#!/usr/bin/env python3
import os, re, io, csv, json, zipfile, tempfile, threading, uuid, string, hashlib, html as html_module
from urllib.parse import quote
from openpyxl import Workbook
from openpyxl.styles import Font
from pathlib import Path
from functools import wraps
from datetime import datetime, timedelta
from zoneinfo import ZoneInfo
from flask import Flask, request, jsonify, send_file, render_template, session, redirect, url_for, Response
from pdf2image import convert_from_path
from pypdf import PdfReader, PdfWriter, PageObject, Transformation
from reportlab.pdfgen import canvas
import pytesseract
import pdfplumber
import psycopg2
from postcode_checker import check_label_postcode, render_pdf_pages, extract_postcode_from_text, is_out_of_area
from psycopg2.extras import RealDictCursor

app = Flask(__name__)
app.secret_key = os.environ.get('ADMIN_PASSWORD', 'changeme') + '_secret'
app.config['MAX_CONTENT_LENGTH'] = 200 * 1024 * 1024
jobs = {}
jobs_lock = threading.Lock()
# job_id -> fingerprint of the exact set of files in that upload. Used so a
# re-upload of the same file(s) replaces its pick-list totals instead of adding
# them again. Cleared when the job finishes.
batch_fingerprints = {}
# job_id -> forced owner (e.g. 'USMAN') when the upload came from Usman's login,
# so every line of that upload is counted as his regardless of SKU. Set in
# upload(), read by the processors, cleared when the job finishes.
job_force_owner = {}
ADMIN_PASSWORD = os.environ.get('ADMIN_PASSWORD', 'M4Mart2026')
USMAN_PASSWORD = os.environ.get('USMAN_PASSWORD', 'Usman2026')
# Faraz's own front-door password for the main app. Defaults to the admin
# password so there's one password to remember; set MAIN_PASSWORD on Railway to
# make it different.
MAIN_PASSWORD = os.environ.get('MAIN_PASSWORD') or ADMIN_PASSWORD
DATABASE_URL = os.environ.get('DATABASE_URL')
WEBSITE_URL = 'pillowfactory.co.uk'


# ── DATABASE ──────────────────────────────────────────────────────────────────

def get_db():
    conn = psycopg2.connect(DATABASE_URL)
    return conn

def init_db():
    """Create tables if they don't exist."""
    try:
        conn = get_db()
        cur = conn.cursor()
        cur.execute('''
            CREATE TABLE IF NOT EXISTS batch_counter (
                id INTEGER PRIMARY KEY DEFAULT 1,
                value INTEGER NOT NULL DEFAULT 0,
                CHECK (id = 1)
            )
        ''')
        cur.execute('''
            INSERT INTO batch_counter (id, value) VALUES (1, 0)
            ON CONFLICT (id) DO NOTHING
        ''')
        cur.execute('''
            CREATE TABLE IF NOT EXISTS sku_aliases (
                id SERIAL PRIMARY KEY,
                normalized_key TEXT NOT NULL,
                raw_sku TEXT NOT NULL,
                canonical_sku TEXT NOT NULL,
                date_added TIMESTAMP NOT NULL DEFAULT NOW(),
                last_seen TIMESTAMP NOT NULL DEFAULT NOW(),
                times_seen INTEGER NOT NULL DEFAULT 1,
                UNIQUE (normalized_key, canonical_sku)
            )
        ''')
        cur.execute('''
            CREATE TABLE IF NOT EXISTS sku_unmapped (
                normalized_key TEXT PRIMARY KEY,
                raw_sku TEXT NOT NULL,
                first_seen TIMESTAMP NOT NULL DEFAULT NOW(),
                last_seen TIMESTAMP NOT NULL DEFAULT NOW(),
                times_seen INTEGER NOT NULL DEFAULT 1,
                dismissed BOOLEAN NOT NULL DEFAULT FALSE
            )
        ''')
        # Merged label PDFs, stored in the DB (not the filesystem) so they
        # survive Railway restarts/redeploys. Kept on a rolling basis for LABEL_RETENTION_DAYS — see
        # cleanup_old_label_files(), called on every /upload.
        cur.execute('''
            CREATE TABLE IF NOT EXISTS label_files (
                job_id TEXT PRIMARY KEY,
                tab TEXT NOT NULL,
                batch_id TEXT,
                filename TEXT NOT NULL,
                file_data BYTEA NOT NULL,
                created_at TIMESTAMP NOT NULL DEFAULT NOW()
            )
        ''')
        # Every pick-list line (SKU + qty) ever generated, one row per SKU
        # per batch — kept for 3 months on a rolling basis (NOT the 2-day
        # window used for label_files), swept by cleanup_old_pick_list_entries().
        # This is what /admin/pick-list-totals sums over for weekly totals.
        cur.execute('''
            CREATE TABLE IF NOT EXISTS pick_list_entries (
                id SERIAL PRIMARY KEY,
                job_id TEXT NOT NULL,
                tab TEXT NOT NULL,
                batch_id TEXT,
                sku TEXT NOT NULL,
                qty INTEGER NOT NULL,
                created_at TIMESTAMP NOT NULL DEFAULT NOW()
            )
        ''')
        # batch_fp = fingerprint of the exact upload (set of file hashes) these
        # rows came from. Lets a re-upload of the same file(s) replace its rows
        # instead of adding duplicates — see save_pick_list_entries().
        cur.execute("ALTER TABLE pick_list_entries ADD COLUMN IF NOT EXISTS batch_fp TEXT")
        # Tracking uploads: remember which order IDs have already had their
        # tracking written to a Tesco / B&Q file, so we never re-upload them.
        cur.execute('''
            CREATE TABLE IF NOT EXISTS tracking_uploads (
                id SERIAL PRIMARY KEY,
                order_id TEXT NOT NULL,
                channel TEXT NOT NULL,
                tracking_number TEXT NOT NULL,
                carrier TEXT NOT NULL,
                job_id TEXT,
                created_at TIMESTAMP NOT NULL DEFAULT NOW(),
                UNIQUE (order_id, channel)
            )
        ''')
        # Tracking files (Tesco xlsx / B&Q csv) stored alongside label files.
        cur.execute('''
            CREATE TABLE IF NOT EXISTS tracking_files (
                id SERIAL PRIMARY KEY,
                job_id TEXT NOT NULL,
                channel TEXT NOT NULL,
                filename TEXT NOT NULL,
                file_data BYTEA NOT NULL,
                order_count INTEGER NOT NULL DEFAULT 0,
                created_at TIMESTAMP NOT NULL DEFAULT NOW()
            )
        ''')
        # Mirakl tracking XLSX templates (one per marketplace)
        cur.execute('''
            CREATE TABLE IF NOT EXISTS tracking_templates (
                marketplace TEXT PRIMARY KEY,
                template_data BYTEA NOT NULL,
                uploaded_at TIMESTAMP NOT NULL DEFAULT NOW()
            )
        ''')
        cur.execute('''
            CREATE TABLE IF NOT EXISTS sku_dimensions (
                sku TEXT PRIMARY KEY,
                weight_kg NUMERIC(6,2) NOT NULL DEFAULT 0,
                length_cm NUMERIC(6,1) NOT NULL DEFAULT 0,
                width_cm NUMERIC(6,1) NOT NULL DEFAULT 0,
                height_cm NUMERIC(6,1) NOT NULL DEFAULT 0,
                item_name TEXT NOT NULL DEFAULT '',
                created_at TIMESTAMP NOT NULL DEFAULT NOW(),
                updated_at TIMESTAMP NOT NULL DEFAULT NOW()
            )
        ''')
        # Fingerprint of every PDF already processed, per tab, so re-uploading
        # the exact same file (e.g. while testing) is recognised and skipped
        # instead of being counted again into the weekly pick-list totals.
        # Rolling 3-month window, swept by cleanup_old_processed_files().
        cur.execute('''
            CREATE TABLE IF NOT EXISTS processed_files (
                id SERIAL PRIMARY KEY,
                file_hash TEXT NOT NULL,
                tab TEXT NOT NULL,
                job_id TEXT,
                batch_id TEXT,
                label_count INTEGER NOT NULL DEFAULT 0,
                filename TEXT,
                created_at TIMESTAMP NOT NULL DEFAULT NOW(),
                UNIQUE (file_hash, tab)
            )
        ''')
        # Owner (USMAN) Amazon-SKU → our-code map. Ownership of a processed line
        # is decided here by the Amazon SKU. Seeded from OWNER_SKU_SEED on every
        # startup (seed_owner_skus). `collides` flags an Amazon SKU that is also
        # one of Faraz's confirmed aliases (should be none; surfaced in /admin).
        cur.execute('''
            CREATE TABLE IF NOT EXISTS owner_skus (
                normalized_key TEXT PRIMARY KEY,
                amazon_sku TEXT NOT NULL,
                our_code TEXT NOT NULL,
                owner TEXT NOT NULL DEFAULT 'USMAN',
                note TEXT NOT NULL DEFAULT '',
                collides BOOLEAN NOT NULL DEFAULT FALSE,
                created_at TIMESTAMP NOT NULL DEFAULT NOW()
            )
        ''')
        # Owner tag on each pick-list line so Usman's volumes are counted and
        # billed separately. NULL = Faraz's own (legacy rows + default).
        cur.execute("ALTER TABLE pick_list_entries ADD COLUMN IF NOT EXISTS owner TEXT")
        # Evri Direct label-provision log — the billing record for postage Faraz
        # provides to Usman. One row per Evri Direct label belonging to USMAN:
        # order number + tracking number + service (Next Day / Standard). Kept
        # permanently (never auto-deleted) so Faraz can charge by any date range.
        cur.execute('''
            CREATE TABLE IF NOT EXISTS usman_evri_labels (
                id SERIAL PRIMARY KEY,
                job_id TEXT,
                batch_id TEXT,
                order_id TEXT,
                tracking_number TEXT,
                service TEXT NOT NULL DEFAULT 'Standard',
                our_codes TEXT NOT NULL DEFAULT '',
                qty INTEGER NOT NULL DEFAULT 0,
                mixed BOOLEAN NOT NULL DEFAULT FALSE,
                created_at TIMESTAMP NOT NULL DEFAULT NOW(),
                UNIQUE (order_id, tracking_number)
            )
        ''')
        # Review list: Usman SKUs seen (detected as his by brand or an 'as Usman'
        # upload) that are NOT on his list yet, so Faraz knows what to add.
        cur.execute('''
            CREATE TABLE IF NOT EXISTS usman_sku_review (
                normalized_key TEXT PRIMARY KEY,
                raw_sku TEXT NOT NULL,
                sample_title TEXT NOT NULL DEFAULT '',
                times_seen INTEGER NOT NULL DEFAULT 1,
                resolved BOOLEAN NOT NULL DEFAULT FALSE,
                first_seen TIMESTAMP NOT NULL DEFAULT NOW(),
                last_seen TIMESTAMP NOT NULL DEFAULT NOW()
            )
        ''')
        conn.commit()
        cur.close()
        conn.close()
        print("Database initialised")
        seed_owner_skus()
    except Exception as e:
        print(f"DB init error: {e}")

def get_next_batch_id():
    """Get and increment batch counter from database."""
    def num_to_letters(num):
        result = ''
        num += 1
        while num > 0:
            num -= 1
            result = string.ascii_uppercase[num % 26] + result
            num //= 26
        return result
    try:
        conn = get_db()
        cur = conn.cursor()
        cur.execute('UPDATE batch_counter SET value = value + 1 WHERE id = 1 RETURNING value')
        n = cur.fetchone()[0] - 1
        conn.commit()
        cur.close()
        conn.close()
        return num_to_letters(n)
    except Exception as e:
        print(f"Batch counter error: {e}")
        return 'A'


# ── LABEL FILE STORAGE (31-day rolling retention) + PICK LIST HISTORY ───────

# How long finished label PDFs are kept and remain downloadable. Was 2 days;
# raised to 31 so a label can be found and reprinted up to a month later.
# A month of batches is a few hundred MB at most, well within Postgres limits.
LABEL_RETENTION_DAYS = 31


def cleanup_old_label_files():
    """Delete label PDFs older than LABEL_RETENTION_DAYS. Called opportunistically
    on every /upload rather than via a separate scheduled worker — Railway has no
    lightweight built-in cron for this app, and an upload-triggered sweep
    keeps the table pruned without adding a second process to run/monitor."""
    try:
        conn = get_db()
        cur = conn.cursor()
        cur.execute("DELETE FROM label_files WHERE created_at < NOW() - INTERVAL '%s days'"
                    % int(LABEL_RETENTION_DAYS))
        conn.commit()
        cur.close()
        conn.close()
    except Exception as e:
        print(f"Label file cleanup error: {e}")


def cleanup_old_pick_list_entries():
    """Delete pick-list history rows older than 3 months, same
    called-on-every-upload approach as cleanup_old_label_files(). This is a
    separate, much longer window than label_files — pick-list rows are tiny
    (~100-150 bytes each) so 3 months of even a busy operation's worth is
    only a few MB, but a fixed retention was requested over "keep forever"."""
    try:
        conn = get_db()
        cur = conn.cursor()
        # USMAN rows are the billing record — never auto-deleted.
        cur.execute("DELETE FROM pick_list_entries WHERE created_at < NOW() - INTERVAL '3 months'"
                    " AND (owner IS NULL OR owner <> 'USMAN')")
        conn.commit()
        cur.close()
        conn.close()
    except Exception as e:
        print(f"Pick list history cleanup error: {e}")


def cleanup_old_processed_files():
    """Delete file fingerprints older than 3 months (same rolling window as
    pick-list history). Keeps duplicate detection effective for recent
    re-uploads without the table growing forever."""
    try:
        conn = get_db()
        cur = conn.cursor()
        cur.execute("DELETE FROM processed_files WHERE created_at < NOW() - INTERVAL '3 months'")
        conn.commit()
        cur.close()
        conn.close()
    except Exception as e:
        print(f"Processed-files cleanup error: {e}")


# ── DUPLICATE UPLOAD HANDLING ────────────────────────────────────────────────
# Re-uploading the exact same PDF(s) — common while testing, retrying after an
# error, or reprinting — used to re-count every SKU into the weekly pick-list
# totals. We now fingerprint the whole upload (the sorted set of file hashes).
# Labels are ALWAYS produced (a re-upload is never blocked), but the pick-list
# contribution of an identical re-upload REPLACES the previous one instead of
# adding to it (see save_pick_list_entries), so the weekly totals don't inflate.

def file_sha256(path):
    """Content hash of a file's bytes, streamed so large PDFs don't load whole."""
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(65536), b''):
            h.update(chunk)
    return h.hexdigest()


def compute_batch_fingerprint(pdf_files):
    """Fingerprint of an entire upload: hash of its files' sorted content
    hashes. Same files (any order) → same fingerprint. None on any error."""
    try:
        hs = sorted(file_sha256(p) for p in pdf_files)
    except Exception:
        return None
    if not hs:
        return None
    return hashlib.sha256('|'.join(hs).encode()).hexdigest()


def batch_fingerprint_seen(batch_fp, tab):
    """True if this exact upload was already turned into pick-list rows on this
    tab before (so the user can be told it's a repeat). Fail-safe: False."""
    if not batch_fp:
        return False
    try:
        conn = get_db()
        cur = conn.cursor()
        cur.execute('SELECT 1 FROM pick_list_entries WHERE batch_fp = %s AND tab = %s LIMIT 1',
                    (batch_fp, tab))
        found = cur.fetchone() is not None
        cur.close()
        conn.close()
        return found
    except Exception:
        return False


def save_label_file(job_id, tab, batch_id, filename, file_bytes):
    """Store a finished merged-labels PDF in the DB, keyed by job_id, so
    /download/<job_id> keeps working for LABEL_RETENTION_DAYS even across app restarts.
    batch_id is stored alongside so the front-end history list can show it."""
    try:
        conn = get_db()
        cur = conn.cursor()
        cur.execute('''
            INSERT INTO label_files (job_id, tab, batch_id, filename, file_data)
            VALUES (%s, %s, %s, %s, %s)
            ON CONFLICT (job_id) DO UPDATE SET
                tab = EXCLUDED.tab, batch_id = EXCLUDED.batch_id,
                filename = EXCLUDED.filename, file_data = EXCLUDED.file_data,
                created_at = NOW()
        ''', (job_id, tab, batch_id, filename, psycopg2.Binary(file_bytes)))
        conn.commit()
        cur.close()
        conn.close()
    except Exception as e:
        print(f"Save label file error: {e}")


def save_pick_list_entries(job_id, tab, batch_id, pick_list):
    """Record every SKU/qty line from a generated pick list. Kept for 3
    months (its own cleanup, separate from the 2-day label-file window —
    see cleanup_old_pick_list_entries()) — this is the running history
    that /admin/pick-list-totals sums for weekly totals.

    Deduplication: if this exact upload (same set of files) was recorded
    before, its previous rows are deleted first so re-running the same file
    replaces its totals instead of adding them again. The fingerprint is
    looked up by job_id from batch_fingerprints, set in upload()."""
    if not pick_list:
        return
    batch_fp = batch_fingerprints.get(job_id)
    try:
        conn = get_db()
        cur = conn.cursor()
        if batch_fp:
            cur.execute('DELETE FROM pick_list_entries WHERE batch_fp = %s AND tab = %s',
                        (batch_fp, tab))
        for entry in pick_list:
            cur.execute('''
                INSERT INTO pick_list_entries (job_id, tab, batch_id, sku, qty, batch_fp, owner)
                VALUES (%s, %s, %s, %s, %s, %s, %s)
            ''', (job_id, tab, batch_id, entry['sku'], entry['qty'], batch_fp,
                  entry.get('owner', OWNER_ME)))
        conn.commit()
        cur.close()
        conn.close()
    except Exception as e:
        print(f"Save pick list history error: {e}")


# ── SKU ALIAS / CANONICAL MAPPING ────────────────────────────────────────────
# Many Amazon listings are duplicates of the same physical product, distinguished
# only by symbols added to the SKU to satisfy Amazon's "no duplicate SKU" rule
# (e.g. HF-P2Px3~ , HF-P2Px3* , HF-P2Px3!! are all the same item as HF-P2Px3).
# '+' and '-' are NOT noise — they carry real meaning (e.g. v-plo+cse = "with case",
# 6372-P2 vs 6372-P4 = different quantities) so they're preserved, with repeated
# runs (++, +++, --, ---) collapsed to a single occurrence so messy OCR variants
# of the *same* meaningful symbol still match each other.
# Matching is exact-only against a confirmed table — nothing is ever auto-merged
# without the user explicitly approving the mapping in /admin.

def normalize_sku_key(sku):
    """Build the lookup key used for alias matching.
    Strips all symbols except + - and . , then collapses runs of + or - into one.
    The dot is preserved so codes like D13.5T (duvet 13.5 tog) keep their meaning
    instead of becoming D135T. Backward compatibility with aliases stored before
    the dot was preserved is handled in get_canonical_sku() via legacy_sku_key()."""
    if not sku:
        return ''
    key = re.sub(r'[^A-Za-z0-9+\-.]', '', sku).upper()
    key = re.sub(r'\+{2,}', '+', key)
    key = re.sub(r'-{2,}', '-', key)
    return key

def _clean_raw_sku(sku):
    """Strip trailing slip text that sometimes leaks into the SKU column, e.g.
    'U2-QEMD-B7D4 Item total £9.99' → 'U2-QEMD-B7D4'. A real SKU never contains
    '£' or the words 'item total', so cutting there is safe."""
    if not sku:
        return sku
    s = re.split(r'(?i)\bitem\s+total\b', sku)[0]
    s = s.split('£')[0]
    # also drop a trailing bare price like '9.99' or '10.99' left dangling
    s = re.sub(r'\s+\d+\.\d{2}\s*$', '', s)
    return re.sub(r'\s+', ' ', s).strip().rstrip(',').strip()

def legacy_sku_key(sku):
    """The pre-dot-preservation key (dots stripped). Used only as a fallback so
    aliases confirmed before normalize_sku_key kept dots still resolve."""
    if not sku:
        return ''
    key = re.sub(r'[^A-Za-z0-9+\-]', '', sku).upper()
    key = re.sub(r'\+{2,}', '+', key)
    key = re.sub(r'-{2,}', '-', key)
    return key

def _ocr_fuzzy_candidates(key):
    """Generate candidate normalized keys by swapping 0↔O and 5↔S at each
    ambiguous position. Caps at 4 ambiguous positions (2^4=16 candidates max)
    to avoid combinatorial blowup on pathological SKUs."""
    SWAPS = {'0': 'O', 'O': '0', '5': 'S', 'S': '5'}
    ambiguous = [i for i, ch in enumerate(key) if ch in SWAPS]
    if not ambiguous:
        return []
    # Cap the number of positions we consider
    ambiguous = ambiguous[:4]
    candidates = []
    for mask in range(1, 2 ** len(ambiguous)):
        chars = list(key)
        for bit, pos in enumerate(ambiguous):
            if mask & (1 << bit):
                chars[pos] = SWAPS[chars[pos]]
        candidate = ''.join(chars)
        if candidate != key:
            candidates.append(candidate)
    return candidates


def get_canonical_sku(raw_sku):
    """Look up raw_sku against confirmed aliases. Returns (canonical_sku, was_mapped).
    If no confirmed mapping exists, tries fuzzy 0↔O / 5↔S correction against
    already-confirmed canonical SKUs before falling back to the unmapped queue.
    A fuzzy match is auto-confirmed as a new alias so the same garbled variant
    resolves instantly next time."""
    if not raw_sku or raw_sku in ('NOT FOUND', 'ERROR'):
        return raw_sku, False
    key = normalize_sku_key(raw_sku)
    if not key:
        return raw_sku, False
    try:
        conn = get_db()
        cur = conn.cursor(cursor_factory=RealDictCursor)
        cur.execute('SELECT canonical_sku FROM sku_aliases WHERE normalized_key = %s LIMIT 1', (key,))
        row = cur.fetchone()
        if row:
            cur.execute('''
                UPDATE sku_aliases SET last_seen = NOW(), times_seen = times_seen + 1
                WHERE normalized_key = %s AND canonical_sku = %s
            ''', (key, row['canonical_sku']))
            conn.commit()
            cur.close()
            conn.close()
            return row['canonical_sku'], True

        # --- Legacy-key fallback (dots stripped) ---
        # Aliases confirmed before normalize_sku_key() preserved the dot were
        # stored under a dot-stripped key. If the current key differs, try the
        # legacy form so those older mappings keep resolving.
        lkey = legacy_sku_key(raw_sku)
        if lkey and lkey != key:
            cur.execute('SELECT canonical_sku FROM sku_aliases WHERE normalized_key = %s LIMIT 1', (lkey,))
            lrow = cur.fetchone()
            if lrow:
                cur.execute('''
                    UPDATE sku_aliases SET last_seen = NOW(), times_seen = times_seen + 1
                    WHERE normalized_key = %s AND canonical_sku = %s
                ''', (lkey, lrow['canonical_sku']))
                conn.commit()
                cur.close()
                conn.close()
                return lrow['canonical_sku'], True

        # --- Fuzzy 0↔O / 5↔S fallback ---
        # Only fires when exact lookup found nothing. Generates candidates by
        # swapping these two known OCR-error pairs and checks if any single
        # candidate matches an already-confirmed alias. If exactly one matches,
        # use it and auto-register this garbled variant as a new confirmed alias.
        candidates = _ocr_fuzzy_candidates(key)
        if candidates:
            placeholders = ','.join(['%s'] * len(candidates))
            cur.execute(f'''
                SELECT DISTINCT normalized_key, canonical_sku FROM sku_aliases
                WHERE normalized_key IN ({placeholders})
            ''', candidates)
            fuzzy_rows = cur.fetchall()
            # Deduplicate by canonical_sku — we want exactly one distinct canonical
            distinct_canonicals = {}
            for fr in fuzzy_rows:
                distinct_canonicals[fr['canonical_sku']] = fr['normalized_key']
            if len(distinct_canonicals) == 1:
                matched_canonical = list(distinct_canonicals.keys())[0]
                print(f"OCR fuzzy match: '{raw_sku}' (key={key}) → '{matched_canonical}' "
                      f"(via 0↔O/5↔S swap)")
                # Auto-register as a confirmed alias so it's instant next time
                cur.execute('''
                    INSERT INTO sku_aliases (normalized_key, raw_sku, canonical_sku, date_added, last_seen, times_seen)
                    VALUES (%s, %s, %s, NOW(), NOW(), 1)
                    ON CONFLICT (normalized_key, canonical_sku) DO UPDATE
                    SET raw_sku = EXCLUDED.raw_sku, last_seen = NOW()
                ''', (key, raw_sku, matched_canonical))
                # Clean up from unmapped queue if it was there
                cur.execute('DELETE FROM sku_unmapped WHERE normalized_key = %s', (key,))
                conn.commit()
                cur.close()
                conn.close()
                return matched_canonical, True

        # No confirmed mapping and no fuzzy match — log/refresh in the unmapped queue
        cur.execute('''
            INSERT INTO sku_unmapped (normalized_key, raw_sku, first_seen, last_seen, times_seen, dismissed)
            VALUES (%s, %s, NOW(), NOW(), 1, FALSE)
            ON CONFLICT (normalized_key) DO UPDATE
            SET last_seen = NOW(), times_seen = sku_unmapped.times_seen + 1,
                raw_sku = EXCLUDED.raw_sku
        ''', (key, raw_sku))
        conn.commit()
        cur.close()
        conn.close()
        return raw_sku, False
    except Exception as e:
        print(f"SKU alias lookup error: {e}")
        return raw_sku, False


# ── OWNER (USMAN) SKUs ────────────────────────────────────────────────────────
# A second owner (USMAN) whose orders Faraz fulfils through his own account.
# Ownership is decided by the *Amazon SKU* (the raw code read off the label /
# slip), NOT by the short "our code" — because the same physical product can be
# sold by both owners under the same our-code but different Amazon SKUs. When a
# read SKU matches one of Usman's Amazon SKUs we (a) stamp OUR code on the label
# just like Faraz's own, and (b) tag that line's record as USMAN so his volumes
# are counted and billed separately. Everything else stays Faraz's, untouched.
#
# OWNER_SKU_SEED is loaded from "Usman SKU codes v11.xlsx" and upserted into the
# owner_skus table on startup (seed_owner_skus), so a GitHub deploy loads it with
# no shell step. Add later lists the same way (append to the seed) or via the
# /admin/owner-skus page.
OWNER_USMAN = 'USMAN'
OWNER_ME = 'ME'

# (amazon_sku, our_code, note) — auto-generated from the latest workbook, 509 rows.
OWNER_SKU_SEED = [
    ('YN-NA9X-P4C5', 'B-FLT-BL-D', ''),
    ('5C-J9PY-ZEGG', 'B-FLT-BL-S', ''),
    ('BU-CFYH-8FLA', 'B-FLT-CR-D', ''),
    ('QL-3H5J-EJ3V', 'B-FLT-LC-D', ''),
    ('VL-5PB1-FT0H', 'B-FLT-PK-D', ''),
    ('BP-O3QJ-ZMC0', 'B-FLT-WH-D', ''),
    ('IL-47WU-41P2', 'B-FLT-WH-K', ''),
    ('38-JZDC-JSA0', 'B-SET-WH-K', 'CHECK: title says Fitted/Flat, variation does not say which'),
    ('6H-ZKS2-13H1', 'BLST-D+GRY', ''),
    ('PK-92R1-A87Y', 'BLST-D+PK', ''),
    ('YQ-67GV-PMEW', 'BLST-K+PK', ''),
    ('QO-039B-0D3F', 'BLST-S+BK', ''),
    ('HT-91HN-UXHP', 'BLST-S+CR', ''),
    ('FW-ITPE-QLXR', 'BLST-SD+WN', ''),
    ('H1-D841-E3Y0', 'BLST-SK+LA', ''),
    ('TE-GXLC-3UMZ', 'BLST-SK+WN', ''),
    ('DA-95OB-FL3V', 'BOX-P2', ''),
    ('8H-FB5Q-P02R', 'BOX-P4', ''),
    ('Q6-SYZE-H6NH', 'D13.5T-D', ''),
    ('IF-BYS5-TS6F', 'T200-FLT-PK-D', ''),
    ('UF-5ZXV-RTPU', 'T200-FLT-WH-S', ''),
    ('TC-VQ2U-RSBW', 'FLT-BR-D', ''),
    ('FD-V81X-APAN', 'FLT-BR-S', ''),
    ('7Z-P78L-4QP2', 'FLT-FU-D', ''),
    ('FLAT-KFUSH-FBA', 'FLT-FU-K', ''),
    ('H2-49VE-2AHH', 'FLT-FU-S', ''),
    ('28-1QA2-ECYJ', 'FLT-SL-SK', ''),
    ('EV-U9B7-1A9H', 'FLT-LC-D', ''),
    ('1C-MI74-OWN2', 'FLT-LC-K', ''),
    ('5J-XQ19-ABCG', 'FLT-LM-D', ''),
    ('LM-3Q7G-QXUL', 'FLT-MB-SK', ''),
    ('E9-6R7R-TPR5', 'FLT-MNT-D', ''),
    ('U2-QEMD-B7D4', 'FLT-MNT-S', ''),
    ('B4-CGEN-P5CG', 'FLT-NV-SK', ''),
    ('60-4TOJ-74KZ', 'FLT-PK-D', ''),
    ('PL-2RHE-53WQ', 'FLT-PK-K', ''),
    ('2P-AV4I-1QQJ', 'FLT-PK-S', ''),
    ('O4-4EGX-MUM7', 'FLT-PLM-S', ''),
    ('L7-0MOD-YQE1', 'FLT-RBL-D', ''),
    ('4Z-EJT4-CYYO', 'FLT-RBL-S', ''),
    ('AU-9EWI-XWJ1', 'FLT-TL-D', ''),
    ('1O-OHJB-95SQ', 'FLT-TL-K', ''),
    ('05-XF1L-X1JW', 'FLT-WH-K', ''),
    ('2O-00W1-8UA1', 'FLT-WH-S', ''),
    ('AP-SX7M-DR2J', 'FLT-WN-D', ''),
    ('AN-172I-5U11', 'FM-18X16X3', ''),
    ('OL-OTNN-6G00', 'FM-18X18X1-P4', ''),
    ('NQ-MYE9-EL13', 'FM-18X18X2-P4', ''),
    ('DY-IKVA-H38E', 'FM-18X18X2-P8', ''),
    ('SY-CLKX-BK6B', 'FM-18X18X4', ''),
    ('TK-CREE-YNQZ', 'FTD40-BR-D', ''),
    ('T4-ZAF3-0QOM', 'FTD40-FU-K', ''),
    ('DFTD-FBA-DLATTE', 'FTD40-LA-D', ''),
    ('FM-Y662-4ET1', 'FTD40-MNT-SK', ''),
    ('XH-PLAA-CMHL', 'FTD40-PLM-K', ''),
    ('5H-M8ZX-RNM5', 'FTD40-PLM-S', ''),
    ('NL-V9W5-IFUG', 'FTD40-PLM-SK', ''),
    ('QS-IZ23-OJSV', 'FTD40-RBL-S', ''),
    ('UL-4G6L-IEK3', 'FTD40-RD-SK', ''),
    ('R2-4CNW-15GX', 'FTD40-TL-D', ''),
    ('C8-1IXZ-Y1L7', 'FTD40-TL-K', ''),
    ('T9-VZ3Z-MAOD', 'FTD40-TL-S', ''),
    ('AZ-VQX5-MVKK', 'FTD40-WH-SD', ''),
    ('FO-D040-6MGB', 'FTD40-WN-K', ''),
    ('U3-IHEI-7VHN', 'LNB-S', ''),
    ('4U-DB6A-IWWE', 'LNB-SD', ''),
    ('XJ-S6T1-EMLU', 'LNH-S', ''),
    ('70-JJDR-EOR5', 'PC-RD', ''),
    ('A2-7OEU-7UZ3', 'T200-PC-PK', 'Listed under a sheet title but the variation is pillowcases only'),
    ('W7-VHH3-LEZN', 'PC-PLM', 'Listed under a sheet title but the variation is pillowcases only'),
    ('GW-086B-AYHD', 'PC-TL', 'Listed under a sheet title but the variation is pillowcases only'),
    ('9G-I7F9-MKMG', 'PC-WN', 'Listed under a sheet title but the variation is pillowcases only'),
    ('6I-VONB-U825', 'PC-BR', 'Listed under a sheet title but the variation is pillowcases only'),
    ('Z5-UHZC-PIMF', 'PC-LM', 'Listed under a sheet title but the variation is pillowcases only'),
    ('5J-5FD7-MX18', 'PTK-LC-SD', ''),
    ('Z0-F646-64J9', 'PTK-LA-SD', ''),
    ('QQ-3KCC-BWG4', 'PTK-PK-SD', ''),
    ('MS-4516-5VWO', 'QLT-P1', ''),
    ('BHSP2', 'STR-P2', ''),
    ('BHSP4', 'STR-P4', ''),
    ('69-7CZH-LJOX', 'VAL-WH-D', ''),
    ('AJ-5VAM-4EFU', 'GF-D', ''),
    ('RO-VIK7-TCPZ', 'GF-D', ''),
    ('RS-56SI-4HLX', 'GF-K', ''),
    ('PJ-I7U2-CGYS', 'GF-S', ''),
    ('84-089C-OV5C', 'GF-SD', ''),
    ('8S-59C5-2SF9', 'GF-SD', ''),
    ('7Q-V69W-734S', 'GF-K', 'Another SKU of an item already coded'),
    ('PP-S65Y-L505', 'GF-S', 'Another SKU of an item already coded'),
    ('AO-SDYH-VUYR', 'FM-18X18X2-P4', 'Another SKU of an item already coded'),
    ('YM-2SKQ-ACEP', 'FM-18X18X1-P4', 'Another SKU of an item already coded'),
    ('KX-Z6NI-EHD4', 'STR-P4', 'Another SKU of an item already coded'),
    ('46-X3MP-26UP', 'FLT-CR-S', 'Added from 2-month report'),
    ('2J-Q2MI-V96X', 'DRFT-BG-P2', 'Added from 2-month report'),
    ('LX-A2N6-OG8O', 'DRFT-BG-P2', 'Added from 2-month report'),
    ('ZR-AK96-Z7K1', 'BLST-K+LA', 'Added from 2-month report'),
    ('50-7M3Q-NZDU', 'FTD40-RD-D', 'Added from 2-month report'),
    ('2A-YWZJ-AHIY', 'FTD40-RD-D', 'Added from 2-month report'),
    ('9H-5X0F-7543', 'BLST-K+GRY', 'Added from 2-month report'),
    ('6N-C5EG-FPWC', 'D15T-K', 'Added from 2-month report'),
    ('9O-4KK4-AW2V', 'PC-RD', 'Added from 2-month report'),
    ('B6-9OLJ-85ZV', 'PC-RD', 'Added from 2-month report'),
    ('M8-4O0C-QBXF', 'FLT-GRY-D', 'Added from 2-month report'),
    ('HW-ZUKI-LYRO', 'FTD40-LA-D', 'Another SKU of an item already coded'),
    ('9Q-W55A-708C', 'FLT-WN-S', 'Added from 2-month report'),
    ('2M-9EVI-U7F9', 'FLT-PLM-D', 'Added from 2-month report'),
    ('U7-J92M-W0ME', 'FTD40-RD-K', 'Added from 2-month report'),
    ('77-E7RN-P1UN', 'FTD40-RD-K', 'Added from 2-month report'),
    ('FLAT-SBLK-FBA', 'FLT-BK-S', 'Added from 2-month report'),
    ('J1-DLUG-JPFN', 'FLT-BK-S', 'Added from 2-month report'),
    ('6T-RRI5-K2JO', 'FLT-TL-SK', 'Added from 2-month report'),
    ('LP-QYFH-9J1T', 'FLT-WH-D', 'Added from 2-month report'),
    ('FLAT-DCRM-FBA', 'FLT-CR-D', 'Added from 2-month report'),
    ('3V-Y86W-LKXD', 'FLT-CR-D', 'Added from 2-month report'),
    ('H8-2XCK-6IFO', 'FTD40-WN-D', 'Added from 2-month report'),
    ('FLAT-SPNK-FBA', 'FLT-PK-S', 'Another SKU of an item already coded'),
    ('7C-Q91K-1ITC', 'FLT-LM-S', 'Added from 2-month report'),
    ('MF-R7EI-HO2P', 'B-FLT-GRY-D', 'Added from 2-month report'),
    ('94-5RJI-HWBM', 'B-FLT-GRY-SK', 'Added from 2-month report'),
    ('OO-DA0J-MXXZ', 'TDY-BR-K', 'Added from 2-month report'),
    ('VAL4FT-FBA-WHITE', 'VAL-WH-SD', 'Added from 2-month report'),
    ('ND-96LZ-OEUP', 'VAL-WH-SD', 'Added from 2-month report'),
    ('V4FT-FBA-BROWN', 'VAL-BR-SD', 'Added from 2-month report'),
    ('PK-HMPU-1ZCL', 'VAL-BR-SD', 'Added from 2-month report'),
    ('OY-D88I-34MH', 'BLST-S+PK', 'Added from 2-month report'),
    ('ZC-9E6I-CHLA', 'BLST-K+CR', 'Added from 2-month report'),
    ('12-M3IR-A5WE', 'BLST-SD+GRY', 'Added from 2-month report'),
    ('OQ-71PL-JW7H', 'BLST-D+BK', 'Added from 2-month report'),
    ('CT-9UNA-WATF', 'BLST-D+LA', 'Added from 2-month report'),
    ('H2-3Z09-UY6C', 'STR-P2', 'Another SKU of an item already coded'),
    ('OZ-5DZZ-2RDA', 'FM-20X18X2', 'Added from 2-month report'),
    ('EF-KUAU-CR66', 'FLT-RBL-SK', 'Added from 2-month report'),
    ('YB-IHC5-MIIC', 'FLT-FU-K', 'Another SKU of an item already coded'),
    ('2Y-7ZCS-7GBJ', 'FLT-BR-SK', 'Added from 2-month report'),
    ('QD-21FF-CKA4', 'FTD40-BK-S', 'Added from 2-month report'),
    ('FLAT-SRED-FBA', 'FLT-RD-S', 'Added from 2-month report'),
    ('PQ-UHJP-YRZ5', 'FLT-RD-S', 'Added from 2-month report'),
    ('SY-4SRO-56SL', 'FTD40-PLM-D', 'Added from 2-month report'),
    ('HN-XMNG-XIF8', 'FLT-LC-K', 'Another SKU of an item already coded'),
    ('FLAT-DRED-FBA', 'FLT-RD-D', 'Added from 2-month report'),
    ('0O-ML3R-VY4R', 'FLT-RD-D', 'Added from 2-month report'),
    ('5V-8WD7-8SLQ', 'FTD40-RBL-D', 'Added from 2-month report'),
    ('VD-W3S9-JXHY', 'PC-LA', 'Added from 2-month report'),
    ('Q3-HB40-K85I', 'PC-LA', 'Added from 2-month report'),
    ('JK-QOD3-NETT', 'FLT-PCH-D', 'Added from 2-month report'),
    ('FLAT-SFUSH-FBA', 'FLT-FU-S', 'Another SKU of an item already coded'),
    ('6H-VBHS-EPZO', 'FLT-CR-SK', 'Added from 2-month report'),
    ('FLAT-DGRY-FBA', 'FLT-SL-D', 'Added from 2-month report'),
    ('6X-OR7H-7L8O', 'FLT-SL-D', 'Added from 2-month report'),
    ('LO-S24O-Z8OB', 'FLT-BK-D', 'Added from 2-month report'),
    ('RV-DF0R-VDHO', 'FLT-BK-D', 'Added from 2-month report'),
    ('G5-KPVU-Q74N', 'FLT-WN-SK', 'Added from 2-month report'),
    ('X3-AHTW-DJKV', 'FLT-SL-K', 'Added from 2-month report'),
    ('ZA-H7FV-V7I5', 'FLT-SL-K', 'Added from 2-month report'),
    ('GQ-7L7V-0HEN', 'FTD40-FU-D', 'Added from 2-month report'),
    ('0P-XK6S-M2OI', 'FLT-LC-S', 'Added from 2-month report'),
    ('Q2-HES7-W1LP', 'FTD40-BR-K', 'Added from 2-month report'),
    ('4Q-UH2K-RH0S', 'FTD40-PK-D', 'Added from 2-month report'),
    ('IP-G5B9-JEJI', 'PC-RBL', 'Added from 2-month report'),
    ('DFTD-FBA-SCREAM', 'FTD40-CR-S', 'Added from 2-month report'),
    ('PS-8CHH-5A4D', 'FTD40-CR-S', 'Added from 2-month report'),
    ('DFTD-FBA-BKING', 'FTD40-BK-K', 'Added from 2-month report'),
    ('RS-YP4U-TW24', 'FTD40-BK-K', 'Added from 2-month report'),
    ('UT-1WO8-7CFL', 'FLT-NV-S', 'Added from 2-month report'),
    ('DFTD-FBA-BDOUBLE', 'FTD40-BK-D', 'Added from 2-month report'),
    ('16-XD0K-FSI9', 'FTD40-BK-D', 'Added from 2-month report'),
    ('FLAT-SGRY-FBA', 'FLT-SL-S', 'Added from 2-month report'),
    ('7Y-PW4Y-VO9U', 'FLT-SL-S', 'Added from 2-month report'),
    ('WA-2TV3-4V4J', 'FLT-TL-S', 'Added from 2-month report'),
    ('QU-G5IL-9AIN', 'U-MNK-CR-K', 'Added from 2-month report'),
    ('UY-K72M-0R6X', 'U-MNK-TAN-D', 'Added from 2-month report'),
    ('P6-A13T-YLY9', 'FLT-FU-D', 'Added from 2-month report'),
    ('77-0IKH-FUH1', 'B-FLT-WH-S', 'Added from 2-month report'),
    ('7U-1OZL-47OR', 'B-FLT-PK-S', 'Added from 2-month report'),
    ('ZQ-G9D3-X0H5', 'B-FLT-BK-D', 'Added from 2-month report'),
    ('J8-C17W-OX0N', 'B-FLT-GRY-S', 'Added from 2-month report'),
    ('II-Z2BV-ZQ80', 'B-FLT-GRY-K', 'Added from 2-month report'),
    ('2Z-PC7S-HJKJ', 'B-SET-WH-K', 'Another SKU of an item already coded'),
    ('5C-1KHW-ROWM', 'B-SET-RD-K', 'Added from 2-month report'),
    ('EK-5CGT-UBO3', 'B-SET-RD-K', 'Added from 2-month report'),
    ('9F-X2TZ-1JTC', 'DRFT-CR-P2', 'Added from 2-month report'),
    ('K8-0J2B-MHA1', 'DRFT-GN-P2', 'Added from 2-month report'),
    ('VY-NRP1-C0WJ', 'PC-LM', 'Added from 2-month report'),
    ('43-ZBYJ-RK1B', 'PTK-LM-K', 'Added from 2-month report'),
    ('SK-DNH1-N0DT', 'PC-PK', 'Added from 2-month report'),
    ('AB-B768-LUXM', 'PC-TL', 'Added from 2-month report'),
    ('VE-RQSF-AW65', 'PC-SL', 'Added from 2-month report'),
    ('W8-XI41-93SN', 'FTD40-CR-SD', 'Added from 2-month report'),
    ('HQ-VYPG-I46E', 'FTD40-PUP-SD', 'Added from 2-month report'),
    ('6E-76RC-9CJU', 'BLST-D+CR', 'Added from 2-month report'),
    ('6W-DUGZ-E9OF', 'BLST-K+WH', 'Added from 2-month report'),
    ('29-4RVR-U7R0', 'BLST-SK+CR', 'Added from 2-month report'),
    ('H1-61Y1-28A1', 'BLST-K+BK', 'Added from 2-month report'),
    ('YJ-WNGC-SFNP', 'BLST-SK+GRY', 'Added from 2-month report'),
    ('S9-W2LG-KEV5', 'BLST-SD+LA', 'Added from 2-month report'),
    ('V8-KQQ7-KBA2', 'BLST-S+WH', 'Added from 2-month report'),
    ('05-ZSSE-6B83', 'D15T-D', 'Added from 2-month report'),
    ('ZP-3LJJ-92P1', 'D15T-S', 'Added from 2-month report'),
    ('S4-JRM0-DO6X', 'U-6323', 'Added from 2-month report'),
    ('F6-JCBU-GAMP', 'QLT-P4', 'Added from 2-month report'),
    ('JN-WYDO-U2EV', 'FM-18X18X2-P8', 'Another SKU of an item already coded'),
    ('CP-HSJC-9ESQ', 'FM-18X18X1-P2', 'Added from 2-month report'),
    ('B7-NN16-QJO2', 'FM-18X18X1-P2', 'Added from 2-month report'),
    ('KC-AZV7-AYKW', 'BOX-P1', 'Added from 2-month report'),
    ('DT-KX6Y-P784', 'DRFT-GRY-P4', 'Added from 2-month report'),
    ('F7-48WX-2S8Y', 'FM-24X24X4', 'Added from 2-month report'),
    ('UU-63FO-YY78', 'FM-18X18X2', 'Added from 2-month report'),
    ('LF-7QYL-SU4P', 'FM-22X20X2', 'Added from 2-month report'),
    ('X5-QHXB-8S18', 'DOG-BR-PAW-XL', ''),
    ('SA-YNHF-0XF3', 'DRFT-SL-P1', ''),
    ('1J-IEP1-OHE3', 'GF-D', ''),
    ('7K-TUF3-MKYR', 'GF-SD', ''),
    ('E5-CL03-YEMD', 'DUCK-P2', ''),
    ('inner-Foam M', 'DOGIN-FM-M', ''),
    ('inner-fiber M', 'DOGIN-FIB-M', ''),
    ('EA-3FVL-CTDQ', 'GF-K', ''),
    ('XN-J6Y3-6PC8', 'GF-SK', ''),
    ('0K-9VXO-1T1C', 'DRFT-TXBR-P1', ''),
    ('ZR-ZPNS-BDSA', 'GF-S', ''),
    ('COOL-S PILLOW P2', 'STR-P2', ''),
    ('MC-Y3L9-I5M6', 'FLT-MB-K', ''),
    ('1U-Q6IS-XW6A', 'DRFT-BK-P1', ''),
    ('9Z-C902-ZUKD', 'FM-16X16X2', ''),
    ('5B-WWQV-FR70', 'WOOL-P4', ''),
    ('A2-1AMV-WPYM', 'FTD25-DE-SD', ''),
    ('AX-YGXY-35AF', 'DOG-RD-PAW-L', ''),
    ('5K-C7LC-R3VB', 'BLST-SD+BK', ''),
    ('33-QS7F-Z5RN', 'VAL-WH-S', ''),
    ('3I-YUY4-UHWU', 'VAL-WH-D', ''),
    ('AW-1X94-57AK', 'DRFT-CV-GRY-P1', ''),
    ('3K-OGWG-ANFK', 'CUSH-16-P4', ''),
    ('WH-4Y6O-A14Q', 'FM-14X14X1', ''),
    ('UE-X6W3-6AXS', 'CUSH-14-P2', ''),
    ('68-3652-TUC3', 'BPC-GRY-S', ''),
    ('WL-ACOB-GNYA', 'FLT-PK-D', ''),
    ('XQ-267H-CPYO', 'FLT-MB-SK', ''),
    ('5J-7ZHH-YN0G', 'FLT-FU-S', ''),
    ('H9-WYY4-Q0M3', 'BLST-S+RD', ''),
    ('JO-74FV-QDSH', 'VAL-PK-D', ''),
    ('SX-SR73-IDMB', 'VAL-WH-K', ''),
    ('NX-9TYX-OU5R', 'DRFT-NV-P1', ''),
    ('LA-733P-G09A', 'WOOL-P2', ''),
    ('V7-QZSD-GQRJ', 'BLST-D+BL', ''),
    ('TB-EDMK-8O48', 'VAL-CR-K', ''),
    ('PU-2ZN2-V85I', 'DRFT-TRD-P1', ''),
    ('B4-MVVQ-GR8T', 'FLT-PCH-S', ''),
    ('FR-LI4V-EQO7', 'FLT-WH-S', ''),
    ('2P-DKDK-FAJJ', 'QPTR-P1', ''),
    ('BAMB-3FT', 'LNB-S', ''),
    ('7G-050G-ICB1', 'BLST-D+GRY', ''),
    ('CJ-SHVE-NBO2', 'VAL-MB-D', ''),
    ('LH-OYJT-HNJF', 'VAL-RD-D', ''),
    ('OF-X01V-GQ5R', 'PC-PK', ''),
    ('YN-Y8PP-DK2T', 'SEAT-BR-P4', ''),
    ('GJ-UTL8-5VQ2', 'VPC-CR', ''),
    ('BAMB-5FT', 'LNB-K', ''),
    ('RS-3Y3R-8BR1', 'U-6323-BAM', ''),
    ('D1-3Y4G-7HSV', 'PC-LA', ''),
    ('RU-J0EV-OYUA', 'FLT-WH-D', ''),
    ('YP-9ZJ4-9L9Q', 'PC-WH', ''),
    ('QUILTED-HP2', 'QLT-P2', ''),
    ('BLK-4.6FT', 'BLST-D+BK', ''),
    ('LE-ALOZ-5P8S', 'QPTR-P2', ''),
    ('54-AVIH-8GSH', 'DRFT-CR-P1', ''),
    ('SW-WASW-GG17', 'DOG-BL-BONE-L', ''),
    ('0L-058B-C4ZC', 'T200-FTD40-WH-SD', ''),
    ('48-CKYV-Z7A9', 'DOG-BK-PAW-L', ''),
    ('YR-7U64-M6SD', 'WOOL-P1', ''),
    ('YD-XJ0B-0EHN', 'VAL-GRY-K', ''),
    ('P5-4DI0-QXZ3', 'FTD40-RD-K', ''),
    ('VD-VUUI-EKKP', 'FTD40-TL-K', ''),
    ('98-AIAP-ET3X', 'VAL-NV-K', ''),
    ('SL-9C6P-A09Q', 'DRFT-PK-P1', ''),
    ('K9-WLWI-1NP8', 'VAL-MNT-D', ''),
    ('U9-ZG6W-TV69', 'B-FTD25-WH-K', ''),
    ('1M-J9FD-DTKD', 'B-PC-WH', ''),
    ('17-DQAA-25NL', 'CUSH-18-P6', ''),
    ('BAMB-4FT', 'LNB-SD', ''),
    ('14-9YT8-EY9K', 'VAL-SBL-SD', ''),
    ('N9-ATRW-2KI8', 'DOG-FUR-GIRAFFE-L', ''),
    ('N9-ATS2-2KI8', 'DOG-FUR-GRY-L', ''),
    ('LP-2D61-QCZ5', 'VAL-WH-SD', ''),
    ('GE-A9PS-HSDH', 'VAL-TL-D', ''),
    ('4L-2T2E-HGPD', 'VAL-BK-S', ''),
    ('18-1', 'FM-18X18X1-P2', ''),
    ('63-UPEJ-FLRM', 'VAL-DE-D', ''),
    ('ZB-YY60-2VJO', 'VAL-SBL-SD', ''),
    ('BS-Y7Q2-IUVT', 'BLST-SD+CR', ''),
    ('P6-WBZW-MSK8', 'FM-18X18X1', ''),
    ('IL-4C0W-DRRO', 'FLT-CR-D', ''),
    ('UW-FCSS-T81Q', 'PC-CR', ''),
    ('FG-FUVE-IJZ0', 'FTD25-CR-D', ''),
    ('E9-HEQQ-PS64', 'CUSH-20-P2', ''),
    ('XD-JB3R-XU4V', 'VAL-BR-S', ''),
    ('6T-RIB1-SZ31', 'VAL-FU-SK', ''),
    ('LE-YI5Z-2XP9', 'BLST-SK+WH', ''),
    ('5J-Z18D-I0T5', 'FTD40-RBL-D', ''),
    ('WF-07I5-U516', 'VAL-CR-D', ''),
    ('G4-NSYV-B6TQ', 'FM-24X24X2-P2', ''),
    ('J4-DNPB-6Z64', 'DOG-FUR-GRY-XL', ''),
    ('QUILTED-HP4', 'QLT-P4', ''),
    ('VZ-81IX-YP3P', 'QPTR-P4', ''),
    ('J7-99QE-TTUC', 'FM-24X24X3', ''),
    ('YK-I958-UEN5', 'U-6050+SL', ''),
    ('NU-82UF-GR5R', 'BLST-SK+MB', ''),
    ('BAMB-4.6FT', 'LNB-D', ''),
    ('65-9JRE-D1XR', 'FLT-RBL-S', ''),
    ('BW-CWKJ-WE9J', 'VAL-PK-S', ''),
    ('54-8LU6-CCXE', 'U-6050+PK', ''),
    ('18-2', 'FM-18X18X2-P2', ''),
    ('UE-MSCA-V8KH', 'CUSH-14-P2', ''),
    ('IJ-4DSH-7N02', 'BLST-S+WH', ''),
    ('3L-ARJI-VXBY', 'PC-WH', ''),
    ('TX-PRRG-E2CU', 'CUSH-18-P4', ''),
    ('WH-VCPJ-9UCC', 'VP+PK', ''),
    ('H0-KTUS-A6CG', 'FLT-RBL-S', ''),
    ('2J-1H66-5C5M', 'CUSH-12-P4', ''),
    ('GF-4RFA-NR6M', 'CUSH-16-P2', ''),
    ('WW-RAVO-DBLU', 'BLST-K+GRY', ''),
    ('FU-NMYA-HT9R', 'FM-16X16X1-P2', ''),
    ('TV-QBWX-YOHJ', 'BLST-K+LA', ''),
    ('EZ-GHMP-BDU0', 'DOG-FUR-ZEBRA-L', ''),
    ('VT-N2H3-7NS1', 'VP+WH', ''),
    ('QUILTED-SP', 'QLT-P1', ''),
    ('D4-MFME-K2B1', 'CUSH-14-P4', ''),
    ('BOL-3FTWINE', 'BLST-S+WN', ''),
    ('GM-0Y55-1UWY', 'CUSH-16-P2', ''),
    ('S2-YCWB-SH1J', 'BLST-SK+GRY', ''),
    ('HH-TJWO-BZJ4', 'CUSH-18-P2', ''),
    ('GH-8F5Q-02T0', 'CUSH-12-P2', ''),
    ('inner-Foam XL', 'DOGIN-FM-XL', ''),
    ('49-CT0F-4EYW', 'VP+BK', ''),
    ('AB-4DK4-V4JW', 'DOG-BL-HAPPY-L', ''),
    ('E6-NX8P-S43C', 'VP-BAM', ''),
    ('TI-W4I6-PPU1', 'FM-17X17X2-P2', ''),
    ('XW-5L0U-3RFQ', 'VP+BL', ''),
    ('C5-GQWJ-UDXO', 'DCS-ISB-RD-D', ''),
    ('SE-MRM3-IQIL', 'VPC-CF', ''),
    ('C3-DLBM-RH7W', 'U-6050+GRY', ''),
    ('7Z-V9UB-5ANK', 'BLST-S+BK', ''),
    ('1N-I3DE-4Y46', 'BLST-D+TL', ''),
    ('5C-EQRB-U63R', 'PC-LA', ''),
    ('I2-GE30-6SOC', 'FM-18X18X3-P2', ''),
    ('AM-ZZ8Y-A3A4', 'CUSH-14-P4', ''),
    ('09-10QF-DEN8', 'CUSH-18-P1', ''),
    ('TD-XZNO-ADMA', 'BLST-K+BK', ''),
    ('CQ-9XYS-4FQZ', 'CUSH-20-P4', ''),
    ('QG-OAK7-ANNN', 'CUSH-16-P4', ''),
    ('P4-CGHN-BN8S', 'VP+GRY', ''),
    ('BH-NPON-W24G', 'FLT-BK-S', ''),
    ('WT-A1Z6-44SL', 'FLT-PLM-SK', ''),
    ('LV-35J6-NJW6', 'VAL-PLT-WH-S', ''),
    ('Y0-54NS-LMUC', 'CUSH-18-P8', ''),
    ('BOL-3FTWHITE', 'BLST-S+WH', ''),
    ('I8-HR0R-J4C5', 'BLST-SK+MNT', ''),
    ('XM-CH6C-SIGB', 'VP+RD', ''),
    ('7G-121K-K2D7', 'VPC-BK', ''),
    ('QUILTED-HP6', 'QLT-P6', ''),
    ('6Z-Y9EI-VKNK', 'BLST-D+WH', ''),
    ('3V-OUAC-CYKL', 'U-MNK-PUP-S', ''),
    ('4P-ULR1-QDBP', 'BLST-K+BL', ''),
    ('SM-CPF7-1RE3', 'FM-17X17X1', ''),
    ('D6-UWOK-V2VB', 'FTD40-GRY-D', ''),
    ('DA-LUGU-QVLI', 'PC-GRY', ''),
    ('MY-MRCX-SUF4', 'U-6050+AQ', ''),
    ('BOL-4.6FTWHT', 'BLST-D+WH', ''),
    ('6U-L941-JP6L', 'VP+CR', ''),
    ('X0-2TH6-RT3L', 'BLST-SK+PK', ''),
    ('O3-6UKM-UV1K', 'FM-18X18X2', ''),
    ('3R-F733-M8I7', 'CUSH-18-P4', ''),
    ('71-DFU1-3KWL', 'LNH-SD', ''),
    ('IR-PYM7-5QMH', 'FLT-WN-SK', ''),
    ('AO-R5CG-OOY1', 'BAM-P1', ''),
    ('TU-5UYM-HYGC', 'FLT-CR-K', ''),
    ('COOL-S PILLOW P4', 'STR-P4', ''),
    ('OS-QAVR-IJQ8', 'FM-24X24X1-P2', ''),
    ('C3-7H1J-4HM2', 'BLST-K+BL', ''),
    ('S9-NNR1-322T', 'BLST-K+BL', ''),
    ('EF-J3QU-9WT4', 'T200-FTD40-CR-K', ''),
    ('D7-0IL3-5V6L', 'FTD25-WH-S', ''),
    ('TG-547H-P39Y', 'FM-20X20X2-P2', ''),
    ('SY-6I8R-418M', 'FLT-LM-D', ''),
    ('JE-1ASU-Y92J', 'CUSH-18-P2', ''),
    ('UF-1TEP-FOMH', 'FM-17X17X3', ''),
    ('WY-9N9A-PYZJ', 'T200-FTD30-LC-D', ''),
    ('8E-BOQ8-9RUJ', 'BLST-D+NV', ''),
    ('NT-MUW6-HCTA', 'TOP-DF-S', ''),
    ('ZI-YRXP-XE5H', 'BLST-S+CR', ''),
    ('AJ-MNZB-QFAS', 'BLST-S+GRY', ''),
    ('ZU-IMH9-6HB0', 'BLST-SD+MB', ''),
    ('4U-35LF-VQ2G', 'VAL-MNT-SD', ''),
    ('K2-4EZH-BNZX', 'BLST-K+WH', ''),
    ('PR-6IW3-375Q', 'DOG-GN-PAW-L', ''),
    ('B8-I88T-QZUH', 'FM-22X22X2', ''),
    ('AQ-2Y4B-NLCU', 'T200-FTD30-PK-D', ''),
    ('JT-AZS6-BS1D', 'CUSH-18-P4', ''),
    ('Y7-UJVI-N4I3', 'DOG-BL-PAW-L', ''),
    ('1R-2J3A-BFVY', 'CUSH-18-P2', ''),
    ('F3-5SC0-KLZD', 'FM-20X20X3-P2', ''),
    ('8M-CWOL-G0HH', 'VAL-WH-D', ''),
    ('4M-WB9Q-TJHO', 'FTD25-PK-D', ''),
    ('G3-JW2W-UO16', 'T200-FLT-CR-K', ''),
    ('2J-8UHX-ITRY', 'BLST-K+PLM', ''),
    ('VU-QAI9-ILX1', 'BLST-D+RD', ''),
    ('D4-DH9J-HPC4', 'CUSH-FM-30X50CM-P2', ''),
    ('MB-JMOV-HJTH', 'FLT-TL-SK', ''),
    ('X4-6A1O-6MYN', 'CUSH-FM-45X45CM-P2', ''),
    ('PS-3OX3-KGR1', 'STR-P6', ''),
    ('EM-KCTX-Y4K2', 'BLST-SD+WH', ''),
    ('OL-AVZB-YNPI', 'BLST-K+PK', ''),
    ('OY-X3SI-K4FX', 'FLT-PCH-D', ''),
    ('03-50N0-4VGF', 'DCS-TL-S', ''),
    ('AC-BSLK-P3SK', 'FM-18X18X4', ''),
    ('3Y-1U6S-SF3R', 'FM-14X14X4', ''),
    ('5W-ONU6-2O1B', 'BLST-D+MNT', ''),
    ('GS-D3LS-740B', 'FLT-WH-K', ''),
    ('M7-7Q0X-IFFA', 'BLST-SK+PCH', ''),
    ('7G-G0TM-233G', 'VAL-GRY-S', ''),
    ('IH-I55L-PZS8', 'FTD40-WH-K', ''),
    ('1D-CJ5A-YSKD', 'FM-20X20X1-P2', ''),
    ('LG-4ETC-XCNR', 'DOG-BL-BONE-XL', ''),
    ('33-WSK7-4GFL', 'B-SET-CR-D', ''),
    ('1L-4O6G-68SP', 'BLST-FM-SK', ''),
    ('GF-M70D-D6F1', 'U-6050+LC', ''),
    ('WM-FOAL-IE67', 'FM-20X20X4-P2', ''),
    ('16-ZJZN-OA4S', 'BLST-SK+PLM', ''),
    ('7S-6167-UCPZ', 'DOG-BR-BONE-L', ''),
    ('YM-15MN-KF29', 'DOG-BR-PAW-L', ''),
    ('60-FCDC-QYHY', 'B-FLT-WH-SK', ''),
    ('0T-TUJW-9M5K', 'B-FLT-CR-S', ''),
    ('Y9-L3RX-8YVZ', 'FTD40-LA-K', ''),
    ('X7-MLCE-0DIE', 'BLST-D+BK', ''),
    ('X2-YYZR-GJ46', 'B-FTD25-RD-D', ''),
    ('VF-HZQ8-ZMO3', 'BLST-SD+PK', ''),
    ('V6-ET5R-E45H', 'D13.5T-K', ''),
    ('T2-OZXY-9DRX', 'PTK-AUB-SD', ''),
    ('RZ-1VCN-UYI3', 'FTD40-TL-SK', ''),
    ('PJ-TLIU-O95K', 'T200-FTD40-SL-SD', ''),
    ('P5-T2Q5-Z6S5', 'T200-PC-SL', ''),
    ('OT-Y6Q7-CRKZ', 'FTD40-PK-SK', ''),
    ('L6-4BH6-QZCF', 'BLST-SD+MB', ''),
    ('KU-3F96-O7SC', 'DRFT-CKRD-P2', "CHECK: 'Check Red'. Same as tartan red (TRD)?"),
    ('K4-8ZFV-HS9T', 'PC-LC', ''),
    ('IG-ABMS-2S9S', 'PC-SL', ''),
    ('HP-CK2Y-DFDE', 'BLST-K+WN', ''),
    ('GX-A9YK-43A6', 'B-FLT-CR-K', ''),
    ('GV-FM0G-WJEW', 'D15T-SK', ''),
    ('FM-CPJJ-IXHF', 'FLT-WH-K', ''),
    ('F1-50NX-TTLP', 'BPC-PK-S', ''),
    ('BA-NZAL-BEM6', 'BLST-SD+CR', ''),
    ('B6-13C6-EC93', 'FTD40-RD-S', ''),
    ('4G-GOJY-RK64', 'PC-BR', ''),
    ('3I-6W20-IYZT', 'PC-PK', ''),
    ('06-AUUD-ETMN', 'FTD40-SL-K', ''),
    ('ZY-V77H-6AR2', 'U-MNK-TAN-S', ''),
    ('ZX-HQSL-BV7V', 'FTD25-PLM-D', ''),
    ('ZX-719C-FN4I', 'T200-FLT-LC-S', ''),
    ('ZV-XE1W-9XXV', 'T200-FTD25-RD-K', ''),
    ('ZV-CJJS-Z71G', 'T200-FTD25-PK-K', ''),
    ('ZV-5MPZ-5ADX', 'VAL-MNT-SD', ''),
    ('ZV-3NLJ-ECSE', 'T400-FLT-WH-S', ''),
    ('ZV-3J22-8YZ6', 'BPC-PLM-S', ''),
    ('ZT-WMO9-MNBD', 'BLST-K+RD', ''),
    ('ZT-91MQ-YBZS', 'T200-FLT-WH-D', ''),
    ('ZS-HSG9-5MEY', 'T200-FTD40-LC-K', ''),
    ('ZQ-17R9-TNRC', 'T200-FTD40-WH-D', ''),
    ('ZO-EFDD-7I0L', 'DRFT-GRY-P2', ''),
    ('ZM-WAYN-2V4E', 'B-SET-PK-D', 'Listing is closed'),
    ('ZM-16O3-UASJ', 'T200-PC-RD', ''),
    ('ZL-CTN4-TJI7', 'B-FTD25-CR-S', ''),
    ('ZI-X601-T5NJ', 'B-PC-CR', ''),
    ('ZI-HI0X-QO1J', 'FLT-NV-D', ''),
    ('ZH-HTTG-UDZ2', 'FLT-TL-SK', ''),
    ('ZH-BR4I-Z95E', 'T400-PC-WH', 'CHECK: listed under fitted sheets but the option is a pillow pair. Coded as pillowcases.'),
    ('ZF-BSOV-25BI', 'U-MNK-CR-D', ''),
    ('ZD-13ED-0CHU', 'PC-DE', ''),
    ('ZC-YX42-XJUC', 'B-FLT-RD-SK', ''),
    ('ZC-VYUF-RJ2W', 'PC-PCH', ''),
    ('Z8-S7YM-1Z0L', 'FTD25-NV-SK', ''),
    ('Z8-N5C7-ANEH', 'VAL-PCH-S', ''),
    ('Z8-5H1W-8K2D', 'BPC-PK-D', ''),
    ('Z7-Z6YV-SJQ9', 'TDY-TL-D', ''),
    ('Z4-532C-RBTQ', 'VAL-BUR-K', 'CHECK: burgundy. Same as wine (WN)?'),
    ('Z3-LQNR-PDA8', 'FTD25-TL-SK', ''),
    ('Z3-JSMU-WY9C', 'FTD40-BR-SK', ''),
    ('Z3-G30X-3L7B', 'T400-FTD-WH-SK', "CHECK: 'deep' fitted sheet with no depth given. How deep?"),
    ('Z1-OY3R-8T7M', 'FLT-MB-D', ''),
    ('YT-39FJ-Q6ET', 'PC-WN', ''),
    ('YS-FOA3-SMYG', 'T200-FTD40-BK-S', ''),
    ('YR-CBMD-ULS6', 'PC-BR', ''),
    ('YQ-AZC6-XBS7', 'B-SET-BL-S', ''),
    ('YQ-2FKM-EPQ5', 'T200-FTD40-CR-SD', ''),
    ('YP-QJYH-4RNC', 'T200-PC-AQ', ''),
    ('YO-UGM2-UFIH', 'D13.5T-D+PIL', 'CHECK: duvet with free pillows, so I put +PIL'),
    ('YN-QZRJ-BP7L', 'FLT-CR-K', ''),
    ('XB-9ZW5-Z0SQ', 'FTD40-LC-K', ''),
    ('U7-B7I8-X3EK', 'FLT-LC-K', ''),
    ('TK-8NT3-64WQ', 'FLT-MB-S', ''),
    ('S2-EA0N-0LKZ', 'FLT-WH-D', ''),
    ('Q8-V0WC-91TT', 'FLT-SL-S', ''),
    ('PW-BWX6-EYQV', 'DUCK-BOX-P1', ''),
    ('O7-O711-1X17', 'FLT-RD-D', ''),
    ('NQ-LS9J-1SX2', 'FLT-CR-K', ''),
    ('MO-UY0O-7OJ4', 'VAL-SL-D', ''),
    ('LV-H5KZ-8CVH', 'FLT-PK-S', ''),
    ('LM-6IIV-ARA2', 'FLT-RD-SK', ''),
    ('HK-DNFQ-LU9P', 'DRFT-GN-P1', ''),
    ('GY-ARXD-Y7B4', 'DUCK-P2', ''),
    ('GT-FU2S-8G3H', 'FLT-RD-S', ''),
]


def seed_owner_skus():
    """Upsert OWNER_SKU_SEED into owner_skus (owner=USMAN). Runs on startup.
    Existing rows are updated (our_code / note) but never deleted, so manually
    added SKUs survive. Also refreshes the collision flag against sku_aliases
    (a shared Amazon SKU that is also one of Faraz's confirmed codes)."""
    try:
        conn = get_db()
        cur = conn.cursor()
        for amz, code, note in OWNER_SKU_SEED:
            nk = normalize_sku_key(amz)
            if not nk:
                continue
            # Collision: is this same Amazon SKU already a confirmed alias of Faraz's?
            cur.execute('SELECT 1 FROM sku_aliases WHERE normalized_key = %s LIMIT 1', (nk,))
            collides = cur.fetchone() is not None
            cur.execute('''
                INSERT INTO owner_skus (normalized_key, amazon_sku, our_code, owner, note, collides)
                VALUES (%s, %s, %s, %s, %s, %s)
                ON CONFLICT (normalized_key) DO UPDATE SET
                    amazon_sku = EXCLUDED.amazon_sku,
                    our_code = EXCLUDED.our_code,
                    owner = EXCLUDED.owner,
                    note = EXCLUDED.note,
                    collides = EXCLUDED.collides
            ''', (nk, amz, code, OWNER_USMAN, note, collides))
        conn.commit()
        cur.close()
        conn.close()
    except Exception as e:
        print(f"Owner SKU seed error: {e}")


def resolve_sku_owner(raw_sku):
    """Resolve a raw SKU to (display_sku, owner, was_mapped).

    If the raw SKU matches one of Usman's Amazon SKUs (owner_skus), returns his
    OUR code and owner=USMAN — and does NOT touch Faraz's alias/unmapped tables.
    Otherwise defers to get_canonical_sku() and owner=ME (Faraz), preserving the
    existing behaviour exactly. Matching tries the exact key, the legacy
    (dot-stripped) key, and the same 0<->O / 5<->S fuzzy candidates used for
    Faraz's aliases, so OCR'd tabs (Easy Ship) still match his codes."""
    if not raw_sku or raw_sku in ('NOT FOUND', 'ERROR'):
        return raw_sku, OWNER_ME, False
    key = normalize_sku_key(raw_sku)
    if not key:
        return raw_sku, OWNER_ME, False
    try:
        conn = get_db()
        cur = conn.cursor(cursor_factory=RealDictCursor)
        # exact + legacy key
        keys = [key]
        lkey = legacy_sku_key(raw_sku)
        if lkey and lkey != key:
            keys.append(lkey)
        placeholders = ','.join(['%s'] * len(keys))
        cur.execute(f'SELECT our_code, owner FROM owner_skus WHERE normalized_key IN ({placeholders}) LIMIT 1', keys)
        row = cur.fetchone()
        if not row:
            # fuzzy 0<->O / 5<->S, exactly one distinct owner match
            cands = _ocr_fuzzy_candidates(key)
            if cands:
                ph = ','.join(['%s'] * len(cands))
                cur.execute(f'SELECT DISTINCT our_code, owner FROM owner_skus WHERE normalized_key IN ({ph})', cands)
                frows = cur.fetchall()
                if len(frows) == 1:
                    row = frows[0]
        cur.close()
        conn.close()
        if row:
            return row['our_code'], row['owner'], True
    except Exception as e:
        print(f"Owner SKU lookup error: {e}")
    # Not Usman's — Faraz's normal path, unchanged.
    canonical, was_mapped = get_canonical_sku(raw_sku)
    return canonical, OWNER_ME, was_mapped


_SKU_SENTINELS = ('NOT FOUND', 'ERROR', '(no SKU)', '(no SKU read)', '(no SKU on label)')

def force_items_owner(items, force_owner):
    """In an owner-scoped session (Usman logged in), tag every line with that
    owner. A line whose SKU is NOT in that owner's list is flagged
    (unknown_for_owner) so the operator checks it — its read code is left as-is,
    never mis-stamped. Returns True if any line was unknown for that owner."""
    if not force_owner:
        return False
    had_unknown = False
    for it in items:
        sku = it.get('sku', '')
        if sku in _SKU_SENTINELS:
            it['owner'] = force_owner
            continue
        if it.get('owner') != force_owner:
            it['unknown_for_owner'] = True
            had_unknown = True
        it['owner'] = force_owner
    return had_unknown


# Usman's brands, read off the packing/Evri slip. These identify his orders even
# when the exact SKU isn't on his list yet — his brands never overlap with
# Faraz's (Nod Off, Sleep & Snuggle, Pillow Factory). Easy to extend: add a
# lower-case brand word/phrase. Matched as a case-insensitive substring.
USMAN_BRANDS = [
    'dulce lino', 'haani', 'queens land', 'ridas', 'marilyn bed', 'plain fabric',
]

def text_is_usman_brand(text):
    if not text:
        return False
    t = text.lower()
    return any(b in t for b in USMAN_BRANDS)

def apply_usman_brand(items, text):
    """If the order's slip shows one of Usman's brands, count the whole order as
    his — even if its SKU isn't mapped yet. Returns True if it applied."""
    if not text_is_usman_brand(text):
        return False
    force_items_owner(items, OWNER_USMAN)
    return True

def save_usman_sku_review(items, title=''):
    """Log Usman SKUs that were detected (by brand or by an 'as Usman' upload)
    but are NOT on his list yet, so Faraz can see exactly what still needs a
    code. Keyed by the raw SKU; counts repeats. Never auto-deleted."""
    flagged = [it for it in items if it.get('unknown_for_owner')
               and it.get('sku') and it['sku'] not in _SKU_SENTINELS]
    if not flagged:
        return
    snippet = (title or '').strip().replace('\n', ' ')[:120]
    try:
        conn = get_db()
        cur = conn.cursor()
        for it in flagged:
            raw = it['sku']
            nk = normalize_sku_key(raw)
            cur.execute('''
                INSERT INTO usman_sku_review (normalized_key, raw_sku, sample_title, times_seen, last_seen)
                VALUES (%s, %s, %s, 1, NOW())
                ON CONFLICT (normalized_key) DO UPDATE SET
                    raw_sku = EXCLUDED.raw_sku,
                    sample_title = CASE WHEN EXCLUDED.sample_title <> '' THEN EXCLUDED.sample_title
                                        ELSE usman_sku_review.sample_title END,
                    times_seen = usman_sku_review.times_seen + 1,
                    last_seen = NOW()
            ''', (nk, raw, snippet))
        conn.commit()
        cur.close()
        conn.close()
    except Exception as e:
        print(f"Usman SKU review log error: {e}")


def get_unmapped_skus():
    """Get all unmapped SKUs seen (excluding dismissed) for admin page."""
    try:
        conn = get_db()
        cur = conn.cursor(cursor_factory=RealDictCursor)
        cur.execute('''
            SELECT * FROM sku_unmapped WHERE dismissed = FALSE
            ORDER BY last_seen DESC
        ''')
        rows = cur.fetchall()
        cur.close()
        conn.close()
        return rows
    except Exception as e:
        print(f"Get unmapped SKUs error: {e}")
        return []

def get_alias_variants_for_canonical(canonical_sku):
    """Get all confirmed variants for one canonical SKU (for AJAX fragment rendering)."""
    try:
        conn = get_db()
        cur = conn.cursor(cursor_factory=RealDictCursor)
        cur.execute('''
            SELECT * FROM sku_aliases WHERE canonical_sku = %s ORDER BY date_added DESC
        ''', (canonical_sku,))
        rows = cur.fetchall()
        cur.close()
        conn.close()
        return rows
    except Exception as e:
        print(f"Get alias variants error: {e}")
        return []


def get_all_aliases():
    """Get all confirmed alias mappings, grouped by canonical SKU, for admin page."""
    try:
        conn = get_db()
        cur = conn.cursor(cursor_factory=RealDictCursor)
        cur.execute('''
            SELECT * FROM sku_aliases ORDER BY canonical_sku, date_added DESC
        ''')
        rows = cur.fetchall()
        cur.close()
        conn.close()
        grouped = {}
        for r in rows:
            grouped.setdefault(r['canonical_sku'], []).append(r)
        return grouped
    except Exception as e:
        print(f"Get aliases error: {e}")
        return {}

def find_existing_canonical(canonical_sku):
    """Case-insensitive lookup: if a canonical SKU already exists that matches except for case,
    return its exact stored form so we reuse it instead of creating a near-duplicate group."""
    if not canonical_sku:
        return None
    try:
        conn = get_db()
        cur = conn.cursor()
        cur.execute('''
            SELECT DISTINCT canonical_sku FROM sku_aliases
            WHERE LOWER(canonical_sku) = LOWER(%s) LIMIT 1
        ''', (canonical_sku,))
        row = cur.fetchone()
        cur.close()
        conn.close()
        return row[0] if row else None
    except Exception as e:
        print(f"Find existing canonical error: {e}")
        return None

def confirm_sku_alias(raw_sku, canonical_sku):
    """Add a confirmed mapping and remove it from the unmapped queue."""
    key = normalize_sku_key(raw_sku)
    if not key or not canonical_sku:
        return False
    # Reuse an existing canonical SKU's exact casing if one matches case-insensitively,
    # so typos in casing don't fragment one product into two separate groups.
    existing = find_existing_canonical(canonical_sku)
    if existing:
        canonical_sku = existing
    try:
        conn = get_db()
        cur = conn.cursor()
        cur.execute('''
            INSERT INTO sku_aliases (normalized_key, raw_sku, canonical_sku, date_added, last_seen, times_seen)
            VALUES (%s, %s, %s, NOW(), NOW(), 1)
            ON CONFLICT (normalized_key, canonical_sku) DO UPDATE
            SET raw_sku = EXCLUDED.raw_sku, last_seen = NOW()
        ''', (key, raw_sku, canonical_sku))
        cur.execute('DELETE FROM sku_unmapped WHERE normalized_key = %s', (key,))
        conn.commit()
        cur.close()
        conn.close()
        return True
    except Exception as e:
        print(f"Confirm alias error: {e}")
        return False

def dismiss_unmapped_sku(normalized_key):
    """Mark an unmapped SKU as dismissed (it's its own item, stop asking)."""
    try:
        conn = get_db()
        cur = conn.cursor()
        cur.execute('UPDATE sku_unmapped SET dismissed = TRUE WHERE normalized_key = %s', (normalized_key,))
        conn.commit()
        cur.close()
        conn.close()
        return True
    except Exception as e:
        print(f"Dismiss unmapped SKU error: {e}")
        return False

def delete_sku_alias(alias_id):
    """Delete a single confirmed alias variant (does not affect canonical SKU's other variants)."""
    try:
        conn = get_db()
        cur = conn.cursor()
        cur.execute('DELETE FROM sku_aliases WHERE id = %s', (alias_id,))
        conn.commit()
        cur.close()
        conn.close()
        return True
    except Exception as e:
        print(f"Delete alias error: {e}")
        return False

def update_sku_alias_canonical(alias_id, new_canonical):
    """Re-point a confirmed alias to a different canonical SKU (fixes a wrong mapping)."""
    try:
        conn = get_db()
        cur = conn.cursor()
        cur.execute('UPDATE sku_aliases SET canonical_sku = %s WHERE id = %s', (new_canonical, alias_id))
        conn.commit()
        cur.close()
        conn.close()
        return True
    except Exception as e:
        print(f"Update alias canonical error: {e}")
        return False

def rename_canonical_sku(old_canonical, new_canonical):
    """Rename every alias row under old_canonical to new_canonical. If new_canonical
    already exists as a different group (case-insensitive), merges into that group
    instead of creating a near-duplicate."""
    new_canonical = (new_canonical or '').strip()
    if not old_canonical or not new_canonical or old_canonical == new_canonical:
        return False
    existing = find_existing_canonical(new_canonical)
    target = existing if (existing and existing != old_canonical) else new_canonical
    try:
        conn = get_db()
        cur = conn.cursor()
        cur.execute('UPDATE sku_aliases SET canonical_sku = %s WHERE canonical_sku = %s', (target, old_canonical))
        conn.commit()
        cur.close()
        conn.close()
        return True
    except Exception as e:
        print(f"Rename canonical error: {e}")
        return False


# ── ADMIN HTML SAFETY HELPERS ────────────────────────────────────────────────
# SKUs come from OCR and can contain quotes, ampersands, etc. (e.g. 19" x 29" x 6).
# These must be escaped before being embedded in HTML attributes or onclick="..." JS
# string literals, or the markup breaks and buttons can misfire / navigate wrongly.

def esc_html(s):
    """Safe for HTML text content and double-quoted attributes."""
    return html_module.escape(str(s), quote=True)

def esc_js(s):
    """Safe for embedding inside a single-quoted JS string literal in onclick=\"...('...')\"."""
    return (str(s)
            .replace('\\', '\\\\')
            .replace("'", "\\'")
            .replace('"', '&quot;')
            .replace('\n', '\\n')
            .replace('<', '\\x3C'))


# ── ADMIN AUTH ────────────────────────────────────────────────────────────────

def admin_required(f):
    @wraps(f)
    def decorated(*args, **kwargs):
        # Faraz's main login reaches the admin pages too (same owner), so the
        # menu links work without a second password prompt.
        if not (session.get('admin_logged_in') or session.get('main_logged_in')):
            return redirect('/admin/login')
        return f(*args, **kwargs)
    return decorated


# ── LABEL DETECTION ──────────────────────────────────────────────────────────

def is_royal_mail_label(page_image):
    text = pytesseract.image_to_string(page_image)
    return bool(re.search(r'Royal\s*Mail|Delivered\s+by|Post\s+by\s+the\s+end', text, re.IGNORECASE))

# ── QTY EXTRACTION ───────────────────────────────────────────────────────────

def extract_skus_on_page(page):
    text = pytesseract.image_to_string(page)
    table_match = re.search(
        r'(Quantity.*?Product\s+Details|Item\s+description.*?Qty|Shipment\s+details)',
        text, re.IGNORECASE
    )
    search_text = text[table_match.start():] if table_match else text
    sku_matches = re.findall(
        r'SKU[:\s]*([^\n]{1,50}?)(?:\s*\n|\s*ASIN|\s*Condition|\s*Sold)',
        search_text
    )
    return max(len(sku_matches), 1)

def find_qty_from_column(page):
    """Extract quantities using multiple methods. Returns (list, confident)."""
    text = pytesseract.image_to_string(page)

    # METHOD 1: Partial "Quant" header match then number in next row
    table_match = re.search(r'Quant[^\n]*\n([^\n]+)', text, re.IGNORECASE)
    if table_match:
        table_text = text[table_match.start():]
        rows = re.findall(r'\n\s*([1-9][0-9]?)\s+[A-Za-z£].*?£[\d.]+', table_text)
        if rows:
            return rows, True

    # METHOD 2: Number before product text and £ price
    matches = re.findall(r'(?:^|\n)\s*([1-9][0-9]?)\s+[A-Z£].*?£[\d]+\.[\d]+', text, re.MULTILINE)
    if matches:
        return matches, True

    # METHOD 3: Column position detection with fuzzy header
    try:
        data = pytesseract.image_to_data(page, output_type=pytesseract.Output.DICT)
        qty_header_x = None
        qty_header_y = None
        qty_header_h = 20
        for i, word in enumerate(data['text']):
            w = word.strip().lower()
            if re.match(r'quant', w) or w in ('qty', 'qty}', 'qty|'):
                qty_header_x = data['left'][i]
                qty_header_y = data['top'][i]
                qty_header_h = data['height'][i]
                break
        if qty_header_x is not None:
            col_x_min = max(0, qty_header_x - 20)
            col_x_max = qty_header_x + 100
            col_qtys = []
            for i, word in enumerate(data['text']):
                w = word.strip()
                if not w:
                    continue
                if (data['top'][i] > qty_header_y + qty_header_h and
                        col_x_min <= data['left'][i] <= col_x_max and
                        re.match(r'^[1-9][0-9]{0,2}$', w)):
                    col_qtys.append({'qty': w, 'y': data['top'][i]})
            col_qtys.sort(key=lambda x: x['y'])
            if col_qtys:
                return [q['qty'] for q in col_qtys], True
    except:
        pass

    return None, False


# ── PDF EXTRACTION ────────────────────────────────────────────────────────────

def extract_items_from_pdf(pdf_path):
    pages = convert_from_path(str(pdf_path), dpi=300)
    if len(pages) < 2:
        return [], '', False, False, ''

    rm_label = is_royal_mail_label(pages[0])

    full_text = ''
    for p in pages[1:]:
        full_text += pytesseract.image_to_string(p) + '\n'

    is_business = bool(re.search(r'Amazon\s+[Bb]usiness|Packing\s+slip|Order\s+#:', full_text))
    # On Prime slips "/Prime" butts straight up against the last digit, and OCR
    # sometimes splits the digit run: "205-8954605-95651 19/Prime". Collapse any
    # space sitting between two digits before matching. Scoped to this lookup only
    # so SKU extraction below still sees the original full_text.
    order_text = re.sub(r'(?<=\d)[ \t]+(?=\d)', '', full_text)
    order_match = re.search(r'Order\s+(?:ID|#)[:\s#]*([0-9]{3}-[0-9]{7}-[0-9]{7})', order_text)
    order_id = order_match.group(1) if order_match else ''

    all_qtys = []
    qty_confident = True

    for p in pages[1:]:
        result, confident = find_qty_from_column(p)
        if result is None:
            n = extract_skus_on_page(p)
            all_qtys.extend(['1'] * n)
            qty_confident = False
        else:
            all_qtys.extend(result)
            if not confident:
                qty_confident = False

    table_start = re.search(
        r'(Quantity.*?Product\s+Details|Item\s+description.*?Qty|Shipment\s+details)',
        full_text, re.IGNORECASE
    )
    search_text = full_text[table_start.start():] if table_start else full_text

    sku_iter = list(re.finditer(
        r'SKU[:\s]*([^\n]{1,50}?)(?:\s*\n|\s*ASIN|\s*Condition|\s*Listing|\s*Sold\s+by|\s*Order\s+Item)',
        search_text
    ))
    if not sku_iter:
        sku_iter = list(re.finditer(r'SKU[:\s]*([^\n]{1,50})', search_text))

    items = []
    for idx, sku_match in enumerate(sku_iter):
        sku = sku_match.group(1).strip().rstrip(',').strip()
        sku = re.sub(r'\s*(Promotions|promotion|promo|free gift|gift)\s*$', '', sku, flags=re.IGNORECASE).strip()
        sku = _clean_raw_sku(sku)
        if not sku:
            continue

        if idx < len(all_qtys):
            qty = all_qtys[idx]
        else:
            pre = search_text[max(0, sku_match.start()-600):sku_match.start()]
            if is_business:
                qty_m = re.search(r'(?:^|\s)([1-9][0-9]{0,2})\s+£[\d.]+\s+£[\d.]+', pre, re.MULTILINE)
                qty = qty_m.group(1) if qty_m else '1'
            else:
                table_m = re.search(r'Quantity.*?Product\s+Details[^\n]*\n([^\n]+)', pre, re.IGNORECASE)
                if table_m:
                    row = table_m.group(1).strip()
                    qty_m = re.match(r'^([1-9][0-9]{0,2})\s+\w', row)
                    qty = qty_m.group(1) if qty_m else '1'
                else:
                    qty = '1'

        canonical_sku, owner, was_mapped = resolve_sku_owner(sku)
        item = {'sku': canonical_sku, 'qty': qty, 'owner': owner}
        if was_mapped:
            item['raw_sku'] = sku
        items.append(item)

    return items, order_id, rm_label, qty_confident, full_text


# ── OVERLAY FUNCTIONS ─────────────────────────────────────────────────────────

def draw_label_batch_stamp(c, page_num, total_pages, batch_id, page_h=None, page_w=None):
    """Stamp the label's page number within the batch and the batch id onto
    the bottom-left corner. Printed on every label across all tabs so each one
    can be traced back to its batch and position. No-op when no batch id.

    Both the inset and the font size scale WITH THE PAGE rather than being
    fixed point values, because the page is not always printed at its own
    size. An A4 Easy Ship page printed onto A6 label stock is halved, so a
    fixed 8pt stamp lands at ~4pt and is unreadable, and a fixed 8pt inset
    lands ~1.4mm from the edge, inside the strip printers can't print on.
    Scaling by page width keeps the stamp at the same relative position and
    weight whatever size the page ends up being printed at.

    Roughly: A4 (595pt wide) -> ~30pt inset, ~16pt text; A6 / 4x6 (288-298pt
    wide) -> ~15pt inset, ~8pt text."""
    if not batch_id:
        return
    if page_num and total_pages:
        text = 'p' + str(page_num) + '/' + str(total_pages) + '  B:' + str(batch_id)
    else:
        text = 'B:' + str(batch_id)
    w = float(page_w or page_h or 288.0)
    inset = max(10.0, min(32.0, w * 0.05))
    font_size = max(7.0, min(16.0, w * 0.028))
    c.setFont('Helvetica-Bold', font_size)
    c.setFillColorRGB(0, 0, 0)
    c.drawString(inset, inset, text)


def _fit_sku_text(c, text, font, fs, max_w):
    """Make an SKU string fit the width it has on the label.

    Returns (display_text, overflowed). If it already fits at font size `fs`,
    returns it unchanged. If not, it trims from the end and adds an ellipsis so
    it stays inside its box instead of running over the barcode or off the edge,
    and reports overflowed=True so the caller can flag the label 'CHECK SKU'.

    This is what catches CSV-merged multi-item SKUs (two SKUs joined with '+',
    e.g. 6004-GY-90108+6004-BR-6690) that are too long to show in full — rather
    than silently printing a cut-off SKU, the label is flagged for a check."""
    if not text:
        return text, False
    if c.stringWidth(text, font, fs) <= max_w:
        return text, False
    ell = '\u2026'
    t = text
    while t and c.stringWidth(t + ell, font, fs) > max_w:
        t = t[:-1]
    return (t + ell if t else text[:1]), True


def create_evri_overlay(items, order_id, page_num, total_pages, batch_id, page_w, page_h, warn=False, meta=None):
    packet = io.BytesIO()
    c = canvas.Canvas(packet, pagesize=(page_w, page_h))
    c.setFillColorRGB(0, 0, 0)

    start_y = page_h - 16
    min_y = page_h * 0.72
    available_h = start_y - min_y
    n = len(items)
    line_h = min(13, available_h / n) if n > 0 else 13
    font_size = 9
    # x=36 aligns with "Bury" text, gives more room away from QR code
    x_start = 36
    max_w = page_w * 0.50

    for i, item in enumerate(items):
        y = start_y - (i * line_h)
        text = str(item['qty']) + 'x  ' + item['sku']
        fs = font_size
        c.setFont('Helvetica', fs)
        while c.stringWidth(text, 'Helvetica', fs) > max_w and fs > 5:
            fs -= 0.5
        c.setFont('Helvetica', fs)
        text, cut = _fit_sku_text(c, text, 'Helvetica', fs, max_w)
        if cut and meta is not None:
            meta['overflow'] = True
        c.drawString(x_start, y, text)

    if order_id:
        c.setFont('Helvetica-Bold', 8)
        c.drawString(page_w * 0.62, 82, order_id)

    c.setFont('Helvetica-Bold', 7)
    batch_text = str(page_num) + '/' + str(total_pages) + batch_id
    c.drawString(8, 8, batch_text)
    batch_w = c.stringWidth(batch_text, 'Helvetica-Bold', 7)
    c.setFont('Helvetica', 6)
    c.setFillColorRGB(0.4, 0.4, 0.4)
    c.drawString(8 + batch_w + 6, 8, WEBSITE_URL)
    c.setFillColorRGB(0, 0, 0)

    if warn:
        c.setFillColorRGB(1, 0.4, 0)
        c.setFont('Helvetica-Bold', 9)
        c.drawString(page_w * 0.62, page_h - 16, '⚠ CHECK QTY')
        c.setFillColorRGB(0, 0, 0)

    c.save()
    packet.seek(0)
    return packet


def create_royal_mail_overlay(items, order_id, page_num, total_pages, batch_id, page_w, page_h, warn=False, meta=None):
    packet = io.BytesIO()
    c = canvas.Canvas(packet, pagesize=(page_w, page_h))
    c.setFillColorRGB(0, 0, 0)

    safe_top = page_h * 0.26
    safe_bot = page_h * 0.16
    available_h = safe_top - safe_bot

    n = max(len(items), 1)
    line_h = min(14, available_h / n)
    font_size = min(10, line_h * 0.78)
    font_size = max(font_size, 6)

    start_y = safe_top - 3
    for i, item in enumerate(items):
        y = start_y - (i * line_h)
        text = str(item['qty']) + 'x  ' + item['sku']
        fs = font_size
        c.setFont('Helvetica-Bold', fs)
        while c.stringWidth(text, 'Helvetica-Bold', fs) > page_w - 16 and fs > 5:
            fs -= 0.5
        c.setFont('Helvetica-Bold', fs)
        text, cut = _fit_sku_text(c, text, 'Helvetica-Bold', fs, page_w - 16)
        if cut and meta is not None:
            meta['overflow'] = True
        c.drawString(8, y, text)

    if order_id:
        c.setFont('Helvetica', 7)
        c.setFillColorRGB(0.3, 0.3, 0.3)
        c.drawString(page_w * 0.50, 10, order_id)

    c.setFont('Helvetica-Bold', 7)
    c.setFillColorRGB(0, 0, 0)
    batch_text = str(page_num) + '/' + str(total_pages) + batch_id
    c.drawString(8, 8, batch_text)
    batch_w = c.stringWidth(batch_text, 'Helvetica-Bold', 7)
    c.setFont('Helvetica', 6)
    c.setFillColorRGB(0.4, 0.4, 0.4)
    c.drawString(8 + batch_w + 6, 8, WEBSITE_URL)
    c.setFillColorRGB(0, 0, 0)

    if warn:
        c.setFillColorRGB(1, 0.4, 0)
        c.setFont('Helvetica-Bold', 9)
        c.drawString(8, safe_bot - 14, '⚠ CHECK QTY')
        c.setFillColorRGB(0, 0, 0)

    c.save()
    packet.seek(0)
    return packet


# ── PICK LIST ──────────────────────────────────────────────────────────────────

def build_pick_list(extracted):
    """Aggregate total quantity per SKU across the whole batch, so a picker
    can grab everything needed from stock before packing individual orders.

    Aggregated by (SKU, owner) so Usman's lines are kept distinct for separate
    counting/billing even when they share an our-code with Faraz's. For the
    printed pick-list page the rows are merged back by SKU for the picker (see
    create_pick_list_page), so the picking sheet is unchanged."""
    totals = {}
    for entry in extracted:
        for item in entry.get('items', []):
            sku = item.get('sku', '')
            if not sku or sku in ('NOT FOUND', 'ERROR'):
                continue
            owner = item.get('owner', OWNER_ME) or OWNER_ME
            try:
                qty = int(item.get('qty', 0))
            except (ValueError, TypeError):
                qty = 1  # non-numeric qty (e.g. '?') still counts as 1 unit
            totals[(sku, owner)] = totals.get((sku, owner), 0) + qty
    pick_list = []
    for (sku, owner), qty in sorted(totals.items(), key=lambda kv: (kv[0][0].upper(), kv[0][1])):
        p_match = re.search(r'P(\d+)$', sku)
        total = int(p_match.group(1)) * qty if p_match else None
        pick_list.append({'sku': sku, 'qty': qty, 'total': total, 'owner': owner})
    return pick_list


def create_pick_list_page(pick_list, batch_id, total_orders, page_w=288, page_h=432):
    """Build a printable summary page (default 4x6, same size as the courier
    labels) listing total qty per SKU for the batch, as a ruled table.
    Automatically splits into side-by-side columns so the batch fits on one
    page where possible, only spilling to another page if it's too big even
    for that."""
    # Merge any owner-split rows back by SKU so the picker sees one line per SKU.
    if any('owner' in p for p in pick_list):
        merged = {}
        order = []
        for p in pick_list:
            if p['sku'] not in merged:
                merged[p['sku']] = 0
                order.append(p['sku'])
            merged[p['sku']] += p['qty']
        new_list = []
        for sku in sorted(order, key=lambda s: s.upper()):
            q = merged[sku]
            pm = re.search(r'P(\d+)$', sku)
            new_list.append({'sku': sku, 'qty': q,
                             'total': int(pm.group(1)) * q if pm else None})
        pick_list = new_list
    margin = 10
    left = margin
    right = page_w - margin
    avail_w = right - left
    row_h = 13
    qty_col_w = 22
    total_col_w = 28
    col_gap = 10
    min_col_w = 110  # below this, SKU text has no room left to breathe

    packet = io.BytesIO()
    c = canvas.Canvas(packet, pagesize=(page_w, page_h))

    printed_at = datetime.now(ZoneInfo('Europe/London')).strftime('%d %b %Y, %H:%M')

    def draw_page_header(remaining_note=None):
        c.setFillColorRGB(0, 0, 0)
        c.setFont('Helvetica-Bold', 13)
        c.drawString(left, page_h - 16, 'Pick List' + (remaining_note or ''))
        c.setFont('Helvetica', 7)
        c.drawString(left, page_h - 27, 'Batch ' + batch_id)
        c.drawRightString(right, page_h - 27, 'Printed ' + printed_at)
        total_items = sum(p['qty'] for p in pick_list)
        c.drawString(left, page_h - 37,
                     str(total_orders) + ' orders   ' + str(len(pick_list)) +
                     ' SKUs   ' + str(total_items) + ' items')
        return page_h - 50  # y where the column tables start

    def draw_col_header(x, col_w, y):
        divider2_x = x + col_w - total_col_w
        c.setFont('Helvetica-Bold', 7)
        c.drawString(x + 2, y - 9, 'QTY')
        c.drawString(x + qty_col_w + 4, y - 9, 'SKU')
        c.drawString(divider2_x + 3, y - 9, 'TOTAL')
        c.line(x, y - 13, x + col_w, y - 13)
        return y - 13

    table_top0 = page_h - 50
    avail_h = table_top0 - (margin + 4)
    max_rows_per_col = max(1, int(avail_h // row_h))
    max_cols_by_width = max(1, int((avail_w + col_gap) // (min_col_w + col_gap)))

    num_cols = 1
    if len(pick_list) > max_rows_per_col:
        num_cols = -(-len(pick_list) // max_rows_per_col)  # ceil division
        num_cols = min(num_cols, max_cols_by_width)
    col_w = (avail_w - (num_cols - 1) * col_gap) / num_cols
    rows_per_page = max_rows_per_col * num_cols

    idx = 0
    first_page = True
    while idx < len(pick_list):
        page_items = pick_list[idx: idx + rows_per_page]
        idx += len(page_items)
        table_top = draw_page_header(None if first_page else ' (cont.)')
        first_page = False

        chunk_size = -(-len(page_items) // num_cols)  # ceil, balances columns
        col_start = 0
        for col_idx in range(num_cols):
            col_items = page_items[col_start: col_start + chunk_size]
            col_start += chunk_size
            if not col_items:
                continue
            x = left + col_idx * (col_w + col_gap)
            divider1_x = x + qty_col_w
            divider2_x = x + col_w - total_col_w
            sku_x = divider1_x + 4
            sku_max_w = divider2_x - sku_x - 4
            y = draw_col_header(x, col_w, table_top)
            for item in col_items:
                row_bottom = y - row_h
                c.setFont('Helvetica-Bold', 8)
                c.drawString(x + 2, row_bottom + 4, str(item['qty']) + 'x')
                sku_text = item['sku']
                fs = 8
                while c.stringWidth(sku_text, 'Helvetica', fs) > sku_max_w and fs > 5:
                    fs -= 0.5
                c.setFont('Helvetica', fs)
                c.drawString(sku_x, row_bottom + 4, sku_text)
                total_val = item.get('total')
                if total_val is not None:
                    c.setFont('Helvetica-Bold', 8)
                    c.drawString(divider2_x + 3, row_bottom + 4, str(total_val))
                c.line(x, row_bottom, x + col_w, row_bottom)
                y = row_bottom
            c.rect(x, y, col_w, table_top - y, stroke=1, fill=0)
            c.line(divider1_x, table_top, divider1_x, y)
            c.line(divider2_x, table_top, divider2_x, y)

        if idx < len(pick_list):
            c.showPage()

    c.save()
    packet.seek(0)
    return packet


# ── JOB RUNNER ───────────────────────────────────────────────────────────────

def run_job(job_id, pdf_files, tmpdir):
    def update(progress, message):
        with jobs_lock:
            jobs[job_id]['progress'] = progress
            jobs[job_id]['message'] = message

    batch_id = get_next_batch_id()
    total = len(pdf_files)
    force_owner = job_force_owner.get(job_id)
    update(0, 'Batch ' + batch_id + ' — reading ' + str(total) + ' order(s)...')

    extracted = []
    for i, pdf_path in enumerate(pdf_files):
        fname = Path(pdf_path).name
        update(int((i / total) * 40), 'Reading ' + str(i+1) + '/' + str(total) + ': ' + fname)
        try:
            items, order_id, rm_label, qty_confident, slip_text = extract_items_from_pdf(pdf_path)
            if not items:
                items = [{'sku': 'NOT FOUND', 'qty': '?'}]

            needs_check = not qty_confident
            # Owner: an 'as Usman' upload forces his account; otherwise his brand
            # on the slip counts the order as his even if the SKU isn't mapped.
            if force_owner:
                if force_items_owner(items, force_owner):
                    needs_check = True
            elif apply_usman_brand(items, slip_text):
                needs_check = True
            save_usman_sku_review(items, slip_text)

            extracted.append({
                'path': pdf_path, 'file': fname,
                'items': items, 'order_id': order_id,
                'rm_label': rm_label,
                'qty_confident': qty_confident,
                'needs_check': needs_check,
                'sort_key': items[0]['sku'].upper() if items else 'ZZZZ'
            })
        except Exception as e:
            extracted.append({
                'path': pdf_path, 'file': fname,
                'items': [{'sku': 'ERROR', 'qty': '?'}],
                'order_id': '', 'rm_label': False,
                'qty_confident': False, 'needs_check': False,
                'sort_key': 'ZZZZ', 'error': str(e)
            })

    update(45, 'Sorting by SKU...')
    extracted.sort(key=lambda x: (x['sort_key'], x['file']))

    pick_list = build_pick_list(extracted)

    writer = PdfWriter()
    if pick_list:
        label_w, label_h = 288, 432  # 4x6in fallback if the peek below fails
        try:
            peek_reader = PdfReader(str(extracted[0]['path']))
            label_w = float(peek_reader.pages[0].mediabox.width)
            label_h = float(peek_reader.pages[0].mediabox.height)
        except Exception:
            pass
        pick_list_buf = create_pick_list_page(pick_list, batch_id, len(extracted), label_w, label_h)
        for pg in PdfReader(pick_list_buf).pages:
            writer.add_page(pg)

    results = []
    total_pages = len(extracted)

    for i, entry in enumerate(extracted):
        page_num = i + 1
        update(45 + int((i / total) * 50),
               'Stamping ' + str(page_num) + '/' + str(total_pages) + ' [' + batch_id + ']: ' + entry['file'])
        page_added = False
        try:
            reader = PdfReader(str(entry['path']))
            label_page = reader.pages[0]
            pw = float(label_page.mediabox.width)
            ph = float(label_page.mediabox.height)
            warn = entry.get('needs_check', False)

            # pypdf 7 removed merging onto a page that isn't owned by a writer,
            # so attach the page to the writer FIRST and stamp the attached copy.
            added = writer.add_page(label_page)
            page_added = True
            # Stamp is best-effort: a stamp failure must not drop the label.
            stamp_err = None
            stamp_meta = {}
            try:
                if entry['rm_label']:
                    overlay_buf = create_royal_mail_overlay(
                        entry['items'], entry['order_id'],
                        page_num, total_pages, batch_id, pw, ph, warn=warn, meta=stamp_meta)
                else:
                    overlay_buf = create_evri_overlay(
                        entry['items'], entry['order_id'],
                        page_num, total_pages, batch_id, pw, ph, warn=warn, meta=stamp_meta)
                added.merge_page(PdfReader(overlay_buf).pages[0])
            except Exception as se:
                stamp_err = str(se)
                print(f"Amazon stamp failed p{page_num} ({entry['file']}): {se}")

            sku_cut = stamp_meta.get('overflow', False)
            unknown_owner = any(it.get('unknown_for_owner') for it in entry['items'])
            warn_reason = []
            if not entry['qty_confident']:
                warn_reason.append('qty unconfirmed')
            if sku_cut:
                warn_reason.append('SKU too long to fit — check full SKU')
            if unknown_owner:
                warn_reason.append('SKU not in Usman\'s list — check')
            if stamp_err:
                warn_reason.append('stamp skipped (' + stamp_err + ')')

            results.append({
                'file': entry['file'], 'status': 'ok',
                'items': entry['items'], 'order_id': entry['order_id'],
                'page': page_num, 'batch': batch_id,
                'carrier': 'Royal Mail' if entry['rm_label'] else 'Evri',
                'needs_check': warn or bool(stamp_err) or sku_cut or unknown_owner,
                'warn_reason': ' | '.join(warn_reason) if warn_reason else None
            })
        except Exception as e:
            if not page_added:
                try:
                    raw = PdfReader(str(entry['path'])).pages[0]
                    writer.add_page(raw)
                except Exception:
                    pass
            results.append({'file': entry['file'], 'status': 'error', 'error': str(e),
                           'needs_check': True, 'warn_reason': 'included un-stamped'})

    update(95, 'Saving PDF...')
    out_path = os.path.join(tmpdir, 'labels_batch' + batch_id + '_' + job_id + '.pdf')
    with open(out_path, 'wb') as f:
        writer.write(f)

    ok_count = len([r for r in results if r['status'] == 'ok'])
    warn_count = len([r for r in results if r.get('needs_check')])
    ts = datetime.now(ZoneInfo('Europe/London')).strftime('%Y-%m-%d_%H%M')
    download_name = 'labels_batch' + batch_id + '_' + ts + '.pdf'

    with open(out_path, 'rb') as f:
        save_label_file(job_id, 'amazon', batch_id, download_name, f.read())
    save_pick_list_entries(job_id, 'amazon', batch_id, pick_list)

    with jobs_lock:
        jobs[job_id]['status'] = 'done'
        jobs[job_id]['progress'] = 100
        msg = 'Batch ' + batch_id + ' done — ' + str(ok_count) + '/' + str(total_pages) + ' labels merged'
        if warn_count:
            msg += ' — ⚠ ' + str(warn_count) + ' need checking'
        jobs[job_id]['message'] = msg
        jobs[job_id]['result_path'] = out_path
        jobs[job_id]['results'] = results
        jobs[job_id]['batch_id'] = batch_id
        jobs[job_id]['download_name'] = download_name
        jobs[job_id]['pick_list'] = pick_list


# ── 3RD-PARTY LABELS ──────────────────────────────────────────────────────────
# These are pre-made labels (e.g. Amazon Buy-Shipping / marketplace tools) that
# ALREADY carry SKU + qty printed in a strip below a 4x6 Evri label, on an
# oversized 4x8 page. Unlike the Amazon flow there is no packing slip to OCR —
# the SKU/qty is read straight from the label's text layer. We crop the page
# back to a true 4x6 and move the SKU/qty up into the empty band under the
# datamatrix so nothing is wasted. Kept fully separate from the Amazon pipeline
# so the two formats never share coordinates.

# Empty band inside the 3rd-party Evri label, as fractions of a 4x6 page height
# (measured on real labels: ~top 128–182pt on a 432pt-tall page).
TP_BAND_TOP_FRAC = 0.701
TP_BAND_BOT_FRAC = 0.581


def extract_thirdparty_items(plumb_page):
    """Read every SKU + qty row from the strip *below* the 4x6 label region.
    Returns a list of (sku, qty). Handles multiple line items per label."""
    label_h = plumb_page.width * 1.5          # 4x6 label occupies the top of the page
    words = [w for w in plumb_page.extract_words() if w['top'] > label_h + 2]
    if not words:
        return []
    rows = {}
    for w in words:
        rows.setdefault(round(w['top'] / 3.0), []).append(w)   # ~3pt row buckets
    items = []
    qty_x_gate = plumb_page.width * 0.6       # qty lives in the right column
    for key in sorted(rows):
        rw = sorted(rows[key], key=lambda w: w['x0'])
        texts_lower = [w['text'].strip().lower() for w in rw]
        if 'sku' in texts_lower and any(t in ('qty', 'quantity') for t in texts_lower):
            continue                          # header row
        qty = ''
        sku_parts = []
        for w in rw:
            t = w['text'].strip()
            if re.fullmatch(r'[0-9]{1,3}', t) and w['x0'] > qty_x_gate:
                qty = t
            else:
                sku_parts.append(t)
        sku = _clean_raw_sku(' '.join(sku_parts).strip())
        if sku:
            items.append((sku, qty or '1'))
    return items


def create_thirdparty_overlay(items, page_w, page_h, page_num=None, total_pages=None, batch_id=None, meta=None):
    """Compact SKU/qty box drawn into the empty band inside the label.
    No header; one row per SKU; grows downward and auto-shrinks to fit the band.
    A too-long SKU is ellipsis-trimmed and meta['overflow'] set so the caller
    can flag the label for a check."""
    packet = io.BytesIO()
    c = canvas.Canvas(packet, pagesize=(page_w, page_h))
    draw_label_batch_stamp(c, page_num, total_pages, batch_id, page_h, page_w)
    if not items:
        c.save(); packet.seek(0); return packet

    FONT = 'Helvetica-Bold'
    band_top = page_h * TP_BAND_TOP_FRAC
    band_bot = page_h * TP_BAND_BOT_FRAC
    band_h = band_top - band_bot
    bx0 = 8.0
    width_cap = page_w - 8.0
    n = max(len(items), 1)
    pad = 3.0
    gap = 12.0

    def total_h(fs):
        return pad + n * (fs + 2.2) + pad

    row_fs = 8.0
    for fs in (8.0, 7.5, 7.0, 6.5, 6.0, 5.5):
        row_fs = fs
        if total_h(fs) <= band_h:
            break
    lh = row_fs + 2.2
    th = min(total_h(row_fs), band_h)

    def cols(fs):
        msku = max((c.stringWidth(s, FONT, fs) for s, _ in items), default=40)
        mqty = max((c.stringWidth(str(q), FONT, fs) for _, q in items), default=8)
        return msku, mqty

    msku, mqty = cols(row_fs)
    avail = width_cap - bx0 - pad * 2 - gap - mqty
    while row_fs > 5.0 and msku > avail:
        row_fs -= 0.5
        lh = row_fs + 2.2
        msku, mqty = cols(row_fs)
        avail = width_cap - bx0 - pad * 2 - gap - mqty

    bw = max(min(pad + msku + gap + mqty + pad, width_cap - bx0), 110)
    bx1 = bx0 + bw
    by1 = band_top
    by0 = by1 - th

    c.setLineWidth(0.8)
    c.setFillColorRGB(0.94, 0.94, 0.94)
    c.rect(bx0, by0, bw, th, stroke=1, fill=1)
    c.setFillColorRGB(0, 0, 0)
    c.setFont(FONT, row_fs)
    ry = by1 - pad - row_fs
    sku_max_w = bw - pad * 2 - gap - mqty
    for s, q in items:
        label, cut = _fit_sku_text(c, s, FONT, row_fs, sku_max_w)
        if cut and meta is not None:
            meta['overflow'] = True
        c.drawString(bx0 + pad, ry, label)
        c.drawRightString(bx1 - pad, ry, str(q))
        ry -= lh

    c.save()
    packet.seek(0)
    return packet


# ── AMAZON EASY SHIP (Evri) ──────────────────────────────────────────────────
# Full-page A4 labels, completely flattened to one image (confirmed via
# pdfplumber: 0 real characters anywhere, identical image bounding box across
# every page of a real 15-label batch) — unlike the 3rd-party tab, there is
# no text layer to fall back on anywhere, not even for SKU/Qty, so this has
# to be OCR'd. The SKU/Qty cell position and the blank margin used for the
# stamp were both mapped from real label text positions (pytesseract
# image_to_data), not guessed.

ES_SKU_LEFT_FRAC = 0.28
ES_SKU_TOP_FRAC = 0.803
ES_SKU_RIGHT_FRAC = 0.97
ES_SKU_BOT_FRAC = 0.833
ES_OCR_DPI = 300
# How many pages to render at once. Caps peak memory: at 300dpi each A4 page
# is ~26MB raw, so rendering a whole batch in one call is what pushed this to
# ~3.3GB. Lower this if the container is memory-tight; 4 measured fastest.
ES_RENDER_CHUNK = 4
ES_OCR_WHITELIST = ('ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz'
                     '0123456789 |=_-."')
ES_OCR_BINARIZE_THRESHOLD = 150

# Stamp placement: top of the label, between "M4 MART LIMITED" on the left
# and "Marketplace / EVRi" on the right — a large, fully-blank area confirmed
# by pixel-scanning a real test PDF. Considerably bigger (wider and taller)
# than the previous placements, with no barcode overlap risk.
ES_STAMP_X0_FRAC = 0.33
ES_STAMP_X1_FRAC = 0.69
ES_STAMP_TOP_FRAC = 0.02    # from top of page
ES_STAMP_BOT_FRAC = 0.17    # from top of page

# ── EASY SHIP → A6 THERMAL (100 x 150mm) ─────────────────────────────────────
# Amazon hands these over as A4 pages with the actual label sitting inside a
# wide white border, so printing the A4 straight onto a 100x150mm thermal
# label wastes ~25% of the label to margin. We crop to the real ink area and
# scale it up to fill the thermal label instead.
#
# The ink bounding box was pixel-scanned across pages 1, 2, 11, 26 and 44 of a
# real 44-label batch and came back byte-identical on every page (zero spread),
# so these fractions are fixed rather than measured per page.
ES_CONTENT_L_FRAC = 0.0847
ES_CONTENT_T_FRAC = 0.0855
ES_CONTENT_R_FRAC = 0.9492
ES_CONTENT_B_FRAC = 0.9795

# The sender line ("M 4 MART LIMITED" left, "Marketplace" right) — the SKU/Qty
# is drawn inline on this line, in the gap between the two. Located with
# pytesseract image_to_data on a real label: "LIMITED" ends at x=0.312 and
# "Marketplace" starts at x=0.705, both on the line at y=0.0855.
ES_SENDER_TOP_FRAC = 0.0855   # top of the sender text, from top of page
ES_SENDER_H_FRAC = 0.0131     # its cap height
ES_SKU_INLINE_X0_FRAC = 0.330  # just right of "M 4 MART LIMITED"
ES_SKU_INLINE_X1_FRAC = 0.690  # just left of "Marketplace"

# Top of the big datamatrix block, from the top of the A4 page. Multiple SKUs
# are listed one per line downward from the sender line, so this is the floor
# they must stay above. Measured by row-scanning a rendered label: the block
# starts 55.9pt from the top of the finished 100x150mm label.
ES_BARCODE_TOP_FRAC = 0.185
ES_SKU_LIST_GAP_PT = 3.0       # clearance kept above the barcode block

# Output page: 100 x 150mm thermal label.
ES_OUT_W_PT = 100.0 * 72.0 / 25.4   # 283.46pt
ES_OUT_H_PT = 150.0 * 72.0 / 25.4   # 425.20pt
ES_OUT_MARGIN_PT = 4.0              # keep ink ~1.4mm off the label edge


def cached_reader(cache, path):
    """PdfReader for `path`, parsed once per job and reused.

    The stamping loops used to construct a fresh PdfReader on every label,
    which re-parses the whole source PDF per page — O(n^2) on a batch where
    every label lives in one file. Measured on a 44-page batch: 148ms
    re-opening each time vs 2.7ms opening once (~55x)."""
    r = cache.get(path)
    if r is None:
        r = PdfReader(str(path))
        cache[path] = r
    return r


def easyship_a6_transform(pw, ph):
    """Work out how to place an A4 Easy Ship page onto a 100x150mm thermal
    label: crop to the label's real ink area and scale it up to fill.

    Returns (scale, tx, ty) for a pypdf Transformation, plus the output page
    size. Aspect ratio is preserved (never distort a barcode) and the result
    is centred on the label."""
    cx0 = pw * ES_CONTENT_L_FRAC
    cx1 = pw * ES_CONTENT_R_FRAC
    cy1 = ph * (1.0 - ES_CONTENT_T_FRAC)   # PDF coords: y counts from bottom
    cy0 = ph * (1.0 - ES_CONTENT_B_FRAC)
    cw = max(cx1 - cx0, 1.0)
    ch = max(cy1 - cy0, 1.0)
    m = ES_OUT_MARGIN_PT
    s = min((ES_OUT_W_PT - 2 * m) / cw, (ES_OUT_H_PT - 2 * m) / ch)
    tx = (ES_OUT_W_PT - cw * s) / 2.0 - cx0 * s
    ty = (ES_OUT_H_PT - ch * s) / 2.0 - cy0 * s
    return s, tx, ty


def _ocr_crop(page_image, left, top, right, bot):
    """OCR a rectangular region of a rendered page image. Returns the raw
    text string (stripped). Applies binarization + character whitelist."""
    w, h = page_image.size
    box = (int(left * w), int(top * h), int(right * w), int(bot * h))
    crop = page_image.crop(box).convert('L')
    crop = crop.point(lambda p: 255 if p > ES_OCR_BINARIZE_THRESHOLD else 0)
    config = "--psm 7 -c tessedit_char_whitelist='" + ES_OCR_WHITELIST + "'"
    return pytesseract.image_to_string(crop, config=config).strip()


def extract_easyship_raw_line(page_image):
    """OCR the SKU/Qty table cell off a rendered Easy Ship label page.
    If the primary crop returns nothing, retries with a slightly expanded
    region (some label variants shift the table row a few pixels) and also
    tries PSM 6 (block mode) as a fallback. Logs diagnostics for tracing
    failures in Railway."""
    if page_image is None:
        print("ES OCR: page_image is None — skipping")
        return ''
    # Primary attempt — tight crop, PSM 7 (single line)
    result = _ocr_crop(page_image,
                       ES_SKU_LEFT_FRAC, ES_SKU_TOP_FRAC,
                       ES_SKU_RIGHT_FRAC, ES_SKU_BOT_FRAC)
    if result:
        print(f"ES OCR OK: '{result}'")
        return result

    # Retry 1: expanded crop (±2% vertically, ±3% horizontally) in case
    # the SKU row is shifted on this label variant
    print("ES OCR: primary crop empty, retrying with expanded region...")
    result = _ocr_crop(page_image,
                       max(0, ES_SKU_LEFT_FRAC - 0.03),
                       max(0, ES_SKU_TOP_FRAC - 0.02),
                       min(1, ES_SKU_RIGHT_FRAC + 0.03),
                       min(1, ES_SKU_BOT_FRAC + 0.02))
    if result:
        print(f"ES OCR OK (expanded crop): '{result}'")
        return result

    # Retry 2: try PSM 6 (block of text) on the expanded crop — catches
    # multi-line SKU cells that PSM 7 misses
    w, h = page_image.size
    box = (int(max(0, ES_SKU_LEFT_FRAC - 0.03) * w),
           int(max(0, ES_SKU_TOP_FRAC - 0.02) * h),
           int(min(1, ES_SKU_RIGHT_FRAC + 0.03) * w),
           int(min(1, ES_SKU_BOT_FRAC + 0.02) * h))
    crop = page_image.crop(box).convert('L')
    crop = crop.point(lambda p: 255 if p > ES_OCR_BINARIZE_THRESHOLD else 0)
    config6 = "--psm 6 -c tessedit_char_whitelist='" + ES_OCR_WHITELIST + "'"
    result = pytesseract.image_to_string(crop, config=config6).strip()
    if result:
        print(f"ES OCR OK (PSM 6 fallback): '{result}'")
        return result

    print(f"ES OCR FAILED: all attempts returned empty "
          f"(image size {page_image.size}, "
          f"crop box {box})")
    return ''


def parse_easyship_items(raw_line):
    """Parse 'BD_6372=P2 x1 | PUR3030P1 x2 | PUR5080P1 x1' into
    [(raw_sku, qty), ...]. A leading '|' is just the table's divider line
    bleeding into the crop, not meaningful, so it's stripped.
    The qty part accepts OCR-mangled digits: 'l'/'L' → '1', 'O' → '0'
    (Tesseract sometimes reads '1' as 'l' at any DPI — this caused items
    to be silently dropped when the regex required \\d+ only)."""
    items = []
    text = (raw_line or '').strip().lstrip('|').strip()
    for segment in text.split('|'):
        segment = segment.strip()
        if not segment:
            continue
        m = re.match(r'^(.*?)\s*[xX]\s*([0-9lLoO]+)$', segment)
        if m:
            raw_sku = m.group(1).strip()
            qty_str = m.group(2).replace('l', '1').replace('L', '1').replace('O', '0').replace('o', '0')
            try:
                qty = int(qty_str)
            except ValueError:
                continue
            if raw_sku:
                items.append((raw_sku, qty))
    return items


def create_easyship_overlay(items, page_w, page_h, page_num=None, total_pages=None,
                            batch_id=None, sku_box=None, meta=None):
    """SKU/Qty stamp for an Easy Ship label, drawn INLINE on the sender line \u2014
    on the same line as "M 4 MART LIMITED", in the gap before "Marketplace" \u2014
    rather than in a separate box above it.

    Several SKUs are ALWAYS listed one per line, stacked downward from the
    sender line \u2014 never run side by side \u2014 so a multi-item parcel reads as a
    list the packer can tick off.

    sku_box is (x0, x1, baseline_y, cap_h, band_bottom) in OUTPUT page points,
    already mapped through the A4->A6 transform by the caller, so the text
    lands on the sender line wherever that line ended up after scaling.
    band_bottom is the lowest y the list may reach (just above the barcode
    block); the font shrinks until the whole list fits that band and each
    line fits the gap width.

    If the list still can't fit (too many items, or a too-long SKU), it is
    trimmed to what fits with a '+N more - CHECK' marker / ellipsis and
    meta['overflow'] is set so the caller flags the label."""
    packet = io.BytesIO()
    c = canvas.Canvas(packet, pagesize=(page_w, page_h))
    draw_label_batch_stamp(c, page_num, total_pages, batch_id, page_h, page_w)
    if not items or not sku_box:
        c.save(); packet.seek(0); return packet

    FONT = 'Helvetica-Bold'
    x0, x1, baseline, cap_h = sku_box[0], sku_box[1], sku_box[2], sku_box[3]
    band_bottom = sku_box[4] if len(sku_box) > 4 else baseline
    avail_w = max(x1 - x0, 20.0)
    # Room below the sender line before the barcode block starts.
    avail_h = max(baseline - band_bottom, 0.0)
    # Cap height is ~0.72 of font size for Helvetica; match the sender line
    # and allow a little extra weight so the SKU reads first.
    base_fs = max(5.0, min(14.0, (cap_h / 0.72) * 1.15))

    lines = [f'{s} \u00d7 {q}' for s, q in items]

    # One SKU per line. Shrink until every line fits the width AND the whole
    # stack fits the band above the barcode.
    fs = base_fs
    while fs > 4.0:
        widest = max(c.stringWidth(l, FONT, fs) for l in lines)
        stack_h = (len(lines) - 1) * (fs * 1.15)
        if widest <= avail_w and stack_h <= avail_h:
            break
        fs -= 0.25

    # Cap to the number of lines that fit the band height; mark overflow if the
    # list doesn't all fit, and show a "+N more - CHECK" line instead of the last.
    line_h = fs * 1.15
    max_lines = max(1, int(avail_h / line_h) + 1)
    if len(lines) > max_lines:
        if meta is not None:
            meta['overflow'] = True
        keep = max(max_lines - 1, 1)
        more = len(lines) - keep
        lines = lines[:keep] + ['+' + str(more) + ' more - CHECK']

    c.setFillColorRGB(0, 0, 0)
    c.setFont(FONT, fs)
    ry = baseline
    for l in lines:
        disp, cut = _fit_sku_text(c, l, FONT, fs, avail_w)
        if cut and meta is not None:
            meta['overflow'] = True
        c.drawString(x0, ry, disp)
        ry -= line_h

    c.save()
    packet.seek(0)
    return packet


def process_easyship(job_id, pdf_files, tmpdir):
    """Job runner for the Amazon Easy Ship tab: full-page (A4) Evri labels
    that already carry the SKU/Qty, just printed too small to read at a
    glance. This OCRs that cell, stamps a big, clear version into the blank
    margin, sorts labels by SKU, and prepends an A4 pick-list page — same
    pattern as the 3rd-party tab, sized for this format's full page rather
    than a 4x6 label. No postcode checking here (not asked for on this tab)."""
    def update(progress, message):
        with jobs_lock:
            jobs[job_id]['progress'] = progress
            jobs[job_id]['message'] = message

    update(0, 'Reading Easy Ship labels...')
    run_label = datetime.now(ZoneInfo('Europe/London')).strftime('%H%M')
    force_owner = job_force_owner.get(job_id)

    page_entries = []
    for path in pdf_files:
        try:
            with pdfplumber.open(path) as plumb:
                n = len(plumb.pages)

            # Render in small chunks instead of the whole PDF at once. An A4
            # page at 300dpi is 2480x3509px (~26MB raw), so a 44-label batch
            # rendered in one go peaks at ~3.3GB and will swap or get OOM-killed
            # on a small container — which is what made this tab crawl.
            # Measured on a 44-page batch: all-at-once 3.0s / 3311MB,
            # chunks of 4  2.5s / 369MB. Chunked is both faster and ~9x leaner.
            chunk_cache = {}

            def page_image(pidx):
                """Rendered image for page pidx, rendering a chunk at a time."""
                if pidx in chunk_cache:
                    return chunk_cache[pidx]
                chunk_cache.clear()          # drop the previous chunk's images
                start = (pidx // ES_RENDER_CHUNK) * ES_RENDER_CHUNK
                end = min(start + ES_RENDER_CHUNK, n)
                try:
                    imgs = convert_from_path(str(path), dpi=ES_OCR_DPI,
                                             first_page=start + 1, last_page=end)
                except Exception:
                    imgs = []
                for off, im in enumerate(imgs):
                    chunk_cache[start + off] = im
                return chunk_cache.get(pidx)

            for pidx in range(n):
                img = page_image(pidx)
                print(f"ES processing: {Path(path).name} page {pidx+1}/{n}")
                raw_line = extract_easyship_raw_line(img)
                raw_items = parse_easyship_items(raw_line)
                if not raw_items:
                    print(f"ES WARNING: no items parsed from page {pidx+1} "
                          f"of {Path(path).name} — raw OCR was: '{raw_line}'")
                items = []
                for raw_sku, qty in raw_items:
                    canonical_sku, owner, was_mapped = resolve_sku_owner(raw_sku)
                    it = {'sku': canonical_sku, 'qty': qty, 'owner': owner}
                    if was_mapped:
                        it['raw_sku'] = raw_sku
                    items.append(it)
                if force_owner:
                    force_items_owner(items, force_owner)
                    save_usman_sku_review(items)
                page_entries.append({
                    'path': path, 'index': pidx, 'items': items,
                    'sort_key': items[0]['sku'].upper() if items else 'ZZZZ'
                })
        except Exception as e:
            page_entries.append({'path': path, 'index': 0, 'items': [], 'error': str(e),
                                  'sort_key': 'ZZZZ'})

    error_entries = [e for e in page_entries if e.get('error')]
    included_entries = [e for e in page_entries if not e.get('error')]
    total_labels = max(len(page_entries), 1)

    update(30, 'Sorting by SKU...')
    included_entries.sort(key=lambda e: e['sort_key'])

    # --- Separate curtain labels (SKU starts with 6004-) from the rest ---
    # Routing is done per-label by the is_curtain flag in the stamping loop
    # below; we only need the curtain set here.
    curtain_entries = [e for e in included_entries if
                       any(it['sku'].upper().startswith('6004-') for it in e.get('items', []) if it.get('sku'))]

    # Build pick list from ALL included entries (curtains + main) so the
    # overall pick list is complete — the picker still needs to see what's
    # in the batch even though curtain labels print separately.
    pick_list = build_pick_list(included_entries)

    # Pick list is always 4x6, same as the other tabs, regardless of the
    # actual label page size (Easy Ship labels themselves stay full A4 —
    # only the pick-list summary page is fixed at 4x6, printed on the same
    # stock as everything else rather than as an A4 page mixed into the batch).
    writer = PdfWriter()
    curtain_writer = PdfWriter() if curtain_entries else None
    if pick_list:
        # Same 100x150mm size as the labels, so the whole PDF is one page size
        # for the thermal printer.
        pick_list_buf = create_pick_list_page(pick_list, run_label, len(included_entries),
                                              ES_OUT_W_PT, ES_OUT_H_PT)
        for pg in PdfReader(pick_list_buf).pages:
            writer.add_page(pg)

    results = []
    reader_cache = {}

    for i, ent in enumerate(included_entries):
        update(35 + int((i / max(len(included_entries), 1)) * 55),
               'Stamping ' + str(i + 1) + '/' + str(len(included_entries)))
        fname = Path(ent['path']).name
        is_curtain = ent in curtain_entries
        target_writer = curtain_writer if (is_curtain and curtain_writer) else writer
        page_added = False
        try:
            reader = cached_reader(reader_cache, ent['path'])
            page = reader.pages[ent['index']]
            pw = float(page.mediabox.width)
            ph = float(page.mediabox.height)
            overlay_rows = [(it['sku'], it['qty']) for it in ent['items']] if ent['items'] else []

            # Crop the A4 page to the label's real ink area and scale it up to
            # fill a 100x150mm thermal label, instead of emitting the A4 page
            # with its wide white border. pypdf 7 requires the destination page
            # to belong to a writer before anything is merged onto it.
            s, tx, ty = easyship_a6_transform(pw, ph)
            added = target_writer.add_page(
                PageObject.create_blank_page(width=ES_OUT_W_PT, height=ES_OUT_H_PT))
            page_added = True
            added.merge_transformed_page(page, Transformation().scale(s).translate(tx, ty))

            # Map the sender line ("M 4 MART LIMITED") through the same
            # transform so the SKU lands inline with it on the scaled label.
            sku_x0 = (pw * ES_SKU_INLINE_X0_FRAC) * s + tx
            sku_x1 = (pw * ES_SKU_INLINE_X1_FRAC) * s + tx
            sender_baseline = ph * (1.0 - ES_SENDER_TOP_FRAC - ES_SENDER_H_FRAC)
            sku_y = sender_baseline * s + ty
            sku_cap_h = (ph * ES_SENDER_H_FRAC) * s
            # Floor for the stacked SKU list: just above the barcode block.
            sku_band_bottom = (ph * (1.0 - ES_BARCODE_TOP_FRAC)) * s + ty + ES_SKU_LIST_GAP_PT

            # Stamp is best-effort: if it fails, the un-stamped label still
            # goes out rather than the whole batch being lost.
            stamp_err = None
            stamp_meta = {}
            try:
                ov = create_easyship_overlay(overlay_rows, ES_OUT_W_PT, ES_OUT_H_PT,
                                             page_num=i + 1, total_pages=len(included_entries),
                                             batch_id=run_label,
                                             sku_box=(sku_x0, sku_x1, sku_y, sku_cap_h,
                                                      sku_band_bottom), meta=stamp_meta)
                added.merge_page(PdfReader(ov).pages[0])
            except Exception as se:
                stamp_err = str(se)
                print(f"ES stamp failed p{i+1} ({fname}): {se}")

            has_sku = bool(ent['items'])
            sku_cut = stamp_meta.get('overflow', False)
            unknown_owner = any(it.get('unknown_for_owner') for it in ent.get('items', []))
            warn = None if has_sku else 'could not read SKU/Qty line'
            if sku_cut:
                warn = (warn + '; ' if warn else '') + 'SKU list too long to fit — check all items'
            if unknown_owner:
                warn = (warn + '; ' if warn else '') + 'SKU not in Usman\'s list — check'
            if stamp_err:
                warn = (warn + '; ' if warn else '') + 'stamp skipped (' + stamp_err + ')'
            results.append({
                'file': fname, 'status': 'ok',
                'items': ent['items'] or [{'sku': '(no SKU read)', 'qty': '?'}],
                'order_id': '', 'page': i + 1, 'batch': run_label,
                'carrier': 'Evri · Easy Ship',
                'needs_check': (not has_sku) or bool(stamp_err) or sku_cut or unknown_owner,
                'warn_reason': warn,
                'is_curtain': is_curtain
            })
        except Exception as e:
            # Last resort: still include the raw label page so it's never lost.
            if not page_added:
                try:
                    raw = PdfReader(str(ent['path'])).pages[ent['index']]
                    target_writer.add_page(raw)
                except Exception:
                    pass
            results.append({'file': fname, 'status': 'error', 'error': str(e),
                            'needs_check': True, 'warn_reason': 'included un-stamped'})

    for ent in error_entries:
        fname = Path(ent['path']).name
        results.append({'file': fname, 'status': 'error', 'error': ent['error'],
                        'needs_check': False, 'warn_reason': None})

    update(95, 'Saving PDF...')
    out_path = os.path.join(tmpdir, 'labels_easyship_' + job_id + '.pdf')
    with open(out_path, 'wb') as f:
        writer.write(f)

    ok_count = len([r for r in results if r['status'] == 'ok'])
    warn_count = len([r for r in results if r.get('needs_check')])
    error_count = len([r for r in results if r['status'] == 'error'])
    first_error = next((r['error'] for r in results if r['status'] == 'error'), None)
    ts = datetime.now(ZoneInfo('Europe/London')).strftime('%Y-%m-%d_%H%M')
    download_name = 'labels_easyship_' + ts + '.pdf'

    with open(out_path, 'rb') as f:
        save_label_file(job_id, 'easyship', run_label, download_name, f.read())
    save_pick_list_entries(job_id, 'easyship', run_label, pick_list)

    # Save curtain labels as a separate downloadable PDF if any exist
    curtains_job_id = None
    curtain_count = len(curtain_entries)
    if curtain_writer and curtain_count > 0:
        curtains_job_id = job_id + '_curtains'
        curtain_path = os.path.join(tmpdir, 'curtains_easyship_' + job_id + '.pdf')
        with open(curtain_path, 'wb') as f:
            curtain_writer.write(f)
        curtain_download_name = 'curtains_easyship_' + ts + '.pdf'
        with open(curtain_path, 'rb') as f:
            save_label_file(curtains_job_id, 'easyship', run_label,
                            curtain_download_name, f.read())

    with jobs_lock:
        jobs[job_id]['status'] = 'done'
        jobs[job_id]['progress'] = 100
        msg = str(ok_count) + '/' + str(total_labels) + ' Easy Ship labels stamped'
        if curtain_count:
            msg += ' — 🪟 ' + str(curtain_count) + ' curtain label' + ('s' if curtain_count != 1 else '') + ' separated'
        if warn_count:
            msg += ' — ⚠ ' + str(warn_count) + ' need checking'
        if error_count:
            msg += ' — ❌ ' + str(error_count) + ' errored'
            if first_error:
                msg += ' (' + first_error[:120] + ')'
        jobs[job_id]['message'] = msg
        jobs[job_id]['result_path'] = out_path
        jobs[job_id]['results'] = results
        jobs[job_id]['batch_id'] = run_label
        jobs[job_id]['download_name'] = download_name
        jobs[job_id]['pick_list'] = pick_list
        if curtains_job_id:
            jobs[job_id]['curtains_job_id'] = curtains_job_id
            jobs[job_id]['curtain_count'] = curtain_count


def process_thirdparty(job_id, pdf_files, tmpdir):
    """Job runner for the 3rd-party tab: one page = one finished label."""
    def update(progress, message):
        with jobs_lock:
            jobs[job_id]['progress'] = progress
            jobs[job_id]['message'] = message

    update(0, 'Reading 3rd-party labels...')
    run_label = datetime.now(ZoneInfo('Europe/London')).strftime('%H%M')
    force_owner = job_force_owner.get(job_id)

    # 1. collect every page across all uploaded PDFs + read its SKU/qty,
    #    then map each raw SKU through the shared alias/canonical system
    #    (same confirmed-alias table + unmapped queue as the Amazon flow).
    #    Also read the postcode off the label so Highlands/Islands/Channel
    #    Islands (out-of-area) orders can be pulled before they're merged.
    page_entries = []
    for path in pdf_files:
        try:
            with pdfplumber.open(path) as plumb:
                # The Destination box on these labels is part of a flattened
                # image (no text layer) — render once per file so the postcode
                # check below can OCR just the address crop of each page.
                page_images = render_pdf_pages(path)
                for pidx in range(len(plumb.pages)):
                    plumb_page = plumb.pages[pidx]
                    try:
                        raw_items = extract_thirdparty_items(plumb_page)
                    except Exception:
                        raw_items = []
                    items = []
                    for raw_sku, qty in raw_items:
                        canonical_sku, owner, was_mapped = resolve_sku_owner(raw_sku)
                        it = {'sku': canonical_sku, 'qty': qty, 'owner': owner}
                        if was_mapped:
                            it['raw_sku'] = raw_sku
                        items.append(it)
                    try:
                        page_text = plumb_page.extract_text() or ''
                    except Exception:
                        page_text = ''
                    if force_owner:
                        force_items_owner(items, force_owner)
                    else:
                        apply_usman_brand(items, page_text)
                    save_usman_sku_review(items, page_text)
                    page_img = page_images[pidx] if pidx < len(page_images) else None
                    page_entries.append({
                        'path': path, 'index': pidx, 'items': items,
                        'postcode': check_label_postcode(page_text, page_img),
                        'sort_key': items[0]['sku'].upper() if items else 'ZZZZ'
                    })
        except Exception as e:
            page_entries.append({'path': path, 'index': 0, 'items': [], 'error': str(e),
                                  'postcode': None, 'sort_key': 'ZZZZ'})

    # 2. split off anything that failed to open, is confirmed out-of-area, or
    #    has no readable postcode — none of these should reach the merged PDF.
    error_entries = [e for e in page_entries if e.get('error')]
    excluded_entries = [e for e in page_entries if not e.get('error') and e['postcode']['exclude']]
    included_entries = [e for e in page_entries if not e.get('error') and not e['postcode']['exclude']]
    total_labels = max(len(page_entries), 1)

    update(35, 'Sorting by SKU...')
    included_entries.sort(key=lambda e: e['sort_key'])

    pick_list = build_pick_list(included_entries)

    writer = PdfWriter()

    # peek the first included label's real dimensions for the pick-list page
    label_w, label_h = 288, 432
    if included_entries:
        try:
            peek_reader = PdfReader(str(included_entries[0]['path']))
            peek_page = peek_reader.pages[included_entries[0]['index']]
            pw0 = float(peek_page.mediabox.width)
            ph0 = float(peek_page.mediabox.height)
            target_h0 = pw0 * 1.5
            if ph0 <= target_h0 + 2:
                target_h0 = ph0
            label_w, label_h = pw0, target_h0
        except Exception:
            pass

    if pick_list:
        pick_list_buf = create_pick_list_page(pick_list, run_label, len(included_entries), label_w, label_h)
        for pg in PdfReader(pick_list_buf).pages:
            writer.add_page(pg)

    results = []

    # 3. crop + stamp only the included labels, now in SKU order
    for i, ent in enumerate(included_entries):
        update(40 + int((i / max(len(included_entries), 1)) * 55),
               'Formatting ' + str(i + 1) + '/' + str(len(included_entries)))
        fname = Path(ent['path']).name
        page_added = False
        try:
            reader = PdfReader(str(ent['path']))
            page = reader.pages[ent['index']]
            pw = float(page.mediabox.width)
            ph = float(page.mediabox.height)
            target_h = pw * 1.5                       # true 4x6 height for this width
            shift = ph - target_h if ph > target_h + 2 else 0.0
            if shift < 0:
                shift = 0.0
                target_h = ph

            # pypdf 7 removed merging onto a page that isn't owned by a writer,
            # so add the blank page to the writer FIRST, then compose onto it.
            new_page = writer.add_page(PageObject.create_blank_page(width=pw, height=target_h))
            page_added = True
            new_page.merge_transformed_page(page, Transformation().translate(0, -shift))
            overlay_rows = [(it['sku'], it['qty']) for it in ent['items']] if ent['items'] else []
            # Stamp is best-effort: a stamp failure must not drop the label.
            stamp_err = None
            stamp_meta = {}
            try:
                ov = create_thirdparty_overlay(overlay_rows, pw, target_h,
                                               page_num=i + 1, total_pages=len(included_entries),
                                               batch_id=run_label, meta=stamp_meta)
                new_page.merge_page(PdfReader(ov).pages[0])
            except Exception as se:
                stamp_err = str(se)
                print(f"TP stamp failed p{i+1} ({fname}): {se}")

            has_sku = bool(ent['items'])
            sku_cut = stamp_meta.get('overflow', False)
            warn = None if has_sku else 'no SKU found on label'
            if sku_cut:
                warn = (warn + '; ' if warn else '') + 'SKU too long to fit — check full SKU'
            if stamp_err:
                warn = (warn + '; ' if warn else '') + 'stamp skipped (' + stamp_err + ')'
            results.append({
                'file': fname, 'status': 'ok',
                'items': ent['items'] or [{'sku': '(no SKU on label)', 'qty': '?'}],
                'order_id': '', 'page': i + 1, 'batch': run_label,
                'carrier': 'Evri · 3rd-party',
                'needs_check': (not has_sku) or bool(stamp_err) or sku_cut,
                'postcode': ent['postcode']['postcode'],
                'warn_reason': warn
            })
        except Exception as e:
            if not page_added:
                try:
                    raw = PdfReader(str(ent['path'])).pages[ent['index']]
                    writer.add_page(raw)
                except Exception:
                    pass
            results.append({'file': fname, 'status': 'error', 'error': str(e),
                            'needs_check': True, 'warn_reason': 'included un-stamped'})

    # 4. flagged/unreadable-postcode labels never enter the merge — surfaced
    #    here instead so they can be found and cancelled on Amazon.
    for ent in excluded_entries:
        fname = Path(ent['path']).name
        pc = ent['postcode']
        results.append({
            'file': fname, 'status': 'excluded',
            'items': ent['items'] or [{'sku': '(no SKU on label)', 'qty': '?'}],
            'order_id': '', 'page': None, 'batch': '',
            'carrier': 'Evri · 3rd-party',
            'needs_check': True,
            'postcode': pc['postcode'],
            'postcode_flagged': pc['flagged'],
            'warn_reason': pc['reason']
        })

    for ent in error_entries:
        fname = Path(ent['path']).name
        results.append({'file': fname, 'status': 'error', 'error': ent['error'],
                        'needs_check': False, 'warn_reason': None})

    update(95, 'Saving PDF...')
    out_path = os.path.join(tmpdir, 'labels_4x6_' + job_id + '.pdf')
    with open(out_path, 'wb') as f:
        writer.write(f)

    ok_count = len([r for r in results if r['status'] == 'ok'])
    warn_count = len([r for r in results if r['status'] == 'ok' and r.get('needs_check')])
    out_of_area_count = len([r for r in results if r['status'] == 'excluded' and r.get('postcode_flagged')])
    check_pc_count = len([r for r in results if r['status'] == 'excluded' and not r.get('postcode_flagged')])
    ts = datetime.now(ZoneInfo('Europe/London')).strftime('%Y-%m-%d_%H%M')
    download_name = 'labels_4x6_' + ts + '.pdf'

    with open(out_path, 'rb') as f:
        save_label_file(job_id, 'thirdparty', run_label, download_name, f.read())
    save_pick_list_entries(job_id, 'thirdparty', run_label, pick_list)

    with jobs_lock:
        jobs[job_id]['status'] = 'done'
        jobs[job_id]['progress'] = 100
        msg = str(ok_count) + '/' + str(total_labels) + ' labels resized to 4×6'
        if warn_count:
            msg += ' — ⚠ ' + str(warn_count) + ' had no SKU'
        if out_of_area_count:
            msg += ' — 🚫 ' + str(out_of_area_count) + ' out of area'
        if check_pc_count:
            msg += ' — ⚠ ' + str(check_pc_count) + ' need postcode check'
        jobs[job_id]['message'] = msg
        jobs[job_id]['result_path'] = out_path
        jobs[job_id]['results'] = results
        jobs[job_id]['batch_id'] = run_label
        jobs[job_id]['download_name'] = download_name
        jobs[job_id]['pick_list'] = pick_list


# ── TRACKING UPLOAD HELPERS (Tesco + B&Q) ─────────────────────────────────────
# Extract order ID + tracking from Evri Direct labels, classify by channel,
# and generate Mirakl-format tracking upload files.

def classify_order_id(order_id):
    """Classify a marketplace order ID by its format.
    Returns 'tesco', 'bnq', 'amazon', 'shopify', or 'unknown'.
    Mirakl order IDs:
      Tesco: 1234-5678-901-A or 1234-5678-9012-A  (3-4 digit groups separated by dashes, ending in -Letter)
      B&Q:   1234567890-A or 1234567890-A-1  (long continuous number, dash, letter, optional line suffix)
    """
    if not order_id:
        return 'unknown'
    oid = re.sub(r'-R\d+$', '', order_id.strip())  # strip replacement suffix
    # Strip Mirakl line-item suffix (e.g. -A-1 → -A)
    oid_base = re.sub(r'(-[A-Z])-\d+$', r'\1', oid)
    if re.match(r'^\d{3,4}-\d{3,4}-\d{2,4}-[A-Z]$', oid_base):
        return 'tesco'
    if re.match(r'^\d{6,}-[A-Z]$', oid_base):
        return 'bnq'
    if re.match(r'^\d{3}-\d{7}-\d{7}$', oid):
        return 'amazon'
    if re.match(r'^#\d+$', oid):
        return 'shopify'
    return 'unknown'

def extract_tracking_from_label(label_text):
    """Extract the Evri tracking number from label text layer.
    The label contains a line like 'H-08P0-A-000000001-5' which is the
    tracking number with dashes. We strip dashes to get 'H08P0A0000000015'.
    """
    if not label_text:
        return None
    # Match the H-xxPx-A-xxxxxxxxx-x pattern
    m = re.search(r'\b(H-?\d{2}P\d-?[A-Z]-?\d{6,}-?\d)\b', label_text)
    if m:
        return m.group(1).replace('-', '')
    # Also try matching a clean 16-char tracking number directly
    m = re.search(r'\b(H\d{2}P\d[A-Z]\d{10})\b', label_text)
    if m:
        return m.group(1)
    return None

def extract_order_id_from_label(label_text):
    """Extract the marketplace order ID from the label text layer.
    The label has 'Reference 2 <order_id>' where order_id is the
    marketplace order number (Tesco, B&Q, Amazon, etc.).
    """
    if not label_text:
        return None
    m = re.search(r'Reference\s+2\s+(\S+)', label_text)
    if m:
        return m.group(1)
    return None

def extract_evr_reference_from_label(label_text):
    """Extract the EVR reference number from the label text.
    The label has 'Reference 1 EVR########'.
    """
    if not label_text:
        return None
    m = re.search(r'Reference\s+1\s+(EVR\d+)', label_text)
    if m:
        return m.group(1)
    return None

def extract_evri_service(label_text):
    """Evri Direct labels print 'NDAY' in large text for a next-day parcel;
    a standard parcel shows no such mark. Returns 'Next Day' or 'Standard'."""
    if label_text and re.search(r'\bNDAY\b', label_text, re.IGNORECASE):
        return 'Next Day'
    return 'Standard'

def label_owner_from_items(items):
    """Decide whose parcel an Evri Direct label is, from its slip's items.
    Returns ('USMAN'|'ME'|'MIXED'). Usman's orders come from his own Amazon
    account so a label is normally wholly his or wholly Faraz's; MIXED is
    flagged for a manual check rather than guessed."""
    owners = {it.get('owner', OWNER_ME) for it in items
              if it.get('sku') and it['sku'] not in ('NOT FOUND', 'ERROR', '(no SKU)')}
    if OWNER_USMAN in owners and OWNER_ME in owners:
        return 'MIXED'
    if owners == {OWNER_USMAN}:
        return OWNER_USMAN
    return OWNER_ME

def save_usman_evri_labels(records, job_id, batch_id):
    """Persist Usman's Evri Direct labels for billing (order #, tracking #,
    service, codes, qty). Deduplicated on (order_id, tracking_number) so a
    re-upload of the same file never double-counts. Never auto-deleted."""
    if not records:
        return
    try:
        conn = get_db()
        cur = conn.cursor()
        for r in records:
            cur.execute('''
                INSERT INTO usman_evri_labels
                    (job_id, batch_id, order_id, tracking_number, service, our_codes, qty, mixed)
                VALUES (%s, %s, %s, %s, %s, %s, %s, %s)
                ON CONFLICT (order_id, tracking_number) DO UPDATE SET
                    service = EXCLUDED.service, our_codes = EXCLUDED.our_codes,
                    qty = EXCLUDED.qty, mixed = EXCLUDED.mixed,
                    job_id = EXCLUDED.job_id, batch_id = EXCLUDED.batch_id
            ''', (job_id, batch_id, r.get('order_id'), r.get('tracking_number'),
                  r.get('service', 'Standard'), r.get('our_codes', ''),
                  r.get('qty', 0), r.get('mixed', False)))
        conn.commit()
        cur.close()
        conn.close()
    except Exception as e:
        print(f"Save Usman Evri labels error: {e}")

def resolve_carrier(tracking_number):
    """Determine carrier from tracking number pattern.
    Returns dict with carrier info for both Tesco and B&Q formats.
    """
    if not tracking_number:
        return None
    if re.match(r'^GV\d+GB$', tracking_number):
        return {
            'name': 'Royal Mail',
            'tesco_code': 'Royal Mail',
            'tesco_standard_code': '',
            'tesco_name': 'Royal Mail',
            'bnq_code': 'RM',
            'bnq_standard_code': 'gb-post',
            'bnq_name': 'Royal Mail',
            'url_template': 'https://www.royalmail.com/track-your-item#/tracking-results/{tn}',
        }
    # Default: Evri (H081IA…, H08P0A…, etc.)
    return {
        'name': 'Evri',
        'tesco_code': 'Evri',
        'tesco_standard_code': '',
        'tesco_name': 'Evri',
        'bnq_code': 'EVR',
        'bnq_standard_code': 'hermes-uk',
        'bnq_name': 'Evri',
        'url_template': 'https://www.evri.com/track/parcel/{tn}/details',
    }

def get_already_uploaded_tracking(order_ids):
    """Check which order IDs have already been uploaded for tracking.
    Returns a set of order IDs that are already in the tracking_uploads table.
    """
    if not order_ids:
        return set()
    try:
        conn = get_db()
        cur = conn.cursor()
        cur.execute(
            'SELECT order_id FROM tracking_uploads WHERE order_id = ANY(%s)',
            (list(order_ids),)
        )
        result = {row[0] for row in cur.fetchall()}
        cur.close()
        conn.close()
        return result
    except Exception as e:
        print(f"Tracking history check error: {e}")
        return set()

def save_tracking_uploads(records, job_id):
    """Persist tracking records so they won't be re-uploaded next time.
    records: list of dicts with order_id, channel, tracking_number, carrier.
    """
    if not records:
        return
    try:
        conn = get_db()
        cur = conn.cursor()
        for r in records:
            cur.execute('''
                INSERT INTO tracking_uploads (order_id, channel, tracking_number, carrier, job_id)
                VALUES (%s, %s, %s, %s, %s)
                ON CONFLICT (order_id, channel) DO UPDATE SET
                    tracking_number = EXCLUDED.tracking_number,
                    carrier = EXCLUDED.carrier,
                    job_id = EXCLUDED.job_id
            ''', (r['order_id'], r['channel'], r['tracking_number'], r['carrier'], job_id))
        conn.commit()
        cur.close()
        conn.close()
    except Exception as e:
        print(f"Save tracking uploads error: {e}")

def save_tracking_file(job_id, channel, filename, file_data, order_count):
    """Store a generated tracking file (Tesco xlsx or B&Q csv) in the DB."""
    try:
        conn = get_db()
        cur = conn.cursor()
        cur.execute('''
            INSERT INTO tracking_files (job_id, channel, filename, file_data, order_count)
            VALUES (%s, %s, %s, %s, %s)
        ''', (job_id, channel, filename, psycopg2.Binary(file_data), order_count))
        conn.commit()
        cur.close()
        conn.close()
    except Exception as e:
        print(f"Save tracking file error: {e}")


def _build_mirakl_tracking_xlsx(template_bytes, orders, carrier_key_prefix):
    """Build a Mirakl-compatible tracking XLSX by injecting data rows into the
    official Mirakl template.  This preserves all the template's XML structure
    (data validations, frozen panes, inline-string format, styles) which Mirakl's
    importer is strict about.

    template_bytes: the raw bytes of the downloaded Mirakl tracking template .xlsx
    orders: list of dicts with keys order_id, tracking_number, carrier
    carrier_key_prefix: 'tesco' or 'bnq' — selects carrier dict keys
    Returns the finished XLSX as bytes.
    """
    import zipfile as _zf
    from xml.sax.saxutils import escape as xml_esc

    COL_LETTERS = ['A', 'B', 'C', 'D', 'E', 'F']

    # Build data rows XML (inline strings, style s="0" = normal)
    data_rows_xml = ''
    for idx, o in enumerate(orders, 3):
        carrier = o['carrier']
        tn = o['tracking_number']
        url = carrier['url_template'].format(tn=tn)
        vals = [
            o['order_id'],
            carrier[f'{carrier_key_prefix}_code'],
            carrier[f'{carrier_key_prefix}_standard_code'],
            carrier[f'{carrier_key_prefix}_name'],
            url,
            tn,
        ]
        cells = ''
        for ci, val in enumerate(vals):
            cells += f'<c r="{COL_LETTERS[ci]}{idx}" t="inlineStr"><is><t>{xml_esc(str(val))}</t></is></c>'
        data_rows_xml += f'<row r="{idx}">{cells}</row>\n'

    # Read the template, patch sheet1 with data rows, write new XLSX
    in_zip = _zf.ZipFile(io.BytesIO(template_bytes), 'r')
    out_buf = io.BytesIO()
    out_zip = _zf.ZipFile(out_buf, 'w', _zf.ZIP_DEFLATED)

    for item in in_zip.infolist():
        raw = in_zip.read(item.filename)
        if item.filename == 'xl/worksheets/sheet1.xml':
            xml_str = raw.decode('utf-8')
            # Update dimension
            last_row = 2 + len(orders)
            xml_str = re.sub(r'<dimension ref="A1:F\d+"/>', f'<dimension ref="A1:F{last_row}"/>', xml_str)
            # Insert data rows after the header rows (before </sheetData>)
            xml_str = xml_str.replace('</sheetData>', data_rows_xml + '</sheetData>')
            raw = xml_str.encode('utf-8')
        out_zip.writestr(item, raw)

    in_zip.close()
    out_zip.close()
    return out_buf.getvalue()


# ── Embedded Mirakl tracking templates ──
# These are the official Mirakl XLSX templates downloaded from the marketplace.
# Stored as base64 to keep app.py self-contained.
import base64 as _b64

_BUILTIN_TRACKING_TEMPLATES = {
    'tesco': _b64.b64decode(
        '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'
    ),
    'bnq': _b64.b64decode(
        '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'
    ),
}


def _load_tracking_template(marketplace):
    """Load the Mirakl tracking template for the given marketplace.
    Priority: DB-uploaded template (allows rare override) → built-in template.
    The built-in templates are the official Mirakl XLSX files, so no upload
    is needed unless Mirakl changes their format."""
    try:
        conn = get_db()
        cur = conn.cursor()
        cur.execute("SELECT template_data FROM tracking_templates WHERE marketplace = %s", (marketplace,))
        row = cur.fetchone()
        if row:
            return bytes(row[0])
    except Exception:
        pass
    # Fall back to built-in template
    return _BUILTIN_TRACKING_TEMPLATES.get(marketplace)


def generate_tesco_tracking_xlsx(orders, job_id):
    """Generate Tesco Marketplace tracking upload XLSX using the Mirakl template.
    orders: list of dicts with keys: order_id, tracking_number, carrier (resolved carrier dict).
    Returns (filename, bytes) or None if no orders.
    """
    if not orders:
        return None

    template = _load_tracking_template('tesco')
    if template:
        file_bytes = _build_mirakl_tracking_xlsx(template, orders, 'tesco')
    else:
        # Fallback: use openpyxl (may not be accepted by Mirakl's strict parser)
        wb = Workbook()
        ws = wb.active
        ws.title = 'Data'
        font_bold = Font(name='Calibri', size=11, bold=True)
        font_normal = Font(name='Calibri', size=11, bold=False)
        display_headers = ['Order number', 'Carrier Code', 'Carrier standard code',
                           'Carrier Name', 'Carrier URL', 'Tracking number']
        for col_idx, hdr in enumerate(display_headers, 1):
            ws.cell(row=1, column=col_idx, value=hdr).font = font_bold
        field_keys = ['order-id', 'carrier-code', 'carrier-standard-code',
                      'carrier-name', 'carrier-url', 'tracking-number']
        for col_idx, key in enumerate(field_keys, 1):
            ws.cell(row=2, column=col_idx, value=key).font = font_bold
        for row_idx, o in enumerate(orders, 3):
            carrier = o['carrier']
            tn = o['tracking_number']
            url = carrier['url_template'].format(tn=tn)
            for col_idx, val in enumerate([o['order_id'], carrier['tesco_code'],
                carrier['tesco_standard_code'], carrier['tesco_name'], url, tn], 1):
                ws.cell(row=row_idx, column=col_idx, value=val).font = font_normal
        ws_ref = wb.create_sheet('ReferenceData')
        ws_ref.cell(row=1, column=1, value='carrier-code').font = font_bold
        for ri, cname in enumerate(['Evri', 'Royal Mail'], 2):
            ws_ref.cell(row=ri, column=1, value=cname).font = font_normal
        buf = io.BytesIO()
        wb.save(buf)
        file_bytes = buf.getvalue()

    ts = datetime.now().strftime('%d-%b-%Y').lower()
    filename = f'tesco-tracking-upload-{ts}.xlsx'
    save_tracking_file(job_id, 'tesco', filename, file_bytes, len(orders))
    return filename, file_bytes


def generate_bnq_tracking_xlsx(orders, job_id):
    """Generate B&Q Marketplace tracking upload XLSX using the Mirakl template.
    Falls back to semicolon CSV if no template is stored.
    Returns (filename, bytes) or None if no orders.
    """
    if not orders:
        return None

    template = _load_tracking_template('bnq')
    if template:
        file_bytes = _build_mirakl_tracking_xlsx(template, orders, 'bnq')
        ts = datetime.now().strftime('%d-%b-%Y').lower()
        filename = f'bnq-tracking-upload-{ts}.xlsx'
        save_tracking_file(job_id, 'bnq', filename, file_bytes, len(orders))
        return filename, file_bytes

    # Fallback: semicolon-delimited CSV
    buf = io.StringIO()
    writer = csv.writer(buf, delimiter=';', quoting=csv.QUOTE_NONE)
    writer.writerow(['order-id', 'carrier-code', 'carrier-standard-code',
                     'carrier-name', 'carrier-url', 'tracking-number'])
    for o in orders:
        carrier = o['carrier']
        tn = o['tracking_number']
        url = carrier['url_template'].format(tn=tn)
        writer.writerow([o['order_id'], carrier['bnq_code'],
            carrier['bnq_standard_code'], carrier['bnq_name'], url, tn])
    file_bytes = buf.getvalue().encode('utf-8')
    ts = datetime.now().strftime('%d-%b-%Y').lower()
    filename = f'bnq-tracking-upload-{ts}.csv'
    save_tracking_file(job_id, 'bnq', filename, file_bytes, len(orders))
    return filename, file_bytes


# ── EVRI DIRECT (Business Account) ────────────────────────────────────────────
# Labels from the Evri direct business account.  PDF alternates:
#   even pages (0, 2, 4, …) = shipping label  (283×425 pt, text layer)
#   odd  pages (1, 3, 5, …) = packing slip    (283×425 pt, text layer)
# We keep only the labels; SKU + qty come from the paired packing slip.

# Stamp placement: to the RIGHT of the 2D barcode, in the empty space.
# The barcode occupies roughly x=3–170, y=40–125 (from top of page).
# The stamp goes in the blank rectangle beside it.
ED_STAMP_TOP_PT = 42     # from top of page (top of barcode area)
ED_STAMP_BOT_PT = 122    # from top of page (bottom of barcode area)
ED_STAMP_LEFT_PT = 172   # right edge of barcode + small gap
ED_STAMP_RIGHT_PAD = 4   # from right edge of label


def extract_evri_direct_items(plumb_page):
    """Parse SKU + Qty from an Evri Direct packing-slip page using its text
    layer (no OCR needed).  Returns [(raw_sku, qty_str), ...].

    Layout (from pdfplumber word positions on sample):
      "QtySKU" header at y≈131
      Qty digit(s) at x≈14, y≈148+
      SKU string at x≈28, y≈148+
      Product name at x≈128, y≈148+

    Some slips have no SKU code — only qty + product name.  Those return an
    empty SKU string so the caller can handle them gracefully.
    """
    words = plumb_page.extract_words()
    if not words:
        return []

    # Bucket words into rows (~3pt tolerance)
    rows = {}
    for w in words:
        rows.setdefault(round(w['top'] / 3.0), []).append(w)

    # Find the header row containing "QtySKU" or "Qty" to know where data starts
    header_y = None
    for key in sorted(rows):
        row_text = ' '.join(w['text'] for w in rows[key]).lower()
        if 'qty' in row_text and 'sku' in row_text:
            header_y = key
            break
        if 'qtysku' in row_text.replace(' ', ''):
            header_y = key
            break

    if header_y is None:
        return []

    items = []
    for key in sorted(rows):
        if key <= header_y:
            continue  # skip everything up to and including the header

        rw = sorted(rows[key], key=lambda w: w['x0'])
        if not rw:
            continue

        # Skip rows that look like footer/total text
        row_text = ' '.join(w['text'] for w in rw).strip()
        if not row_text or row_text.lower().startswith('total'):
            continue

        # Parse: qty is the leftmost number (x < 28), SKU is text at 28 ≤ x < 128
        qty_str = ''
        sku_parts = []
        for w in rw:
            t = w['text'].strip()
            x = w['x0']
            if not t:
                continue
            if x < 28 and re.fullmatch(r'\d{1,4}', t):
                qty_str = t
            elif 28 <= x < 125:
                sku_parts.append(t)
            # x ≥ 125 is the product name column — we don't need it for SKU

        sku = ' '.join(sku_parts).strip()
        sku = _clean_raw_sku(sku)   # drop any "Item total £…" / price that leaked in
        if qty_str:  # must have a qty to count as a real data row
            items.append((sku, qty_str or '1'))

    return items


def create_evri_direct_overlay(items, page_w, page_h, page_num=None, total_pages=None, batch_id=None, meta=None):
    """Stamp SKU/Qty onto an Evri Direct label in the sender area at the top.
    Similar to the 3rd-party overlay but positioned at the very top of the
    label (the sender/logo region) instead of mid-label.

    If a SKU is too long to fit even after shrinking (typically a CSV-merged
    multi-item SKU joined with '+'), it is ellipsis-trimmed to stay inside its
    box and meta['overflow'] is set True so the caller flags the label."""
    packet = io.BytesIO()
    c = canvas.Canvas(packet, pagesize=(page_w, page_h))
    draw_label_batch_stamp(c, page_num, total_pages, batch_id, page_h, page_w)
    if not items:
        c.save(); packet.seek(0); return packet

    FONT = 'Helvetica-Bold'
    bx0 = ED_STAMP_LEFT_PT
    bx1 = page_w - ED_STAMP_RIGHT_PAD
    bw = bx1 - bx0
    # In PDF coordinates, y=0 is the bottom, so top of page = page_h
    by_top = page_h - ED_STAMP_TOP_PT
    by_bot = page_h - ED_STAMP_BOT_PT
    band_h = by_top - by_bot

    n = max(len(items), 1)
    pad = 3.0

    # Auto-shrink font to fit all items in the band
    row_fs = 9.0
    for fs in (9.0, 8.0, 7.5, 7.0, 6.5, 6.0, 5.5):
        row_fs = fs
        needed = pad + n * (fs + 2.5) + pad
        if needed <= band_h:
            break
    lh = row_fs + 2.5

    # Measure widths
    def max_widths(fs):
        msku = max((c.stringWidth(s, FONT, fs) for s, _ in items), default=40)
        mqty = max((c.stringWidth(str(q), FONT, fs) for _, q in items), default=8)
        return msku, mqty

    msku, mqty = max_widths(row_fs)
    gap = 10.0
    while row_fs > 5.0 and (msku + gap + mqty + pad * 2) > bw:
        row_fs -= 0.5
        lh = row_fs + 2.5
        msku, mqty = max_widths(row_fs)

    # How many item lines actually fit in the band at this font. If there are
    # more items than fit (e.g. a 6-item order), show what fits and replace the
    # last line with a "+N more — CHECK" marker so nothing is silently dropped.
    max_lines = max(1, int((band_h - pad * 2) // lh))
    if len(items) > max_lines:
        if meta is not None:
            meta['overflow'] = True
        visible = list(items[:max_lines - 1])
        more = len(items) - len(visible)
        draw_rows = visible + [('+' + str(more) + ' more - CHECK', '')]
    else:
        draw_rows = list(items)

    th = min(pad + len(draw_rows) * lh + pad, band_h)

    # Draw background box
    c.setLineWidth(0.8)
    c.setFillColorRGB(1, 1, 1)  # white background to cover sender text
    c.rect(bx0, by_top - th, bw, th, stroke=1, fill=1)
    c.setFillColorRGB(0, 0, 0)
    c.setFont(FONT, row_fs)

    ry = by_top - pad - row_fs
    # Width the SKU may occupy before it would collide with the right-aligned qty.
    sku_max_w = bw - pad * 2 - gap - mqty
    for s, q in draw_rows:
        label = s if s else '(no SKU)'
        label, cut = _fit_sku_text(c, label, FONT, row_fs, sku_max_w)
        if cut and meta is not None:
            meta['overflow'] = True
        c.drawString(bx0 + pad, ry, label)
        if q != '':
            c.drawRightString(bx1 - pad, ry, str(q))
        ry -= lh

    c.save()
    packet.seek(0)
    return packet


def process_evri_direct(job_id, pdf_files, tmpdir):
    """Job runner for the Evri Direct tab.

    PDF structure: alternating pages — label (even index), packing slip (odd).
    We extract SKU/qty from the packing slip text layer, check postcodes on
    the label text layer, stamp labels, strip packing slips, sort by SKU,
    and merge into one PDF with a pick-list page.
    """
    def update(progress, message):
        with jobs_lock:
            jobs[job_id]['progress'] = progress
            jobs[job_id]['message'] = message

    update(0, 'Reading Evri Direct labels...')
    run_label = datetime.now(ZoneInfo('Europe/London')).strftime('%H%M')
    force_owner = job_force_owner.get(job_id)

    # 1. Pair pages (label + packing slip) and extract data
    page_entries = []
    for path in pdf_files:
        try:
            with pdfplumber.open(path) as plumb:
                num_pages = len(plumb.pages)
                for pidx in range(0, num_pages, 2):  # step by 2: label at pidx, slip at pidx+1
                    label_page = plumb.pages[pidx]

                    # Extract SKU from paired packing slip (next page)
                    raw_items = []
                    slip_text = ''
                    if pidx + 1 < num_pages:
                        slip_page = plumb.pages[pidx + 1]
                        try:
                            raw_items = extract_evri_direct_items(slip_page)
                        except Exception as ex:
                            print(f"Evri Direct: slip extraction failed page {pidx+1}: {ex}")
                        try:
                            slip_text = slip_page.extract_text() or ''
                        except Exception:
                            slip_text = ''

                    # Map through canonical SKU system
                    items = []
                    for raw_sku, qty in raw_items:
                        if raw_sku:
                            canonical_sku, owner, was_mapped = resolve_sku_owner(raw_sku)
                        else:
                            canonical_sku = ''
                            owner = OWNER_ME
                            was_mapped = False
                        it = {'sku': canonical_sku or '(no SKU)', 'qty': qty, 'owner': owner}
                        if was_mapped:
                            it['raw_sku'] = raw_sku
                        items.append(it)
                    # Owner: 'as Usman' upload forces his account; else his brand
                    # on the slip counts the order as his even if SKU unmapped.
                    if force_owner:
                        force_items_owner(items, force_owner)
                    else:
                        apply_usman_brand(items, slip_text)
                    save_usman_sku_review(items, slip_text)

                    # Extract postcode from label text layer (no OCR needed)
                    try:
                        label_text = label_page.extract_text() or ''
                    except Exception:
                        label_text = ''
                    postcode_raw = extract_postcode_from_text(label_text)
                    if postcode_raw:
                        flagged, flag_reason = is_out_of_area(postcode_raw)
                        postcode_info = {
                            'postcode': postcode_raw,
                            'flagged': flagged,
                            'exclude': flagged,
                            'reason': flag_reason if flagged else None
                        }
                    else:
                        # No postcode found — flag for manual check
                        postcode_info = {
                            'postcode': None,
                            'flagged': False,
                            'exclude': True,
                            'reason': 'Could not read postcode'
                        }

                    # Extract order ID, tracking number and service from label text
                    order_id = extract_order_id_from_label(label_text)
                    tracking_number = extract_tracking_from_label(label_text)
                    service = extract_evri_service(label_text)

                    page_entries.append({
                        'path': path, 'index': pidx, 'items': items,
                        'postcode': postcode_info,
                        'sort_key': items[0]['sku'].upper() if items else 'ZZZZ',
                        'order_id': order_id,
                        'tracking_number': tracking_number,
                        'service': service,
                        'label_owner': label_owner_from_items(items),
                    })
        except Exception as e:
            page_entries.append({'path': path, 'index': 0, 'items': [], 'error': str(e),
                                 'postcode': None, 'sort_key': 'ZZZZ'})

    # 2. Split into included / excluded / error
    error_entries = [e for e in page_entries if e.get('error')]
    excluded_entries = [e for e in page_entries if not e.get('error') and e['postcode']['exclude']]
    included_entries = [e for e in page_entries if not e.get('error') and not e['postcode']['exclude']]
    total_labels = max(len(page_entries), 1)

    update(35, 'Sorting by SKU...')
    included_entries.sort(key=lambda e: e['sort_key'])

    # --- Separate curtain labels (SKU starts with 6004-) from the rest, same
    # as the Easy Ship tab. Curtains print as their own downloadable PDF. ---
    curtain_entries = [e for e in included_entries if
                       any(it['sku'].upper().startswith('6004-')
                           for it in e.get('items', []) if it.get('sku'))]

    # Pick list is built from ALL included entries (curtains + main) so the
    # overall totals stay complete even though curtains print separately.
    pick_list = build_pick_list(included_entries)

    writer = PdfWriter()
    curtain_writer = PdfWriter() if curtain_entries else None

    # Peek the first included label's dimensions for the pick-list page
    label_w, label_h = 283, 425
    if included_entries:
        try:
            peek_reader = PdfReader(str(included_entries[0]['path']))
            peek_page = peek_reader.pages[included_entries[0]['index']]
            label_w = float(peek_page.mediabox.width)
            label_h = float(peek_page.mediabox.height)
        except Exception:
            pass

    if pick_list:
        pick_list_buf = create_pick_list_page(pick_list, run_label, len(included_entries), label_w, label_h)
        for pg in PdfReader(pick_list_buf).pages:
            writer.add_page(pg)

    results = []

    # 3. Stamp only the label pages (no packing slips in output), in SKU order.
    #    Every label gets its page number (position in this batch) and the
    #    batch id stamped on it; curtain labels route to the curtain PDF.
    total_count = len(included_entries)
    reader_cache = {}
    for i, ent in enumerate(included_entries):
        update(40 + int((i / max(total_count, 1)) * 55),
               'Stamping ' + str(i + 1) + '/' + str(total_count))
        fname = Path(ent['path']).name
        is_curtain = ent in curtain_entries
        target_writer = curtain_writer if (is_curtain and curtain_writer) else writer
        page_added = False
        try:
            reader = cached_reader(reader_cache, ent['path'])
            page = reader.pages[ent['index']]  # the label page (even index)
            pw = float(page.mediabox.width)
            ph = float(page.mediabox.height)

            overlay_rows = [(it['sku'], it['qty']) for it in ent['items']] if ent['items'] else []
            # pypdf 7 removed merging onto a page that isn't owned by a writer,
            # so attach the page to its writer FIRST and stamp the attached copy.
            added = target_writer.add_page(page)
            page_added = True
            # Stamp is best-effort: a stamp failure must not drop the label.
            stamp_err = None
            stamp_meta = {}
            try:
                ov = create_evri_direct_overlay(overlay_rows, pw, ph,
                                                page_num=i + 1, total_pages=total_count,
                                                batch_id=run_label, meta=stamp_meta)
                added.merge_page(PdfReader(ov).pages[0])
            except Exception as se:
                stamp_err = str(se)
                print(f"ED stamp failed p{i+1} ({fname}): {se}")

            has_sku = any(it['sku'] and it['sku'] != '(no SKU)' for it in ent['items'])
            sku_cut = stamp_meta.get('overflow', False)
            warn = None if has_sku else 'no SKU found on packing slip'
            if sku_cut:
                warn = (warn + '; ' if warn else '') + 'SKU too long to fit — check full SKU (may be multiple items)'
            if stamp_err:
                warn = (warn + '; ' if warn else '') + 'stamp skipped (' + stamp_err + ')'
            results.append({
                'file': fname, 'status': 'ok',
                'items': ent['items'] or [{'sku': '(no SKU)', 'qty': '?'}],
                'order_id': '', 'page': i + 1, 'batch': run_label,
                'carrier': 'Evri · Direct',
                'needs_check': (not has_sku) or bool(stamp_err) or sku_cut,
                'postcode': ent['postcode']['postcode'],
                'warn_reason': warn,
                'is_curtain': is_curtain
            })
        except Exception as e:
            if not page_added:
                try:
                    raw = PdfReader(str(ent['path'])).pages[ent['index']]
                    target_writer.add_page(raw)
                except Exception:
                    pass
            results.append({'file': fname, 'status': 'error', 'error': str(e),
                            'needs_check': True, 'warn_reason': 'included un-stamped'})

    # 4. Excluded / error entries — surfaced so user can cancel on Evri
    for ent in excluded_entries:
        fname = Path(ent['path']).name
        pc = ent['postcode']
        results.append({
            'file': fname, 'status': 'excluded',
            'items': ent['items'] or [{'sku': '(no SKU)', 'qty': '?'}],
            'order_id': '', 'page': None, 'batch': '',
            'carrier': 'Evri · Direct',
            'needs_check': True,
            'postcode': pc['postcode'],
            'postcode_flagged': pc['flagged'],
            'warn_reason': pc['reason']
        })

    for ent in error_entries:
        fname = Path(ent['path']).name
        results.append({'file': fname, 'status': 'error', 'error': ent['error'],
                        'needs_check': False, 'warn_reason': None})

    update(95, 'Saving PDF...')
    out_path = os.path.join(tmpdir, 'labels_evri_direct_' + job_id + '.pdf')
    with open(out_path, 'wb') as f:
        writer.write(f)

    ok_count = len([r for r in results if r['status'] == 'ok'])
    warn_count = len([r for r in results if r['status'] == 'ok' and r.get('needs_check')])
    out_of_area_count = len([r for r in results if r['status'] == 'excluded' and r.get('postcode_flagged')])
    check_pc_count = len([r for r in results if r['status'] == 'excluded' and not r.get('postcode_flagged')])
    ts = datetime.now(ZoneInfo('Europe/London')).strftime('%Y-%m-%d_%H%M')
    download_name = 'labels_evri_direct_' + ts + '.pdf'

    with open(out_path, 'rb') as f:
        save_label_file(job_id, 'evri_direct', run_label, download_name, f.read())
    save_pick_list_entries(job_id, 'evri_direct', run_label, pick_list)

    # Usman billing log: one row per Evri Direct label that is his (or mixed),
    # with order #, tracking #, service and codes. Faraz charges him off this.
    usman_label_records = []
    for e in page_entries:
        if e.get('error'):
            continue
        lo = e.get('label_owner', OWNER_ME)
        if lo not in (OWNER_USMAN, 'MIXED'):
            continue
        its = [it for it in e.get('items', [])
               if it.get('sku') and it['sku'] not in ('NOT FOUND', 'ERROR', '(no SKU)')]
        codes = ', '.join(it['sku'] for it in its)
        try:
            qty = sum(int(it.get('qty', 1)) for it in its)
        except (ValueError, TypeError):
            qty = len(its)
        usman_label_records.append({
            'order_id': e.get('order_id'),
            'tracking_number': e.get('tracking_number'),
            'service': e.get('service', 'Standard'),
            'our_codes': codes,
            'qty': qty,
            'mixed': (lo == 'MIXED'),
        })
    save_usman_evri_labels(usman_label_records, job_id, run_label)

    # Save curtain labels as a separate downloadable PDF if any exist
    curtains_job_id = None
    curtain_count = len(curtain_entries)
    if curtain_writer and curtain_count > 0:
        curtains_job_id = job_id + '_curtains'
        curtain_path = os.path.join(tmpdir, 'curtains_evri_direct_' + job_id + '.pdf')
        with open(curtain_path, 'wb') as f:
            curtain_writer.write(f)
        curtain_download_name = 'curtains_evri_direct_' + ts + '.pdf'
        with open(curtain_path, 'rb') as f:
            save_label_file(curtains_job_id, 'evri_direct', run_label,
                            curtain_download_name, f.read())

    # ── Tracking upload generation ──────────────────────────────────────────
    update(96, 'Generating tracking uploads...')
    tracking_summary = {'tesco': 0, 'bnq': 0, 'skipped_dup': 0,
                        'skipped_unknown': 0, 'no_tracking': 0,
                        'tesco_file': None, 'bnq_file': None,
                        'unknown_ids': []}
    tracking_files_info = []

    # Collect tracking data from all included entries (labels that went into the PDF)
    all_tracking = []
    for ent in included_entries:
        oid = ent.get('order_id')
        tn = ent.get('tracking_number')
        if not oid or not tn:
            tracking_summary['no_tracking'] += 1
            continue
        channel = classify_order_id(oid)
        carrier = resolve_carrier(tn)
        all_tracking.append({
            'order_id': oid,
            'tracking_number': tn,
            'channel': channel,
            'carrier': carrier,
        })

    # De-duplicate against tracking history
    if all_tracking:
        existing_oids = get_already_uploaded_tracking([t['order_id'] for t in all_tracking])
        new_tracking = []
        for t in all_tracking:
            if t['order_id'] in existing_oids:
                tracking_summary['skipped_dup'] += 1
            elif t['channel'] not in ('tesco', 'bnq'):
                tracking_summary['skipped_unknown'] += 1
                if len(tracking_summary['unknown_ids']) < 5:
                    tracking_summary['unknown_ids'].append(t['order_id'])
            else:
                new_tracking.append(t)

        tesco_orders = [t for t in new_tracking if t['channel'] == 'tesco']
        bnq_orders = [t for t in new_tracking if t['channel'] == 'bnq']

        if tesco_orders:
            result = generate_tesco_tracking_xlsx(tesco_orders, job_id)
            if result:
                tracking_summary['tesco'] = len(tesco_orders)
                tracking_summary['tesco_file'] = result[0]
                tracking_files_info.append({
                    'channel': 'tesco', 'filename': result[0],
                    'count': len(tesco_orders)
                })

        if bnq_orders:
            result = generate_bnq_tracking_xlsx(bnq_orders, job_id)
            if result:
                tracking_summary['bnq'] = len(bnq_orders)
                tracking_summary['bnq_file'] = result[0]
                tracking_files_info.append({
                    'channel': 'bnq', 'filename': result[0],
                    'count': len(bnq_orders)
                })

        # Persist all new tracking records
        records_to_save = [{'order_id': t['order_id'], 'channel': t['channel'],
                            'tracking_number': t['tracking_number'],
                            'carrier': t['carrier']['name']}
                           for t in new_tracking]
        save_tracking_uploads(records_to_save, job_id)

    with jobs_lock:
        jobs[job_id]['status'] = 'done'
        jobs[job_id]['progress'] = 100
        msg = str(ok_count) + '/' + str(total_labels) + ' Evri Direct labels processed'
        if curtain_count:
            msg += ' — 🪟 ' + str(curtain_count) + ' curtain label' + ('s' if curtain_count != 1 else '') + ' separated'
        if warn_count:
            msg += ' — ⚠ ' + str(warn_count) + ' had no SKU'
        if out_of_area_count:
            msg += ' — 🚫 ' + str(out_of_area_count) + ' out of area'
        if check_pc_count:
            msg += ' — ⚠ ' + str(check_pc_count) + ' need postcode check'
        # Tracking summary
        t_parts = []
        if tracking_summary['tesco']:
            t_parts.append(str(tracking_summary['tesco']) + ' Tesco')
        if tracking_summary['bnq']:
            t_parts.append(str(tracking_summary['bnq']) + ' B&Q')
        if t_parts:
            msg += ' — 📦 Tracking: ' + ', '.join(t_parts)
        if tracking_summary['skipped_dup']:
            msg += ' (' + str(tracking_summary['skipped_dup']) + ' already uploaded)'
        jobs[job_id]['message'] = msg
        jobs[job_id]['result_path'] = out_path
        jobs[job_id]['results'] = results
        jobs[job_id]['batch_id'] = run_label
        jobs[job_id]['download_name'] = download_name
        jobs[job_id]['pick_list'] = pick_list
        jobs[job_id]['tracking_summary'] = tracking_summary
        jobs[job_id]['tracking_files'] = tracking_files_info
        if curtains_job_id:
            jobs[job_id]['curtains_job_id'] = curtains_job_id
            jobs[job_id]['curtain_count'] = curtain_count


# ── ROUTES ────────────────────────────────────────────────────────────────────

@app.route('/')
def index():
    return render_template('index.html')

def run_with_dedup(target, job_id, pdf_files, tmpdir, repeat_note):
    """Run a processor on ALL uploaded files — duplicates are never skipped, so
    a re-upload (retry after an error, or a reprint) always produces its labels.
    Totals don't inflate because save_pick_list_entries replaces this upload's
    previous pick-list rows via the batch fingerprint. Any 'same file again'
    note is prepended to the finished message."""
    try:
        target(job_id, pdf_files, tmpdir)
    finally:
        if repeat_note:
            with jobs_lock:
                job = jobs.get(job_id)
                if job is not None:
                    job['message'] = repeat_note + ' — ' + job.get('message', '')
        batch_fingerprints.pop(job_id, None)
        job_force_owner.pop(job_id, None)


@app.route('/upload', methods=['POST'])
def upload():
    cleanup_old_label_files()
    cleanup_old_pick_list_entries()
    cleanup_old_processed_files()
    job_id = str(uuid.uuid4())[:8]
    tmpdir = tempfile.mkdtemp()
    pdf_files = []

    mode = request.form.get('mode', 'amazon')

    # Usman's own login: force everything he uploads to his account, and limit
    # him to the two tabs he's allowed (Amazon + Easy Ship).
    is_usman = bool(session.get('usman_logged_in'))
    if is_usman and mode not in ('amazon', 'easyship'):
        mode = 'amazon'
    # Faraz's "Upload as Usman" button: count this whole upload as his, same as
    # his login (works on any tab, incl. for SKUs not yet on his list).
    as_usman = request.form.get('as_usman') in ('1', 'true', 'on', 'yes')
    force_usman = is_usman or as_usman

    uploaded = request.files.getlist('files') or request.files.getlist('file')
    if not uploaded:
        return jsonify({'error': 'No file uploaded'}), 400
    for f in uploaded:
        if f.filename.endswith('.zip'):
            zip_path = os.path.join(tmpdir, 'upload.zip')
            f.save(zip_path)
            with zipfile.ZipFile(zip_path) as z:
                for name in z.namelist():
                    if name.lower().endswith('.pdf') and not name.startswith('__'):
                        z.extract(name, tmpdir)
                        pdf_files.append(os.path.join(tmpdir, name))
        elif f.filename.endswith('.pdf'):
            pdf_path = os.path.join(tmpdir, f.filename)
            f.save(pdf_path)
            pdf_files.append(pdf_path)
    if not pdf_files:
        return jsonify({'error': 'No PDF files found in upload'}), 400

    # Tab key matches the one used for label_files / pick_list_entries.
    tab = {'thirdparty': 'thirdparty', 'easyship': 'easyship',
           'evri_direct': 'evri_direct'}.get(mode, 'amazon')

    # Fingerprint the whole upload. Re-uploading the same file(s) is NOT blocked
    # — labels are always produced — but its pick-list contribution replaces the
    # previous one (handled in save_pick_list_entries) so totals don't inflate.
    batch_fp = compute_batch_fingerprint(pdf_files)
    batch_fingerprints[job_id] = batch_fp
    if force_usman:
        job_force_owner[job_id] = OWNER_USMAN
    repeat_note = None
    if batch_fingerprint_seen(batch_fp, tab):
        repeat_note = '♻ Same file run before — totals updated in place, not added'

    with jobs_lock:
        jobs[job_id] = {
            'status': 'processing', 'progress': 0,
            'message': 'Starting — ' + str(len(pdf_files)) + ' PDF(s) found...',
            'result_path': None, 'results': [], 'batch_id': '', 'download_name': 'merged_labels.pdf'
        }

    if mode == 'thirdparty':
        target = process_thirdparty
    elif mode == 'easyship':
        target = process_easyship
    elif mode == 'evri_direct':
        target = process_evri_direct
    else:
        target = run_job
    t = threading.Thread(target=run_with_dedup,
                         args=(target, job_id, pdf_files, tmpdir, repeat_note))
    t.daemon = True
    t.start()
    return jsonify({'job_id': job_id, 'total': len(pdf_files)})

@app.route('/status/<job_id>')
def status(job_id):
    with jobs_lock:
        job = jobs.get(job_id)
    if not job:
        return jsonify({'error': 'Job not found'}), 404
    return jsonify(job)

@app.route('/download/<job_id>')
def download(job_id):
    # Served from the DB, not the (ephemeral) filesystem or the in-memory
    # jobs dict, so downloads keep working for the full retention window even across app
    # restarts/redeploys — see label_files / cleanup_old_label_files().
    try:
        conn = get_db()
        cur = conn.cursor()
        cur.execute('SELECT filename, file_data FROM label_files WHERE job_id = %s', (job_id,))
        row = cur.fetchone()
        cur.close()
        conn.close()
    except Exception as e:
        return jsonify({'error': str(e)}), 500
    if not row:
        return jsonify({'error': 'Not ready, or this file has expired (labels are kept for %d days — check the Label Archive)' % LABEL_RETENTION_DAYS}), 404
    filename, file_data = row
    return send_file(io.BytesIO(bytes(file_data)), as_attachment=True,
                     download_name=filename, mimetype='application/pdf')

@app.route('/download-tracking/<job_id>/<channel>')
def download_tracking(job_id, channel):
    """Serve a generated tracking upload file (Tesco xlsx or B&Q csv) from the DB."""
    if channel not in ('tesco', 'bnq'):
        return jsonify({'error': 'Invalid channel'}), 400
    try:
        conn = get_db()
        cur = conn.cursor()
        cur.execute('SELECT filename, file_data FROM tracking_files WHERE job_id = %s AND channel = %s',
                    (job_id, channel))
        row = cur.fetchone()
        cur.close()
        conn.close()
    except Exception as e:
        return jsonify({'error': str(e)}), 500
    if not row:
        return jsonify({'error': 'Tracking file not found'}), 404
    filename, file_data = row
    if filename.endswith('.xlsx'):
        mime = 'application/vnd.openxmlformats-officedocument.spreadsheetml.sheet'
    else:
        mime = 'text/csv'
    return send_file(io.BytesIO(bytes(file_data)), as_attachment=True,
                     download_name=filename, mimetype=mime)


def _usman_range(from_d, to_d):
    """Parse ?from / ?to (YYYY-MM-DD) into [start, end) in Europe/London.
    Default (neither given) = last 30 days ending today. `to` is inclusive."""
    tz = ZoneInfo('Europe/London')
    now = datetime.now(tz)
    def parse(d):
        try:
            return datetime.strptime(d, '%Y-%m-%d').replace(tzinfo=tz)
        except Exception:
            return None
    start = parse(from_d)
    end = parse(to_d)
    if end:
        end = end + timedelta(days=1)   # make `to` inclusive
    if not start and not end:
        end = now.replace(hour=0, minute=0, second=0, microsecond=0) + timedelta(days=1)
        start = end - timedelta(days=30)
    elif start and not end:
        end = now.replace(hour=0, minute=0, second=0, microsecond=0) + timedelta(days=1)
    elif end and not start:
        start = end - timedelta(days=3650)
    return start, end


def _usman_fetch(start, end):
    """Return (sku_rows, label_rows) for USMAN within [start, end)."""
    conn = get_db()
    cur = conn.cursor(cursor_factory=RealDictCursor)
    cur.execute('''
        SELECT sku, SUM(qty) AS total_qty, COUNT(DISTINCT job_id) AS batches
        FROM pick_list_entries
        WHERE owner = 'USMAN' AND created_at >= %s AND created_at < %s
        GROUP BY sku ORDER BY total_qty DESC, sku
    ''', [start, end])
    sku_rows = cur.fetchall()
    cur.execute('''
        SELECT order_id, tracking_number, service, our_codes, qty, mixed, batch_id, created_at
        FROM usman_evri_labels
        WHERE created_at >= %s AND created_at < %s
        ORDER BY created_at DESC
    ''', [start, end])
    label_rows = cur.fetchall()
    cur.close()
    conn.close()
    return sku_rows, label_rows


@app.route('/usman-records/export')
def usman_records_export():
    """CSV export for billing. ?type=labels (Evri Direct label log) or
    ?type=skus (SKU totals), with ?from / ?to date range."""
    typ = request.args.get('type', 'labels')
    from_d = request.args.get('from', '')
    to_d = request.args.get('to', '')
    start, end = _usman_range(from_d, to_d)
    try:
        sku_rows, label_rows = _usman_fetch(start, end)
    except Exception as e:
        return jsonify({'error': str(e)}), 500
    tz = ZoneInfo('Europe/London')
    buf = io.StringIO()
    w = csv.writer(buf)
    tag = (from_d or start.strftime('%Y-%m-%d')) + '_to_' + (to_d or (end - timedelta(days=1)).strftime('%Y-%m-%d'))
    if typ == 'skus':
        w.writerow(['SKU', 'Total qty', 'Batches'])
        for r in sku_rows:
            w.writerow([r['sku'], r['total_qty'], r['batches']])
        fname = 'usman_sku_totals_' + tag + '.csv'
    else:
        w.writerow(['Date', 'Order number', 'Tracking number', 'Service', 'Our codes', 'Qty', 'Mixed', 'Batch'])
        for r in label_rows:
            dt = r['created_at']
            if dt is not None:
                dt = dt.astimezone(tz) if dt.tzinfo else dt.replace(tzinfo=ZoneInfo('UTC')).astimezone(tz)
            w.writerow([dt.strftime('%Y-%m-%d %H:%M') if dt else '',
                        r['order_id'] or '', r['tracking_number'] or '', r['service'] or '',
                        r['our_codes'] or '', r['qty'], 'YES' if r['mixed'] else '',
                        r['batch_id'] or ''])
        fname = 'usman_evri_labels_' + tag + '.csv'
    data = buf.getvalue().encode('utf-8-sig')
    return send_file(io.BytesIO(data), as_attachment=True,
                     download_name=fname, mimetype='text/csv')


@app.route('/usman-records')
def usman_records():
    """Usman's separate record for billing: his SKU totals and his Evri Direct
    label log (order #, tracking #, service), filterable by date range, with CSV
    export. Kept apart from Faraz's own pick-list totals; never auto-deleted."""
    from_d = request.args.get('from', '')
    to_d = request.args.get('to', '')
    start, end = _usman_range(from_d, to_d)
    try:
        sku_rows, label_rows = _usman_fetch(start, end)
    except Exception as e:
        return jsonify({'error': str(e)}), 500

    def esc(s):
        return html_module.escape(str(s if s is not None else ''))
    tz = ZoneInfo('Europe/London')

    total_labels = len(label_rows)
    nextday = sum(1 for r in label_rows if (r['service'] or '') == 'Next Day')
    standard = total_labels - nextday
    mixed_ct = sum(1 for r in label_rows if r['mixed'])
    total_items = sum(int(r['qty'] or 0) for r in label_rows)
    sku_units = sum(int(r['total_qty'] or 0) for r in sku_rows)

    rng_start = from_d or start.strftime('%Y-%m-%d')
    rng_end = to_d or (end - timedelta(days=1)).strftime('%Y-%m-%d')
    qs = f'from={esc(rng_start)}&to={esc(rng_end)}'

    label_html = []
    for r in label_rows:
        dt = r['created_at']
        if dt is not None:
            dt = dt.astimezone(tz) if dt.tzinfo else dt.replace(tzinfo=ZoneInfo('UTC')).astimezone(tz)
        badge = ('<span class="nd">Next Day</span>' if (r['service'] or '') == 'Next Day'
                 else '<span class="std">Standard</span>')
        mix = ' <span class="mix">MIXED — check</span>' if r['mixed'] else ''
        label_html.append(
            '<tr>'
            f'<td>{esc(dt.strftime("%d %b %Y %H:%M")) if dt else ""}</td>'
            f'<td class="mono">{esc(r["order_id"])}</td>'
            f'<td class="mono">{esc(r["tracking_number"])}</td>'
            f'<td>{badge}{mix}</td>'
            f'<td class="mono">{esc(r["our_codes"])}</td>'
            f'<td>{esc(r["qty"])}</td>'
            '</tr>')
    if not label_rows:
        label_html.append('<tr><td colspan="6" class="empty">No Evri Direct labels for Usman in this range.</td></tr>')

    sku_html = []
    for r in sku_rows:
        sku_html.append(f'<tr><td class="mono">{esc(r["sku"])}</td><td>{r["total_qty"]}</td><td>{r["batches"]}</td></tr>')
    if not sku_rows:
        sku_html.append('<tr><td colspan="3" class="empty">No items recorded for Usman in this range.</td></tr>')

    return f'''<!DOCTYPE html>
<html><head><title>Usman — Records</title>
<meta name="viewport" content="width=device-width, initial-scale=1">
<style>
  body {{ font-family: sans-serif; background: #f5f4f0; margin: 0; padding: 1.5rem; }}
  h1 {{ font-size: 1.4rem; margin: 0 0 0.25rem; }}
  h2 {{ font-size: 1.05rem; margin: 1.6rem 0 0.4rem; border-bottom: 2px solid #333; padding-bottom: 2px; }}
  .sub {{ color: #666; font-size: 13px; margin-bottom: 1rem; }}
  form.range {{ margin: 0 0 1rem; font-size: 13px; }}
  form.range input[type=date] {{ padding: 4px 6px; }}
  form.range button {{ padding: 5px 12px; background:#1a7f37; color:#fff; border:none; border-radius:5px; cursor:pointer; }}
  .cards {{ display:flex; flex-wrap:wrap; gap:10px; margin-bottom:0.5rem; }}
  .card {{ background:#fff; border:1px solid #e5e3de; border-radius:7px; padding:10px 14px; min-width:110px; }}
  .card .n {{ font-size:1.5rem; font-weight:700; }}
  .card .l {{ font-size:12px; color:#666; }}
  table {{ border-collapse: collapse; width: 100%; max-width: 900px; background: #fff; margin-bottom: 0.5rem; }}
  th, td {{ text-align: left; padding: 7px 10px; border-bottom: 1px solid #e5e3de; font-size: 13px; }}
  th {{ background: #efece5; }}
  td.mono {{ font-family: monospace; font-size: 12px; }}
  .nd {{ background:#1d4ed8; color:#fff; padding:2px 7px; border-radius:4px; font-size:11px; }}
  .std {{ background:#e5e7eb; color:#333; padding:2px 7px; border-radius:4px; font-size:11px; }}
  .mix {{ background:#b91c1c; color:#fff; padding:2px 7px; border-radius:4px; font-size:11px; }}
  a.dl {{ background:#1a7f37; color:#fff; padding:5px 12px; border-radius:5px; text-decoration:none; font-size:12px; }}
  a.dl:hover {{ background:#15682d; }}
  .empty {{ color:#777; text-align:center; }}
  a.home {{ color:#2563eb; text-decoration:none; font-size:13px; }}
</style></head>
<body>
  <a class="home" href="/">&larr; Back</a>
  <h1>Usman — Records</h1>
  <div class="sub">For billing. Range: {esc(rng_start)} to {esc(rng_end)} · kept permanently</div>
  <form class="range" method="get" action="/usman-records">
    From <input type="date" name="from" value="{esc(rng_start)}">
    To <input type="date" name="to" value="{esc(rng_end)}">
    <button type="submit">Apply</button>
  </form>
  <div class="cards">
    <div class="card"><div class="n">{total_labels}</div><div class="l">Evri Direct labels</div></div>
    <div class="card"><div class="n">{nextday}</div><div class="l">Next Day</div></div>
    <div class="card"><div class="n">{standard}</div><div class="l">Standard</div></div>
    <div class="card"><div class="n">{total_items}</div><div class="l">Items (labels)</div></div>
    <div class="card"><div class="n">{sku_units}</div><div class="l">Units (all tabs)</div></div>
    {('<div class="card"><div class="n" style="color:#b91c1c">' + str(mixed_ct) + '</div><div class="l">Mixed — check</div></div>') if mixed_ct else ''}
  </div>
  <h2>Evri Direct labels (postage billing)
    &nbsp;<a class="dl" href="/usman-records/export?type=labels&amp;{qs}">Export CSV</a></h2>
  <table>
    <tr><th>Date</th><th>Order number</th><th>Tracking number</th><th>Service</th><th>Our codes</th><th>Qty</th></tr>
    {''.join(label_html)}
  </table>
  <h2>SKU totals (all tabs)
    &nbsp;<a class="dl" href="/usman-records/export?type=skus&amp;{qs}">Export CSV</a></h2>
  <table>
    <tr><th>SKU</th><th>Total qty</th><th>Batches</th></tr>
    {''.join(sku_html)}
  </table>
</body></html>'''


@app.route('/admin/owner-skus')
@admin_required
def admin_owner_skus():
    """View Usman's Amazon-SKU → our-code map, and any collisions (an Amazon SKU
    that is also one of Faraz's confirmed aliases — should be none)."""
    try:
        conn = get_db()
        cur = conn.cursor(cursor_factory=RealDictCursor)
        cur.execute("SELECT amazon_sku, our_code, owner, note, collides FROM owner_skus ORDER BY our_code, amazon_sku")
        rows = cur.fetchall()
        cur.close()
        conn.close()
    except Exception as e:
        return jsonify({'error': str(e)}), 500

    def esc(s):
        return html_module.escape(str(s if s is not None else ''))
    collisions = [r for r in rows if r['collides']]
    notes = [r for r in rows if r['note']]
    body = []
    if collisions:
        body.append('<div class="warn"><b>⚠ ' + str(len(collisions)) +
                    ' collision(s):</b> these Amazon SKUs are also confirmed as your own. '
                    'Owner routing uses the Amazon SKU, so review these before relying on them.</div>')
    rows_html = ''.join(
        '<tr' + (' class="col"' if r['collides'] else '') + '>'
        f'<td class="mono">{esc(r["amazon_sku"])}</td>'
        f'<td class="mono">{esc(r["our_code"])}</td>'
        f'<td>{esc(r["owner"])}</td>'
        f'<td>{("⚠ " + esc(r["note"])) if r["note"] else ""}</td>'
        '</tr>' for r in rows)
    return f'''<!DOCTYPE html>
<html><head><title>Owner SKUs</title>
<meta name="viewport" content="width=device-width, initial-scale=1">
<style>
  body {{ font-family: sans-serif; background:#f5f4f0; margin:0; padding:1.5rem; }}
  h1 {{ font-size:1.4rem; margin:0 0 0.25rem; }}
  .sub {{ color:#666; font-size:13px; margin-bottom:1rem; }}
  .warn {{ background:#fef3c7; border:1px solid #f59e0b; padding:8px 12px; border-radius:5px; margin-bottom:1rem; font-size:13px; }}
  table {{ border-collapse:collapse; width:100%; max-width:760px; background:#fff; }}
  th, td {{ text-align:left; padding:7px 10px; border-bottom:1px solid #e5e3de; font-size:13px; }}
  th {{ background:#efece5; }}
  td.mono {{ font-family:monospace; font-size:12px; }}
  tr.col {{ background:#fff1f1; }}
  a.home {{ color:#2563eb; text-decoration:none; font-size:13px; }}
</style></head>
<body>
  <a class="home" href="/">&larr; Back</a>
  <h1>Owner SKUs (Usman)</h1>
  <div class="sub">{len(rows)} mapping(s) · {len(collisions)} collision(s) · {len(notes)} with a note</div>
  {''.join(body)}
  <table>
    <tr><th>Amazon SKU</th><th>Our code</th><th>Owner</th><th>Note</th></tr>
    {rows_html}
  </table>
</body></html>'''


def _add_owner_sku(amazon_sku, our_code, note=''):
    """Upsert one Usman SKU mapping. Returns (ok, message)."""
    amazon_sku = (amazon_sku or '').strip()
    our_code = (our_code or '').strip()
    if not amazon_sku or not our_code:
        return False, 'Both Amazon SKU and our code are required'
    nk = normalize_sku_key(amazon_sku)
    if not nk:
        return False, 'Amazon SKU is not valid'
    try:
        conn = get_db()
        cur = conn.cursor()
        cur.execute('SELECT 1 FROM sku_aliases WHERE normalized_key = %s LIMIT 1', (nk,))
        collides = cur.fetchone() is not None
        cur.execute('''
            INSERT INTO owner_skus (normalized_key, amazon_sku, our_code, owner, note, collides)
            VALUES (%s, %s, %s, 'USMAN', %s, %s)
            ON CONFLICT (normalized_key) DO UPDATE SET
                amazon_sku = EXCLUDED.amazon_sku, our_code = EXCLUDED.our_code,
                owner = 'USMAN', note = EXCLUDED.note, collides = EXCLUDED.collides
        ''', (nk, amazon_sku, our_code, note, collides))
        # clear it from the review queue if it was waiting
        cur.execute('UPDATE usman_sku_review SET resolved = TRUE WHERE normalized_key = %s', (nk,))
        conn.commit()
        cur.close()
        conn.close()
        return True, f'Saved {amazon_sku} → {our_code}' + (' (⚠ also one of your SKUs — check)' if collides else '')
    except Exception as e:
        return False, f'Error: {e}'


@app.route('/admin/add-owner-sku', methods=['POST'])
@admin_required
def admin_add_owner_sku():
    """Manually add/update one of Usman's SKUs (Amazon SKU → our code). Used by
    the review page and the add box on the owner-SKUs page."""
    ok, msg = _add_owner_sku(request.form.get('amazon_sku'),
                             request.form.get('our_code'),
                             request.form.get('note', ''))
    back = request.form.get('back', '/usman-sku-review')
    sep = '&' if '?' in back else '?'
    return redirect(f"{back}{sep}msg={quote(msg)}")


@app.route('/usman-sku-review')
@admin_required
def usman_sku_review():
    """SKUs detected as Usman's (by brand or an 'as Usman' upload) that aren't on
    his list yet — add a code here in two clicks instead of resending the sheet."""
    try:
        conn = get_db()
        cur = conn.cursor(cursor_factory=RealDictCursor)
        cur.execute('''
            SELECT normalized_key, raw_sku, sample_title, times_seen, last_seen
            FROM usman_sku_review WHERE resolved = FALSE
            ORDER BY last_seen DESC
        ''')
        rows = cur.fetchall()
        cur.close()
        conn.close()
    except Exception as e:
        return jsonify({'error': str(e)}), 500

    def esc(s):
        return html_module.escape(str(s if s is not None else ''))
    msg = request.args.get('msg', '')
    tz = ZoneInfo('Europe/London')
    rows_html = []
    for r in rows:
        dt = r['last_seen']
        if dt is not None:
            dt = dt.astimezone(tz) if dt.tzinfo else dt.replace(tzinfo=ZoneInfo('UTC')).astimezone(tz)
        rows_html.append(
            '<tr>'
            f'<td class="mono">{esc(r["raw_sku"])}</td>'
            f'<td class="title">{esc(r["sample_title"])}</td>'
            f'<td>{esc(r["times_seen"])}</td>'
            f'<td>{esc(dt.strftime("%d %b %H:%M")) if dt else ""}</td>'
            '<td><form method="post" action="/admin/add-owner-sku" style="display:flex;gap:6px;">'
            f'<input type="hidden" name="amazon_sku" value="{esc(r["raw_sku"])}">'
            '<input type="hidden" name="back" value="/usman-sku-review">'
            '<input name="our_code" placeholder="our code" required '
            'style="padding:4px 6px;font-family:monospace;width:140px;">'
            '<button type="submit" style="padding:4px 12px;background:#1a7f37;color:#fff;border:none;border-radius:5px;cursor:pointer;">Save</button>'
            '</form></td>'
            '</tr>')
    if not rows:
        rows_html.append('<tr><td colspan="5" class="empty">Nothing waiting — all detected SKUs are on the list.</td></tr>')

    msg_html = f'<div class="msg">{esc(msg)}</div>' if msg else ''
    return f'''<!DOCTYPE html>
<html><head><title>Usman — SKUs to add</title>
<meta name="viewport" content="width=device-width, initial-scale=1">
<style>
  body {{ font-family: sans-serif; background:#f5f4f0; margin:0; padding:1.5rem; }}
  h1 {{ font-size:1.4rem; margin:0 0 0.25rem; }}
  .sub {{ color:#666; font-size:13px; margin-bottom:1rem; }}
  .msg {{ background:#dcfce7; border:1px solid #16a34a; padding:8px 12px; border-radius:5px; margin-bottom:1rem; font-size:13px; }}
  table {{ border-collapse:collapse; width:100%; max-width:900px; background:#fff; }}
  th, td {{ text-align:left; padding:7px 10px; border-bottom:1px solid #e5e3de; font-size:13px; vertical-align:middle; }}
  th {{ background:#efece5; }}
  td.mono {{ font-family:monospace; font-size:12px; }}
  td.title {{ color:#555; font-size:12px; max-width:360px; }}
  .empty {{ color:#777; text-align:center; }}
  a.home {{ color:#2563eb; text-decoration:none; font-size:13px; }}
  .addbox {{ background:#fff; border:1px solid #e5e3de; border-radius:8px; padding:12px; margin:1rem 0; max-width:900px; }}
  .addbox input {{ padding:5px 7px; margin-right:6px; }}
  .addbox button {{ padding:5px 14px; background:#1a1916; color:#fff; border:none; border-radius:5px; cursor:pointer; }}
</style></head>
<body>
  <a class="home" href="/">&larr; Back</a>
  <h1>Usman — SKUs to add</h1>
  <div class="sub">Detected as Usman's but not on his list yet. Type the code and Save — it's added to his list straight away.</div>
  {msg_html}
  <div class="addbox">
    <form method="post" action="/admin/add-owner-sku">
      <input type="hidden" name="back" value="/usman-sku-review">
      <input name="amazon_sku" placeholder="Amazon SKU" required style="font-family:monospace;width:180px;">
      <input name="our_code" placeholder="Our code" required style="font-family:monospace;width:160px;">
      <button type="submit">Add SKU</button>
    </form>
    <div style="font-size:12px;color:#777;margin-top:6px;">Add any SKU manually here, whether or not it's in the list below.</div>
  </div>
  <table>
    <tr><th>Amazon SKU</th><th>Seen on</th><th>Times</th><th>Last seen</th><th>Add code</th></tr>
    {''.join(rows_html)}
  </table>
</body></html>'''


@app.route('/tracking-archive')
def tracking_archive():
    """Every tracking-upload file (Tesco xlsx / B&Q csv) ever generated, newest
    first, grouped by day, each with a download link. Tracking files are kept
    permanently (never swept), so this recovers a CSV whose results page was
    lost — e.g. if the page refreshed before it was downloaded. Server-rendered,
    so it needs no front-end change."""
    tz = ZoneInfo('Europe/London')
    try:
        conn = get_db()
        cur = conn.cursor(cursor_factory=RealDictCursor)
        # Join to label_files for the batch id when it's still in the 31-day
        # window; older runs just show no batch id.
        cur.execute('''
            SELECT tf.job_id, tf.channel, tf.filename, tf.order_count, tf.created_at,
                   lf.batch_id
            FROM tracking_files tf
            LEFT JOIN label_files lf ON lf.job_id = tf.job_id
            ORDER BY tf.created_at DESC
            LIMIT 2000
        ''')
        rows = cur.fetchall()
        cur.close()
        conn.close()
    except Exception as e:
        return jsonify({'error': str(e)}), 500

    def esc(s):
        return html_module.escape(str(s if s is not None else ''))

    chan_label = {'tesco': 'Tesco', 'bnq': 'B&Q'}
    groups, order = {}, []
    for r in rows:
        dt = r['created_at']
        if dt is not None:
            dt = dt.astimezone(tz) if dt.tzinfo else dt.replace(tzinfo=ZoneInfo('UTC')).astimezone(tz)
        day = dt.strftime('%A %d %b %Y') if dt else 'Unknown date'
        if day not in groups:
            groups[day] = []; order.append(day)
        groups[day].append((r, dt))

    body = []
    for day in order:
        body.append('<h2 class="day">' + esc(day) + '</h2>')
        body.append('<table><tr><th>Time</th><th>Channel</th><th>Batch</th>'
                    '<th>Orders</th><th>File</th><th></th></tr>')
        for r, dt in groups[day]:
            tm = dt.strftime('%H:%M') if dt else ''
            body.append(
                '<tr>'
                f'<td>{esc(tm)}</td>'
                f'<td>{esc(chan_label.get(r["channel"], r["channel"]))}</td>'
                f'<td>{esc(r["batch_id"]) if r["batch_id"] else "—"}</td>'
                f'<td>{esc(r["order_count"])}</td>'
                f'<td class="fn">{esc(r["filename"])}</td>'
                f'<td><a class="dl" href="/download-tracking/{esc(r["job_id"])}/{esc(r["channel"])}">Download</a></td>'
                '</tr>')
        body.append('</table>')
    if not rows:
        body.append('<p class="empty">No tracking files yet.</p>')

    return f'''<!DOCTYPE html>
<html><head><title>Tracking Archive</title>
<meta name="viewport" content="width=device-width, initial-scale=1">
<style>
  body {{ font-family: sans-serif; background: #f5f4f0; margin: 0; padding: 1.5rem; }}
  h1 {{ font-size: 1.4rem; margin: 0 0 0.25rem; }}
  .sub {{ color: #666; font-size: 13px; margin-bottom: 1rem; }}
  h2.day {{ font-size: 1.05rem; margin: 1.4rem 0 0.4rem; border-bottom: 2px solid #333; padding-bottom: 2px; }}
  table {{ border-collapse: collapse; width: 100%; max-width: 760px; background: #fff; margin-bottom: 0.5rem; }}
  th, td {{ text-align: left; padding: 7px 10px; border-bottom: 1px solid #e5e3de; font-size: 13px; }}
  th {{ background: #efece5; }}
  td.fn {{ font-family: monospace; font-size: 12px; color: #444; }}
  a.dl {{ background: #1a7f37; color: #fff; padding: 4px 12px; border-radius: 5px; text-decoration: none; font-size: 12px; white-space: nowrap; }}
  a.dl:hover {{ background: #15682d; }}
  .empty {{ color: #777; }}
  a.home {{ color:#2563eb; text-decoration:none; font-size:13px; }}
</style></head>
<body>
  <a class="home" href="/">&larr; Back</a>
  <h1>Tracking Archive</h1>
  <div class="sub">{len(rows)} tracking file(s) · kept permanently · Tesco &amp; B&amp;Q</div>
  {''.join(body)}
</body></html>'''


# ── SKU DIMENSIONS LOOKUP ────────────────────────────────────────────────────

def get_sku_dimensions_map():
    """Load all SKU → dimensions from the DB into a dict."""
    try:
        conn = get_db()
        cur = conn.cursor(cursor_factory=RealDictCursor)
        cur.execute('SELECT sku, weight_kg, length_cm, width_cm, height_cm, item_name FROM sku_dimensions ORDER BY sku')
        rows = cur.fetchall()
        cur.close()
        conn.close()
        return {r['sku']: r for r in rows}
    except Exception:
        return {}


@app.route('/sku-dimensions', methods=['GET'])
def list_sku_dimensions():
    """Return all SKU dimension entries."""
    dims = get_sku_dimensions_map()
    return jsonify(list(dims.values()))


@app.route('/sku-dimensions', methods=['POST'])
def save_sku_dimension():
    """Create or update a single SKU dimension entry."""
    data = request.get_json()
    if not data or not data.get('sku'):
        return jsonify({'error': 'SKU is required'}), 400
    sku = data['sku'].strip()
    weight = float(data.get('weight_kg', 0) or 0)
    length = float(data.get('length_cm', 0) or 0)
    width = float(data.get('width_cm', 0) or 0)
    height = float(data.get('height_cm', 0) or 0)
    item_name = data.get('item_name', '').strip()
    try:
        conn = get_db()
        cur = conn.cursor()
        cur.execute('''
            INSERT INTO sku_dimensions (sku, weight_kg, length_cm, width_cm, height_cm, item_name, updated_at)
            VALUES (%s, %s, %s, %s, %s, %s, NOW())
            ON CONFLICT (sku) DO UPDATE SET
                weight_kg = EXCLUDED.weight_kg,
                length_cm = EXCLUDED.length_cm,
                width_cm = EXCLUDED.width_cm,
                height_cm = EXCLUDED.height_cm,
                item_name = EXCLUDED.item_name,
                updated_at = NOW()
        ''', (sku, weight, length, width, height, item_name))
        conn.commit()
        cur.close()
        conn.close()
        return jsonify({'ok': True, 'sku': sku})
    except Exception as e:
        return jsonify({'error': str(e)}), 500


@app.route('/sku-dimensions/<sku>', methods=['DELETE'])
def delete_sku_dimension(sku):
    """Delete a SKU dimension entry."""
    try:
        conn = get_db()
        cur = conn.cursor()
        cur.execute('DELETE FROM sku_dimensions WHERE sku = %s', (sku,))
        conn.commit()
        cur.close()
        conn.close()
        return jsonify({'ok': True})
    except Exception as e:
        return jsonify({'error': str(e)}), 500


@app.route('/tracking-template', methods=['POST'])
def upload_tracking_template():
    """Upload a Mirakl tracking XLSX template for Tesco or B&Q.
    The template is stored in the DB and used when generating tracking files.
    """
    marketplace = request.form.get('marketplace', '').strip().lower()
    if marketplace not in ('tesco', 'bnq'):
        return jsonify({'error': 'marketplace must be tesco or bnq'}), 400
    f = request.files.get('file')
    if not f:
        return jsonify({'error': 'No file uploaded'}), 400
    file_data = f.read()
    if not file_data:
        return jsonify({'error': 'Empty file'}), 400
    try:
        conn = get_db()
        cur = conn.cursor()
        cur.execute('''
            INSERT INTO tracking_templates (marketplace, template_data, uploaded_at)
            VALUES (%s, %s, NOW())
            ON CONFLICT (marketplace) DO UPDATE SET
                template_data = EXCLUDED.template_data,
                uploaded_at = NOW()
        ''', (marketplace, file_data))
        conn.commit()
        cur.close()
        conn.close()
        return jsonify({'ok': True, 'marketplace': marketplace, 'size': len(file_data)})
    except Exception as e:
        return jsonify({'error': str(e)}), 500


@app.route('/tracking-templates', methods=['GET'])
def list_tracking_templates():
    """List which tracking templates have been uploaded."""
    try:
        conn = get_db()
        cur = conn.cursor()
        cur.execute("SELECT marketplace, uploaded_at, length(template_data) as size FROM tracking_templates ORDER BY marketplace")
        rows = cur.fetchall()
        cur.close()
        conn.close()
        return jsonify([dict(r) for r in rows])
    except Exception:
        return jsonify([])


# ── MIRAKL → EVRI CONVERTER ─────────────────────────────────────────────────

def parse_mirakl_csv(file_data):
    """Parse a Mirakl order export CSV (Tesco or B&Q).
    Auto-detects delimiter and marketplace.
    Returns (marketplace, list_of_order_dicts).
    """
    text = file_data.decode('utf-8-sig')
    # Detect delimiter: B&Q uses semicolons, Tesco uses commas
    first_line = text.split('\n')[0]
    if first_line.count(';') > first_line.count(','):
        delimiter = ';'
        marketplace = 'bnq'
    else:
        delimiter = ','
        marketplace = 'tesco'

    reader = csv.DictReader(io.StringIO(text), delimiter=delimiter)
    orders = []
    for row in reader:
        # Skip empty rows
        if not row.get('Order number', '').strip():
            continue
        orders.append(row)
    return marketplace, orders


def extract_item_name(details_str):
    """Extract a clean product name from the Mirakl 'Details' field.
    E.g. 'Bamboo Memory Foam... (Product SKU : ... | Offer SKU : ...)' → 'Bamboo Memory Foam...'
    """
    if not details_str:
        return ''
    # Strip the (Product SKU : ... | Offer SKU : ...) suffix
    match = re.match(r'^(.+?)\s*\(Product SKU\s*:', details_str)
    if match:
        return match.group(1).strip().strip('"')
    return details_str.strip().strip('"')


def get_sku_dims(row, marketplace, dims_map):
    """Get weight (kg) and dimensions (cm) from the DB lookup, falling back to
    the Mirakl Weight column (grams) if no DB entry exists.
    Returns (weight_kg, length_cm, width_cm, height_cm, source).
    source is 'db', 'mirakl', or 'missing'.
    """
    sku = row.get('Seller SKU', row.get('Shop SKU', '')).strip()

    # Priority 1: DB lookup by SKU
    if sku and sku in dims_map:
        d = dims_map[sku]
        return (float(d['weight_kg']), float(d['length_cm']),
                float(d['width_cm']), float(d['height_cm']), 'db')

    # Priority 2: Mirakl Weight column (Tesco variant, value in grams)
    w = row.get('Weight', '').strip()
    if w and w.replace('.', '', 1).isdigit():
        grams = float(w)
        weight_kg = round(grams / 1000, 2) if grams > 100 else round(grams, 2)
        return (weight_kg, 0, 0, 0, 'mirakl')

    # No data available
    return (0, 0, 0, 0, 'missing')


_STREET_SUFFIXES = re.compile(
    r'\b(Street|Road|Lane|Drive|Avenue|Close|Way|Place|Crescent|Terrace|'
    r'Gardens?|Park|Court|Walk|Rise|Grove|Hill|Mews|Row|Square|Parade|'
    r'Circus|View|Gate|End|Green|Fields?|Meadow|Path|Track|'
    r'St|Rd|Ln|Dr|Ave|Cl|Ct|Pl|Cres|Gr|Pk)\b',
    re.IGNORECASE
)

def split_address(street1, street2):
    """Split a Mirakl 'Shipping address street 1' into (property, street).
    Evri wants house name/number in Property and the street name in Street.

    Examples:
      '11 Riverside Park'                          → ('11', 'Riverside Park')
      'Flat B 85 Corbyn Street'                    → ('Flat B 85', 'Corbyn Street')
      'Chestnut House, Wind Whistle Lane'          → ('Chestnut House', 'Wind Whistle Lane')
      'Flat 6, Alfred Dellar Court, Minnis Road'   → ('Flat 6, Alfred Dellar Court', 'Minnis Road')
    """
    if not street1:
        return ('', street2 or '')

    s1 = street1.strip()

    # If street2 is populated, use street1 as Property and street2 as Street
    if street2 and street2.strip():
        return (s1, street2.strip())

    # Strategy 1: If there's a comma, split on the LAST comma.
    # "Chestnut House, Wind Whistle Lane" → prop="Chestnut House", street="Wind Whistle Lane"
    # "Flat 6, Alfred Dellar Court, Minnis Road" → prop="Flat 6, Alfred Dellar Court", street="Minnis Road"
    if ',' in s1:
        last_comma = s1.rfind(',')
        prop = s1[:last_comma].strip()
        street = s1[last_comma + 1:].strip()
        if prop and street:
            return (prop, street)

    # Strategy 2: Find the last street-type suffix word and split before its
    # accompanying street name.  E.g. "Flat B 85 Corbyn Street" → find "Street",
    # then include the word before it ("Corbyn") as part of the street name.
    matches = list(_STREET_SUFFIXES.finditer(s1))
    if matches:
        last_match = matches[-1]
        # Walk backwards from the suffix to find where the street name starts.
        # The street name is typically the word(s) before the suffix.
        before = s1[:last_match.start()].rstrip()
        suffix_and_after = s1[last_match.start():]
        if before:
            # Find the last "word boundary" — the street name word before the suffix
            # E.g. "Flat B 85 Corbyn" → last word is "Corbyn"
            parts = before.rsplit(None, 1)
            if len(parts) == 2:
                prop = parts[0].strip()
                street = parts[1] + ' ' + suffix_and_after.strip()
                return (prop, street)
            else:
                # Only one word before suffix — it's all street, no property
                return ('', s1)

    # Strategy 3: If it starts with a number, split after the leading number/letter group.
    # "27 Mickleton Close" → ('27', 'Mickleton Close')
    m = re.match(r'^(\d+\w?)\s+(.+)$', s1)
    if m:
        return (m.group(1), m.group(2))

    # Fallback: everything in Property
    return (s1, '')


def mirakl_to_evri_rows(orders, marketplace):
    """Convert parsed Mirakl orders to Evri CSV rows.
    Returns (evri_rows, zone_b_orders, missing_skus, stats_dict).
    Each evri_row is a dict matching Evri column headers.
    """
    # Load SKU dimensions from DB
    dims_map = get_sku_dimensions_map()

    evri_rows = []
    zone_b_orders = []
    missing_skus = {}  # sku → item_name for SKUs with no dimensions in DB
    stats = {'total': len(orders), 'converted': 0, 'zone_b': 0, 'skipped': 0,
             'dims_from_db': 0, 'dims_from_mirakl': 0, 'dims_missing': 0}

    for row in orders:
        order_num = row.get('Order number', '').strip()
        quantity = int(row.get('Quantity', '1').strip() or '1')

        # Get product name
        item_name = extract_item_name(row.get('Details', ''))

        # Value — order amount
        value = row.get('Amount', '0').strip()

        # SKU
        if marketplace == 'bnq':
            sku = row.get('Shop SKU', '').strip()
        else:
            sku = row.get('Seller SKU', '').strip()

        # Weight & dimensions from DB lookup or Mirakl fallback
        weight_kg, length_cm, width_cm, height_cm, dims_source = get_sku_dims(row, marketplace, dims_map)
        if dims_source == 'db':
            stats['dims_from_db'] += 1
        elif dims_source == 'mirakl':
            stats['dims_from_mirakl'] += 1
            if sku and sku not in missing_skus:
                missing_skus[sku] = item_name[:60]
        else:
            stats['dims_missing'] += 1
            if sku and sku not in missing_skus:
                missing_skus[sku] = item_name[:60]

        # Recipient name
        first_name = row.get('Shipping address first name', '').strip()
        last_name = row.get('Shipping address last name', '').strip()
        name = f"{first_name} {last_name}".strip()

        # Address
        company = row.get('Shipping address company', '').strip()
        street1 = row.get('Shipping address street 1', '').strip()
        street2 = row.get('Shipping address street 2', '').strip()
        postcode = row.get('Shipping address zip', '').strip()
        city = row.get('Shipping address city', '').strip()
        state = row.get('Shipping address state', '').strip()
        country_raw = row.get('Shipping address country', '').strip()
        phone = row.get('Shipping address phone', '').strip()

        # Email — skip Mirakl proxy addresses
        email_raw = row.get('Shipping address email', '').strip()
        email = '' if '@notification.mirakl.net' in email_raw else email_raw

        # Normalise country code to ISO2
        country = 'GB'
        if country_raw.upper() in ('GBR', 'UK', 'GB'):
            country = 'GB'
        elif country_raw:
            country = country_raw[:2].upper()

        # Split street1 into Property (house name/number) and Street
        prop, street = split_address(street1, street2)

        # Prepend company to Property if present
        if company:
            prop = company + ', ' + prop if prop else company

        # Flag Zone B / out-of-area (included in CSV — Evri Direct handles them)
        flagged, reason = is_out_of_area(postcode)
        if flagged:
            zone_b_orders.append({
                'order': order_num,
                'name': name,
                'postcode': postcode,
                'reason': reason
            })
            stats['zone_b'] += 1
            # NOT skipped — Evri Direct supports Zone B postcodes

        # Build Evri row — one row per unit of quantity
        for _ in range(quantity):
            evri_row = {
                'Item Name': item_name[:80] if item_name else f'Order {order_num}',
                'Value': value,
                'Weight': weight_kg if weight_kg else '',
                'Length': length_cm if length_cm else '',
                'Width': width_cm if width_cm else '',
                'Height': height_cm if height_cm else '',
                'Name': name,
                'Property': prop,
                'Street': street,
                'Town': city,
                'County': state,
                'PostCode': postcode,
                'Country': country,
                'Telephone': phone,
                'Reference': order_num,
                'SKU': sku,
                'Quantity': 1,
                'Email': email
            }
            evri_rows.append(evri_row)

        stats['converted'] += quantity

    return evri_rows, zone_b_orders, missing_skus, stats


@app.route('/convert-mirakl', methods=['POST'])
def convert_mirakl():
    """Accept one or more Mirakl order export CSVs and return an Evri bulk-upload CSV."""
    uploaded = request.files.getlist('files') or request.files.getlist('file')
    if not uploaded:
        return jsonify({'error': 'No file uploaded'}), 400

    all_evri_rows = []
    all_zone_b = []
    seen_orders = set()  # Track order numbers to detect duplicates across files
    all_stats = {'total': 0, 'converted': 0, 'zone_b': 0, 'files': 0,
                 'marketplaces': set(), 'duplicates': 0}

    for f in uploaded:
        if not f.filename.lower().endswith('.csv'):
            continue
        file_data = f.read()
        try:
            marketplace, orders = parse_mirakl_csv(file_data)
        except Exception as e:
            return jsonify({'error': f'Error parsing {f.filename}: {str(e)}'}), 400

        # De-duplicate: remove orders already seen in previous files
        unique_orders = []
        file_dups = 0
        for order in orders:
            order_key = order.get('Order number', '').strip()
            if order_key and order_key in seen_orders:
                file_dups += 1
                continue
            if order_key:
                seen_orders.add(order_key)
            unique_orders.append(order)

        all_stats['duplicates'] += file_dups

        evri_rows, zone_b, missing, stats = mirakl_to_evri_rows(unique_orders, marketplace)
        all_evri_rows.extend(evri_rows)
        all_zone_b.extend(zone_b)
        all_stats['total'] += stats['total']
        all_stats['converted'] += stats['converted']
        all_stats['zone_b'] += stats['zone_b']
        all_stats['files'] += 1
        all_stats['marketplaces'].add(marketplace)
        all_stats.setdefault('missing_skus', {}).update(missing)
        all_stats['dims_from_db'] = all_stats.get('dims_from_db', 0) + stats.get('dims_from_db', 0)
        all_stats['dims_missing'] = all_stats.get('dims_missing', 0) + stats.get('dims_missing', 0)

    if not all_evri_rows:
        return jsonify({
            'error': 'No orders to convert' + (f' ({all_stats["zone_b"]} excluded as Zone B/out-of-area)' if all_stats['zone_b'] else ''),
            'zone_b': all_zone_b,
            'stats': {**all_stats, 'marketplaces': list(all_stats['marketplaces'])}
        }), 400

    # Generate the Evri CSV
    output = io.StringIO()
    fieldnames = ['Item Name', 'Value', 'Weight', 'Length', 'Width', 'Height',
                  'Name', 'Property', 'Street', 'Town', 'County', 'PostCode',
                  'Country', 'Telephone', 'Reference', 'SKU', 'Quantity', 'Email']
    writer = csv.DictWriter(output, fieldnames=fieldnames)
    writer.writeheader()
    writer.writerows(all_evri_rows)
    csv_bytes = output.getvalue().encode('utf-8')

    # Store in memory for download
    job_id = str(uuid.uuid4())[:8]
    with jobs_lock:
        jobs[job_id] = {
            'status': 'done',
            'type': 'mirakl_convert',
            'csv_data': csv_bytes,
            'filename': f'evri_upload_{datetime.now().strftime("%Y%m%d_%H%M")}.csv'
        }

    return jsonify({
        'job_id': job_id,
        'stats': {
            'total_orders': all_stats['total'],
            'converted_rows': all_stats['converted'],
            'zone_b': all_stats['zone_b'],
            'files_processed': all_stats['files'],
            'marketplaces': list(all_stats['marketplaces']),
            'dims_from_db': all_stats.get('dims_from_db', 0),
            'dims_missing': all_stats.get('dims_missing', 0),
            'duplicates': all_stats.get('duplicates', 0)
        },
        'zone_b': all_zone_b,
        'missing_skus': all_stats.get('missing_skus', {})
    })


@app.route('/download-evri-csv/<job_id>')
def download_evri_csv(job_id):
    """Serve the generated Evri bulk-upload CSV."""
    with jobs_lock:
        job = jobs.get(job_id)
    if not job or job.get('type') != 'mirakl_convert':
        return jsonify({'error': 'File not found'}), 404
    return send_file(
        io.BytesIO(job['csv_data']),
        as_attachment=True,
        download_name=job['filename'],
        mimetype='text/csv'
    )


@app.route('/label-history')
def label_history():
    """The front-page "Recent Label Files" list: only the last 2 days, so the
    home page stays short. Everything is still kept for 31 days and browsable
    on /label-archive — this list is just the recent view."""
    try:
        conn = get_db()
        cur = conn.cursor(cursor_factory=RealDictCursor)
        cur.execute('''
            SELECT job_id, tab, batch_id, filename, created_at
            FROM label_files
            WHERE created_at >= NOW() - INTERVAL '2 days'
            ORDER BY created_at DESC
            LIMIT 100
        ''')
        rows = cur.fetchall()
        cur.close()
        conn.close()
    except Exception as e:
        return jsonify({'error': str(e)}), 500
    return jsonify([{
        'job_id': r['job_id'],
        'tab': r['tab'],
        'batch_id': r['batch_id'],
        'filename': r['filename'],
        'created_at': r['created_at'].isoformat() if r['created_at'] else None,
    } for r in rows])


@app.route('/label-archive')
def label_archive():
    """Browsable list of every label file still retained (now a 31-day window),
    newest first, grouped by day, each with a download link. A search box
    filters by filename / batch / tab so an older batch can be found and
    reprinted. Server-rendered so it works without any front-end change."""
    q = (request.args.get('q', '') or '').strip()
    tab_filter = request.args.get('tab', 'all')
    tz = ZoneInfo('Europe/London')
    try:
        conn = get_db()
        cur = conn.cursor(cursor_factory=RealDictCursor)
        sql = ('SELECT job_id, tab, batch_id, filename, created_at, '
               'length(file_data) AS bytes FROM label_files')
        clauses, params = [], []
        if tab_filter in ('amazon', 'thirdparty', 'easyship', 'evri_direct'):
            clauses.append('tab = %s'); params.append(tab_filter)
        if q:
            clauses.append('(filename ILIKE %s OR batch_id ILIKE %s OR tab ILIKE %s)')
            like = '%' + q + '%'; params += [like, like, like]
        if clauses:
            sql += ' WHERE ' + ' AND '.join(clauses)
        sql += ' ORDER BY created_at DESC LIMIT 2000'
        cur.execute(sql, params)
        rows = cur.fetchall()
        cur.close()
        conn.close()
    except Exception as e:
        return jsonify({'error': str(e)}), 500

    total = len(rows)
    total_bytes = sum((r['bytes'] or 0) for r in rows)
    tab_label = {'amazon': 'Amazon', 'thirdparty': '3rd-Party',
                 'easyship': 'Easy Ship', 'evri_direct': 'Evri Direct'}

    def esc(s):
        return html_module.escape(str(s if s is not None else ''))

    # Group rows by local date.
    groups, order = {}, []
    for r in rows:
        dt = r['created_at']
        if dt is not None:
            dt = dt.astimezone(tz) if dt.tzinfo else dt.replace(tzinfo=ZoneInfo('UTC')).astimezone(tz)
        day = dt.strftime('%A %d %b %Y') if dt else 'Unknown date'
        if day not in groups:
            groups[day] = []; order.append(day)
        groups[day].append((r, dt))

    body = []
    for day in order:
        body.append('<h2 class="day">' + esc(day) + '</h2>')
        body.append('<table>')
        body.append('<tr><th>Time</th><th>Tab</th><th>Batch</th><th>File</th>'
                    '<th>Size</th><th></th></tr>')
        for r, dt in groups[day]:
            tm = dt.strftime('%H:%M') if dt else ''
            kb = (r['bytes'] or 0) / 1024.0
            size = (f'{kb/1024:.1f} MB' if kb >= 1024 else f'{kb:.0f} KB')
            is_curtain = str(r['job_id']).endswith('_curtains')
            tabname = tab_label.get(r['tab'], esc(r['tab']))
            if is_curtain:
                tabname += ' 🪟'
            body.append(
                '<tr>'
                f'<td>{esc(tm)}</td>'
                f'<td>{tabname}</td>'
                f'<td>{esc(r["batch_id"])}</td>'
                f'<td class="fn">{esc(r["filename"])}</td>'
                f'<td>{size}</td>'
                f'<td><a class="dl" href="/download/{esc(r["job_id"])}">Download</a></td>'
                '</tr>')
        body.append('</table>')
    if not rows:
        body.append('<p class="empty">No label files found'
                    + (' for that search.' if (q or tab_filter != 'all') else '.') + '</p>')

    def tab_link(t, label):
        on = ' style="font-weight:bold;text-decoration:underline;"' if tab_filter == t else ''
        qq = ('&q=' + html_module.escape(q)) if q else ''
        return f'<a href="/label-archive?tab={t}{qq}"{on}>{label}</a>'

    total_size = (f'{total_bytes/1048576:.1f} MB' if total_bytes >= 1048576
                  else f'{total_bytes/1024:.0f} KB')

    return f'''<!DOCTYPE html>
<html><head><title>Label Archive</title>
<meta name="viewport" content="width=device-width, initial-scale=1">
<style>
  body {{ font-family: sans-serif; background: #f5f4f0; margin: 0; padding: 1.5rem; }}
  h1 {{ font-size: 1.4rem; margin: 0 0 0.25rem; }}
  .sub {{ color: #666; font-size: 13px; margin-bottom: 1rem; }}
  h2.day {{ font-size: 1.05rem; margin: 1.4rem 0 0.4rem; border-bottom: 2px solid #333; padding-bottom: 2px; }}
  table {{ border-collapse: collapse; width: 100%; max-width: 760px; background: #fff; margin-bottom: 0.5rem; }}
  th, td {{ text-align: left; padding: 7px 10px; border-bottom: 1px solid #e5e3de; font-size: 13px; }}
  th {{ background: #efece5; }}
  td.fn {{ font-family: monospace; font-size: 12px; color: #444; }}
  a.dl {{ background: #1a1916; color: #fff; padding: 4px 12px; border-radius: 5px; text-decoration: none; font-size: 12px; white-space: nowrap; }}
  a.dl:hover {{ background: #000; }}
  .bar {{ display: flex; flex-wrap: wrap; gap: 10px; align-items: center; margin-bottom: 1rem; }}
  .tabs a {{ margin-right: 14px; color: #2563eb; text-decoration: none; font-size: 13px; }}
  form.search {{ display: inline; }}
  form.search input {{ padding: 6px 8px; border: 1px solid #ccc; border-radius: 5px; font-size: 13px; width: 200px; }}
  form.search button {{ padding: 6px 12px; font-size: 13px; cursor: pointer; border-radius: 5px; border: 1px solid #ccc; background:#fff; }}
  .empty {{ color: #777; }}
  a.home {{ color:#2563eb; text-decoration:none; font-size:13px; }}
</style></head>
<body>
  <a class="home" href="/">&larr; Back</a>
  <h1>Label Archive</h1>
  <div class="sub">{total} file(s) · {total_size} · kept for {LABEL_RETENTION_DAYS} days</div>
  <div class="bar">
    <form class="search" method="get" action="/label-archive">
      <input type="hidden" name="tab" value="{esc(tab_filter)}">
      <input type="text" name="q" value="{esc(q)}" placeholder="Search SKU batch / file / tab…">
      <button type="submit">Search</button>
    </form>
    {'<a href="/label-archive?tab=' + esc(tab_filter) + '">clear search</a>' if q else ''}
  </div>
  <div class="tabs">
    {tab_link('all', 'All')} {tab_link('amazon', 'Amazon')} {tab_link('thirdparty', '3rd-Party')} {tab_link('easyship', 'Easy Ship')} {tab_link('evri_direct', 'Evri Direct')}
  </div>
  {''.join(body)}
</body></html>'''


# ── ADMIN ROUTES ──────────────────────────────────────────────────────────────

@app.route('/admin/login', methods=['GET', 'POST'])
def admin_login():
    error = ''
    if request.method == 'POST':
        if request.form.get('password') == ADMIN_PASSWORD:
            session['admin_logged_in'] = True
            return redirect('/admin')
        error = 'Wrong password'
    return '''
    <!DOCTYPE html>
    <html><head><title>Admin Login</title>
    <style>
      body { font-family: sans-serif; background: #f5f4f0; display: flex; align-items: center; justify-content: center; min-height: 100vh; margin: 0; }
      .box { background: white; padding: 2rem; border-radius: 10px; box-shadow: 0 2px 8px rgba(0,0,0,0.1); width: 320px; }
      h2 { margin-bottom: 1.5rem; font-size: 1.2rem; }
      input { width: 100%; padding: 10px; border: 1px solid #ddd; border-radius: 6px; margin-bottom: 1rem; box-sizing: border-box; font-size: 14px; }
      button { width: 100%; padding: 10px; background: #1a1916; color: white; border: none; border-radius: 6px; cursor: pointer; font-size: 14px; }
      .err { color: red; font-size: 13px; margin-bottom: 1rem; }
    </style></head>
    <body><div class="box">
      <h2>🔐 Admin Login</h2>
      ''' + (f'<div class="err">{error}</div>' if error else '') + '''
      <form method="POST">
        <input type="password" name="password" placeholder="Password" autofocus>
        <button type="submit">Login</button>
      </form>
    </div></body></html>
    '''

@app.route('/admin/logout')
def admin_logout():
    session.pop('admin_logged_in', None)
    return redirect('/admin/login')


# ── USMAN LOGIN (separate, restricted label-printing area) ───────────────────
def usman_required(f):
    @wraps(f)
    def decorated(*args, **kwargs):
        if not session.get('usman_logged_in'):
            return redirect('/usman/login')
        return f(*args, **kwargs)
    return decorated


@app.route('/usman/login', methods=['GET', 'POST'])
def usman_login():
    error = ''
    if request.method == 'POST':
        if request.form.get('password') == USMAN_PASSWORD:
            session['usman_logged_in'] = True
            return redirect('/usman')
        error = 'Wrong password'
    return '''
    <!DOCTYPE html>
    <html><head><title>Login</title>
    <meta name="viewport" content="width=device-width, initial-scale=1">
    <style>
      body { font-family: sans-serif; background: #f5f4f0; display: flex; align-items: center; justify-content: center; min-height: 100vh; margin: 0; }
      .box { background: white; padding: 2rem; border-radius: 10px; box-shadow: 0 2px 8px rgba(0,0,0,0.1); width: 320px; }
      h2 { margin-bottom: 1.5rem; font-size: 1.2rem; }
      input { width: 100%; padding: 10px; border: 1px solid #ddd; border-radius: 6px; margin-bottom: 1rem; box-sizing: border-box; font-size: 14px; }
      button { width: 100%; padding: 10px; background: #1a1916; color: white; border: none; border-radius: 6px; cursor: pointer; font-size: 14px; }
      .err { color: red; font-size: 13px; margin-bottom: 1rem; }
    </style></head>
    <body><div class="box">
      <h2>🔐 Label Printing — Login</h2>
      ''' + (f'<div class="err">{error}</div>' if error else '') + '''
      <form method="POST">
        <input type="password" name="password" placeholder="Password" autofocus>
        <button type="submit">Login</button>
      </form>
    </div></body></html>
    '''


@app.route('/usman/logout')
def usman_logout():
    session.pop('usman_logged_in', None)
    return redirect('/usman/login')


# ── FARAZ MAIN-PAGE LOGIN + ACCESS GATE ──────────────────────────────────────
# The main app (everything except Usman's own /usman area and the /admin area) is
# gated behind Faraz's login. Usman's page still needs the shared processing
# endpoints (/upload, /status/, /download/), so those accept EITHER login.
@app.route('/login', methods=['GET', 'POST'])
def main_login():
    error = ''
    if request.method == 'POST':
        if request.form.get('password') == MAIN_PASSWORD:
            session['main_logged_in'] = True
            return redirect('/')
        error = 'Wrong password'
    return '''
    <!DOCTYPE html>
    <html><head><title>Login</title>
    <meta name="viewport" content="width=device-width, initial-scale=1">
    <style>
      body { font-family: sans-serif; background: #f5f4f0; display: flex; align-items: center; justify-content: center; min-height: 100vh; margin: 0; }
      .box { background: white; padding: 2rem; border-radius: 10px; box-shadow: 0 2px 8px rgba(0,0,0,0.1); width: 320px; }
      h2 { margin-bottom: 1.5rem; font-size: 1.2rem; }
      input { width: 100%; padding: 10px; border: 1px solid #ddd; border-radius: 6px; margin-bottom: 1rem; box-sizing: border-box; font-size: 14px; }
      button { width: 100%; padding: 10px; background: #1a1916; color: white; border: none; border-radius: 6px; cursor: pointer; font-size: 14px; }
      .err { color: red; font-size: 13px; margin-bottom: 1rem; }
    </style></head>
    <body><div class="box">
      <h2>🔐 Label Merger — Login</h2>
      ''' + (f'<div class="err">{error}</div>' if error else '') + '''
      <form method="POST">
        <input type="password" name="password" placeholder="Password" autofocus>
        <button type="submit">Login</button>
      </form>
    </div></body></html>
    '''


@app.route('/logout')
def main_logout():
    session.pop('main_logged_in', None)
    return redirect('/login')


@app.before_request
def _access_gate():
    """Central access control so every current and future route is covered:
      • /login, /usman/login, /admin/login and static assets are public
      • /usman* and /admin* are handled by their own decorators
      • /upload, /status/, /download/ work for EITHER Faraz or Usman (Usman's
        page uses them to process and download his labels)
      • everything else is Faraz's — needs the main (or admin) login"""
    p = request.path or '/'
    if (p == '/login' or p.startswith('/usman/login') or p.startswith('/admin/login')
            or p.startswith('/static/') or p == '/favicon.ico'):
        return None
    # Let the per-area decorators handle these.
    if p == '/usman' or p.startswith('/usman/') or p.startswith('/admin'):
        return None
    main = session.get('main_logged_in')
    usman = session.get('usman_logged_in')
    admin = session.get('admin_logged_in')
    # Shared processing endpoints — reachable by either login.
    if p == '/upload' or p.startswith('/status/') or p.startswith('/download/'):
        if main or usman or admin:
            return None
        return redirect('/login')
    # Everything else is Faraz's area.
    if main or admin:
        return None
    return redirect('/login')


@app.route('/usman')
@usman_required
def usman_home():
    """Usman's own label-printing page — Amazon + Easy Ship only. Everything he
    uploads here is counted under his account automatically. Self-contained so it
    needs no change to the main index.html."""
    return '''<!DOCTYPE html>
<html><head><title>Label Printing</title>
<meta name="viewport" content="width=device-width, initial-scale=1">
<style>
  body { font-family: sans-serif; background:#f5f4f0; margin:0; padding:1.25rem; color:#1a1916; }
  .wrap { max-width:620px; margin:0 auto; }
  h1 { font-size:1.3rem; margin:0 0 0.2rem; }
  .sub { color:#666; font-size:13px; margin-bottom:1rem; }
  .modes { display:flex; gap:10px; margin-bottom:1rem; }
  .mode { flex:1; padding:12px; text-align:center; background:#fff; border:2px solid #e5e3de; border-radius:8px; cursor:pointer; font-weight:600; font-size:14px; }
  .mode.active { border-color:#1a7f37; background:#eaf7ee; }
  .drop { background:#fff; border:2px dashed #cfcabf; border-radius:10px; padding:1.5rem; text-align:center; color:#666; cursor:pointer; }
  .drop.over { border-color:#1a7f37; background:#f0faf2; }
  #fileList { font-size:13px; color:#444; margin:0.6rem 0; }
  button.go { margin-top:0.8rem; width:100%; padding:12px; background:#1a7f37; color:#fff; border:none; border-radius:8px; font-size:15px; font-weight:600; cursor:pointer; }
  button.go:disabled { background:#9cc2a8; cursor:default; }
  .bar { height:10px; background:#e5e3de; border-radius:6px; overflow:hidden; margin-top:1rem; display:none; }
  .bar > div { height:100%; width:0; background:#1a7f37; transition:width .3s; }
  #msg { font-size:13px; color:#444; margin-top:0.6rem; min-height:18px; }
  a.dl { display:none; margin-top:1rem; background:#1a7f37; color:#fff; padding:12px; border-radius:8px; text-decoration:none; text-align:center; font-weight:600; }
  .results { margin-top:1rem; }
  .r { background:#fff; border:1px solid #e5e3de; border-radius:7px; padding:8px 10px; margin-bottom:6px; font-size:13px; }
  .r.warn { border-color:#f59e0b; background:#fffbeb; }
  .r .sku { font-family:monospace; font-size:12px; }
  .r .flag { color:#b45309; font-size:12px; }
  .top { display:flex; justify-content:space-between; align-items:center; }
  a.out { color:#2563eb; text-decoration:none; font-size:13px; }
</style></head>
<body><div class="wrap">
  <div class="top"><h1>Label Printing</h1><a class="out" href="/usman/logout">Log out</a></div>
  <div class="sub">Upload your Amazon or Easy Ship label PDFs. They'll be stamped and merged ready to print.</div>
  <div class="modes">
    <div class="mode active" data-mode="amazon">Amazon</div>
    <div class="mode" data-mode="easyship">Easy Ship</div>
  </div>
  <div class="drop" id="drop">Tap to choose PDF files (or a .zip) — you can pick several</div>
  <input type="file" id="file" multiple accept=".pdf,.zip" style="display:none">
  <div id="fileList"></div>
  <button class="go" id="go" disabled>Process labels</button>
  <div class="bar" id="bar"><div id="fill"></div></div>
  <div id="msg"></div>
  <a class="dl" id="dl">⬇ Download labels</a>
  <div class="results" id="results"></div>
</div>
<script>
  var mode='amazon', files=[];
  document.querySelectorAll('.mode').forEach(function(m){
    m.onclick=function(){ document.querySelectorAll('.mode').forEach(function(x){x.classList.remove('active')});
      m.classList.add('active'); mode=m.dataset.mode; };
  });
  var drop=document.getElementById('drop'), fileInput=document.getElementById('file');
  drop.onclick=function(){ fileInput.click(); };
  ['dragover','dragenter'].forEach(function(e){ drop.addEventListener(e,function(ev){ev.preventDefault(); drop.classList.add('over');});});
  ['dragleave','drop'].forEach(function(e){ drop.addEventListener(e,function(ev){ev.preventDefault(); drop.classList.remove('over');});});
  drop.addEventListener('drop',function(ev){ files=Array.from(ev.dataTransfer.files); showFiles(); });
  fileInput.onchange=function(){ files=Array.from(fileInput.files); showFiles(); };
  function showFiles(){
    var g=document.getElementById('go');
    if(files.length){ document.getElementById('fileList').textContent=files.length+' file(s): '+files.map(function(f){return f.name;}).join(', '); g.disabled=false; }
    else { document.getElementById('fileList').textContent=''; g.disabled=true; }
  }
  document.getElementById('go').onclick=function(){
    if(!files.length) return;
    var fd=new FormData(); fd.append('mode',mode);
    files.forEach(function(f){ fd.append('files',f); });
    document.getElementById('go').disabled=true;
    document.getElementById('bar').style.display='block';
    document.getElementById('dl').style.display='none';
    document.getElementById('results').innerHTML='';
    document.getElementById('msg').textContent='Uploading...';
    fetch('/upload',{method:'POST',body:fd}).then(function(r){return r.json();}).then(function(d){
      if(d.error){ document.getElementById('msg').textContent='Error: '+d.error; document.getElementById('go').disabled=false; return; }
      poll(d.job_id);
    }).catch(function(e){ document.getElementById('msg').textContent='Error: '+e; document.getElementById('go').disabled=false; });
  };
  function poll(job){
    var iv=setInterval(function(){
      fetch('/status/'+job).then(function(r){return r.json();}).then(function(d){
        document.getElementById('fill').style.width=(d.progress||0)+'%';
        document.getElementById('msg').textContent=d.message||'';
        if(d.status==='done'){ clearInterval(iv); finish(job,d); }
        else if(d.status==='error'){ clearInterval(iv); document.getElementById('msg').textContent='Error: '+(d.message||'failed'); document.getElementById('go').disabled=false; }
      });
    },1200);
  }
  function finish(job,d){
    document.getElementById('go').disabled=false;
    var dl=document.getElementById('dl'); dl.href='/download/'+job; dl.style.display='block';
    var out=document.getElementById('results'), html='';
    (d.results||[]).forEach(function(r){
      var warn=r.needs_check; var skus=(r.items||[]).map(function(i){return i.sku+' ×'+i.qty;}).join(', ');
      html+='<div class="r'+(warn?' warn':'')+'"><div class="sku">'+(skus||'')+'</div>'+
            (r.warn_reason?'<div class="flag">⚠ '+r.warn_reason+'</div>':'')+'</div>';
    });
    out.innerHTML=html;
  }
</script>
</body></html>'''


def render_group_html(g_idx, canonical, variants):
    """Render a single confirmed-alias group's HTML (used both for full page render and AJAX patches).
    Compact grid-cell card: canonical name + add button on top, variant chips wrap below (hover reveals delete ×)."""
    canonical_safe = esc_html(canonical)
    canonical_search = esc_html(canonical.lower())
    variant_chips = ''
    for v in variants:
        raw_safe = esc_html(v['raw_sku'])
        title_safe = esc_html(f"seen {v['times_seen']}×, last {str(v['last_seen'])[:10]}")
        variant_chips += f'''
            <span class="variant-chip" id="variant-{v['id']}" data-sku="{raw_safe}" title="{title_safe}">
              <span class="raw-sku-text">{raw_safe}</span>
              <button class="variant-x" onclick="deleteAlias({v['id']}, this)" title="Remove this mapping" aria-label="Remove mapping for {raw_safe}">✕</button>
            </span>'''
    group_search = canonical_search + ' ' + ' '.join(esc_html(v['raw_sku'].lower()) for v in variants)
    return f'''
        <div class="alias-group" id="group-{g_idx}" data-search="{group_search}" data-canonical="{canonical_safe}"
             ondragover="onGroupDragOver(event)" ondragleave="onGroupDragLeave(event)" ondrop="onGroupDrop(event, this)">
          <div class="group-top-row">
            <span class="canonical-name" title="{canonical_safe}">{canonical_safe}</span>
            <button class="rename-btn" onclick="renameCanonical(event, this)" title="Rename this canonical SKU">✎</button>
            <button class="add-here-btn" onclick="addSelectedToGroup(event, this)" title="Add currently selected SKUs to this group">+ Add</button>
          </div>
          <span class="variant-chips">{variant_chips}</span>
        </div>'''




@app.route('/admin/export-weights.csv')
@admin_required
def export_weights_csv():
    """One-off export of the orphaned sku_weights table (kept from before the
    weight-validation system was removed; data was never deleted)."""
    try:
        conn = get_db()
        cur = conn.cursor(cursor_factory=RealDictCursor)
        cur.execute('SELECT sku, typical_weight, count, updated_at FROM sku_weights ORDER BY sku')
        rows = cur.fetchall()
        cur.close()
        conn.close()
    except Exception as e:
        return jsonify({'error': str(e)}), 500

    output = io.StringIO()
    writer = csv.writer(output)
    writer.writerow(['sku', 'typical_weight', 'count', 'updated_at'])
    for r in rows:
        writer.writerow([r['sku'], r['typical_weight'], r['count'], r['updated_at']])

    return Response(
        output.getvalue(),
        mimetype='text/csv',
        headers={'Content-Disposition': 'attachment; filename=sku_weights_export.csv'}
    )


def _week_bounds(week_str):
    """Parse 'YYYY-Www' (ISO week) into (monday_midnight, next_monday_midnight)
    in Europe/London. Falls back to the current week if missing/invalid."""
    tz = ZoneInfo('Europe/London')
    try:
        year_str, w_str = week_str.split('-W')
        monday = datetime.fromisocalendar(int(year_str), int(w_str), 1).replace(tzinfo=tz)
    except Exception:
        now = datetime.now(tz)
        iso = now.isocalendar()
        monday = datetime.fromisocalendar(iso[0], iso[1], 1).replace(tzinfo=tz)
    return monday, monday + timedelta(days=7)


def _period_bounds(period, ref_date_str=None, from_str=None, to_str=None):
    """Compute (start, end, label, prev_params, next_params) for a given period.
    period: 'week' | 'fortnight' | 'month' | 'custom'
    ref_date_str: 'YYYY-MM-DD' anchor date (Monday for week/fortnight, 1st for month)
    from_str / to_str: 'YYYY-MM-DD' for custom range
    Returns (start_dt, end_dt, label_str, prev_params_dict, next_params_dict)."""
    tz = ZoneInfo('Europe/London')
    now = datetime.now(tz)

    if period == 'custom' and from_str and to_str:
        try:
            start = datetime.strptime(from_str, '%Y-%m-%d').replace(tzinfo=tz)
            end = datetime.strptime(to_str, '%Y-%m-%d').replace(tzinfo=tz) + timedelta(days=1)
        except Exception:
            start = now.replace(hour=0, minute=0, second=0, microsecond=0) - timedelta(days=6)
            end = now.replace(hour=0, minute=0, second=0, microsecond=0) + timedelta(days=1)
        label = f"{start.strftime('%d %b %Y')} – {(end - timedelta(days=1)).strftime('%d %b %Y')}"
        span = (end - start).days
        prev_start = start - timedelta(days=span)
        next_start = end
        prev_p = {'period': 'custom', 'from': prev_start.strftime('%Y-%m-%d'),
                  'to': (start - timedelta(days=1)).strftime('%Y-%m-%d')}
        next_p = {'period': 'custom', 'from': next_start.strftime('%Y-%m-%d'),
                  'to': (next_start + timedelta(days=span - 1)).strftime('%Y-%m-%d')}
        return start, end, label, prev_p, next_p

    if period == 'month':
        if ref_date_str:
            try:
                ref = datetime.strptime(ref_date_str, '%Y-%m-%d').replace(tzinfo=tz)
            except Exception:
                ref = now
        else:
            ref = now
        start = ref.replace(day=1, hour=0, minute=0, second=0, microsecond=0)
        if start.month == 12:
            end = start.replace(year=start.year + 1, month=1)
        else:
            end = start.replace(month=start.month + 1)
        label = start.strftime('%B %Y')
        if start.month == 1:
            prev_start = start.replace(year=start.year - 1, month=12)
        else:
            prev_start = start.replace(month=start.month - 1)
        if start.month == 12:
            next_start = start.replace(year=start.year + 1, month=1)
        else:
            next_start = start.replace(month=start.month + 1)
        prev_p = {'period': 'month', 'ref': prev_start.strftime('%Y-%m-%d')}
        next_p = {'period': 'month', 'ref': next_start.strftime('%Y-%m-%d')}
        return start, end, label, prev_p, next_p

    if period == 'fortnight':
        step = 14
    else:
        step = 7  # 'week' is the default

    # Rolling window based on actual dates — NOT snapped to a Monday, so the
    # total never resets on a calendar-week boundary. The default ("current")
    # window is today plus the previous step-1 days (e.g. the last 7 days
    # ending today). Navigating with ?ref= sets the window's start date and
    # steps backward/forward in whole `step`-day blocks from there.
    if ref_date_str:
        try:
            ref = datetime.strptime(ref_date_str, '%Y-%m-%d').replace(tzinfo=tz)
        except Exception:
            ref = None
    else:
        ref = None

    if ref is not None:
        # Explicit navigation: ref is the window's start date.
        start = ref.replace(hour=0, minute=0, second=0, microsecond=0)
        end = start + timedelta(days=step)
    else:
        # Current window: rolling, ending today.
        today = now.replace(hour=0, minute=0, second=0, microsecond=0)
        end = today + timedelta(days=1)       # include all of today
        start = end - timedelta(days=step)    # last `step` days
    end_display = end - timedelta(days=1)
    if step == 7:
        label = f"Last 7 days: {start.strftime('%d %b %Y')} – {end_display.strftime('%d %b %Y')}"
    else:
        label = f"Last 14 days: {start.strftime('%d %b %Y')} – {end_display.strftime('%d %b %Y')}"
    prev_p = {'period': period, 'ref': (start - timedelta(days=step)).strftime('%Y-%m-%d')}
    next_p = {'period': period, 'ref': end.strftime('%Y-%m-%d')}
    return start, end, label, prev_p, next_p


def _pick_list_totals_query(monday, next_monday, tab_filter):
    conn = get_db()
    cur = conn.cursor(cursor_factory=RealDictCursor)
    query = '''
        SELECT sku, SUM(qty) AS total_qty, COUNT(DISTINCT job_id) AS batches
        FROM pick_list_entries
        WHERE created_at >= %s AND created_at < %s
          AND (owner IS NULL OR owner <> 'USMAN')
    '''
    params = [monday, next_monday]
    if tab_filter in ('amazon', 'thirdparty', 'easyship', 'evri_direct'):
        query += ' AND tab = %s'
        params.append(tab_filter)
    query += ' GROUP BY sku ORDER BY total_qty DESC'
    cur.execute(query, params)
    rows = cur.fetchall()
    cur.close()
    conn.close()
    return rows


@app.route('/admin/pick-list-totals')
@admin_required
def pick_list_totals():
    """Totals across every pick list ever generated, with selectable period:
    Week (rolling last 7 days ending today), Fortnight (rolling last 14 days),
    Month (calendar month), or Custom date range. The week/fortnight windows
    are date-based and do NOT reset on a Monday. Data comes from
    pick_list_entries (3-month rolling retention)."""
    period = request.args.get('period', 'week')
    if period not in ('week', 'fortnight', 'month', 'custom'):
        period = 'week'
    tab_filter = request.args.get('tab', 'all')
    ref = request.args.get('ref', '')
    from_d = request.args.get('from', '')
    to_d = request.args.get('to', '')

    # Also accept old ?week= param for backward compat
    old_week = request.args.get('week', '')
    if old_week and not ref:
        try:
            yr, wk = old_week.split('-W')
            m = datetime.fromisocalendar(int(yr), int(wk), 1)
            ref = m.strftime('%Y-%m-%d')
        except Exception:
            pass

    start, end, period_label, prev_p, next_p = _period_bounds(period, ref, from_d, to_d)

    try:
        rows = _pick_list_totals_query(start, end, tab_filter)
    except Exception as e:
        return jsonify({'error': str(e)}), 500

    # Check data retention \u2014 warn if range extends past oldest entry
    retention_warn = ''
    try:
        conn = get_db()
        cur = conn.cursor(cursor_factory=RealDictCursor)
        cur.execute('SELECT MIN(created_at) AS oldest FROM pick_list_entries')
        oldest_row = cur.fetchone()
        cur.close()
        conn.close()
        if oldest_row and oldest_row['oldest']:
            oldest = oldest_row['oldest']
            if hasattr(oldest, 'tzinfo') and oldest.tzinfo is None:
                oldest = oldest.replace(tzinfo=ZoneInfo('Europe/London'))
            if start < oldest:
                retention_warn = (f'<div style="background:#fef3c7;border:1px solid #f59e0b;'
                                  f'padding:8px 12px;border-radius:4px;margin-bottom:1rem;'
                                  f'font-size:13px;">\u26a0 Data retention is ~3 months. '
                                  f'Oldest entry: {oldest.strftime("%d %b %Y")}. '
                                  f'Totals before that date are incomplete.</div>')
    except Exception:
        pass

    total_units = sum(r['total_qty'] for r in rows)
    rows_html = ''.join(
        f'<tr><td>{esc_html(r["sku"])}</td><td>{r["total_qty"]}</td><td>{r["batches"]}</td></tr>'
        for r in rows
    )

    def _qs(params):
        parts = [f'{k}={v}' for k, v in params.items()]
        parts.append(f'tab={tab_filter}')
        return '&'.join(parts)

    def _current_qs():
        if period == 'custom':
            return f'period=custom&from={start.strftime("%Y-%m-%d")}&to={(end - timedelta(days=1)).strftime("%Y-%m-%d")}&tab={tab_filter}'
        elif period == 'month':
            return f'period=month&ref={start.strftime("%Y-%m-%d")}&tab={tab_filter}'
        else:
            return f'period={period}&ref={start.strftime("%Y-%m-%d")}&tab={tab_filter}'

    def period_link(p, label):
        bold = ' style="font-weight:bold;text-decoration:underline;"' if period == p else ''
        return f'<a href="/admin/pick-list-totals?period={p}&tab={tab_filter}"{bold}>{label}</a>'

    def tab_link(t, label):
        style = ' style="font-weight:bold;text-decoration:underline;"' if tab_filter == t else ''
        return f'<a href="/admin/pick-list-totals?{_current_qs().replace("tab=" + tab_filter, "tab=" + t)}"{style}>{label}</a>'

    period_word = {'week': 'week', 'fortnight': 'fortnight', 'month': 'month', 'custom': 'period'}[period]

    return f'''<!DOCTYPE html>
    <html><head><title>Pick List Totals</title>
    <style>
      body {{ font-family: sans-serif; background: #f5f4f0; margin: 0; padding: 2rem; }}
      h1 {{ font-size: 1.4rem; margin-bottom: 0.5rem; }}
      .sub {{ color: #666; font-size: 13px; margin-bottom: 1rem; }}
      table {{ border-collapse: collapse; width: 100%; max-width: 640px; background: #fff; }}
      th, td {{ text-align: left; padding: 8px 12px; border-bottom: 1px solid #e5e3de; font-size: 14px; }}
      th {{ background: #efece5; }}
      .nav a, .tabs a, .periods a {{ margin-right: 16px; color: #2563eb; text-decoration: none; font-size: 14px; }}
      .nav a:hover, .tabs a:hover, .periods a:hover {{ text-decoration: underline; }}
      .total-row td {{ font-weight: bold; border-top: 2px solid #333; }}
      .custom-form {{ display: inline; font-size: 13px; }}
      .custom-form input[type=date] {{ font-size: 13px; padding: 2px 4px; }}
      .custom-form button {{ font-size: 13px; padding: 2px 8px; cursor: pointer; }}
    </style></head>
    <body>
      <h1>Pick List Totals \u2014 {period_label}</h1>
      <div class="sub">{total_units} total units across {len(rows)} SKUs this {period_word}</div>
      <div class="periods" style="margin-bottom:0.5rem;">
        {period_link('week', 'Week')} {period_link('fortnight', 'Fortnight')} {period_link('month', 'Month')}
        <form class="custom-form" method="get" action="/admin/pick-list-totals">
          <input type="hidden" name="period" value="custom">
          <input type="hidden" name="tab" value="{tab_filter}">
          From <input type="date" name="from" value="{from_d or start.strftime('%Y-%m-%d')}">
          to <input type="date" name="to" value="{to_d or (end - timedelta(days=1)).strftime('%Y-%m-%d')}">
          <button type="submit">Go</button>
        </form>
      </div>
      <div class="nav">
        <a href="/admin/pick-list-totals?{_qs(prev_p)}">&larr; Previous {period_word}</a>
        <a href="/admin/pick-list-totals?period={period}&tab={tab_filter}">Current {period_word}</a>
        <a href="/admin/pick-list-totals?{_qs(next_p)}">Next {period_word} &rarr;</a>
      </div>
      {retention_warn}
      <div class="tabs" style="margin-bottom:1rem;">
        {tab_link('all', 'All')} {tab_link('amazon', 'Amazon Orders')} {tab_link('thirdparty', '3rd-Party')} {tab_link('easyship', 'Easy Ship')} {tab_link('evri_direct', 'Evri Direct')}
        &nbsp;|&nbsp; <a href="/admin/pick-list-totals.csv?{_current_qs()}">Download CSV</a>
      </div>
      <table>
        <tr><th>SKU</th><th>Total Qty</th><th>Batches</th></tr>
        {rows_html}
        <tr class="total-row"><td>Total</td><td>{total_units}</td><td>\u2014</td></tr>
      </table>
      <p><a href="/admin">&larr; Back to admin</a></p>
    </body></html>'''


@app.route('/admin/pick-list-totals.csv')
@admin_required
def pick_list_totals_csv():
    period = request.args.get('period', 'week')
    if period not in ('week', 'fortnight', 'month', 'custom'):
        period = 'week'
    tab_filter = request.args.get('tab', 'all')
    ref = request.args.get('ref', '')
    from_d = request.args.get('from', '')
    to_d = request.args.get('to', '')

    # Backward compat with old ?week= param
    old_week = request.args.get('week', '')
    if old_week and not ref:
        try:
            yr, wk = old_week.split('-W')
            m = datetime.fromisocalendar(int(yr), int(wk), 1)
            ref = m.strftime('%Y-%m-%d')
        except Exception:
            pass

    start, end, period_label, _, _ = _period_bounds(period, ref, from_d, to_d)

    try:
        rows = _pick_list_totals_query(start, end, tab_filter)
    except Exception as e:
        return jsonify({'error': str(e)}), 500

    output = io.StringIO()
    w = csv.writer(output)
    w.writerow(['sku', 'total_qty', 'batches'])
    for r in rows:
        w.writerow([r['sku'], r['total_qty'], r['batches']])

    date_part = f'{start.strftime("%Y%m%d")}-{(end - timedelta(days=1)).strftime("%Y%m%d")}'
    fname = f'pick_list_totals_{period}_{date_part}.csv'
    return Response(
        output.getvalue(),
        mimetype='text/csv',
        headers={'Content-Disposition': f'attachment; filename={fname}'}
    )


@app.route('/admin')
@admin_required
def admin():
    unmapped = get_unmapped_skus()
    unmapped_html = ''
    all_canonicals_for_options = sorted(get_all_aliases().keys())
    datalist_html = ''.join(f'<option value="{esc_html(c)}">' for c in all_canonicals_for_options)
    for u in unmapped:
        raw_safe = esc_html(u['raw_sku'])
        search_safe = esc_html(u['raw_sku'].lower())
        unmapped_html += f'''
        <div class="sku-chip" id="unmapped-{u['normalized_key']}" draggable="true"
             data-key="{u['normalized_key']}" data-raw="{raw_safe}"
             data-search="{search_safe}"
             ondragstart="onChipDragStart(event)"
             onclick="toggleSelect(event, '{u['normalized_key']}', '{raw_safe}')">
          <span class="raw-sku">{raw_safe}</span>
          <span class="seen-count">{u['times_seen']}×</span>
          <button class="chip-x" onclick="dismissUnmapped(event, '{u['normalized_key']}')" title="Dismiss — this is its own item" aria-label="Dismiss">✕</button>
        </div>'''

    grouped = get_all_aliases()
    groups_html = ''
    for g_idx, (canonical, variants) in enumerate(grouped.items()):
        groups_html += render_group_html(g_idx, canonical, variants)

    return f'''<!DOCTYPE html>
    <html><head><title>Admin</title>
    <style>
      body {{ font-family: sans-serif; background: #f5f4f0; margin: 0; padding: 2rem; }}
      h1 {{ font-size: 1.4rem; margin-bottom: 0.5rem; }}
      .sub {{ color: #666; font-size: 13px; margin-bottom: 1.5rem; }}
      table {{ width: 100%; border-collapse: collapse; background: white; border-radius: 10px; overflow: hidden; box-shadow: 0 1px 4px rgba(0,0,0,0.1); }}
      th {{ background: #1a1916; color: white; padding: 10px 14px; text-align: left; font-size: 12px; text-transform: uppercase; letter-spacing: 0.05em; }}
      td {{ padding: 10px 14px; border-bottom: 1px solid #f0efe8; font-size: 13px; }}
      tr:last-child td {{ border-bottom: none; }}
      tr:hover td {{ background: #fafaf8; }}
      .nav {{ display: flex; gap: 12px; margin-bottom: 1.5rem; align-items: center; }}
      .btn {{ padding: 8px 16px; background: #1a1916; color: white; border: none; border-radius: 6px; cursor: pointer; font-size: 13px; text-decoration: none; display: inline-block; }}
      .msg {{ padding: 10px 14px; background: #dcfce7; color: #166534; border-radius: 6px; margin-bottom: 1rem; display: none; font-size: 13px; }}
      .tabs {{ display: flex; gap: 4px; margin-bottom: 1.5rem; border-bottom: 2px solid #e5e3da; }}
      .tab {{ padding: 8px 16px; cursor: pointer; font-size: 13px; font-weight: 600; color: #888; border-bottom: 2px solid transparent; margin-bottom: -2px; }}
      .tab.active {{ color: #1a1916; border-bottom-color: #1a1916; }}
      .panel {{ display: none; }}
      .panel.active {{ display: block; }}
      .search-box {{ width: 100%; padding: 10px 14px; border: 1px solid #ddd; border-radius: 8px; font-size: 13px; box-sizing: border-box; margin-bottom: 1.2rem; }}
      .section-label {{ font-size: 12px; font-weight: 700; text-transform: uppercase; letter-spacing: 0.04em; color: #888; margin: 0 0 8px; }}
      .unmapped-row {{ display: flex; align-items: center; gap: 8px; padding: 8px 12px; background: #fef3c7; border-radius: 6px; margin-bottom: 6px; font-size: 13px; }}
      .raw-sku {{ font-weight: 600; flex: 1; }}
      .seen-count {{ font-size: 11px; color: #888; white-space: nowrap; }}
      .hint {{ font-size: 12px; color: #999; margin: -4px 0 10px; }}
      .chip-pool {{ display: flex; flex-wrap: wrap; gap: 8px; min-height: 20px; }}
      .sku-chip {{ display: flex; align-items: center; gap: 6px; padding: 7px 10px; background: #fef3c7; border: 1px solid #f5d889; border-radius: 8px; font-size: 13px; cursor: pointer; user-select: none; }}
      .sku-chip.selected {{ background: #dcfce7; border-color: #166534; box-shadow: 0 0 0 1px #166534 inset; }}
      .sku-chip.selected .seen-count {{ color: #166534; }}
      .sku-chip:active {{ cursor: grabbing; }}
      .sku-chip.dragging {{ opacity: 0.4; }}
      .sku-chip .raw-sku {{ font-weight: 600; }}
      .sku-chip .seen-count {{ font-size: 10px; color: #92400e; background: rgba(255,255,255,0.5); padding: 1px 6px; border-radius: 10px; }}
      .chip-x {{ border: none; background: none; cursor: pointer; color: #92400e; font-size: 13px; padding: 0 2px; line-height: 1; opacity: 0.6; }}
      .chip-x:hover {{ opacity: 1; }}
      .staging-tray {{ border: 2px dashed #ccc8b8; border-radius: 10px; padding: 14px; margin-bottom: 1.2rem; background: #fafaf8; transition: background 0.15s, border-color 0.15s; }}
      .staging-tray.drag-over {{ background: #eef6ee; border-color: #166534; }}
      .tray-label {{ font-size: 12px; color: #999; margin: 0 0 8px; }}
      .tray-chips {{ display: flex; flex-wrap: wrap; gap: 8px; min-height: 24px; align-items: center; }}
      .tray-empty {{ font-size: 12px; color: #aaa; font-style: italic; }}
      .tray-chips .sku-chip {{ background: #dcfce7; border-color: #86efac; }}
      .tray-chips .sku-chip .seen-count {{ color: #166534; }}
      .tray-chips .chip-x {{ color: #166534; }}
      .tray-master-row {{ margin-top: 12px; padding-top: 12px; border-top: 1px solid #e5e3da; }}
      .tray-master-input-wrap {{ display: flex; align-items: center; gap: 8px; }}
      .tray-master-label {{ font-size: 13px; font-weight: 600; color: #555; }}
      .manual-map-box {{ border: 1px solid #e5e3da; border-radius: 10px; padding: 12px 14px; margin-bottom: 1.2rem; background: #fafaf8; }}
      .manual-map-input {{ padding: 7px 10px; border: 1px solid #ddd; border-radius: 6px; font-size: 13px; flex: 1; min-width: 0; }}
      #tray-master-input {{ flex: 1; max-width: 260px; padding: 7px 10px; border: 1px solid #ddd; border-radius: 6px; font-size: 13px; }}
      .master-match-hint {{ font-size: 12px; margin: 6px 0 0; padding: 5px 10px; border-radius: 6px; }}
      .master-match-hint.match {{ background: #dbeafe; color: #1e40af; }}
      .master-match-hint.nomatch {{ background: #f0efe8; color: #888; }}
      select {{ font-size: 12px; padding: 4px 6px; border-radius: 4px; border: 1px solid #ddd; max-width: 160px; }}
      .groups-grid {{ display: grid; grid-template-columns: repeat(3, 1fr); gap: 8px; align-items: start; }}
      .alias-group {{ display: flex; flex-direction: column; align-items: flex-start; gap: 6px; background: white; border: 1px solid #f0efe8; border-radius: 8px; margin-bottom: 0; padding: 8px 10px; font-size: 13px; min-width: 0; }}
      .alias-group .group-top-row {{ display: flex; align-items: center; gap: 6px; width: 100%; }}
      .alias-group.drag-over {{ outline: 2px solid #166534; outline-offset: -2px; }}
      .canonical-name {{ font-weight: 700; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; flex: 1; min-width: 0; }}
      .variant-chips {{ display: flex; flex-wrap: wrap; gap: 4px; width: 100%; }}
      .variant-chip {{ position: relative; display: inline-flex; align-items: center; max-width: 100%; padding: 4px 8px; background: #fafaf8; border: 1px solid #e5e3da; border-radius: 14px; font-size: 12px; color: #555; overflow: hidden; }}
      .variant-chip .raw-sku-text {{ overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }}
      .variant-x {{ border: none; background: none; cursor: pointer; color: #991b1b; font-size: 11px; padding: 0 0 0 5px; line-height: 1; opacity: 0; width: 0; overflow: hidden; transition: opacity 0.1s, width 0.1s; flex-shrink: 0; }}
      .variant-chip:hover .variant-x {{ opacity: 1; width: 12px; }}
      .add-here-btn {{ font-size: 11px; padding: 3px 8px; background: #1a1916; color: white; border: none; border-radius: 10px; cursor: pointer; opacity: 0.4; pointer-events: none; white-space: nowrap; flex-shrink: 0; }}
      .add-here-btn.armed {{ opacity: 1; pointer-events: auto; background: #166534; }}
      .rename-btn {{ font-size: 12px; padding: 2px 6px; background: none; color: #999; border: 1px solid #e5e3da; border-radius: 6px; cursor: pointer; flex-shrink: 0; line-height: 1.4; }}
      .rename-btn:hover {{ color: #1a1916; border-color: #bbb; background: #f5f4f0; }}
      .empty-note {{ color: #888; font-size: 13px; }}
    </style></head>
    <body>
      <div class="nav">
        <h1>⚙️ Admin</h1>
        <a href="/" class="btn">← Back to App</a>
        <a href="/admin/export-weights.csv" class="btn" style="background:#166534">⬇ Export legacy SKU weights (CSV)</a>
        <a href="/admin/pick-list-totals" class="btn" style="background:#1e40af">📊 Pick List Totals</a>
        <a href="/admin/logout" class="btn" style="background:#666">Logout</a>
      </div>
      <div id="msg" class="msg"></div>

      <div id="panel-aliases" class="panel active">
        <p class="sub">Duplicate Amazon listings (e.g. HF-P2Px3~, HF-P2Px3*) can be mapped to one canonical SKU. Nothing merges automatically — click SKUs below to select them, set the master SKU, then confirm.</p>
        <input type="text" class="search-box" id="alias-search" placeholder="Search SKU or canonical name..." oninput="filterAliases()">
        <datalist id="canonical-options">{datalist_html}</datalist>
        <script>window.knownCanonicals = {json.dumps(all_canonicals_for_options)};</script>

        <div id="staging-tray" class="staging-tray" ondragover="onTrayDragOver(event)" ondrop="onTrayDrop(event)" ondragleave="onTrayDragLeave(event)">
          <p class="tray-label">Selected SKUs (click chips below, or drag them here)</p>
          <div id="tray-chips" class="tray-chips"><span class="tray-empty">None selected yet</span></div>
          <div id="tray-master-row" class="tray-master-row" style="display:none">
            <div class="tray-master-input-wrap">
              <span class="tray-master-label">Master SKU:</span>
              <input type="text" id="tray-master-input" list="canonical-options" placeholder="e.g. HF-P2Px3" oninput="checkMasterMatch()">
              <button onclick="confirmTray()" style="padding:6px 14px;background:#166534;color:white;border:none;border-radius:6px;cursor:pointer;font-size:13px">Confirm group</button>
              <button onclick="clearTray()" style="padding:6px 10px;background:#888;color:white;border:none;border-radius:6px;cursor:pointer;font-size:13px">Clear</button>
            </div>
            <p id="master-match-hint" class="master-match-hint" style="display:none"></p>
          </div>
        </div>

        <div class="manual-map-box">
          <p class="tray-label">Manually map a SKU — for one you've already dismissed, or haven't seen yet</p>
          <div class="tray-master-input-wrap">
            <input type="text" id="manual-raw-input" class="manual-map-input" placeholder="Raw SKU (exact, e.g. BD6372-P4)">
            <input type="text" id="manual-canonical-input" class="manual-map-input" list="canonical-options" placeholder="Canonical SKU">
            <button onclick="manualMapSku()" style="padding:7px 14px;background:#166534;color:white;border:none;border-radius:6px;cursor:pointer;font-size:13px;flex-shrink:0">Map</button>
          </div>
        </div>

        <p class="section-label">Unmapped SKUs seen ({len(unmapped)})</p>
        <p class="hint">Click a SKU to select it (selected = green). Select 2+ that are the same product, set a master SKU above, then confirm. Click ✕ to dismiss a SKU as its own item.</p>
        <div id="unmapped-list" class="chip-pool" ondragover="onTrayDragOver(event)" ondrop="onPoolDrop(event)">
          {unmapped_html if unmapped else "<p class='empty-note'>No unmapped SKUs pending — process some batches to see new ones appear here.</p>"}
        </div>

        <p class="section-label" style="margin-top:1.5rem">Confirmed mappings ({len(grouped)} canonical SKU{'s' if len(grouped) != 1 else ''})</p>
        <div id="groups-list" class="groups-grid">
          {groups_html if grouped else "<p class='empty-note'>No confirmed mappings yet.</p>"}
        </div>
      </div>

      <script>
        function showMsg(text, ok=true) {{
          const m = document.getElementById('msg');
          m.textContent = text;
          m.style.display = 'block';
          m.style.background = ok ? '#dcfce7' : '#fee2e2';
          m.style.color = ok ? '#166534' : '#991b1b';
          setTimeout(() => m.style.display = 'none', 3000);
        }}
        (function restoreScroll() {{
          const y = sessionStorage.getItem('admin-scroll-y');
          if (y) {{ window.scrollTo(0, parseInt(y)); sessionStorage.removeItem('admin-scroll-y'); }}
        }})();
        function saveScrollAndReload() {{
          sessionStorage.setItem('admin-scroll-y', window.scrollY);
          location.reload();
        }}
        function filterAliases() {{
          const q = document.getElementById('alias-search').value.toLowerCase().trim();
          document.querySelectorAll('#unmapped-list .sku-chip').forEach(el => {{
            el.style.display = !q || el.dataset.search.includes(q) ? '' : 'none';
          }});
          document.querySelectorAll('#groups-list .alias-group').forEach(el => {{
            el.style.display = (!q || el.dataset.search.includes(q)) ? '' : 'none';
          }});
        }}
        // ── Selection tray (click-to-select, with drag-and-drop as a secondary option) ──
        let trayItems = {{}}; // key -> rawSku

        function toggleSelect(e, key, raw) {{
          if (e.target.closest('.chip-x')) return; // dismiss button handles its own click
          if (trayItems[key]) {{
            removeFromTray(key);
          }} else {{
            addToTray(key, raw);
          }}
        }}
        function onChipDragStart(e) {{
          const chip = e.target.closest('.sku-chip');
          e.dataTransfer.setData('text/plain', JSON.stringify({{ key: chip.dataset.key, raw: chip.dataset.raw }}));
          chip.classList.add('dragging');
        }}
        function onTrayDragOver(e) {{
          e.preventDefault();
          document.getElementById('staging-tray').classList.add('drag-over');
        }}
        function onTrayDragLeave(e) {{
          if (e.currentTarget === e.target) document.getElementById('staging-tray').classList.remove('drag-over');
        }}
        function onTrayDrop(e) {{
          e.preventDefault();
          document.getElementById('staging-tray').classList.remove('drag-over');
          const data = JSON.parse(e.dataTransfer.getData('text/plain'));
          addToTray(data.key, data.raw);
        }}
        function onPoolDrop(e) {{
          e.preventDefault();
          const data = JSON.parse(e.dataTransfer.getData('text/plain') || '{{}}');
          if (data.key && trayItems[data.key]) removeFromTray(data.key);
        }}
        function addToTray(key, raw) {{
          trayItems[key] = raw;
          const chip = document.getElementById('unmapped-' + key);
          if (chip) chip.classList.add('selected');
          renderTray();
        }}
        function removeFromTray(key) {{
          delete trayItems[key];
          const chip = document.getElementById('unmapped-' + key);
          if (chip) chip.classList.remove('selected');
          renderTray();
        }}
        function escapeHtml(s) {{
          const d = document.createElement('div');
          d.textContent = s;
          return d.innerHTML;
        }}
        function renderTray() {{
          const keys = Object.keys(trayItems);
          const trayChips = document.getElementById('tray-chips');
          const masterRow = document.getElementById('tray-master-row');
          trayChips.innerHTML = keys.length
            ? keys.map(k => `
              <div class="sku-chip selected" draggable="true" data-key="${{k}}" data-raw="${{escapeHtml(trayItems[k])}}" ondragstart="onChipDragStart(event)">
                <span class="raw-sku">${{escapeHtml(trayItems[k])}}</span>
                <button class="chip-x" onclick="removeFromTray('${{k}}')" title="Remove from selection" aria-label="Remove">✕</button>
              </div>`).join('')
            : '<span class="tray-empty">None selected yet</span>';
          masterRow.style.display = keys.length ? 'flex' : 'none';
          if (keys.length && !document.getElementById('tray-master-input').value) {{
            document.getElementById('tray-master-input').value = trayItems[keys[0]];
          }}
          updateArmedButtons();
          checkMasterMatch();
        }}
        function clearTray() {{
          Object.keys(trayItems).forEach(k => {{
            const chip = document.getElementById('unmapped-' + k);
            if (chip) chip.classList.remove('selected');
          }});
          trayItems = {{}};
          document.getElementById('tray-master-input').value = '';
          renderTray();
          checkMasterMatch();
        }}
        function checkMasterMatch() {{
          const val = document.getElementById('tray-master-input').value.trim();
          const hint = document.getElementById('master-match-hint');
          if (!val) {{ hint.style.display = 'none'; return; }}
          const known = window.knownCanonicals || [];
          const exact = known.find(c => c.toLowerCase() === val.toLowerCase());
          if (exact) {{
            hint.textContent = exact === val
              ? 'Will add to existing group "' + exact + '"'
              : 'Will merge into existing group "' + exact + '" (matched, ignoring letter case)';
            hint.className = 'master-match-hint match';
            hint.style.display = 'block';
          }} else {{
            hint.textContent = 'New canonical SKU — no existing group matches "' + val + '"';
            hint.className = 'master-match-hint nomatch';
            hint.style.display = 'block';
          }}
        }}
        async function confirmTray() {{
          const master = document.getElementById('tray-master-input').value.trim();
          const keys = Object.keys(trayItems);
          if (!master) {{ showMsg('✗ Enter a master SKU first', false); return; }}
          if (!keys.length) {{ showMsg('✗ Select at least one SKU first', false); return; }}
          await mapKeysToCanonical(keys, master);
          clearTray();
        }}
        async function mapKeysToCanonical(keys, master) {{
          let okCount = 0;
          let lastFragment = null;
          let resolvedCanonical = master;
          let mergedNotice = false;
          for (const key of keys) {{
            const chip = document.getElementById('unmapped-' + key);
            const raw = trayItems[key] || (chip ? chip.dataset.raw : null);
            if (!raw) continue;
            const res = await fetch('/admin/confirm-alias', {{
              method: 'POST',
              headers: {{'Content-Type': 'application/json'}},
              body: JSON.stringify({{raw_sku: raw, canonical_sku: master}})
            }});
            const data = await res.json();
            if (data.ok) {{
              okCount++;
              lastFragment = data.fragment;
              resolvedCanonical = data.canonical_sku;
              if (data.merged_into_existing) mergedNotice = true;
              if (chip) chip.remove();
            }}
          }}
          if (okCount !== keys.length) {{
            showMsg('✗ Mapped ' + okCount + '/' + keys.length + ' — check and retry', false);
          }} else if (mergedNotice) {{
            showMsg('✓ Mapped ' + okCount + ' SKU' + (okCount !== 1 ? 's' : '') + ' → existing group "' + resolvedCanonical + '" (matched an existing canonical SKU)');
          }} else {{
            showMsg('✓ Mapped ' + okCount + ' SKU' + (okCount !== 1 ? 's' : '') + ' → ' + resolvedCanonical);
          }}
          if (lastFragment) patchGroupFragment(resolvedCanonical, lastFragment);
          updateUnmappedCount();
        }}
        async function manualMapSku() {{
          const rawInput = document.getElementById('manual-raw-input');
          const canonicalInput = document.getElementById('manual-canonical-input');
          const raw = rawInput.value.trim();
          const canonical = canonicalInput.value.trim();
          if (!raw || !canonical) {{ showMsg('✗ Enter both a raw SKU and a canonical SKU', false); return; }}
          const res = await fetch('/admin/confirm-alias', {{
            method: 'POST',
            headers: {{'Content-Type': 'application/json'}},
            body: JSON.stringify({{raw_sku: raw, canonical_sku: canonical}})
          }});
          const data = await res.json();
          if (data.ok) {{
            patchGroupFragment(data.canonical_sku, data.fragment);
            // in case it was still sitting (undismissed) in the unmapped queue, clear that chip too
            const chip = Array.from(document.querySelectorAll('#unmapped-list .sku-chip')).find(c => c.dataset.raw === raw);
            if (chip) chip.remove();
            updateUnmappedCount();
            rawInput.value = ''; canonicalInput.value = '';
            if (data.merged_into_existing) {{
              showMsg('✓ Mapped "' + raw + '" → existing group "' + data.canonical_sku + '"');
            }} else {{
              showMsg('✓ Mapped "' + raw + '" → ' + data.canonical_sku);
            }}
          }} else showMsg('✗ Error: ' + data.error, false);
        }}
        async function renameCanonical(e, btn) {{
          e.preventDefault();
          e.stopPropagation();
          const groupEl = btn.closest('.alias-group');
          const oldCanonical = groupEl.dataset.canonical;
          const newCanonical = prompt('Rename "' + oldCanonical + '" to:', oldCanonical);
          if (!newCanonical || newCanonical.trim() === '' || newCanonical.trim() === oldCanonical) return;
          const res = await fetch('/admin/rename-canonical', {{
            method: 'POST',
            headers: {{'Content-Type': 'application/json'}},
            body: JSON.stringify({{old_canonical: oldCanonical, new_canonical: newCanonical.trim()}})
          }});
          const data = await res.json();
          if (data.ok) {{
            groupEl.remove();
            patchGroupFragment(data.canonical_sku, data.fragment);
            if (data.merged_into_existing) {{
              showMsg('✓ Renamed → merged into existing group "' + data.canonical_sku + '"');
            }} else {{
              showMsg('✓ Renamed to "' + data.canonical_sku + '"');
            }}
          }} else showMsg('✗ Error: ' + data.error, false);
        }}
        function patchGroupFragment(canonical, fragmentHtml) {{
          const groupsList = document.getElementById('groups-list');
          const emptyNote = groupsList.querySelector('.empty-note');
          if (emptyNote) emptyNote.remove();
          const existing = Array.from(groupsList.querySelectorAll('.alias-group')).find(
            g => (g.dataset.canonical || '').toLowerCase() === canonical.toLowerCase());
          const temp = document.createElement('div');
          temp.innerHTML = fragmentHtml.trim();
          const newGroupEl = temp.firstElementChild;
          if (existing) {{
            existing.replaceWith(newGroupEl);
          }} else {{
            groupsList.appendChild(newGroupEl);
          }}
          if (!(window.knownCanonicals || []).some(c => c.toLowerCase() === canonical.toLowerCase())) {{
            window.knownCanonicals = (window.knownCanonicals || []).concat(canonical);
            const dl = document.getElementById('canonical-options');
            const opt = document.createElement('option');
            opt.value = canonical;
            dl.appendChild(opt);
          }}
          updateArmedButtons();
          const groupCount = groupsList.querySelectorAll('.alias-group').length;
          const allLabels = document.querySelectorAll('.section-label');
          if (allLabels[1]) allLabels[1].textContent = 'Confirmed mappings (' + groupCount + ' canonical SKU' + (groupCount !== 1 ? 's' : '') + ')';
        }}
        function updateUnmappedCount() {{
          const remaining = document.querySelectorAll('#unmapped-list .sku-chip').length;
          const allLabels = document.querySelectorAll('.section-label');
          if (allLabels[0]) allLabels[0].textContent = 'Unmapped SKUs seen (' + remaining + ')';
          if (!remaining) {{
            document.getElementById('unmapped-list').innerHTML =
              "<p class='empty-note'>No unmapped SKUs pending — process some batches to see new ones appear here.</p>";
          }}
        }}
        function onGroupDragOver(e) {{
          e.preventDefault();
          e.currentTarget.classList.add('drag-over');
        }}
        function onGroupDragLeave(e) {{
          if (e.currentTarget === e.target) e.currentTarget.classList.remove('drag-over');
        }}
        async function onGroupDrop(e, groupEl) {{
          e.preventDefault();
          groupEl.classList.remove('drag-over');
          const data = JSON.parse(e.dataTransfer.getData('text/plain') || '{{}}');
          if (!data.key) return;
          const master = groupEl.dataset.canonical;
          if (trayItems[data.key]) delete trayItems[data.key];
          renderTray();
          await mapKeysToCanonical([data.key], master);
        }}
        async function addSelectedToGroup(e, btn) {{
          e.preventDefault();
          e.stopPropagation();
          const keys = Object.keys(trayItems);
          if (!keys.length) return; // button is inert (not armed) with nothing selected
          const groupEl = btn.closest('.alias-group');
          const master = groupEl.dataset.canonical;
          await mapKeysToCanonical(keys, master);
          clearTray();
        }}
        function updateArmedButtons() {{
          const armed = Object.keys(trayItems).length > 0;
          document.querySelectorAll('.add-here-btn').forEach(b => b.classList.toggle('armed', armed));
        }}
        async function dismissUnmapped(e, key) {{
          e.stopPropagation();
          const res = await fetch('/admin/dismiss-unmapped', {{
            method: 'POST',
            headers: {{'Content-Type': 'application/json'}},
            body: JSON.stringify({{normalized_key: key}})
          }});
          const data = await res.json();
          if (data.ok) {{
            document.getElementById('unmapped-' + key).remove();
            if (trayItems[key]) {{ delete trayItems[key]; renderTray(); }}
            showMsg('✓ Dismissed — won\\'t ask again');
          }} else showMsg('✗ Error: ' + data.error, false);
        }}
        async function deleteAlias(id, btn) {{
          const chip = btn.closest('.variant-chip');
          const rawSku = chip.dataset.sku;
          if (!confirm('Remove mapping for ' + rawSku + '? It will print as-is next time and be re-queued as unmapped.')) return;
          const res = await fetch('/admin/delete-alias', {{
            method: 'POST',
            headers: {{'Content-Type': 'application/json'}},
            body: JSON.stringify({{id}})
          }});
          const data = await res.json();
          if (data.ok) {{
            const group = chip.closest('.alias-group');
            chip.remove();
            // If that was the last variant in the group, remove the whole group card
            if (group && !group.querySelector('.variant-chip')) {{
              group.remove();
              const groupsList = document.getElementById('groups-list');
              if (!groupsList.querySelector('.alias-group')) {{
                groupsList.innerHTML = "<p class='empty-note'>No confirmed mappings yet.</p>";
              }}
              const groupCount = groupsList.querySelectorAll('.alias-group').length;
              const allLabels = document.querySelectorAll('.section-label');
              if (allLabels[1]) allLabels[1].textContent = 'Confirmed mappings (' + groupCount + ' canonical SKU' + (groupCount !== 1 ? 's' : '') + ')';
            }}
            showMsg('✓ Removed mapping for ' + rawSku);
          }} else showMsg('✗ Error: ' + data.error, false);
        }}
      </script>
    </body></html>'''

@app.route('/admin/rename-canonical', methods=['POST'])
@admin_required
def admin_rename_canonical():
    data = request.json
    old_canonical = data.get('old_canonical')
    new_canonical = (data.get('new_canonical') or '').strip()
    if not old_canonical or not new_canonical:
        return jsonify({'ok': False, 'error': 'Missing old_canonical or new_canonical'})
    if new_canonical == old_canonical:
        return jsonify({'ok': False, 'error': 'That is already the current name'})
    existing = find_existing_canonical(new_canonical)
    resolved_canonical = existing if (existing and existing != old_canonical) else new_canonical
    ok = rename_canonical_sku(old_canonical, new_canonical)
    if not ok:
        return jsonify({'ok': False, 'error': 'Could not rename'})
    variants = get_alias_variants_for_canonical(resolved_canonical)
    all_canonicals = sorted(get_all_aliases().keys())
    g_idx = all_canonicals.index(resolved_canonical) if resolved_canonical in all_canonicals else len(all_canonicals)
    fragment = render_group_html(g_idx, resolved_canonical, variants)
    merged_into_existing = bool(existing) and existing != old_canonical
    return jsonify({
        'ok': True, 'canonical_sku': resolved_canonical, 'fragment': fragment,
        'merged_into_existing': merged_into_existing
    })

@app.route('/admin/confirm-alias', methods=['POST'])
@admin_required
def admin_confirm_alias():
    data = request.json
    raw_sku = data.get('raw_sku')
    canonical_sku = data.get('canonical_sku')
    if not raw_sku or not canonical_sku:
        return jsonify({'ok': False, 'error': 'Missing raw_sku or canonical_sku'})
    existing = find_existing_canonical(canonical_sku)
    resolved_canonical = existing or canonical_sku
    ok = confirm_sku_alias(raw_sku, canonical_sku)
    if not ok:
        return jsonify({'ok': False, 'error': 'Could not save mapping'})
    variants = get_alias_variants_for_canonical(resolved_canonical)
    all_canonicals = sorted(get_all_aliases().keys())
    g_idx = all_canonicals.index(resolved_canonical) if resolved_canonical in all_canonicals else len(all_canonicals)
    fragment = render_group_html(g_idx, resolved_canonical, variants)
    merged_into_existing = bool(existing) and existing != canonical_sku
    return jsonify({
        'ok': True, 'canonical_sku': resolved_canonical, 'fragment': fragment,
        'variant_count': len(variants), 'merged_into_existing': merged_into_existing
    })

@app.route('/admin/dismiss-unmapped', methods=['POST'])
@admin_required
def admin_dismiss_unmapped():
    data = request.json
    normalized_key = data.get('normalized_key')
    if not normalized_key:
        return jsonify({'ok': False, 'error': 'Missing normalized_key'})
    ok = dismiss_unmapped_sku(normalized_key)
    return jsonify({'ok': ok})

@app.route('/admin/delete-alias', methods=['POST'])
@admin_required
def admin_delete_alias():
    data = request.json
    alias_id = data.get('id')
    if not alias_id:
        return jsonify({'ok': False, 'error': 'Missing id'})
    ok = delete_sku_alias(alias_id)
    return jsonify({'ok': ok})


# ── SHOPIFY → EVRI CONVERTER ─────────────────────────────────────────────────

def parse_shopify_csv(file_data):
    """Parse a Shopify orders export CSV and group rows by order.
    Shopify puts one row per line-item, so a single order with 3 items has 3 rows.
    Returns a list of order dicts, each with aggregated line items.
    """
    text = file_data.decode('utf-8-sig')
    reader = csv.DictReader(io.StringIO(text))
    orders = {}  # keyed by Name (order number)

    for row in reader:
        order_name = (row.get('Name') or '').strip()
        if not order_name:
            continue

        # Skip cancelled orders
        if row.get('Cancelled at', '').strip():
            continue

        # Skip already-fulfilled orders if user wants only unfulfilled
        # (we include all non-cancelled for now — user can filter)

        if order_name not in orders:
            orders[order_name] = {
                'name': order_name,
                'email': (row.get('Email') or '').strip(),
                'total': (row.get('Total') or '0').strip(),
                'shipping_name': (row.get('Shipping Name') or '').strip(),
                'shipping_address1': (row.get('Shipping Address1') or '').strip(),
                'shipping_address2': (row.get('Shipping Address2') or '').strip(),
                'shipping_company': (row.get('Shipping Company') or '').strip(),
                'shipping_city': (row.get('Shipping City') or '').strip(),
                'shipping_zip': (row.get('Shipping Zip') or '').strip(),
                'shipping_province': (row.get('Shipping Province') or '').strip(),
                'shipping_country': (row.get('Shipping Country') or row.get('Shipping Country Code') or '').strip(),
                'shipping_phone': (row.get('Shipping Phone') or row.get('Phone') or '').strip(),
                'fulfillment_status': (row.get('Fulfillment Status') or '').strip().lower(),
                'financial_status': (row.get('Financial Status') or '').strip().lower(),
                'line_items': []
            }

        # Add this line item
        qty = 1
        try:
            qty = int(float(row.get('Lineitem quantity', '1').strip() or '1'))
        except (ValueError, TypeError):
            qty = 1

        li = {
            'name': (row.get('Lineitem name') or '').strip(),
            'sku': (row.get('Lineitem sku') or '').strip(),
            'price': (row.get('Lineitem price') or '0').strip(),
            'quantity': qty,
        }
        orders[order_name]['line_items'].append(li)

    return list(orders.values())


def shopify_to_evri_rows(orders):
    """Convert parsed Shopify orders to Evri CSV rows.
    Returns (evri_rows, zone_b_orders, missing_skus, stats).
    """
    dims_map = get_sku_dimensions_map()

    evri_rows = []
    zone_b_orders = []
    missing_skus = {}
    stats = {'total': len(orders), 'converted': 0, 'zone_b': 0,
             'unfulfilled': 0, 'fulfilled_skipped': 0,
             'dims_from_db': 0, 'dims_missing': 0}

    for order in orders:
        order_name = order['name']

        # Address fields
        name = order['shipping_name']
        if not name:
            continue  # no shipping address — skip

        company = order['shipping_company']
        prop, street = split_address(order['shipping_address1'], order['shipping_address2'])
        if company:
            prop = company + ', ' + prop if prop else company

        city = order['shipping_city']
        county = order['shipping_province']
        postcode = order['shipping_zip']
        phone = order['shipping_phone']
        email = order['email']

        # Normalise country
        country_raw = order['shipping_country'].upper()
        country = 'GB'
        if country_raw in ('GBR', 'UK', 'GB', 'UNITED KINGDOM', 'GREAT BRITAIN'):
            country = 'GB'
        elif country_raw:
            country = country_raw[:2]

        # Zone B check
        flagged, reason = is_out_of_area(postcode)
        if flagged:
            zone_b_orders.append({
                'order': order_name, 'name': name,
                'postcode': postcode, 'reason': reason
            })
            stats['zone_b'] += 1

        # Track fulfillment
        if order['fulfillment_status'] == 'unfulfilled' or not order['fulfillment_status']:
            stats['unfulfilled'] += 1

        # Build one Evri row per line-item unit
        for li in order['line_items']:
            sku = li['sku']

            # Weight & dims from DB
            weight_kg = ''
            length_cm = ''
            width_cm = ''
            height_cm = ''
            if sku and sku in dims_map:
                d = dims_map[sku]
                weight_kg = d.get('weight', '')
                length_cm = d.get('length', '')
                width_cm = d.get('width', '')
                height_cm = d.get('height', '')
                stats['dims_from_db'] += 1
            else:
                stats['dims_missing'] += 1
                if sku and sku not in missing_skus:
                    missing_skus[sku] = (li['name'] or '')[:60]

            for _ in range(li['quantity']):
                evri_row = {
                    'Item Name': (li['name'] or f'Order {order_name}')[:80],
                    'Value': li['price'],
                    'Weight': weight_kg,
                    'Length': length_cm,
                    'Width': width_cm,
                    'Height': height_cm,
                    'Name': name,
                    'Property': prop,
                    'Street': street,
                    'Town': city,
                    'County': county,
                    'PostCode': postcode,
                    'Country': country,
                    'Telephone': phone,
                    'Reference': order_name,
                    'SKU': sku,
                    'Quantity': 1,
                    'Email': email,
                }
                evri_rows.append(evri_row)

            stats['converted'] += li['quantity']

    return evri_rows, zone_b_orders, missing_skus, stats


@app.route('/csv-converter')
def csv_converter_page():
    return render_template('csv_converter.html')


@app.route('/convert-shopify', methods=['POST'])
def convert_shopify():
    """Accept a Shopify orders export CSV and return an Evri bulk-upload CSV."""
    uploaded = request.files.getlist('files') or request.files.getlist('file')
    if not uploaded:
        return jsonify({'error': 'No file uploaded'}), 400

    filter_unfulfilled = request.form.get('filter_unfulfilled', 'true') == 'true'

    all_evri_rows = []
    all_zone_b = []
    all_stats = {'total': 0, 'converted': 0, 'zone_b': 0, 'files': 0,
                 'unfulfilled': 0, 'fulfilled_skipped': 0}

    for f in uploaded:
        if not f.filename.lower().endswith('.csv'):
            continue
        file_data = f.read()
        try:
            orders = parse_shopify_csv(file_data)
        except Exception as e:
            return jsonify({'error': f'Error parsing {f.filename}: {str(e)}'}), 400

        # Optionally filter to only unfulfilled orders
        if filter_unfulfilled:
            original_count = len(orders)
            orders = [o for o in orders if o['fulfillment_status'] in ('unfulfilled', 'pending', '')]
            all_stats['fulfilled_skipped'] = all_stats.get('fulfilled_skipped', 0) + (original_count - len(orders))

        evri_rows, zone_b, missing, stats = shopify_to_evri_rows(orders)
        all_evri_rows.extend(evri_rows)
        all_zone_b.extend(zone_b)
        all_stats['total'] += stats['total']
        all_stats['converted'] += stats['converted']
        all_stats['zone_b'] += stats['zone_b']
        all_stats['unfulfilled'] += stats.get('unfulfilled', 0)
        all_stats['files'] += 1
        all_stats.setdefault('missing_skus', {}).update(missing)
        all_stats['dims_from_db'] = all_stats.get('dims_from_db', 0) + stats.get('dims_from_db', 0)
        all_stats['dims_missing'] = all_stats.get('dims_missing', 0) + stats.get('dims_missing', 0)

    if not all_evri_rows:
        return jsonify({
            'error': 'No orders to convert',
            'zone_b': all_zone_b,
            'stats': all_stats
        }), 400

    # Generate the Evri CSV
    output = io.StringIO()
    fieldnames = ['Item Name', 'Value', 'Weight', 'Length', 'Width', 'Height',
                  'Name', 'Property', 'Street', 'Town', 'County', 'PostCode',
                  'Country', 'Telephone', 'Reference', 'SKU', 'Quantity', 'Email']
    writer = csv.DictWriter(output, fieldnames=fieldnames)
    writer.writeheader()
    writer.writerows(all_evri_rows)
    csv_bytes = output.getvalue().encode('utf-8')

    job_id = str(uuid.uuid4())[:8]
    with jobs_lock:
        jobs[job_id] = {
            'status': 'done',
            'type': 'shopify_convert',
            'csv_data': csv_bytes,
            'filename': f'evri_shopify_{datetime.now().strftime("%Y%m%d_%H%M")}.csv'
        }

    return jsonify({
        'job_id': job_id,
        'stats': {
            'total_orders': all_stats['total'],
            'converted_rows': all_stats['converted'],
            'zone_b': all_stats['zone_b'],
            'files_processed': all_stats['files'],
            'unfulfilled': all_stats.get('unfulfilled', 0),
            'fulfilled_skipped': all_stats.get('fulfilled_skipped', 0),
            'dims_from_db': all_stats.get('dims_from_db', 0),
            'dims_missing': all_stats.get('dims_missing', 0),
        },
        'zone_b': all_zone_b,
        'missing_skus': all_stats.get('missing_skus', {})
    })


@app.route('/download-shopify-csv/<job_id>')
def download_shopify_csv(job_id):
    """Serve the generated Shopify→Evri CSV."""
    with jobs_lock:
        job = jobs.get(job_id)
    if not job or job.get('type') != 'shopify_convert':
        return 'Not found', 404
    return send_file(
        io.BytesIO(job['csv_data']),
        mimetype='text/csv',
        as_attachment=True,
        download_name=job.get('filename', 'evri_shopify.csv')
    )


# ── AMAZON (LINNWORKS) → EVRI CONVERTER ──────────────────────────────────────

def parse_amazon_csv(file_data):
    """Parse a Linnworks / channel-manager Amazon orders export CSV.
    Groups rows by order number (multiple line items per order).
    Returns a list of order dicts with aggregated line items.
    """
    text = file_data.decode('utf-8-sig')
    reader = csv.DictReader(io.StringIO(text))
    orders = {}

    for row in reader:
        order_num = (row.get('number') or '').strip()
        if not order_num:
            continue

        # Skip cancelled
        if row.get('cancelled_at', '').strip():
            continue

        status = (row.get('status') or '').strip().lower()

        if order_num not in orders:
            # Name
            first = (row.get('shipping_address_first_name') or '').strip()
            last = (row.get('shipping_address_last_name') or '').strip()

            # Phone — try shipping first, then billing, then customer
            phone = (row.get('shipping_address_phone') or
                     row.get('billing_address_phone') or
                     row.get('customer_phone') or
                     row.get('customer_mobile') or '').strip()

            orders[order_num] = {
                'number': order_num,
                'name': f"{first} {last}".strip(),
                'email': (row.get('customer_email') or '').strip(),
                'company': (row.get('shipping_address_company') or '').strip(),
                'address1': (row.get('shipping_address_address1') or '').strip(),
                'address2': (row.get('shipping_address_address2') or '').strip(),
                'city': (row.get('shipping_address_city') or '').strip(),
                'state': (row.get('shipping_address_state') or '').strip(),
                'postcode': (row.get('shipping_address_zip') or '').strip(),
                'country': (row.get('shipping_address_country') or '').strip(),
                'phone': phone,
                'status': status,
                'total': (row.get('total_price') or '0').strip(),
                'line_items': []
            }

        qty = 1
        try:
            qty = int(float(row.get('quantity', '1').strip() or '1'))
        except (ValueError, TypeError):
            qty = 1

        orders[order_num]['line_items'].append({
            'name': (row.get('product_title') or '').strip(),
            'sku': (row.get('sku') or '').strip(),
            'price': (row.get('price_per_unit') or '0').strip(),
            'quantity': qty,
            'variant': (row.get('variant_title') or '').strip(),
        })

    return list(orders.values())


def amazon_to_evri_rows(orders):
    """Convert parsed Amazon/Linnworks orders to Evri CSV rows."""
    dims_map = get_sku_dimensions_map()

    evri_rows = []
    zone_b_orders = []
    missing_skus = {}
    stats = {'total': len(orders), 'converted': 0, 'zone_b': 0,
             'awaiting': 0, 'dims_from_db': 0, 'dims_missing': 0}

    for order in orders:
        order_num = order['number']
        name = order['name']
        if not name:
            continue

        company = order['company']
        prop, street = split_address(order['address1'], order['address2'])
        if company:
            prop = company + ', ' + prop if prop else company

        city = order['city']
        county = order['state']
        postcode = order['postcode']
        phone = order['phone']

        # Skip marketplace proxy emails
        email_raw = order['email']
        email = '' if '@marketplace.amazon' in email_raw else email_raw

        # Country
        country_raw = order['country'].upper()
        country = 'GB'
        if country_raw in ('GBR', 'UK', 'GB', 'UNITED KINGDOM', 'GREAT BRITAIN'):
            country = 'GB'
        elif country_raw:
            country = country_raw[:2]

        # Zone B
        flagged, reason = is_out_of_area(postcode)
        if flagged:
            zone_b_orders.append({
                'order': order_num, 'name': name,
                'postcode': postcode, 'reason': reason
            })
            stats['zone_b'] += 1

        if order['status'] == 'awaiting_fulfillment':
            stats['awaiting'] += 1

        for li in order['line_items']:
            sku = li['sku']
            weight_kg = ''
            length_cm = ''
            width_cm = ''
            height_cm = ''
            if sku and sku in dims_map:
                d = dims_map[sku]
                weight_kg = d.get('weight', '')
                length_cm = d.get('length', '')
                width_cm = d.get('width', '')
                height_cm = d.get('height', '')
                stats['dims_from_db'] += 1
            else:
                stats['dims_missing'] += 1
                if sku and sku not in missing_skus:
                    missing_skus[sku] = (li['name'] or '')[:60]

            item_name = li['name']
            if li['variant']:
                item_name = f"{item_name} - {li['variant']}"

            for _ in range(li['quantity']):
                evri_rows.append({
                    'Item Name': (item_name or f'Order {order_num}')[:80],
                    'Value': li['price'],
                    'Weight': weight_kg,
                    'Length': length_cm,
                    'Width': width_cm,
                    'Height': height_cm,
                    'Name': name,
                    'Property': prop,
                    'Street': street,
                    'Town': city,
                    'County': county,
                    'PostCode': postcode,
                    'Country': country,
                    'Telephone': phone,
                    'Reference': order_num,
                    'SKU': sku,
                    'Quantity': 1,
                    'Email': email,
                })

            stats['converted'] += li['quantity']

    return evri_rows, zone_b_orders, missing_skus, stats


@app.route('/convert-amazon', methods=['POST'])
def convert_amazon():
    """Accept a Linnworks/channel-manager Amazon orders CSV and return Evri CSV."""
    uploaded = request.files.getlist('files') or request.files.getlist('file')
    if not uploaded:
        return jsonify({'error': 'No file uploaded'}), 400

    filter_awaiting = request.form.get('filter_unfulfilled', 'true') == 'true'

    all_evri_rows = []
    all_zone_b = []
    all_stats = {'total': 0, 'converted': 0, 'zone_b': 0, 'files': 0,
                 'awaiting': 0, 'fulfilled_skipped': 0}

    for f in uploaded:
        if not f.filename.lower().endswith('.csv'):
            continue
        file_data = f.read()
        try:
            orders = parse_amazon_csv(file_data)
        except Exception as e:
            return jsonify({'error': f'Error parsing {f.filename}: {str(e)}'}), 400

        if filter_awaiting:
            original_count = len(orders)
            orders = [o for o in orders if o['status'] in ('awaiting_fulfillment', 'awaiting_shipment')]
            all_stats['fulfilled_skipped'] = all_stats.get('fulfilled_skipped', 0) + (original_count - len(orders))

        evri_rows, zone_b, missing, stats = amazon_to_evri_rows(orders)
        all_evri_rows.extend(evri_rows)
        all_zone_b.extend(zone_b)
        all_stats['total'] += stats['total']
        all_stats['converted'] += stats['converted']
        all_stats['zone_b'] += stats['zone_b']
        all_stats['awaiting'] += stats.get('awaiting', 0)
        all_stats['files'] += 1
        all_stats.setdefault('missing_skus', {}).update(missing)
        all_stats['dims_from_db'] = all_stats.get('dims_from_db', 0) + stats.get('dims_from_db', 0)
        all_stats['dims_missing'] = all_stats.get('dims_missing', 0) + stats.get('dims_missing', 0)

    if not all_evri_rows:
        return jsonify({
            'error': 'No orders to convert',
            'zone_b': all_zone_b,
            'stats': all_stats
        }), 400

    output = io.StringIO()
    fieldnames = ['Item Name', 'Value', 'Weight', 'Length', 'Width', 'Height',
                  'Name', 'Property', 'Street', 'Town', 'County', 'PostCode',
                  'Country', 'Telephone', 'Reference', 'SKU', 'Quantity', 'Email']
    writer = csv.DictWriter(output, fieldnames=fieldnames)
    writer.writeheader()
    writer.writerows(all_evri_rows)
    csv_bytes = output.getvalue().encode('utf-8')

    job_id = str(uuid.uuid4())[:8]
    with jobs_lock:
        jobs[job_id] = {
            'status': 'done',
            'type': 'amazon_convert',
            'csv_data': csv_bytes,
            'filename': f'evri_amazon_{datetime.now().strftime("%Y%m%d_%H%M")}.csv'
        }

    return jsonify({
        'job_id': job_id,
        'stats': {
            'total_orders': all_stats['total'],
            'converted_rows': all_stats['converted'],
            'zone_b': all_stats['zone_b'],
            'files_processed': all_stats['files'],
            'awaiting': all_stats.get('awaiting', 0),
            'fulfilled_skipped': all_stats.get('fulfilled_skipped', 0),
            'dims_from_db': all_stats.get('dims_from_db', 0),
            'dims_missing': all_stats.get('dims_missing', 0),
        },
        'zone_b': all_zone_b,
        'missing_skus': all_stats.get('missing_skus', {})
    })


@app.route('/download-amazon-csv/<job_id>')
def download_amazon_csv(job_id):
    """Serve the generated Amazon→Evri CSV."""
    with jobs_lock:
        job = jobs.get(job_id)
    if not job or job.get('type') != 'amazon_convert':
        return 'Not found', 404
    return send_file(
        io.BytesIO(job['csv_data']),
        mimetype='text/csv',
        as_attachment=True,
        download_name=job.get('filename', 'evri_amazon.csv')
    )


if __name__ == '__main__':
    init_db()
    port = int(os.environ.get('PORT', 5000))
    print("\n  Label Merger running at http://localhost:" + str(port) + "\n")
    app.run(debug=False, host='0.0.0.0', port=port)
