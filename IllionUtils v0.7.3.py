"""
=============================================================================
 IllionUtils (v0.7.3) — Video Fractal & Iteration Suite
 Vibe coded by RaxiTheFloof, Jinic-2K8 & NewFall
=============================================================================
 Features:
   1. Visual Layering Mode - Interactive grid with bypassable sliders, presets,
      and dynamic tile customizer.
   2. Auto-Brightness / Normalize RGB - Auto-boosts video colors to 100% peak
      brightness per iteration without fading to black.
   3. Python Formula & Script Engine - Injects total_frames, fps, and duration
      directly into get_tile(...); redirects print() to live console logs.
   4. Custom Tab Header - Modes on the left with a purple border & solid arrow '▶';
      Audio FX and Iteration settings tabs right-aligned on the opposite side.
   5. Frame-Accurate Speeding & Omega - Mathematical precision with Standard
      (Zeno 2x-start) and Long (doubling) Omega variants.
   6. Multi-Iteration Progress Bar - Consistent progress across all iterations.
   7. Real-time FFmpeg Logging - Stream live FFmpeg progress during renders/merges.
   8. Low-RAM Engine - Pipe-streamed processing with minimal memory footprint.
   9. Math Operator Support - Type fractions or equations directly into entry boxes
      (Unlimited floating point precision, e.g. 4/3 -> 1.3333333333333333).
  10. Trim Base Duration & Sample Trim - Perfect sample cuts at custom duration.
  11. Tile Repeats & [0 1] Invert Sequences - Pitch-accurate audio looping and
      alternating color-invert cycles.
  12. Tile Master Duration - Pick specific tiles to force-end the overall video.
  13. Uncapped Inspector Inputs - Free numeric inputs (e.g. x32.7422) with at most
      4 decimals; visual thumb clamps without overriding entry text or tile data.
  14. DC Offset Removal - Automatically center audio waveforms to absolute zero.
  15. Merge Counter Overlay - Stamps a power-of-base counter on each iteration of the merged
      compilation (2x2: 1, 4, 16... | 3x3: 1, 9, 81...). Custom font, 7 anchor positions,
      never leaves the frame, steps its size down every few iterations, and switches to
      Illion names (e.g. "1.18 Sextillion") past a digit limit.
  16. Crash-Safe Iterations & Resume - Every finished iteration is kept in a work folder
      (<output>/_illion_work_<name>_<mode>). If a render or merge dies, press START RENDER
      again and it detects the finished iterations and continues instead of re-rendering.
  17. Merge Existing Iterations - Point it at any folder of iteration files (iter_5_pure.mp4,
      name_layering_iter5.mp4 ...); it detects them, sorts them, reports gaps and merges.
  18. Scalable Merge - 100+ iteration merges no longer open hundreds of ffmpeg inputs at once
      (that is what crashed v6). Counters are stamped per segment, then joined; ffmpeg's real
      error text is now shown instead of a giant command dump.
  19. Sub-Bass Cut (0-20 Hz high-pass) - Removes the rumble DC offsets leave behind.
  20. Auto-Boost Quiet Audio (mixer) - Lifts audio that came out too quiet toward a target
      loudness with a soft limiter so it gets loud without harsh clipping.
  21. Rubber Band audio method ("Filmora-style") - Pitch-preserving speed with Rubber Band's
      classic real-time engine, the engine found in Filmora 10 (AudioPlugins\\pitch_shifter.dll).
      On a calibration clip it matches Filmora's single-pass output (same amplitude wobble on
      pure tones, same level profile). Iterated, it produces the same FAMILY of ghost tone
      (roughly 430-620 Hz, near D#5); the exact note and how it evolves past ~300
      iterations depend on small details, so treat it as "very close", not bit-identical.
      Filmora start delay (~79 ms) is applied PER ITERATION ([x2 sample + 79 ms][x2 sample + 79 ms]),
      with a choice of start fill: silence / repeat / rubberband (fill made by the engine itself).
      Needs:  pip install pylibrb   (GPL library).
=============================================================================
"""

import os
import sys
import re
import math
import time
import json
import random
import shutil
import tempfile
import threading
import subprocess
import colorsys
import decimal
import ast
from fractions import Fraction
import inspect
import tkinter as tk
from tkinter import ttk, filedialog, messagebox

# Fast array math
try:
    import numpy as np
except ImportError:
    messagebox.showerror(
        "Missing Dependency",
        "NumPy is required for fast array processing.\nPlease run: pip install numpy"
    )
    sys.exit(1)

# OpenCV for fast SIMD scaling (with PIL fallback)
try:
    import cv2
    HAS_CV2 = True
except ImportError:
    HAS_CV2 = False
    try:
        from PIL import Image
    except ImportError:
        pass

# Pillow is required for the merge counter (TrueType/OpenType font rendering)
try:
    from PIL import Image, ImageDraw, ImageFont
    HAS_PIL = True
except ImportError:
    HAS_PIL = False

# Rubber Band (pitch-preserving time stretch, Filmora-style). Optional: pip install pylibrb
try:
    from pylibrb import RubberBandStretcher as _RBStretcher, Option as _RBOption
    HAS_PYLIBRB = True
except Exception:
    _RBStretcher = _RBOption = None
    HAS_PYLIBRB = False


# =============================================================================
# Helper Utilities & Formatters
# =============================================================================

def format_num(val, max_decimals=4):
    """Format float or int to string with at most max_decimals, stripping redundant trailing zeros."""
    try:
        val = float(val)
    except (ValueError, TypeError):
        return "0"
    if math.isnan(val) or math.isinf(val):
        return "0"
    rounded = round(val, max_decimals)
    if rounded.is_integer():
        return str(int(rounded))
    s = f"{rounded:.{max_decimals}f}".rstrip('0').rstrip('.')
    return s if s else "0"


def eval_math(expr):
    """
    Safely evaluate basic math expressions from UI input strings.
    Handles '4/3' -> 1.3333, 'x32.7422' -> 32.7422, '32.7422x' -> 32.7422, '100%' -> 100.
    """
    expr = str(expr).replace("%", "").strip()
    if not expr:
        return 0.0

    # Strip leading/trailing 'x' or 'X' (e.g. 'x32.7422', '16x', 'X2')
    while expr and expr[0] in "xX":
        expr = expr[1:].strip()
    while expr and expr[-1] in "xX":
        expr = expr[:-1].strip()

    if not expr:
        return 0.0

    # Replace internal 'x' between digits with multiplication '*' (e.g. '2x3' -> '2*3')
    expr = re.sub(r'(?<=\d)\s*[xX]\s*(?=\d)', '*', expr)

    if all(c in "0123456789.+-*/() " for c in expr):
        try:
            return float(eval(expr, {"__builtins__": None}, {}))
        except Exception:
            pass
    try:
        return float(expr)
    except Exception:
        return 0.0


def eval_big_int(expr, max_digits=100000):
    """
    Safely evaluate an exact integer expression that may use '^' for powers,
    e.g. '4^55', '2^100*3', '10^33'. Returns a Python int (>= 1).
    Raises ValueError with a clear message if the text can't be used.
    """
    txt = str(expr).strip().replace(" ", "").replace(",", "").replace("_", "")
    if not txt:
        return 1
    txt = txt.replace("^", "**")

    def ev(node):
        if isinstance(node, ast.Expression):
            return ev(node.body)
        if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)) \
                and not isinstance(node.value, bool):
            return Fraction(str(node.value))
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.USub, ast.UAdd)):
            v = ev(node.operand)
            return -v if isinstance(node.op, ast.USub) else v
        if isinstance(node, ast.BinOp):
            a, b = ev(node.left), ev(node.right)
            if isinstance(node.op, ast.Add):
                return a + b
            if isinstance(node.op, ast.Sub):
                return a - b
            if isinstance(node.op, ast.Mult):
                return a * b
            if isinstance(node.op, ast.Div):
                if b == 0:
                    raise ValueError("division by zero")
                return a / b
            if isinstance(node.op, ast.Pow):
                if b.denominator != 1:
                    raise ValueError("exponents must be whole numbers")
                e = int(b)
                if a == 0:
                    return Fraction(0) if e > 0 else Fraction(1)
                size = max(abs(a.numerator), a.denominator)
                if abs(e) * math.log10(size) > max_digits:
                    raise ValueError("number is too large")
                return a ** e
        raise ValueError("unsupported character or operator (use digits, + - * / ^ and parentheses)")

    try:
        tree = ast.parse(txt, mode="eval")
        val = ev(tree)
    except ValueError:
        raise
    except Exception:
        raise ValueError(f"could not read '{expr}' as a number")
    out = int(round(val))
    if out < 1:
        raise ValueError("the starting number must be 1 or higher")
    return out


def parse_delay_random_spec(spec):
    """
    Parse a tile's Delay Randomizer spec string and roll a value from it.
    Supports two layering syntaxes (auto-detected):
      'a-b'    -> random value drawn from the inclusive range [a, b].
                  If both bounds are whole numbers, an integer is drawn
                  (random.randint); otherwise a continuous float is drawn.
      'a&b&c'  -> random choice among the explicitly listed discrete values.
    Returns a float, or None if the spec is empty/unparsable (caller should
    fall back to the tile's fixed 'delay' value in that case).
    """
    spec = str(spec).strip()
    if not spec:
        return None

    if "&" in spec:
        parts = [p.strip() for p in spec.split("&") if p.strip() != ""]
        vals = []
        for p in parts:
            try:
                vals.append(eval_math(p))
            except Exception:
                pass
        if not vals:
            return None
        return float(random.choice(vals))

    # Look for a '-' range separator that isn't just a leading negative sign
    dash_idx = spec.find("-", 1)
    if dash_idx > 0:
        a_txt, b_txt = spec[:dash_idx].strip(), spec[dash_idx + 1:].strip()
        try:
            a = eval_math(a_txt)
            b = eval_math(b_txt)
        except Exception:
            return None
        lo, hi = min(a, b), max(a, b)
        if float(lo).is_integer() and float(hi).is_integer():
            return float(random.randint(int(lo), int(hi)))
        return random.uniform(lo, hi)

    try:
        return eval_math(spec)
    except Exception:
        return None


def resolve_effective_delay_exact(t, fps):
    """
    Resolve a tile's *actual* delay in output frames as an exact (unrounded)
    float, applying:
      1. The optional Delay Randomizer spec ('delay_rand'), which re-rolls a
         fresh delay value from a range ('1-4') or a discrete set ('2&3')
         every time a render happens.
      2. The optional Custom Delay FPS ('delay_fps'), which reinterprets the
         (possibly randomized) delay value as a frame count measured at a
         different, arbitrary framerate, then converts it to an equivalent
         frame count at the render's real output fps. This lets a delay of
         e.g. 1 unit at 1000/438958 "fps" translate into a huge real-frame
         offset, while the rendered video itself stays at the base fps.
    Unlike resolve_effective_delay_frames(), this does NOT round to a whole
    frame, so sub-frame offsets survive (e.g. a Delay FPS higher than the
    base video fps yields a fractional-frame delay). Video placement is
    necessarily quantized to whole frames, but audio is sample-accurate and
    can honor the fractional remainder, so callers doing audio-only delay
    math should use this instead of the rounded frame count.
    Returns a non-negative float frame count.
    """
    base_val = t.get("delay", 0)

    spec = t.get("delay_rand", "")
    if spec:
        rand_val = parse_delay_random_spec(spec)
        if rand_val is not None:
            base_val = rand_val

    d_fps = t.get("delay_fps", 0) or 0
    try:
        d_fps = float(d_fps)
    except (TypeError, ValueError):
        d_fps = 0.0

    if d_fps > 0 and abs(d_fps - fps) > 1e-9:
        frames = (float(base_val) / d_fps) * fps
    else:
        frames = float(base_val)

    return max(0.0, frames)


def resolve_effective_delay_frames(t, fps):
    """
    Resolve a tile's *actual* delay in output frames, rounded to the nearest
    whole frame for video placement (a video frame is atomic and can't be
    shifted by a fraction of itself). See resolve_effective_delay_exact()
    for the unrounded value, which audio delay math should use instead so
    that a Custom Delay FPS higher than the base video fps still produces a
    real, audible sub-frame (sample-accurate) shift instead of being rounded
    away to nothing.
    Returns a non-negative integer frame count.
    """
    return max(0, int(round(resolve_effective_delay_exact(t, fps))))


def format_size(bytes_val):
    """Format bytes to human-readable string."""
    if bytes_val <= 0:
        return "0 B"
    if bytes_val < 1024:
        return f"{bytes_val} B"
    elif bytes_val < 1024 * 1024:
        return f"{bytes_val / 1024:.1f} KB"
    elif bytes_val < 1024 * 1024 * 1024:
        return f"{bytes_val / (1024 * 1024):.2f} MB"
    else:
        return f"{bytes_val / (1024 * 1024 * 1024):.2f} GB"


def format_time(seconds):
    """Format seconds to MM:SS.ss string."""
    if seconds < 0:
        seconds = 0
    m = int(seconds // 60)
    s = seconds % 60
    return f"{m:02d}:{s:05.2f}"


def find_ffmpeg(custom_path=""):
    """Locate ffmpeg.exe in project folder, custom path, or system PATH."""
    if custom_path and os.path.isfile(custom_path):
        return custom_path

    script_dir = os.path.dirname(os.path.abspath(__file__))
    candidates = [
        os.path.join(script_dir, "ffmpeg.exe"),
        os.path.join(script_dir, "ffmpeg"),
        os.path.join(script_dir, "IllionUtils", "ffmpeg.exe"),
        os.path.join(os.getcwd(), "ffmpeg.exe"),
    ]
    for c in candidates:
        if os.path.isfile(c):
            return c

    sys_ff = shutil.which("ffmpeg")
    if sys_ff:
        return sys_ff
    return ""


def get_video_info(ffmpeg_path, video_path):
    """Retrieve video dimensions, fps, duration, and audio information accurately."""
    info = {
        "width": 1280,
        "height": 720,
        "fps": 60.0,
        "duration": 0.0,
        "frame_count": 0,
        "sample_rate": 48000,
        "channels": 2,
        "has_audio": False,
        "file_size": 0
    }

    if not video_path or not os.path.isfile(video_path):
        return info

    try:
        info["file_size"] = os.path.getsize(video_path)
    except Exception:
        pass

    if not ffmpeg_path or not os.path.isfile(ffmpeg_path):
        return info

    ffprobe_path = ""
    dir_name = os.path.dirname(ffmpeg_path)
    base = os.path.basename(ffmpeg_path)
    probe_name = "ffprobe.exe" if base.lower().endswith(".exe") else "ffprobe"
    cand = os.path.join(dir_name, probe_name)
    if os.path.isfile(cand):
        ffprobe_path = cand
    else:
        ffprobe_path = shutil.which("ffprobe") or ""

    if ffprobe_path:
        try:
            cmd = [
                ffprobe_path, "-v", "error",
                "-select_streams", "v:0",
                "-show_entries", "stream=width,height,r_frame_rate,avg_frame_rate,nb_frames,duration",
                "-show_entries", "format=duration",
                "-of", "json", video_path
            ]
            proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            out, _ = proc.communicate()
            if out:
                data = json.loads(out)
                streams = data.get("streams", [])
                if streams:
                    s = streams[0]
                    info["width"] = int(s.get("width", 1280))
                    info["height"] = int(s.get("height", 720))
                    r_fps = s.get("r_frame_rate", "") or s.get("avg_frame_rate", "")
                    if "/" in r_fps:
                        num, den = r_fps.split("/")
                        if float(den) > 0:
                            info["fps"] = float(num) / float(den)
                    elif r_fps:
                        info["fps"] = float(r_fps)

                    if s.get("nb_frames") and s.get("nb_frames") != "N/A":
                        info["frame_count"] = int(s["nb_frames"])

                    if s.get("duration") and s.get("duration") != "N/A":
                        info["duration"] = float(s["duration"])

                fmt = data.get("format", {})
                if fmt.get("duration") and fmt.get("duration") != "N/A" and info["duration"] == 0.0:
                    info["duration"] = float(fmt["duration"])
        except Exception:
            pass

    cmd = [ffmpeg_path, "-i", video_path]
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, errors="replace")
    _, stderr = proc.communicate()

    if info["duration"] == 0.0:
        dur_match = [line for line in stderr.splitlines() if "Duration:" in line]
        if dur_match:
            try:
                part = dur_match[0].split("Duration:")[1].split(",")[0].strip()
                h, m, s = part.split(":")
                info["duration"] = float(h) * 3600 + float(m) * 60 + float(s)
            except Exception:
                pass

    for line in stderr.splitlines():
        if "Stream #" in line and "Video:" in line and info["frame_count"] == 0:
            res_match = re.search(r"(\d{3,5})x(\d{3,5})", line)
            if res_match and info["width"] == 1280:
                info["width"] = int(res_match.group(1))
                info["height"] = int(res_match.group(2))
            fps_match = re.search(r"(\d+(?:\.\d+)?) fps", line)
            if fps_match:
                info["fps"] = float(fps_match.group(1))
            elif "tbr" in line:
                tbr_match = re.search(r"(\d+(?:\.\d+)?) tbr", line)
                if tbr_match:
                    info["fps"] = float(tbr_match.group(1))
        if "Stream #" in line and "Audio:" in line:
            info["has_audio"] = True
            sr_match = re.search(r"(\d{4,6}) Hz", line)
            if sr_match:
                info["sample_rate"] = int(sr_match.group(1))
            if "stereo" in line:
                info["channels"] = 2
            elif "mono" in line:
                info["channels"] = 1

    if info["frame_count"] == 0 and info["duration"] > 0 and info["fps"] > 0:
        info["frame_count"] = int(round(info["duration"] * info["fps"]))

    return info


def extract_pcm_audio(ffmpeg_path, video_path, sample_rate, channels):
    """Extract raw 32-bit float PCM audio from video into a NumPy array."""
    cmd = [
        ffmpeg_path, "-y", "-i", video_path,
        "-vn", "-f", "f32le", "-ac", str(channels), "-ar", str(sample_rate),
        "-"
    ]
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    raw_data, _ = proc.communicate()
    if not raw_data:
        return np.zeros((0, channels), dtype=np.float32)
    audio = np.frombuffer(raw_data, dtype=np.float32)
    return audio.reshape(-1, channels)


# =============================================================================
# v7 Helpers: FFmpeg errors, audio cleanup, iteration detection
# =============================================================================

MERGE_SCALABLE_THRESHOLD = 16   # above this many segments, merge via the scalable path


class FFmpegError(subprocess.CalledProcessError):
    """CalledProcessError with a short, readable message (no giant command dump)."""
    def __init__(self, returncode, cmd, desc="", tail=""):
        super().__init__(returncode, cmd)
        self.desc = desc
        self.tail = tail

    def __str__(self):
        head = f"FFmpeg failed (exit code {self.returncode})"
        if self.desc:
            head += f" during: {self.desc}"
        if self.tail:
            head += "\n\nLast FFmpeg output:\n" + self.tail
        return head


def highpass_audio(pcm, sr, cutoff_hz=20.0, order=4):
    """
    Zero-phase high-pass (default 20 Hz, Butterworth). Removes sub-bass / DC drift
    without shifting the phase of the audible range. Uses scipy when available,
    otherwise an FFT-domain Butterworth magnitude (also zero-phase).
    """
    if pcm is None or len(pcm) < 64 or cutoff_hz <= 0:
        return pcm
    cutoff_hz = min(float(cutoff_hz), sr * 0.45)
    x = np.asarray(pcm, dtype=np.float64)
    try:
        from scipy.signal import butter, sosfiltfilt
        sos = butter(order, cutoff_hz, btype="highpass", fs=sr, output="sos")
        if len(x) > 2000:
            return sosfiltfilt(sos, x, axis=0).astype(np.float32)
    except Exception:
        pass

    n = len(x)
    nfft = 1 << int(math.ceil(math.log2(n + 1)))
    freqs = np.fft.rfftfreq(nfft, d=1.0 / sr)
    freqs[0] = 1e-9
    h = 1.0 / np.sqrt(1.0 + (cutoff_hz / freqs) ** (2 * order))
    out = np.empty_like(x)
    for c in range(x.shape[1]):
        spec = np.fft.rfft(x[:, c], n=nfft)
        out[:, c] = np.fft.irfft(spec * h, n=nfft)[:n]
    return out.astype(np.float32)


def soft_limit(pcm, ceiling=0.98, knee=0.70):
    """Transparent below the knee, smoothly rounds peaks toward the ceiling (never exceeds it)."""
    a = np.abs(pcm)
    over = a > knee
    if not np.any(over):
        return pcm
    span = max(1e-6, ceiling - knee)
    out = pcm.copy()
    out[over] = np.sign(pcm[over]) * (knee + span * np.tanh((a[over] - knee) / span))
    return out


def auto_boost_audio(pcm, threshold_db=-30.0, target_db=-16.0, max_gain_db=40.0,
                     gate_db=-50.0, log=None):
    """
    If the (gated) RMS loudness is below threshold_db, raise it toward target_db
    (never more than max_gain_db) and soft-limit the peaks. Loud audio is untouched.
    """
    if pcm is None or len(pcm) == 0:
        return pcm
    peak = float(np.max(np.abs(pcm)))
    if peak < 1e-5:
        return pcm
    mono_peak = np.max(np.abs(pcm), axis=1)
    gate = 10.0 ** (gate_db / 20.0)
    active = mono_peak > gate
    if np.count_nonzero(active) < max(1, int(len(pcm) * 0.01)):
        active = np.ones(len(pcm), dtype=bool)
    rms = math.sqrt(float(np.mean(np.square(pcm[active].astype(np.float64)))))
    rms_db = 20.0 * math.log10(max(rms, 1e-9))

    if rms_db >= threshold_db:
        if log:
            log(f"[Auto-Boost] Loudness {rms_db:.1f} dBFS is above the {threshold_db:.0f} dB trigger - no boost needed.")
        return pcm

    gain_db = max(0.0, min(target_db - rms_db, max_gain_db))
    gain = 10.0 ** (gain_db / 20.0)
    boosted = soft_limit(pcm * gain)
    if log:
        log(f"[Auto-Boost] Loudness {rms_db:.1f} dBFS was too quiet -> +{gain_db:.1f} dB (target {target_db:.0f} dBFS, soft-limited).")
    return boosted.astype(np.float32)


_ITER_FILE_RE = re.compile(
    r'^(?P<pre>.*?)(?P<tag>iter(?:ation)?[_\-\s]?)(?P<num>\d+)(?P<suf>_pure)?\.(?P<ext>mp4|mkv|mov|avi|webm)$',
    re.IGNORECASE)
_PURE_NAME_RE = re.compile(r'^iter_\d+_pure\.mp4$', re.IGNORECASE)


def detect_iteration_files(folder):
    """
    Find iteration files in a folder (iter_5_pure.mp4, name_layering_iter5.mp4, ...).
    Returns (sorted [(number, path)], note). If several naming families exist, the biggest wins.
    """
    groups = {}
    try:
        names = os.listdir(folder)
    except Exception:
        return [], "Folder could not be read."
    for fn in names:
        if "ALL_MERGED" in fn.upper():
            continue
        m = _ITER_FILE_RE.match(fn)
        if not m:
            continue
        path = os.path.join(folder, fn)
        if not os.path.isfile(path) or os.path.getsize(path) == 0:
            continue
        key = (m.group("pre").lower(), (m.group("suf") or "").lower(), m.group("ext").lower())
        groups.setdefault(key, {})[int(m.group("num"))] = path
    if not groups:
        return [], "No iteration files found."
    key = max(groups, key=lambda k: len(groups[k]))
    items = sorted(groups[key].items())
    note = ""
    if len(groups) > 1:
        note = f"{len(groups)} naming families found; using the largest ({len(items)} files)."
    return items, note



def resample_audio(audio_data, factor):
    """Fast linear interpolation audio resampler (pitch-shift style)."""
    if factor == 1.0 or len(audio_data) == 0:
        return audio_data
    n_in = len(audio_data)
    n_out = max(1, int(round(n_in / factor)))
    x_old = np.linspace(0, 1, n_in)
    x_new = np.linspace(0, 1, n_out)
    out = np.zeros((n_out, audio_data.shape[1]), dtype=np.float32)
    for c in range(audio_data.shape[1]):
        out[:, c] = np.interp(x_new, x_old, audio_data[:, c])
    return out


# True  = remove Rubber Band's start latency so audio stays exactly on the beat (default).
# False = leave the latency in, closer to how a raw real-time plugin chain behaves
#         (Filmora's own export is ~70 ms late on a 2x pass). Flip this to compare sounds.
RB_COMPENSATE_LATENCY = True


def _rubberband_pass(audio_data, sr, speed, block=2048):
    """One Rubber Band pass: classic ('R2' / 'faster') engine in REAL-TIME mode, pitch kept.

    This is the configuration that matches Filmora 10's 'Maintain Pitch' on a calibration
    file (same amplitude wobble on pure tones, same level profile). Iterated, it gives the
    same family of ghost tone (see feature 21); see RB_COMPENSATE_LATENCY."""
    n_in, ch = audio_data.shape
    n_out = max(1, int(round(n_in / speed)))
    opts = _RBOption.PROCESS_REALTIME | _RBOption.ENGINE_FASTER
    rb = _RBStretcher(int(sr), ch, opts, 1.0 / speed, 1.0)
    rb.set_max_process_size(block)
    pad = int(rb.get_preferred_start_pad()) if RB_COMPENSATE_LATENCY else 0
    delay = int(rb.get_start_delay()) if RB_COMPENSATE_LATENCY else 0
    data = np.ascontiguousarray(audio_data.T, dtype=np.float32)          # (channels, samples)
    if pad > 0:
        data = np.concatenate([np.zeros((ch, pad), dtype=np.float32), data], axis=1)
    total = data.shape[1]
    chunks = []
    for i in range(0, total, block):
        blk = np.ascontiguousarray(data[:, i:i + block])
        rb.process(blk, i + block >= total)
        while rb.available() > 0:
            chunks.append(rb.retrieve_available())
    while rb.available() > 0:
        chunks.append(rb.retrieve_available())
    if not chunks:
        return np.zeros((n_out, ch), dtype=np.float32)
    out = np.concatenate(chunks, axis=1)[:, delay:].T
    if len(out) >= n_out:
        out = out[:n_out]
    else:
        out = np.vstack((out, np.zeros((n_out - len(out), ch), dtype=np.float32)))
    return np.ascontiguousarray(out, dtype=np.float32)


def apply_filmora_gap(audio_data, gap_samples, frame_samples, mode="silence"):
    """Filmora start delay for ONE cycle (one sped-up copy of the sample).

    Every iteration starts its sound gap_samples late and is cut at the end so the cycle keeps
    its length:  [x2 sample + 80ms] [x2 sample + 80ms] ...  The delay is NOT carried across
    the whole stream - each cycle gets its own delay and its own start fill.
      mode "silence": the start gap is empty.
      mode "repeat" : the start gap is filled with the first video frame's worth of raw sound,
                      looped (the 1-frame stutter).
    (mode "rubberband" needs the source audio, so it is built by FractalEngine._filmora_cycle.)"""
    n = len(audio_data)
    gap = int(max(0, min(gap_samples, n)))
    if gap <= 0 or n == 0:
        return audio_data
    if mode == "repeat":
        fl = int(max(1, min(frame_samples, n)))
        fill = np.tile(audio_data[:fl], (int(math.ceil(gap / fl)), 1))[:gap]
    else:
        fill = np.zeros((gap, audio_data.shape[1]), dtype=np.float32)
    return np.ascontiguousarray(np.vstack((fill, audio_data))[:n], dtype=np.float32)


def filmora_boost_audio(pcm, sr, gain_db=12.0, ceiling=0.99, lookahead_ms=3.0, release_ms=80.0):
    """Filmora-style EQ boost: +gain_db, then a look-ahead peak limiter (like Filmora's / CapCut's
    limiter) instead of hard clipping. Gain reduction starts BEFORE a peak arrives and recovers
    slowly, so loud parts come out dense and loud but not crunchy."""
    if pcm is None or len(pcm) == 0 or gain_db == 0:
        return pcm
    x = (pcm * (10.0 ** (gain_db / 20.0))).astype(np.float32)
    n = len(x)
    B = max(1, int(sr * 0.001))                                   # 1 ms blocks
    nb = int(math.ceil(n / B))
    peak = np.max(np.abs(x), axis=1)
    if nb * B > n:
        peak = np.concatenate([peak, np.zeros(nb * B - n, dtype=peak.dtype)])
    need = np.minimum(1.0, ceiling / np.maximum(peak.reshape(nb, B).max(axis=1), 1e-9))
    L = max(1, int(round(lookahead_ms)))
    tgt = need.copy()
    for s in range(1, L + 1):                                     # look ahead
        tgt[:-s] = np.minimum(tgt[:-s], need[s:])
    tgt[1:] = np.minimum(tgt[1:], need[:-1])                      # and one block back (interpolation safety)
    rel = 1.0 - math.exp(-1.0 / max(1.0, release_ms))             # per-ms release step
    g = np.empty(nb, dtype=np.float64)
    cur = 1.0
    for i in range(nb):
        t = tgt[i]
        cur = t if t < cur else min(t, cur + (1.0 - cur) * rel)
        g[i] = cur
    gain = np.interp(np.arange(n), np.arange(nb) * B, g).astype(np.float32)
    return np.clip(x * gain[:, None], -1.0, 1.0).astype(np.float32)


def declick_joins(pcm, sr, join_samples, ms=1.5):
    """Smooth the hard splices at repeat / chunk joins with a very short fade-out + fade-in
    (a tiny dip instead of a click). Filmora does NOT do this - its joins are hard cuts, which is
    where the broadband 'click stutter' in the highs comes from - so this is the opt-out."""
    n = len(pcm)
    if n == 0 or not len(join_samples):
        return pcm
    out = pcm.copy()
    for j in join_samples:
        j = int(j)
        if j <= 1 or j >= n - 1:
            continue
        k = int(min(max(2, sr * ms / 1000.0), j // 2, (n - j) // 2))
        if k < 2:
            continue
        ramp = 0.5 - 0.5 * np.cos(np.linspace(0.0, np.pi, k, dtype=np.float32))     # 0 -> 1
        out[j - k:j] *= ramp[::-1, None]
        out[j:j + k] *= ramp[:, None]
    return out


def rubberband_stretch(audio_data, sr, speed):
    """Pitch-preserving speed change (Filmora-style). Extreme speeds are done as chained
    passes of at most 8x so Rubber Band stays in its comfortable range."""
    if speed == 1.0 or len(audio_data) == 0:
        return audio_data
    out = audio_data
    rem = float(speed)
    while rem > 8.0:
        out = _rubberband_pass(out, sr, 8.0)
        rem /= 8.0
    while rem < 0.125:
        out = _rubberband_pass(out, sr, 0.125)
        rem /= 0.125
    if rem != 1.0:
        out = _rubberband_pass(out, sr, rem)
    return out


def scale_frame(frame, target_w, target_h, interp_method):
    """Resize frame using OpenCV (fast SIMD) or PIL fallback."""
    if frame.shape[1] == target_w and frame.shape[0] == target_h:
        return frame
    if HAS_CV2:
        interp_map = {
            "AREA (Crisp / Best Downscale)": cv2.INTER_AREA,
            "LINEAR (Fast Bilinear)": cv2.INTER_LINEAR,
            "CUBIC (Smooth Bicubic)": cv2.INTER_CUBIC,
            "NEAREST (Pixelated)": cv2.INTER_NEAREST
        }
        cv_flag = interp_map.get(interp_method, cv2.INTER_AREA)
        return cv2.resize(frame, (target_w, target_h), interpolation=cv_flag)
    else:
        img = Image.fromarray(frame)
        return np.array(img.resize((target_w, target_h), Image.Resampling.BILINEAR))


# =============================================================================
# Merge Counter: power-of-base counter with Illion abbreviation
# =============================================================================

COUNTER_POSITIONS = [
    "Top Left", "Top Center", "Top Right", "Center Middle",
    "Bottom Left", "Bottom Center", "Bottom Right"
]
COUNTER_MAX_EXACT_DIGITS = 4000   # Python's default int<->str limit is 4300 digits
COUNTER_MIN_FONT_PX = 6


def get_magnitude_name(mag_index):
    """Dynamically builds the -illion suffix using Conway-Wechsler & Extended SI Tiers."""
    if mag_index == 0: return ""
    if mag_index == 1: return "Thousand"
    
    n = mag_index - 1
    if n == 0: return ""
    
    units_alone = ["", "Mi", "Bi", "Tri", "Quadri", "Quinti", "Sexti", "Septi", "Octi", "Noni"]
    units_comb = ["", "Un", "Duo", "Tre", "Quattuor", "Quin", "Sex", "Septen", "Octo", "Novem"]
    tens = ["", "Deci", "Viginti", "Triginti", "Quadraginti", "Quinquaginti", "Sexaginti", "Septuaginti", "Octoginti", "Nonaginti"]
    hundreds = ["", "Centi", "Ducenti", "Trecenti", "Quadringenti", "Quingenti", "Sescenti", "Septingenti", "Octingenti", "Nongenti"]

    def get_cw_root(val, is_base=False):
        if val == 0: return ""
        if is_base and val < 10:
            return units_alone[val]
            
        u = val % 10
        t = (val // 10) % 10
        h = (val // 100) % 10
        
        u_str = units_comb[u]
        if t == 0 and h == 0:
            if u == 2: u_str = "Du"
            if u == 3: u_str = "Tri"
            
        return u_str + tens[t] + hundreds[h]

    # Deconstruct n into SI-extended blocks
    blocks = [
        (10**30, "veci"),    # Tier 15
        (10**27, "xoni"),    # Tier 14
        (10**24, "yocti"),   # Tier 13
        (10**21, "zepti"),   # Tier 12
        (10**18, "atti"),    # Tier 11
        (10**15, "femti"),   # Tier 10
        (10**12, "pici"),    # Tier 9
        (10**9, "nani"),     # Tier 8
        (10**6, "micri"),    # Tier 7
        (10**4, "myri"),     # Tier 5
        (10**3, "milli")     # Tier 4
    ]
    
    parts = []
    rem = n
    
    for limit, suffix in blocks:
        val = rem // limit
        rem %= limit
        
        if val > 0:
            root = get_cw_root(val)
            if suffix == "milli":
                if val == 1: 
                    parts.append("Millini" if rem == 0 else "Milli")
                else: 
                    parts.append(root + ("millini" if rem == 0 else "milli"))
            else:
                if val == 1: parts.append(suffix.capitalize())
                else: parts.append(root + suffix)
                
    if rem > 0:
        parts.append(get_cw_root(rem, True))
        
    full_prefix = "".join(parts)
    
    if full_prefix and full_prefix[-1] in ['a', 'e', 'i', 'o', 'u']:
        full_prefix = full_prefix[:-1]
        
    return full_prefix.capitalize() + "illion"


def counter_power_digits(base, k, start=1):
    """
    Return (total_digit_count, leading_digits_str) for start * base**k.
    Small values are computed exactly; huge ones use Decimal logarithms so a
    big iteration count never builds a giant integer.
    leading_digits_str is the full number for exact values and 9 leading digits
    for logarithmic ones (always enough for 'X.YY <illion>').
    """
    base, k, start = max(1, int(base)), max(0, int(k)), max(1, int(start))

    est = math.log10(start) + k * math.log10(base)
    if est < COUNTER_MAX_EXACT_DIGITS + 100:
        s = str(start * base ** k)
        return len(s), s

    with decimal.localcontext() as ctx:
        ctx.prec = 80
        try:
            start_log = decimal.Decimal(start).log10()
        except Exception:
            start_log = decimal.Decimal(math.log10(start))
        L = start_log + decimal.Decimal(k) * decimal.Decimal(base).log10()
        ip = int(L)
        frac = L - ip
        lead = int((decimal.Decimal(10) ** frac) * (10 ** 8))
    if lead >= 10 ** 9:
        lead //= 10
        ip += 1
    return ip + 1, str(lead)


def format_counter_value(base, k, digit_limit=20, commas=False, start=1):
    """
    Text for the counter at iteration k (value = start * base**k).
    Up to `digit_limit` digits it prints the whole number; one digit past it,
    it switches to the Illion form, e.g. 4**35 with limit 20 -> '1.18 Sextillion'.
    """
    digit_limit = max(3, min(COUNTER_MAX_EXACT_DIGITS, int(digit_limit)))
    total, lead = counter_power_digits(base, k, start)

    if total <= digit_limit:
        if commas:
            return re.sub(r"(?<=\d)(?=(\d{3})+$)", ",", lead)
        return lead

    mag_index = (total - 1) // 3
    digits_before = total - mag_index * 3
    whole = lead[:digits_before]
    dec = lead[digits_before:digits_before + 2].rstrip("0")
    name = get_magnitude_name(mag_index)
    return f"{whole}.{dec} {name}" if dec else f"{whole} {name}"


def parse_hex_color(txt, default=(255, 255, 255)):
    txt = str(txt).strip().lstrip("#")
    if len(txt) == 3:
        txt = "".join(ch * 2 for ch in txt)
    if len(txt) == 6:
        try:
            return (int(txt[0:2], 16), int(txt[2:4], 16), int(txt[4:6], 16))
        except ValueError:
            pass
    return default


def _counter_stroke(size, outline):
    return max(1, size // 12) if outline else 0


def plan_counter_font_sizes(texts, W, H, font_path, base_size, every, margin, outline=True):
    """
    Pick a font size for every counter text so none ever leaves the frame.
    Texts are processed in groups of `every` iterations; each group shares one
    size (the biggest that fits its widest text), and the size can only step
    DOWN from group to group, never back up.
    """
    n = len(texts)
    every = max(1, int(every))
    avail_w = max(1, W - 2 * margin)
    avail_h = max(1, H - 2 * margin)
    probe = ImageDraw.Draw(Image.new("L", (8, 8)))
    fonts = {}

    def measure(group, size):
        if size not in fonts:
            fonts[size] = ImageFont.truetype(font_path, size)
        sw = _counter_stroke(size, outline)
        mw = mh = 1
        for t in group:
            l, tp, r, b = probe.textbbox((0, 0), t, font=fonts[size], stroke_width=sw)
            mw, mh = max(mw, r - l), max(mh, b - tp)
        return mw, mh

    sizes = []
    cap = max(COUNTER_MIN_FONT_PX, int(base_size))
    for g in range(0, n, every):
        group = texts[g:g + every]
        size = cap
        while True:
            mw, mh = measure(group, size)
            if (mw <= avail_w and mh <= avail_h) or size <= COUNTER_MIN_FONT_PX:
                break
            ratio = min(avail_w / mw, avail_h / mh)
            size = max(COUNTER_MIN_FONT_PX, min(size - 1, int(size * ratio)))
        cap = size
        sizes.extend([size] * len(group))
    return sizes


def render_counter_overlay(path, W, H, text, font_path, size, position,
                           color=(255, 255, 255), margin=0, outline=True):
    """Render one transparent full-frame PNG with the counter text anchored in-bounds."""
    if not text:   # hidden counter (e.g. base video) -> fully transparent overlay
        Image.new("RGBA", (W, H), (0, 0, 0, 0)).save(path)
        return
    font = ImageFont.truetype(font_path, size)
    sw = _counter_stroke(size, outline)
    probe = ImageDraw.Draw(Image.new("L", (8, 8)))
    l, t, r, b = probe.textbbox((0, 0), text, font=font, stroke_width=sw)
    tw, th = r - l, b - t

    pos = position.lower()
    if "left" in pos:
        bx = margin
    elif "right" in pos:
        bx = W - margin - tw
    else:
        bx = (W - tw) / 2.0
    if "top" in pos:
        by = margin
    elif "bottom" in pos:
        by = H - margin - th
    else:
        by = (H - th) / 2.0
    # Final safety clamp: the whole text box stays inside the frame
    bx = int(round(max(0, min(W - tw, bx))))
    by = int(round(max(0, min(H - th, by))))
    x, y = bx - l, by - t

    # Build alpha masks and paste a solid colour through them so the antialiased
    # edges stay clean (drawing straight onto RGBA would darken the fringe).
    mask_fill = Image.new("L", (W, H), 0)
    ImageDraw.Draw(mask_fill).text((x, y), text, font=font, fill=255)
    if sw:
        img = Image.new("RGBA", (W, H), (0, 0, 0, 0))
        mask_out = Image.new("L", (W, H), 0)
        ImageDraw.Draw(mask_out).text((x, y), text, font=font, fill=255,
                                      stroke_width=sw, stroke_fill=255)
        img.paste((0, 0, 0, 255), (0, 0), mask_out)
    else:
        img = Image.new("RGBA", (W, H), (color[0], color[1], color[2], 0))
    img.paste((color[0], color[1], color[2], 255), (0, 0), mask_fill)
    img.save(path)


# =============================================================================
# Core Rendering Engines (Streaming & Vectorized)
# =============================================================================

class FractalEngine:
    def __init__(self, ffmpeg_path, log_callback, progress_callback):
        self.ffmpeg_path = ffmpeg_path
        self.log = log_callback
        self.progress = progress_callback
        self.is_cancelled = False

    def check_cancel(self):
        if self.is_cancelled:
            raise RuntimeError("Operation was cancelled by user.")

    def run_cmd_with_logging(self, cmd, show_logs=False, desc="", cwd=None):
        """Run FFmpeg with optional real-time logs. Raises FFmpegError (with stderr tail) on failure."""
        from collections import deque
        tail = deque(maxlen=14)
        try:
            if show_logs:
                if desc:
                    self.log(f"[{desc}] Starting FFmpeg process...")
                proc = subprocess.Popen(
                    cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
                    text=True, errors="replace", bufsize=1, cwd=cwd
                )
                for line in proc.stderr:
                    self.check_cancel()
                    line_s = line.strip()
                    if not line_s:
                        continue
                    tail.append(line_s)
                    if "frame=" in line_s or "size=" in line_s or "time=" in line_s:
                        self.log(f"[FFmpeg] {line_s}")
                    elif "error" in line_s.lower() or "warning" in line_s.lower():
                        self.log(f"[FFmpeg Alert] {line_s}")
                proc.wait()
                rc = proc.returncode
            else:
                res = subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
                                     text=True, errors="replace", cwd=cwd)
                rc = res.returncode
                for l in (res.stderr or "").strip().splitlines()[-14:]:
                    tail.append(l.strip())
        except OSError as e:
            raise FFmpegError(-1, cmd, desc, f"Could not start FFmpeg: {e}")
        if rc != 0:
            raise FFmpegError(rc, cmd, desc, "\n".join(tail))

    # -------------------------------------------------------------------------
    # MODE 1: LAYERING
    # -------------------------------------------------------------------------
    def process_layering(self, input_video, output_video, settings, stats_context=None):
        self.log("[Layering] Probing input video metadata...")
        info = get_video_info(self.ffmpeg_path, input_video)
        fps = info["fps"]
        in_w, in_h = info["width"], info["height"]
        out_w = settings.get("out_w", in_w)
        out_h = settings.get("out_h", in_h)

        cols = settings["grid_cols"]
        rows = settings["grid_rows"]
        tile_w = max(1, out_w // cols)
        tile_h = max(1, out_h // rows)

        # Resolve per-tile Delay Randomizer / Custom Delay FPS into a plain
        # integer frame delay before anything else touches "delay". This is
        # re-rolled every render call, so randomized delays vary per iteration.
        # The exact (unrounded) frame delay is kept separately as "delay_exact"
        # so audio -- which is sample-accurate, not frame-quantized -- can
        # still honor a sub-frame offset that a Custom Delay FPS above the
        # base video fps would otherwise round away to 0 whole frames.
        tiles = []
        for raw_t in settings["tiles"]:
            rt = dict(raw_t)
            eff_delay_exact = resolve_effective_delay_exact(raw_t, fps)
            eff_delay = max(0, int(round(eff_delay_exact)))
            has_rand = bool(raw_t.get("delay_rand", ""))
            has_custom_fps = bool(raw_t.get("delay_fps", 0)) and float(raw_t.get("delay_fps", 0)) > 0
            if has_rand or has_custom_fps:
                self.log(
                    f"[Delay] Tile resolved -> {eff_delay}f video / {eff_delay_exact:.6f}f audio "
                    f"(base={raw_t.get('delay', 0)}, rand='{raw_t.get('delay_rand', '')}', "
                    f"delay_fps={raw_t.get('delay_fps', 0)})"
                )
            rt["delay"] = eff_delay
            rt["delay_exact"] = eff_delay_exact
            tiles.append(rt)

        pre_roll_mode = settings["pre_roll"]
        post_roll_mode = settings["post_roll"]
        antialiasing = settings["antialiasing"]
        normalize_rgb = settings.get("normalize_rgb", False)
        sample_trim = settings.get("sample_trim", 0.0)

        self.log("[Layering] Decoding input frames (stream-buffered)...")
        read_cmd = [
            self.ffmpeg_path, "-i", input_video,
            "-f", "rawvideo", "-pix_fmt", "bgr24", "-"
        ]
        read_proc = subprocess.Popen(read_cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        frame_bytes = in_w * in_h * 3
        input_frames = []

        max_sample_frames = 0
        if sample_trim > 0:
            max_sample_frames = max(1, int(round(sample_trim * fps)))

        while True:
            self.check_cancel()
            raw = read_proc.stdout.read(frame_bytes)
            if not raw or len(raw) < frame_bytes:
                break
            frame = np.frombuffer(raw, dtype=np.uint8).reshape((in_h, in_w, 3))
            tile_frame = scale_frame(frame, tile_w, tile_h, antialiasing)
            input_frames.append(tile_frame)

            if max_sample_frames > 0 and len(input_frames) >= max_sample_frames:
                break

        read_proc.stdout.close()
        read_proc.terminate()
        read_proc.wait()

        total_in_frames = len(input_frames)
        if total_in_frames == 0:
            raise RuntimeError("Could not decode any frames from input video.")

        if sample_trim > 0:
            self.log(f"[Sample Trim] Trimmed base video to {sample_trim:.2f}s ({total_in_frames} frames).")
        else:
            self.log(f"[Layering] Loaded {total_in_frames} frames ({in_w}x{in_h} -> {tile_w}x{tile_h} per tile).")

        # Compute peak RGB color normalization scale factor
        rgb_norm_scale = 1.0
        if normalize_rgb and total_in_frames > 0:
            frame_maxes = np.array(
                [[f[:, :, 0].max(), f[:, :, 1].max(), f[:, :, 2].max()] for f in input_frames],
                dtype=np.float32
            )
            global_peak = 0.0
            for t in tiles:
                tr = t.get("tint_r", 1.0)
                tg = t.get("tint_g", 1.0)
                tb = t.get("tint_b", 1.0)
                tint_vec = np.array([tb, tg, tr], dtype=np.float32)
                tile_peak = float((frame_maxes * tint_vec).max())
                if tile_peak > global_peak:
                    global_peak = tile_peak

            if global_peak > 0:
                rgb_norm_scale = 255.0 / global_peak
                self.log(f"[Auto-Brightness] Peak color value: {global_peak:.1f}/255 ({global_peak/255.0*100:.1f}%) -> Normalizing with {rgb_norm_scale:.2f}x gain")
            else:
                rgb_norm_scale = 1.0

        # Exact duration computation (Delay + Base Duration tracking)
        tile_durations = []
        master_durations = []
        for t in tiles:
            spd = max(0.0001, t.get("speed", 1.0))
            if t.get("trim_base", False) or t.get("repeat", False):
                dur = int(t.get("delay", 0)) + total_in_frames
            else:
                dur = int(t.get("delay", 0)) + math.ceil(total_in_frames / spd)
            
            tile_durations.append(dur)
            if t.get("is_master", False):
                master_durations.append(dur)

        # Output video bounds determined by "Master" tiles, otherwise standard Max
        if master_durations:
            out_total_frames = max(master_durations)
        else:
            out_total_frames = max(tile_durations)

        out_duration = out_total_frames / fps
        self.log(f"[Layering] Generating {out_total_frames} frames ({format_time(out_duration)}) on a {cols}x{rows} grid...")

        temp_dir = tempfile.mkdtemp(prefix="illion_")
        temp_v = os.path.join(temp_dir, "temp_video.mp4")
        temp_a = os.path.join(temp_dir, "temp_audio.wav")

        enc_cmd = [
            self.ffmpeg_path, "-y",
            "-f", "rawvideo", "-vcodec", "rawvideo",
            "-s", f"{out_w}x{out_h}", "-pix_fmt", "bgr24",
            "-r", str(fps), "-i", "-",
            "-c:v", settings.get("codec", "libx264"),
            "-preset", settings.get("preset", "veryfast"),
            "-crf", str(settings.get("crf", 22)),
            "-pix_fmt", "yuv420p"
        ]
        if settings.get("custom_args"):
            enc_cmd.extend(settings["custom_args"].split())
        enc_cmd.append(temp_v)

        enc_proc = subprocess.Popen(enc_cmd, stdin=subprocess.PIPE, stderr=subprocess.DEVNULL)
        black_tile = np.zeros((tile_h, tile_w, 3), dtype=np.uint8)

        prev_files_size = stats_context.get("prev_files_size", 0) if stats_context else 0
        prev_duration = stats_context.get("prev_duration", 0.0) if stats_context else 0.0
        prev_frames = stats_context.get("prev_frames", 0) if stats_context else 0

        try:
            for f in range(out_total_frames):
                self.check_cancel()
                canvas = np.zeros((out_h, out_w, 3), dtype=np.uint8)

                for idx, t in enumerate(tiles):
                    if idx >= cols * rows:
                        break
                    r = idx // cols
                    c = idx % cols
                    y0, y1 = r * tile_h, (r + 1) * tile_h
                    x0, x1 = c * tile_w, (c + 1) * tile_w

                    output_frames_active = f - t.get("delay", 0)
                    spd = t.get("speed", 1.0)
                    rel_frame = output_frames_active * spd

                    if output_frames_active < 0:
                        tile_img = input_frames[0].copy() if pre_roll_mode == "hold" else black_tile.copy()
                    elif t.get("trim_base", False) and output_frames_active >= total_in_frames:
                        tile_img = input_frames[-1].copy() if post_roll_mode == "hold" else black_tile.copy()
                    elif not t.get("repeat", False) and rel_frame >= total_in_frames:
                        tile_img = input_frames[-1].copy() if post_roll_mode == "hold" else black_tile.copy()
                    else:
                        # Frame indexing with Repeats support
                        if t.get("repeat", False) and total_in_frames > 0:
                            cycle = int(math.floor(rel_frame / total_in_frames))
                            src_idx = int(math.floor(rel_frame)) % total_in_frames
                        else:
                            cycle = 0
                            src_idx = min(int(math.floor(rel_frame)), total_in_frames - 1)

                        tile_img = input_frames[max(0, min(src_idx, total_in_frames - 1))].copy()

                        # Invert effect: Always inverted OR [0 1] Repeat Inversion Sequence
                        do_invert = t.get("invert", False)
                        if t.get("invert_on_repeat", False) and (cycle % 2 == 1):
                            do_invert = not do_invert

                        if do_invert:
                            tile_img = 255 - tile_img

                    if t.get("fliph", False) and t.get("flipv", False):
                        tile_img = np.flipud(np.fliplr(tile_img))
                    elif t.get("fliph", False):
                        tile_img = np.fliplr(tile_img)
                    elif t.get("flipv", False):
                        tile_img = np.flipud(tile_img)

                    tr = t.get("tint_r", 1.0)
                    tg = t.get("tint_g", 1.0)
                    tb = t.get("tint_b", 1.0)
                    mult = np.array([tb * rgb_norm_scale, tg * rgb_norm_scale, tr * rgb_norm_scale], dtype=np.float32)

                    if not np.allclose(mult, [1.0, 1.0, 1.0]):
                        tile_img = np.clip(tile_img.astype(np.float32) * mult, 0, 255).astype(np.uint8)

                    th_actual = min(tile_h, out_h - y0)
                    tw_actual = min(tile_w, out_w - x0)
                    canvas[y0:y0+th_actual, x0:x0+tw_actual] = tile_img[:th_actual, :tw_actual]

                enc_proc.stdin.write(canvas.tobytes())

                if f % 15 == 0 or f == out_total_frames - 1:
                    pct = (f + 1) / out_total_frames * 75.0
                    cur_size = os.path.getsize(temp_v) if os.path.exists(temp_v) else 0
                    self.progress(
                        pct,
                        f"Rendering frame {f+1}/{out_total_frames}",
                        stats={
                            "cur_duration": out_duration,
                            "cur_frames": out_total_frames,
                            "total_duration": prev_duration + out_duration,
                            "total_frames": prev_frames + out_total_frames,
                            "cur_size": cur_size,
                            "total_size": prev_files_size + cur_size
                        }
                    )

            enc_proc.stdin.close()
            enc_proc.wait()
        except Exception:
            enc_proc.kill()
            raise

        # Audio Rendering
        if info["has_audio"] and not settings.get("mute_audio", False):
            self.progress(78.0, "Extracting and mixing multi-tile audio...")
            raw_pcm = extract_pcm_audio(self.ffmpeg_path, input_video, info["sample_rate"], info["channels"])
            sr = info["sample_rate"]
            channels = info["channels"]

            # Trim base audio to match sample frames
            exact_input_samples = int(round((total_in_frames / fps) * sr))
            if len(raw_pcm) > exact_input_samples:
                raw_pcm = raw_pcm[:exact_input_samples]
            elif len(raw_pcm) < exact_input_samples:
                pad = np.zeros((exact_input_samples - len(raw_pcm), channels), dtype=np.float32)
                raw_pcm = np.vstack((raw_pcm, pad))

            total_audio_samples = int(math.ceil(out_duration * sr))
            out_pcm = np.zeros((total_audio_samples, channels), dtype=np.float32)

            for t in tiles:
                delay_samples = int(round((t.get("delay_exact", t.get("delay", 0)) / fps) * sr))
                tile_pcm = raw_pcm.copy()

                spd = t.get("speed", 1.0)
                if spd != 1.0 and len(tile_pcm) > 0:
                    tile_pcm = resample_audio(tile_pcm, spd)

                if t.get("repeat", False) and len(tile_pcm) > 0:
                    needed_samples = max(0, total_audio_samples - delay_samples)
                    if needed_samples > len(tile_pcm):
                        reps = int(math.ceil(needed_samples / len(tile_pcm)))
                        tile_pcm = np.tile(tile_pcm, (reps, 1))[:needed_samples]
                elif t.get("trim_base", False) and len(tile_pcm) > 0:
                    max_samples = int(math.ceil((total_in_frames / fps) * sr))
                    if len(tile_pcm) > max_samples:
                        tile_pcm = tile_pcm[:max_samples]

                vol_factor = t.get("volume", 1.0)
                tile_pcm *= vol_factor

                start_s = max(0, delay_samples)
                end_s = min(total_audio_samples, start_s + len(tile_pcm))
                insert_len = end_s - start_s
                if insert_len > 0:
                    out_pcm[start_s:end_s] += tile_pcm[:insert_len]

            out_pcm = self._apply_master_audio(out_pcm, settings, sr)
            self._write_wav(temp_a, out_pcm, sr, channels)

            self.progress(92.0, "Muxing video and audio streams...")
            mux_cmd = [
                self.ffmpeg_path, "-y",
                "-i", temp_v, "-i", temp_a,
                "-c:v", "copy", "-c:a", "aac", "-b:a", "320k",
                output_video
            ]
            self.run_cmd_with_logging(mux_cmd, settings.get("show_ffmpeg_logs", False), "Layering Mux")
        else:
            shutil.move(temp_v, output_video)

        shutil.rmtree(temp_dir, ignore_errors=True)
        final_size = os.path.getsize(output_video) if os.path.exists(output_video) else 0
        self.progress(
            100.0,
            "Render completed successfully!",
            stats={
                "cur_duration": out_duration,
                "cur_frames": out_total_frames,
                "total_duration": prev_duration + out_duration,
                "total_frames": prev_frames + out_total_frames,
                "cur_size": final_size,
                "total_size": prev_files_size + final_size
            }
        )

    # -------------------------------------------------------------------------
    # MODE 2: SPEEDING
    # -------------------------------------------------------------------------
    def process_speeding(self, input_video, output_video, settings, stats_context=None):
        self._fgap_logged = False
        self.log("[Speeding] Analyzing video and audio streams...")
        info = get_video_info(self.ffmpeg_path, input_video)
        speed = max(0.0001, settings["speed_factor"])
        repeat = max(1, settings["repeat_count"])
        method = settings.get("audio_method", "resample")

        fps = info["fps"]
        total_in_frames = info["frame_count"]
        if total_in_frames == 0:
            total_in_frames = int(round(info["duration"] * fps))

        sample_trim = settings.get("sample_trim", 0.0)
        if sample_trim > 0:
            total_in_frames = min(total_in_frames, max(1, int(round(sample_trim * fps))))

        temp_dir = tempfile.mkdtemp(prefix="illion_speed_")
        temp_a = os.path.join(temp_dir, "sped_audio.wav")

        sped_frames = max(1, int(round(total_in_frames / speed)))
        total_output_frames = sped_frames * repeat
        total_output_duration = total_output_frames / fps

        prev_files_size = stats_context.get("prev_files_size", 0) if stats_context else 0
        prev_duration = stats_context.get("prev_duration", 0.0) if stats_context else 0.0
        prev_frames = stats_context.get("prev_frames", 0) if stats_context else 0

        self.log(f"[Speeding] Speed: {speed}x | Repeat: {repeat}x | Single cycle: {sped_frames}f ({format_time(sped_frames/fps)}) | Total: {total_output_frames}f ({format_time(total_output_duration)})")

        has_audio = info["has_audio"] and not settings.get("mute_audio", False)
        if has_audio:
            self.progress(20.0, "Extracting and seamlessly aligning audio...")
            sr = info["sample_rate"]
            ch = info["channels"]
            pcm = extract_pcm_audio(self.ffmpeg_path, input_video, sr, ch)

            exact_input_samples = int(round((total_in_frames / fps) * sr))
            if len(pcm) > exact_input_samples:
                pcm = pcm[:exact_input_samples]
            elif len(pcm) < exact_input_samples:
                pad = np.zeros((exact_input_samples - len(pcm), ch), dtype=np.float32)
                pcm = np.vstack((pcm, pad))

            target_cycle_samples = int(round((sped_frames / fps) * sr))
            if method == "resample":
                sped_pcm = resample_audio(pcm, speed)
            elif method == "rubberband":
                sped_pcm = self._rubberband_audio(pcm, sr, ch, speed)
            else:
                sped_pcm = self._atempo_audio(pcm, sr, ch, speed)

            if len(sped_pcm) > target_cycle_samples:
                sped_pcm = sped_pcm[:target_cycle_samples]
            elif len(sped_pcm) < target_cycle_samples:
                pad = np.zeros((target_cycle_samples - len(sped_pcm), ch), dtype=np.float32)
                sped_pcm = np.vstack((sped_pcm, pad))

            # Filmora start delay is per iteration: every cycle gets its own delay + start fill
            sped_pcm = self._filmora_cycle(pcm, sped_pcm, sr, ch, speed, fps, settings, target_cycle_samples)

            rep_pcm = np.tile(sped_pcm, (repeat, 1))
            total_audio_samples = int(round(total_output_duration * sr))
            if len(rep_pcm) > total_audio_samples:
                rep_pcm = rep_pcm[:total_audio_samples]
            elif len(rep_pcm) < total_audio_samples:
                pad = np.zeros((total_audio_samples - len(rep_pcm), ch), dtype=np.float32)
                rep_pcm = np.vstack((rep_pcm, pad))

            if settings.get("join_click") == "soft" and repeat > 1:
                self.log(f"[Audio] Join click: softened ({repeat - 1} join(s), 1.5 ms de-click fade)")
                rep_pcm = declick_joins(rep_pcm, sr, [k * target_cycle_samples for k in range(1, repeat)])
            rep_pcm = self._apply_master_audio(rep_pcm, settings, sr)
            self._write_wav(temp_a, rep_pcm, sr, ch)

        self.progress(40.0, f"Rendering speed fractal ({total_output_frames} frames)...")
        vf = (
            f"setpts=(1/{speed})*PTS,"
            f"fps={fps},"
            f"trim=start_frame=0:end_frame={sped_frames},"
            f"loop=loop={repeat-1}:size={sped_frames}:start=0,"
            f"setpts=N/({fps}*TB)"
        ) if repeat > 1 else (
            f"setpts=(1/{speed})*PTS,"
            f"fps={fps},"
            f"trim=start_frame=0:end_frame={sped_frames},"
            f"setpts=N/({fps}*TB)"
        )

        cmd = [self.ffmpeg_path, "-y", "-i", input_video]
        if has_audio:
            cmd.extend(["-i", temp_a])
            cmd.extend([
                "-filter_complex", f"[0:v]{vf}[v_out]",
                "-map", "[v_out]", "-map", "1:a",
                "-c:a", "aac", "-b:a", "320k"
            ])
        else:
            cmd.extend([
                "-filter_complex", f"[0:v]{vf}[v_out]",
                "-map", "[v_out]"
            ])

        cmd.extend([
            "-c:v", settings.get("codec", "libx264"),
            "-preset", settings.get("preset", "veryfast"),
            "-crf", str(settings.get("crf", 22)),
            "-pix_fmt", "yuv420p",
            "-frames:v", str(total_output_frames),
            "-t", f"{total_output_duration:.6f}",
            output_video
        ])

        self.run_cmd_with_logging(cmd, settings.get("show_ffmpeg_logs", False), "Speeding Render")
        shutil.rmtree(temp_dir, ignore_errors=True)

        final_size = os.path.getsize(output_video) if os.path.exists(output_video) else 0
        self.progress(
            100.0,
            "Speeding render complete!",
            stats={
                "cur_duration": total_output_duration,
                "cur_frames": total_output_frames,
                "total_duration": prev_duration + total_output_duration,
                "total_frames": prev_frames + total_output_frames,
                "cur_size": final_size,
                "total_size": prev_files_size + final_size
            }
        )

    # -------------------------------------------------------------------------
    # MODE 3: OMEGA
    # -------------------------------------------------------------------------
    def process_omega(self, input_video, output_video, settings, stats_context=None):
        self._fgap_logged = False
        info = get_video_info(self.ffmpeg_path, input_video)
        fps = info["fps"]
        total_in_frames = info["frame_count"]
        if total_in_frames == 0:
            total_in_frames = int(round(info["duration"] * fps))

        sample_trim = settings.get("sample_trim", 0.0)
        if sample_trim > 0:
            total_in_frames = min(total_in_frames, max(1, int(round(sample_trim * fps))))

        speed_factor = max(1.0001, settings["speed_factor"])
        variant = settings.get("omega_variant", "standard")
        method = settings.get("audio_method", "resample")

        chunks = []
        if variant == "long":
            target_total_frames = int(round(total_in_frames * 2))
            step = 0
            while True:
                cur_speed = speed_factor ** step
                c_frames = int(round(total_in_frames / cur_speed))
                if c_frames < 1:
                    break
                chunks.append((step, cur_speed, c_frames))
                if c_frames == 1:
                    break
                step += 1

            curr_sum = sum(c[2] for c in chunks)
            if curr_sum < target_total_frames:
                diff = target_total_frames - curr_sum
                highest_speed = chunks[-1][1]
                for _ in range(diff):
                    chunks.append((step, highest_speed, 1))

            self.log(f"[Omega Long] Geometric expansion: starts at 1x -> total {target_total_frames} frames ({format_time(target_total_frames/fps)})")
        else:
            step = 1
            while True:
                cur_speed = speed_factor ** step
                c_frames = int(round(total_in_frames / cur_speed))
                if c_frames < 1:
                    break
                chunks.append((step, cur_speed, c_frames))
                if c_frames == 1:
                    break
                step += 1

            self.log(f"[Omega Standard] Cardinal progression: starts at 2x -> total {sum(c[2] for c in chunks)} frames ({format_time(sum(c[2] for c in chunks)/fps)})")

        total_omega_frames = sum(c[2] for c in chunks)
        total_omega_duration = total_omega_frames / fps

        temp_dir = tempfile.mkdtemp(prefix="illion_omega_")
        temp_a = os.path.join(temp_dir, "omega_audio.wav")
        sr = info["sample_rate"]
        ch = info["channels"]
        has_audio = info["has_audio"] and not settings.get("mute_audio", False)
        base_pcm = extract_pcm_audio(self.ffmpeg_path, input_video, sr, ch) if has_audio else None

        prev_files_size = stats_context.get("prev_files_size", 0) if stats_context else 0
        prev_duration = stats_context.get("prev_duration", 0.0) if stats_context else 0.0
        prev_frames = stats_context.get("prev_frames", 0) if stats_context else 0

        if has_audio and len(base_pcm) > 0:
            self.progress(15.0, "Synthesizing seamless gapless Omega audio...")
            chunk_pcm_list = []
            join_pts, _run = [], 0
            for s_idx, cur_speed, c_frames in chunks:
                target_samples = int(round((c_frames / fps) * sr))
                if method == "resample":
                    pcm_c = resample_audio(base_pcm, cur_speed)
                elif method == "rubberband":
                    pcm_c = self._rubberband_audio(base_pcm, sr, ch, cur_speed)
                else:
                    pcm_c = self._atempo_audio(base_pcm, sr, ch, cur_speed)

                if len(pcm_c) > target_samples:
                    pcm_c = pcm_c[:target_samples]
                elif len(pcm_c) < target_samples:
                    pad = np.zeros((target_samples - len(pcm_c), ch), dtype=np.float32)
                    pcm_c = np.vstack((pcm_c, pad))

                pcm_c = self._filmora_cycle(base_pcm, pcm_c, sr, ch, cur_speed, fps, settings, target_samples)
                chunk_pcm_list.append(pcm_c)
                _run += len(pcm_c)
                join_pts.append(_run)

            full_omega_pcm = np.vstack(chunk_pcm_list)
            target_tot_samples = int(round(total_omega_duration * sr))
            if len(full_omega_pcm) > target_tot_samples:
                full_omega_pcm = full_omega_pcm[:target_tot_samples]
            elif len(full_omega_pcm) < target_tot_samples:
                pad = np.zeros((target_tot_samples - len(full_omega_pcm), ch), dtype=np.float32)
                full_omega_pcm = np.vstack((full_omega_pcm, pad))

            if settings.get("join_click") == "soft" and len(join_pts) > 1:
                self.log(f"[Audio] Join click: softened ({len(join_pts) - 1} join(s), 1.5 ms de-click fade)")
                full_omega_pcm = declick_joins(full_omega_pcm, sr, join_pts[:-1])
            full_omega_pcm = self._apply_master_audio(full_omega_pcm, settings, sr)
            self._write_wav(temp_a, full_omega_pcm, sr, ch)

        chunk_v_files = []
        total_steps = len(chunks)
        for idx, (s_idx, cur_speed, c_frames) in enumerate(chunks):
            self.check_cancel()
            c_v = os.path.join(temp_dir, f"chunk_{idx}.mp4")
            pts_factor = 1.0 / cur_speed

            cmd_v = [
                self.ffmpeg_path, "-y", "-i", input_video,
                "-vf", f"setpts={pts_factor}*PTS,fps={fps}", "-r", str(fps),
                "-frames:v", str(c_frames),
                "-c:v", settings.get("codec", "libx264"),
                "-preset", settings.get("preset", "ultrafast"),
                "-crf", str(settings.get("crf", 22)),
                "-pix_fmt", "yuv420p",
                "-an", c_v
            ]
            subprocess.run(cmd_v, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=True)
            chunk_v_files.append(c_v)

            pct = 20.0 + ((idx + 1) / total_steps * 65.0)
            self.progress(pct, f"Omega step {idx+1}/{total_steps} ({cur_speed:.2f}x, {c_frames}f)")

        self.progress(88.0, "Fusing Omega sequence with monotonic timestamps...")
        inputs = []
        filter_parts = []
        for idx, cv in enumerate(chunk_v_files):
            inputs.extend(["-i", cv])
            filter_parts.append(f"[{idx}:v]")

        n = len(chunk_v_files)
        concat_v_filter = f"{''.join(filter_parts)}concat=n={n}:v=1:a=0,setpts=N/({fps}*TB)[v_out]"

        final_cmd = [self.ffmpeg_path, "-y", *inputs]
        if has_audio:
            final_cmd.extend(["-i", temp_a])
            final_cmd.extend([
                "-filter_complex", concat_v_filter,
                "-map", "[v_out]", "-map", f"{n}:a",
                "-c:a", "aac", "-b:a", "320k"
            ])
        else:
            final_cmd.extend([
                "-filter_complex", concat_v_filter,
                "-map", "[v_out]"
            ])

        final_cmd.extend([
            "-c:v", settings.get("codec", "libx264"),
            "-preset", settings.get("preset", "veryfast"),
            "-crf", str(settings.get("crf", 22)),
            "-pix_fmt", "yuv420p",
            "-frames:v", str(total_omega_frames),
            "-t", f"{total_omega_duration:.6f}",
            output_video
        ])

        self.run_cmd_with_logging(final_cmd, settings.get("show_ffmpeg_logs", False), "Omega Fuse")
        shutil.rmtree(temp_dir, ignore_errors=True)

        final_size = os.path.getsize(output_video) if os.path.exists(output_video) else 0
        self.progress(
            100.0,
            "Omega render complete!",
            stats={
                "cur_duration": total_omega_duration,
                "cur_frames": total_omega_frames,
                "total_duration": prev_duration + total_omega_duration,
                "total_frames": prev_frames + total_omega_frames,
                "cur_size": final_size,
                "total_size": prev_files_size + final_size
            }
        )

    # -------------------------------------------------------------------------
    # Audio Utilities
    # -------------------------------------------------------------------------
    def _apply_master_audio(self, pcm_data, settings, sr=48000):
        if settings.get("remove_dc_offset", False) and len(pcm_data) > 0:
            pcm_data = pcm_data - np.mean(pcm_data, axis=0)

        hp = settings.get("highpass_hz", 0.0)
        if hp and hp > 0 and len(pcm_data) > 0:
            pcm_data = highpass_audio(pcm_data, sr, hp)

        vol = settings.get("master_volume", 1.0)
        pcm_data = pcm_data * vol

        fb_db = settings.get("filmora_boost_db", 0.0)
        if fb_db and fb_db > 0 and len(pcm_data) > 0:
            self.log(f"[Audio] Filmora boost: +{fb_db:g} dB with look-ahead limiter")
            pcm_data = filmora_boost_audio(pcm_data, sr, fb_db)

        if settings.get("auto_boost", False) and len(pcm_data) > 0:
            pcm_data = auto_boost_audio(
                pcm_data,
                threshold_db=settings.get("boost_threshold_db", -30.0),
                target_db=settings.get("boost_target_db", -16.0),
                max_gain_db=settings.get("boost_max_gain_db", 40.0),
                log=self.log)

        balance = settings.get("balance_mode", "none")
        if balance == "clip":
            pcm_data = np.clip(pcm_data, -1.0, 1.0)
        elif balance == "normalize":
            peak = np.max(np.abs(pcm_data))
            if peak > 1e-5:
                pcm_data = (pcm_data / peak) * 0.98

        return pcm_data

    def _write_wav(self, path, pcm_data, sample_rate, channels):
        import wave
        pcm_16 = np.clip(pcm_data * 32767.0, -32768, 32767).astype(np.int16)
        with wave.open(path, "wb") as wf:
            wf.setnchannels(channels)
            wf.setsampwidth(2)
            wf.setframerate(sample_rate)
            wf.writeframes(pcm_16.tobytes())

    def _rubberband_audio(self, pcm_data, sr, ch, speed):
        """Filmora-style pitch-preserved speed (Rubber Band classic real-time engine)."""
        if not HAS_PYLIBRB:
            if not getattr(self, "_rb_warned", False):
                self._rb_warned = True
                self.log("[Audio] Rubber Band not installed (pip install pylibrb) - falling back to atempo.")
            return self._atempo_audio(pcm_data, sr, ch, speed)
        try:
            return rubberband_stretch(pcm_data, sr, speed)
        except Exception as e:
            if not getattr(self, "_rb_warned", False):
                self._rb_warned = True
                self.log(f"[Audio] Rubber Band failed ({e}) - falling back to atempo.")
            return self._atempo_audio(pcm_data, sr, ch, speed)

    def _filmora_cycle(self, src_pcm, cycle_pcm, sr, ch, speed, fps, settings, target_samples):
        """Filmora start delay for ONE iteration (a sped-up copy of the sample). Only used by the
        rubberband method. Each cycle is pushed gap_ms later and cut back to target_samples, so
        the result looks like [x2 sample + 80ms][x2 sample + 80ms]...

        Start fill modes:
          silence    - empty gap
          repeat     - raw first video frame looped into the gap
          rubberband - the gap is produced BY Rubber Band: the first gap*speed samples of the
                       source are fed through the stretcher right before the real sample, in the
                       same stream. The fill is the engine's own (stretched) start-up output,
                       phase-continuous with what follows, and it is exactly gap_ms long at any
                       speed."""
        ms = float(settings.get("filmora_gap_ms", 0.0) or 0.0)
        if settings.get("audio_method") != "rubberband" or ms <= 0 or len(cycle_pcm) == 0:
            return cycle_pcm
        mode = settings.get("filmora_gap_mode", "silence")
        gap = int(max(0, min(round(ms / 1000.0 * sr), target_samples)))
        if gap <= 0:
            return cycle_pcm
        if not getattr(self, "_fgap_logged", False):
            self._fgap_logged = True
            self.log(f"[Audio] Filmora start delay: {ms:g} ms ({ms / 1000.0 * fps:.2f} frames @ {fps:g} fps) "
                     f"on EVERY iteration, start fill = {mode}")
        if mode == "rubberband":
            if HAS_PYLIBRB and src_pcm is not None and len(src_pcm) > 0:
                try:
                    pre_in = max(1, int(round(gap * float(speed))))
                    reps = int(math.ceil(pre_in / len(src_pcm)))
                    head = np.tile(src_pcm, (reps, 1))[:pre_in]
                    stream = np.vstack((head, src_pcm)).astype(np.float32)
                    out = rubberband_stretch(stream, sr, speed)
                    if len(out) > target_samples:
                        out = out[:target_samples]
                    elif len(out) < target_samples:
                        out = np.vstack((out, np.zeros((target_samples - len(out), ch), dtype=np.float32)))
                    return np.ascontiguousarray(out, dtype=np.float32)
                except Exception as e:
                    if not getattr(self, "_rbfill_warned", False):
                        self._rbfill_warned = True
                        self.log(f"[Audio] Rubber Band start fill failed ({e}) - using silence fill.")
            mode = "silence"
        return apply_filmora_gap(cycle_pcm, gap, int(round(sr / fps)), mode)

    def _atempo_audio(self, pcm_data, sr, ch, speed):
        factors = []
        rem = speed
        while rem > 2.0:
            factors.append(2.0)
            rem /= 2.0
        while rem < 0.5:
            factors.append(0.5)
            rem /= 0.5
        factors.append(rem)

        filter_str = ",".join([f"atempo={f:.4f}" for f in factors])
        temp_in = tempfile.mktemp(suffix=".wav")
        temp_out = tempfile.mktemp(suffix=".wav")

        self._write_wav(temp_in, pcm_data, sr, ch)
        cmd = [self.ffmpeg_path, "-y", "-i", temp_in, "-af", filter_str, temp_out]
        subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=True)

        res = extract_pcm_audio(self.ffmpeg_path, temp_out, sr, ch)
        for p in (temp_in, temp_out):
            if os.path.exists(p):
                os.remove(p)
        return res


# =============================================================================
# Modern Purple Dark Theme GUI (Tkinter)
# =============================================================================

DEFAULT_OVERRIDE_CODE = """# Dynamic Python Script Override (Evaluated per-tile per-iteration)
def get_tile(i, r, c, cols, rows, iteration, total_iterations, total_frames, fps, duration):
    delay = i * iteration
    speed = 1.0 + (iteration - 1) * 0.1
    
    hue = (i / max(1, cols * rows) + (iteration - 1) * 0.15) % 1.0
    rgb = colorsys.hsv_to_rgb(hue, 1.0, 1.0)
    
    return {
        "delay": delay,
        "speed": speed,
        "tint": [rgb[0] * 1.5, rgb[1] * 1.5, rgb[2] * 1.5],
        "volume": 1.0,
        "fliph": (iteration % 2 == 0) and (c % 2 == 1),
        "flipv": False,
        "trim_base": False,
        "is_master": False,
        "repeat": False,
        "invert": False,
        "invert_on_repeat": False
    }
"""

DEFAULT_FORMULA_CODE = """# Python Formula Generator
dist = math.sqrt((r - rows / 2.0 + 0.5) ** 2 + (c - cols / 2.0 + 0.5) ** 2)
hue = (dist / max(1.0, float(max(cols, rows)))) % 1.0
rgb = colorsys.hsv_to_rgb(hue, 1.0, 1.0)

result = {
    "delay": int(dist * 2),
    "speed": 1.0,
    "tint": [rgb[0] * 1.5, rgb[1] * 1.5, rgb[2] * 1.5],
    "volume": 1.0, 
    "fliph": (c % 2 == 1),
    "flipv": False,
    "trim_base": False,
    "is_master": False,
    "repeat": False,
    "invert": False,
    "invert_on_repeat": False
}
"""

class IllionUtilsApp:
    def __init__(self, root):
        self.root = root
        self.root.title("IllionUtils (v0.7.3) — Video Fractal & Iteration Suite")
        self.root.geometry("1220x930")
        self.root.minsize(1050, 780)

        self.C_BG = "#13101c"
        self.C_CARD = "#1c172b"
        self.C_ENTRY = "#251f38"
        self.C_ACCENT = "#8b5cf6"
        self.C_HOVER = "#a78bfa"
        self.C_TEXT = "#f5f3ff"
        self.C_MUTED = "#a7a1b8"
        self.C_CONSOLE = "#0b0912"
        self.C_SUCCESS = "#10b981"
        self.C_BORDER = "#3b2d59"
        self.C_SELECTED = "#c084fc"

        self.root.configure(bg=self.C_BG)
        self.ffmpeg_path = find_ffmpeg()

        self.active_mode = "layering"
        self.current_view = "layering"

        self.tiles_data = []
        self.tile_widgets = []
        self.selected_tile_idx = 0
        self.is_updating_ui = False

        self.override_code = DEFAULT_OVERRIDE_CODE
        self.formula_code = DEFAULT_FORMULA_CODE

        self.worker_thread = None
        self.engine = None

        self._setup_theme()
        self._build_ui()

        self.log_msg("Initialized IllionUtils (v0.7.3) successfully.")
        self.log_msg("✨ Vibe coded by RaxiTheFloof, Jinic-2K8 & NewFall ✨")
        if self.ffmpeg_path:
            self.log_msg(f"FFmpeg detected: {self.ffmpeg_path}")
        else:
            self.log_msg("[WARN] ffmpeg.exe not found automatically. Please browse and select it.")

    def _setup_theme(self):
        self.root.option_add("*TCombobox*Listbox.background", self.C_ENTRY)
        self.root.option_add("*TCombobox*Listbox.foreground", self.C_TEXT)
        self.root.option_add("*TCombobox*Listbox.selectBackground", self.C_ACCENT)
        self.root.option_add("*TCombobox*Listbox.selectForeground", "#ffffff")
        self.root.option_add("*TCombobox*Listbox.font", ("Segoe UI", 9))
        self.root.option_add("*TCombobox*Listbox.relief", "flat")

        style = ttk.Style()
        style.theme_use("clam")

        style.configure(".", background=self.C_BG, foreground=self.C_TEXT, font=("Segoe UI", 9))
        style.configure("Card.TFrame", background=self.C_CARD, relief="flat")
        style.configure("TLabel", background=self.C_CARD, foreground=self.C_TEXT)
        style.configure("Muted.TLabel", background=self.C_CARD, foreground=self.C_MUTED, font=("Segoe UI", 8))
        style.configure("Header.TLabel", background=self.C_CARD, foreground=self.C_TEXT, font=("Segoe UI", 10, "bold"))
        style.configure("Banner.TLabel", background=self.C_BG, foreground=self.C_ACCENT, font=("Segoe UI", 15, "bold"))
        style.configure("Credit.TLabel", background=self.C_BG, foreground=self.C_HOVER, font=("Segoe UI", 9, "italic"))

        style.configure("TCombobox", fieldbackground=self.C_ENTRY, background=self.C_CARD, foreground=self.C_TEXT,
                        arrowcolor=self.C_HOVER, borderwidth=0)
        style.map("TCombobox", fieldbackground=[("readonly", self.C_ENTRY)])

        style.configure("TCheckbutton", background=self.C_CARD, foreground=self.C_TEXT)
        style.map("TCheckbutton", background=[("active", self.C_CARD)])

        style.configure("Purple.Horizontal.TProgressbar",
                        troughcolor=self.C_ENTRY,
                        background=self.C_ACCENT,
                        lightcolor=self.C_HOVER,
                        darkcolor=self.C_ACCENT,
                        bordercolor=self.C_CARD)

    def _build_ui(self):
        top_frame = tk.Frame(self.root, bg=self.C_BG, pady=4, padx=16)
        top_frame.pack(fill=tk.X)

        title_lbl = ttk.Label(top_frame, text="🔮 IllionUtils (v0.7.3) — Video Fractal & Iteration Suite", style="Banner.TLabel")
        title_lbl.pack(side=tk.LEFT)

        credit_lbl = ttk.Label(top_frame, text="✨ Vibe coded by RaxiTheFloof, Jinic-2K8 & NewFall", style="Credit.TLabel")
        credit_lbl.pack(side=tk.RIGHT, pady=4)

        self.main_paned = tk.PanedWindow(self.root, orient=tk.VERTICAL, bg=self.C_BG,
                                         sashwidth=6, sashrelief="flat", bd=0)
        self.main_paned.pack(fill=tk.BOTH, expand=True, padx=16, pady=4)

        top_pane = tk.Frame(self.main_paned, bg=self.C_BG)
        self.main_paned.add(top_pane, minsize=450)

        self._build_io_card(top_pane)

        self.tab_bar = tk.Frame(top_pane, bg=self.C_BG)
        self.tab_bar.pack(fill=tk.X, pady=(2, 6))

        self.mode_tabs_frame = tk.Frame(self.tab_bar, bg=self.C_BG)
        self.mode_tabs_frame.pack(side=tk.LEFT)

        self.settings_tabs_frame = tk.Frame(self.tab_bar, bg=self.C_BG)
        self.settings_tabs_frame.pack(side=tk.RIGHT)

        self.page_container = tk.Frame(top_pane, bg=self.C_CARD)
        self.page_container.pack(fill=tk.BOTH, expand=True)

        self.page_layering = tk.Frame(self.page_container, bg=self.C_CARD, padx=10, pady=6)
        self.page_speeding = tk.Frame(self.page_container, bg=self.C_CARD, padx=12, pady=10)
        self.page_omega = tk.Frame(self.page_container, bg=self.C_CARD, padx=12, pady=10)
        self.page_audio = tk.Frame(self.page_container, bg=self.C_CARD, padx=12, pady=10)
        self.page_iter = tk.Frame(self.page_container, bg=self.C_CARD, padx=12, pady=10)

        self.pages = {
            "layering": self.page_layering,
            "speeding": self.page_speeding,
            "omega": self.page_omega,
            "audio": self.page_audio,
            "iter": self.page_iter
        }

        self._build_tab_layering(self.page_layering)
        self._build_tab_speeding(self.page_speeding)
        self._build_tab_omega(self.page_omega)
        self._build_tab_audio(self.page_audio)
        self._build_tab_iteration(self.page_iter)

        bottom_pane = tk.Frame(self.main_paned, bg=self.C_BG)
        self.main_paned.add(bottom_pane, minsize=160)

        self._build_bottom_controls(bottom_pane)
        self._switch_tab("layering")

    def _build_io_card(self, parent):
        io_card = tk.LabelFrame(parent, text=" 📂 File Routing & Output Options ",
                                bg=self.C_CARD, fg=self.C_HOVER,
                                font=("Segoe UI", 10, "bold"), bd=1, relief="solid", padx=10, pady=4)
        io_card.pack(fill=tk.X, pady=(0, 4))

        tk.Label(io_card, text="Input Video:", bg=self.C_CARD, fg=self.C_TEXT).grid(row=0, column=0, sticky="w", pady=2)
        self.ent_input = tk.Entry(io_card, bg=self.C_ENTRY, fg=self.C_TEXT, insertbackground=self.C_TEXT, relief="flat", width=50)
        self.ent_input.grid(row=0, column=1, sticky="we", padx=6, pady=2)
        self._create_button(io_card, "Browse Video...", self._browse_input).grid(row=0, column=2, padx=4)

        preset_box = tk.Frame(io_card, bg=self.C_CARD)
        preset_box.grid(row=0, column=3, rowspan=2, padx=6)
        self._create_button(preset_box, "💾 Export Preset JSON...", self._export_preset_json).pack(fill=tk.X, pady=1)
        self._create_button(preset_box, "📂 Import Preset JSON...", self._import_preset_json).pack(fill=tk.X, pady=1)

        tk.Label(io_card, text="Output Dir:", bg=self.C_CARD, fg=self.C_TEXT).grid(row=1, column=0, sticky="w", pady=2)
        self.ent_out_dir = tk.Entry(io_card, bg=self.C_ENTRY, fg=self.C_TEXT, insertbackground=self.C_TEXT, relief="flat")
        self.ent_out_dir.grid(row=1, column=1, sticky="we", padx=6, pady=2)
        self.ent_out_dir.insert(0, os.path.abspath("./output"))
        self._create_button(io_card, "Select Folder...", self._browse_out_dir).grid(row=1, column=2, padx=4)

        pat_frame = tk.Frame(io_card, bg=self.C_CARD)
        pat_frame.grid(row=2, column=0, columnspan=4, sticky="we", pady=2)

        tk.Label(pat_frame, text="Name Pattern:", bg=self.C_CARD, fg=self.C_TEXT).pack(side=tk.LEFT)
        self.ent_pattern = tk.Entry(pat_frame, bg=self.C_ENTRY, fg=self.C_TEXT, insertbackground=self.C_TEXT, relief="flat", width=26)
        self.ent_pattern.pack(side=tk.LEFT, padx=6)
        self.ent_pattern.insert(0, "{name}_{mode}_iter{iter}")

        ttk.Label(pat_frame, text="(Vars: {name}, {iter}, {mode}, {grid})", style="Muted.TLabel").pack(side=tk.LEFT, padx=4)

        self._create_button(pat_frame, "FFmpeg Executable...", self._browse_ffmpeg).pack(side=tk.RIGHT, padx=4)
        self.lbl_ffmpeg_status = tk.Label(pat_frame, text="FFmpeg: Ready" if self.ffmpeg_path else "FFmpeg: Missing",
                                          bg=self.C_CARD, fg=self.C_SUCCESS if self.ffmpeg_path else "#ef4444")
        self.lbl_ffmpeg_status.pack(side=tk.RIGHT, padx=6)

        opts_row = tk.Frame(io_card, bg=self.C_CARD)
        opts_row.grid(row=3, column=0, columnspan=4, sticky="w", pady=(3, 1))

        tk.Label(opts_row, text="Sample Trim (s):", bg=self.C_CARD, fg="#38bdf8", font=("Segoe UI", 9, "bold")).pack(side=tk.LEFT, padx=(0, 4))
        self.ent_sample_trim = tk.Entry(opts_row, bg=self.C_ENTRY, fg=self.C_TEXT, insertbackground=self.C_TEXT, relief="flat", width=7, justify=tk.RIGHT)
        self.ent_sample_trim.pack(side=tk.LEFT, padx=(0, 2))
        self.ent_sample_trim.insert(0, "0")
        tk.Label(opts_row, text="(0 = full)", bg=self.C_CARD, fg=self.C_MUTED, font=("Segoe UI", 7)).pack(side=tk.LEFT, padx=(0, 14))

        self.var_prepend_original = tk.BooleanVar(value=True)
        tk.Checkbutton(
            opts_row,
            text="Include original input video at the very beginning of output",
            variable=self.var_prepend_original,
            bg=self.C_CARD, fg=self.C_HOVER,
            font=("Segoe UI", 9, "bold"),
            selectcolor=self.C_ENTRY, activebackground=self.C_CARD
        ).pack(side=tk.LEFT)

        io_card.columnconfigure(1, weight=1)

    def _build_bottom_controls(self, parent):
        self.progress_var = tk.DoubleVar(value=0.0)
        self.progress_bar = ttk.Progressbar(parent, variable=self.progress_var,
                                            maximum=100.0, style="Purple.Horizontal.TProgressbar")
        self.progress_bar.pack(fill=tk.X, pady=(2, 2))

        status_row = tk.Frame(parent, bg=self.C_BG)
        status_row.pack(fill=tk.X, pady=1)

        self.lbl_status = tk.Label(status_row, text="Idle / Ready", bg=self.C_BG, fg=self.C_MUTED, font=("Segoe UI", 9))
        self.lbl_status.pack(side=tk.LEFT)

        self.lbl_armed_badge = tk.Label(status_row, text="ARMED: ▶ 1. Layering",
                                        bg=self.C_ACCENT, fg="#ffffff",
                                        font=("Segoe UI", 8, "bold"), padx=8, pady=1, relief="flat")
        self.lbl_armed_badge.pack(side=tk.RIGHT, padx=(4, 8))

        self.btn_cancel = tk.Button(status_row, text="Cancel", command=self._cancel_render,
                                    bg="#ef4444", fg="#ffffff", activebackground="#dc2626",
                                    activeforeground="#ffffff", disabledforeground="#ffffff",
                                    relief="flat", font=("Segoe UI", 9, "bold"), padx=12, state=tk.DISABLED)
        self.btn_cancel.pack(side=tk.RIGHT, padx=4)

        self.btn_render = tk.Button(status_row, text="🚀 START RENDER", command=self._start_render,
                                    bg=self.C_ACCENT, fg="#ffffff", activebackground=self.C_HOVER,
                                    relief="flat", font=("Segoe UI", 10, "bold"), padx=22, pady=2)
        self.btn_render.pack(side=tk.RIGHT, padx=4)

        stats_row = tk.Frame(parent, bg=self.C_ENTRY, bd=1, relief="solid", padx=6, pady=2)
        stats_row.pack(fill=tk.X, pady=2)

        self.lbl_stats_video = tk.Label(
            stats_row,
            text="⏱️ Video Length: -- | Total Videos Length: --",
            bg=self.C_ENTRY, fg=self.C_HOVER, font=("Segoe UI", 8, "bold")
        )
        self.lbl_stats_video.pack(side=tk.LEFT)

        self.lbl_stats_files = tk.Label(
            stats_row,
            text="💾 Current Size: -- | Total Output Size: --",
            bg=self.C_ENTRY, fg=self.C_SUCCESS, font=("Segoe UI", 8, "bold")
        )
        self.lbl_stats_files.pack(side=tk.RIGHT)

        console_box = tk.Frame(parent, bg=self.C_CONSOLE, bd=1, relief="solid")
        console_box.pack(fill=tk.BOTH, expand=True, pady=(2, 0))

        c_scroll = ttk.Scrollbar(console_box, orient=tk.VERTICAL)
        self.console = tk.Text(console_box, bg=self.C_CONSOLE, fg="#e2e8f0",
                               insertbackground=self.C_TEXT, relief="flat",
                               yscrollcommand=c_scroll.set, font=("Consolas", 8))
        c_scroll.config(command=self.console.yview)

        c_scroll.pack(side=tk.RIGHT, fill=tk.Y)
        self.console.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

    def _create_button(self, parent, text, command):
        return tk.Button(parent, text=text, command=command,
                         bg=self.C_ENTRY, fg=self.C_TEXT, activebackground=self.C_ACCENT,
                         activeforeground="#ffffff", relief="flat", padx=8, pady=2,
                         font=("Segoe UI", 8, "bold"))

    # -------------------------------------------------------------------------
    # Custom Split Tab Bar Switching
    # -------------------------------------------------------------------------
    def _switch_tab(self, tab_id):
        if tab_id in ("layering", "speeding", "omega"):
            self.active_mode = tab_id
        self.current_view = tab_id

        for p in self.pages.values():
            p.pack_forget()
        self.pages[tab_id].pack(fill=tk.BOTH, expand=True)

        self._render_tab_buttons()

    def _render_tab_buttons(self):
        for w in self.mode_tabs_frame.winfo_children():
            w.destroy()
        for w in self.settings_tabs_frame.winfo_children():
            w.destroy()

        mode_defs = [
            ("layering", "🧩 1. Layering"),
            ("speeding", "⚡ 2. Speeding"),
            ("omega", "🌀 3. Omega Fractal")
        ]

        for m_id, label in mode_defs:
            is_active_mode = (self.active_mode == m_id)
            is_viewed = (self.current_view == m_id)

            border_col = "#8b5cf6" if is_active_mode else self.C_BG
            btn_bg = "#271d3d" if is_viewed else self.C_ENTRY
            btn_fg = "#ffffff" if is_active_mode else self.C_TEXT

            display_text = f" ▶ {label} " if is_active_mode else f"   {label} "

            border_box = tk.Frame(self.mode_tabs_frame, bg=border_col, bd=2)
            border_box.pack(side=tk.LEFT, padx=3)

            btn = tk.Button(
                border_box, text=display_text,
                command=lambda mid=m_id: self._switch_tab(mid),
                bg=btn_bg, fg=btn_fg, activebackground=self.C_ACCENT,
                activeforeground="#ffffff", relief="flat",
                font=("Segoe UI", 9, "bold" if is_active_mode else "normal"),
                padx=10, pady=4
            )
            btn.pack()

        settings_defs = [
            ("iter", "🔁 Iteration & Merge"),
            ("audio", "🔊 Audio FX")
        ]

        for s_id, label in settings_defs:
            is_viewed = (self.current_view == s_id)
            btn_bg = "#271d3d" if is_viewed else self.C_ENTRY
            btn_fg = self.C_SELECTED if is_viewed else self.C_TEXT

            border_box = tk.Frame(self.settings_tabs_frame, bg=self.C_BG, bd=2)
            border_box.pack(side=tk.RIGHT, padx=3)

            btn = tk.Button(
                border_box, text=f" {label} ",
                command=lambda sid=s_id: self._switch_tab(sid),
                bg=btn_bg, fg=btn_fg, activebackground=self.C_ACCENT,
                activeforeground="#ffffff", relief="flat",
                font=("Segoe UI", 9), padx=10, pady=4
            )
            btn.pack()

        mode_titles = {
            "layering": "▶ 1. Layering",
            "speeding": "▶ 2. Speeding",
            "omega": "▶ 3. Omega"
        }
        self.lbl_armed_badge.config(text=f"ARMED: {mode_titles.get(self.active_mode, 'UNKNOWN')}")

    # -------------------------------------------------------------------------
    # UI Tab 1: Visual Layering Mode
    # -------------------------------------------------------------------------
    def _build_tab_layering(self, parent):
        top_ctrl = tk.Frame(parent, bg=self.C_CARD)
        top_ctrl.pack(fill=tk.X, pady=(0, 4))

        tk.Label(top_ctrl, text="Grid Cols:", bg=self.C_CARD, fg=self.C_TEXT).pack(side=tk.LEFT, padx=2)
        self.spn_cols = tk.Spinbox(top_ctrl, from_=1, to=8, width=3, bg=self.C_ENTRY, fg=self.C_TEXT, relief="flat")
        self.spn_cols.delete(0, tk.END)
        self.spn_cols.insert(0, "2")
        self.spn_cols.pack(side=tk.LEFT, padx=2)

        tk.Label(top_ctrl, text="Rows:", bg=self.C_CARD, fg=self.C_TEXT).pack(side=tk.LEFT, padx=2)
        self.spn_rows = tk.Spinbox(top_ctrl, from_=1, to=8, width=3, bg=self.C_ENTRY, fg=self.C_TEXT, relief="flat")
        self.spn_rows.delete(0, tk.END)
        self.spn_rows.insert(0, "2")
        self.spn_rows.pack(side=tk.LEFT, padx=2)

        self._create_button(top_ctrl, "Generate Grid", self._rebuild_visual_grid).pack(side=tk.LEFT, padx=4)

        tk.Label(top_ctrl, text="AA:", bg=self.C_CARD, fg=self.C_TEXT).pack(side=tk.LEFT, padx=(6, 2))
        self.cmb_aa = ttk.Combobox(top_ctrl, values=[
            "AREA (Crisp / Best Downscale)",
            "LINEAR (Fast Bilinear)",
            "CUBIC (Smooth Bicubic)",
            "NEAREST (Pixelated)"
        ], state="readonly", width=18)
        self.cmb_aa.current(0)
        self.cmb_aa.pack(side=tk.LEFT, padx=2)

        tk.Label(top_ctrl, text="Pre:", bg=self.C_CARD, fg=self.C_TEXT).pack(side=tk.LEFT, padx=2)
        self.cmb_preroll = ttk.Combobox(top_ctrl, values=["black", "hold"], state="readonly", width=5)
        self.cmb_preroll.current(0)
        self.cmb_preroll.pack(side=tk.LEFT)

        tk.Label(top_ctrl, text="Post:", bg=self.C_CARD, fg=self.C_TEXT).pack(side=tk.LEFT, padx=2)
        self.cmb_postroll = ttk.Combobox(top_ctrl, values=["black", "hold"], state="readonly", width=5)
        self.cmb_postroll.current(0)
        self.cmb_postroll.pack(side=tk.LEFT)

        self.var_normalize_rgb = tk.BooleanVar(value=False)
        chk_norm = tk.Checkbutton(
            top_ctrl, text="Normalize RGB", variable=self.var_normalize_rgb,
            bg=self.C_CARD, fg="#38bdf8", font=("Segoe UI", 8, "bold"),
            selectcolor=self.C_ENTRY, activebackground=self.C_CARD
        )
        chk_norm.pack(side=tk.LEFT, padx=(5, 2))

        self.var_use_override = tk.BooleanVar(value=False)
        chk_override = tk.Checkbutton(top_ctrl, text="Dynamic Script", variable=self.var_use_override,
                                      bg=self.C_CARD, fg="#e879f9", font=("Segoe UI", 8, "bold"),
                                      selectcolor=self.C_ENTRY, activebackground=self.C_CARD)
        chk_override.pack(side=tk.LEFT, padx=(5, 2))
        self._create_button(top_ctrl, "📝 Script...", self._open_override_editor_window).pack(side=tk.LEFT, padx=2)

        split_pane = tk.Frame(parent, bg=self.C_CARD)
        split_pane.pack(fill=tk.BOTH, expand=True)

        left_col = tk.Frame(split_pane, bg=self.C_CARD)
        left_col.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=(0, 6))

        grid_top = tk.Frame(left_col, bg=self.C_CARD)
        grid_top.pack(fill=tk.X, pady=(0, 2))
        tk.Label(grid_top, text="🖥️ Visual Grid (Click tile to edit):",
                 bg=self.C_CARD, fg=self.C_HOVER, font=("Segoe UI", 9, "bold")).pack(side=tk.LEFT)

        self._create_button(grid_top, "⚡ Python Formula...", self._open_formula_window).pack(side=tk.RIGHT, padx=2)

        viewport_frame = tk.Frame(left_col, bg=self.C_ENTRY, bd=1, relief="solid")
        viewport_frame.pack(fill=tk.BOTH, expand=True, pady=2)

        self.grid_canvas = tk.Canvas(viewport_frame, bg=self.C_ENTRY, highlightthickness=0)
        v_bar = ttk.Scrollbar(viewport_frame, orient=tk.VERTICAL, command=self.grid_canvas.yview)
        h_bar = ttk.Scrollbar(viewport_frame, orient=tk.HORIZONTAL, command=self.grid_canvas.xview)
        self.grid_inner = tk.Frame(self.grid_canvas, bg=self.C_ENTRY)

        self.grid_canvas.create_window((0, 0), window=self.grid_inner, anchor="nw")
        self.grid_canvas.configure(xscrollcommand=h_bar.set, yscrollcommand=v_bar.set)

        self.grid_canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        v_bar.pack(side=tk.RIGHT, fill=tk.Y)
        h_bar.pack(side=tk.BOTTOM, fill=tk.X)

        self.grid_inner.bind("<Configure>", lambda e: self.grid_canvas.configure(scrollregion=self.grid_canvas.bbox("all")))

        presets_bar = tk.Frame(left_col, bg=self.C_CARD)
        presets_bar.pack(fill=tk.X, pady=2)
        self._create_button(presets_bar, "Sierpinski [0 1]", lambda: self._apply_tile_preset("sierpinski")).pack(side=tk.LEFT, padx=2)
        self._create_button(presets_bar, "Cascade (0,1,2,3...)", lambda: self._apply_tile_preset("cascade")).pack(side=tk.LEFT, padx=2)
        self._create_button(presets_bar, "Zero Delay", lambda: self._apply_tile_preset("zero")).pack(side=tk.LEFT, padx=2)
        self._create_button(presets_bar, "Rainbow Tint", lambda: self._apply_tile_preset("rainbow")).pack(side=tk.LEFT, padx=2)
        self._create_button(presets_bar, "Reset All", lambda: self._apply_tile_preset("reset")).pack(side=tk.LEFT, padx=2)

        right_col = tk.LabelFrame(split_pane, text=" 🎛️ Tile Inspector ",
                                  bg=self.C_CARD, fg=self.C_SELECTED,
                                  font=("Segoe UI", 10, "bold"), bd=1, relief="solid", padx=4, pady=4)
        right_col.pack(side=tk.RIGHT, fill=tk.Y, padx=(4, 0))
        right_col.pack_propagate(False)
        right_col.config(width=300)

        inspector_canvas = tk.Canvas(right_col, bg=self.C_CARD, highlightthickness=0, width=280)
        inspector_scroll = ttk.Scrollbar(right_col, orient=tk.VERTICAL, command=inspector_canvas.yview)
        right_inner = tk.Frame(inspector_canvas, bg=self.C_CARD, padx=4, pady=0)

        inspector_win_id = inspector_canvas.create_window((0, 0), window=right_inner, anchor="nw")
        inspector_canvas.configure(yscrollcommand=inspector_scroll.set)

        inspector_canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        inspector_scroll.pack(side=tk.RIGHT, fill=tk.Y)

        def _on_inspector_frame_configure(event=None):
            inspector_canvas.configure(scrollregion=inspector_canvas.bbox("all"))

        def _on_inspector_canvas_configure(event):
            inspector_canvas.itemconfig(inspector_win_id, width=event.width)

        right_inner.bind("<Configure>", _on_inspector_frame_configure)
        inspector_canvas.bind("<Configure>", _on_inspector_canvas_configure)

        def _on_inspector_mousewheel(event):
            delta = event.delta
            if delta == 0 and hasattr(event, "num"):
                delta = -120 if event.num == 4 else 120
            inspector_canvas.yview_scroll(int(-1 * (delta / 120)), "units")

        def _bind_inspector_wheel(_e=None):
            inspector_canvas.bind_all("<MouseWheel>", _on_inspector_mousewheel)
            inspector_canvas.bind_all("<Button-4>", _on_inspector_mousewheel)
            inspector_canvas.bind_all("<Button-5>", _on_inspector_mousewheel)

        def _unbind_inspector_wheel(_e=None):
            inspector_canvas.unbind_all("<MouseWheel>")
            inspector_canvas.unbind_all("<Button-4>")
            inspector_canvas.unbind_all("<Button-5>")

        inspector_canvas.bind("<Enter>", _bind_inspector_wheel)
        inspector_canvas.bind("<Leave>", _unbind_inspector_wheel)

        self.lbl_selected_title = tk.Label(right_inner, text="Selected: Tile #1 (0, 0)",
                                           bg=self.C_CARD, fg=self.C_TEXT, font=("Segoe UI", 9, "bold"))
        self.lbl_selected_title.pack(anchor="w", pady=(0, 4))

        self.ent_delay, self.scale_delay = self._create_slider_entry_row(
            right_inner, "Delay (frames):", from_=0, to=120, default=0, is_int=True
        )
        tk.Label(right_inner, text="(Uncapped inputs • Math equations e.g. 4/3 supported)", bg=self.C_CARD, fg=self.C_MUTED, font=("Segoe UI", 7, "italic")).pack(anchor="e")

        row_delay_rand = tk.Frame(right_inner, bg=self.C_CARD)
        row_delay_rand.pack(fill=tk.X, pady=(2, 0))
        tk.Label(row_delay_rand, text="Randomize (a-b or a&b):", bg=self.C_CARD, fg="#facc15", font=("Segoe UI", 8)).pack(side=tk.LEFT)
        self.ent_delay_rand = tk.Entry(row_delay_rand, width=14, bg=self.C_ENTRY, fg="#facc15",
                                       insertbackground=self.C_TEXT, relief="flat", justify=tk.RIGHT, font=("Segoe UI", 8, "bold"))
        self.ent_delay_rand.pack(side=tk.RIGHT)
        self.ent_delay_rand.bind("<Return>", lambda e: self._on_inspector_change())
        self.ent_delay_rand.bind("<FocusOut>", lambda e: self._on_inspector_change())

        row_delay_fps = tk.Frame(right_inner, bg=self.C_CARD)
        row_delay_fps.pack(fill=tk.X, pady=(2, 0))
        tk.Label(row_delay_fps, text="Delay FPS (0 = off):", bg=self.C_CARD, fg="#38bdf8", font=("Segoe UI", 8)).pack(side=tk.LEFT)
        self.ent_delay_fps = tk.Entry(row_delay_fps, width=14, bg=self.C_ENTRY, fg="#38bdf8",
                                      insertbackground=self.C_TEXT, relief="flat", justify=tk.RIGHT, font=("Segoe UI", 8, "bold"))
        self.ent_delay_fps.pack(side=tk.RIGHT)
        self.ent_delay_fps.insert(0, "0")
        self.ent_delay_fps.bind("<Return>", lambda e: self._on_inspector_change())
        self.ent_delay_fps.bind("<FocusOut>", lambda e: self._on_inspector_change())

        tk.Label(
            right_inner,
            text="(Randomize re-rolls a new delay every render, e.g. '1-4' or '2&3' • Delay FPS reinterprets the delay "
                 "number at a custom framerate, e.g. base 30fps + Delay FPS 1000/438958 = a huge frame offset — output stays 30fps)",
            bg=self.C_CARD, fg=self.C_MUTED, font=("Segoe UI", 7, "italic"), wraplength=250, justify=tk.LEFT
        ).pack(anchor="w", pady=(0, 3))

        self.ent_speed, self.scale_speed = self._create_slider_entry_row(
            right_inner, "Speed Mult:", from_=1, to=400, default=100, is_speed=True
        )

        sep_tint = tk.Frame(right_inner, height=1, bg=self.C_BORDER)
        sep_tint.pack(fill=tk.X, pady=3)

        tint_top = tk.Frame(right_inner, bg=self.C_CARD)
        tint_top.pack(fill=tk.X)
        tk.Label(tint_top, text="RGB Tint (Uncapped):", bg=self.C_CARD, fg=self.C_TEXT, font=("Segoe UI", 8, "bold")).pack(side=tk.LEFT)
        self.swatch_preview = tk.Label(tint_top, text="  ", bg="#ffffff", width=4, relief="solid", bd=1)
        self.swatch_preview.pack(side=tk.RIGHT, padx=2)

        self.ent_r, self.scale_r = self._create_slider_entry_row(right_inner, "Red Tint:", from_=0, to=200, default=100, is_tint=True, color="#f87171")
        self.ent_g, self.scale_g = self._create_slider_entry_row(right_inner, "Green Tint:", from_=0, to=200, default=100, is_tint=True, color="#4ade80")
        self.ent_b, self.scale_b = self._create_slider_entry_row(right_inner, "Blue Tint:", from_=0, to=200, default=100, is_tint=True, color="#60a5fa")

        sep_vol = tk.Frame(right_inner, height=1, bg=self.C_BORDER)
        sep_vol.pack(fill=tk.X, pady=3)

        self.ent_vol, self.scale_vol = self._create_slider_entry_row(
            right_inner, "Audio Vol (%):", from_=0, to=200, default=100, is_vol=True
        )

        f_flips = tk.Frame(right_inner, bg=self.C_CARD)
        f_flips.pack(fill=tk.X, pady=2)

        self.var_fliph = tk.BooleanVar(value=False)
        self.chk_fliph = tk.Checkbutton(f_flips, text="Flip H", variable=self.var_fliph,
                                        bg=self.C_CARD, fg=self.C_TEXT, selectcolor=self.C_ENTRY,
                                        activebackground=self.C_CARD, command=self._on_inspector_change)
        self.chk_fliph.pack(side=tk.LEFT, padx=2)

        self.var_flipv = tk.BooleanVar(value=False)
        self.chk_flipv = tk.Checkbutton(f_flips, text="Flip V", variable=self.var_flipv,
                                        bg=self.C_CARD, fg=self.C_TEXT, selectcolor=self.C_ENTRY,
                                        activebackground=self.C_CARD, command=self._on_inspector_change)
        self.chk_flipv.pack(side=tk.LEFT, padx=2)

        f_effects = tk.Frame(right_inner, bg=self.C_CARD)
        f_effects.pack(fill=tk.X, pady=2)

        self.var_repeat = tk.BooleanVar(value=False)
        self.chk_repeat = tk.Checkbutton(f_effects, text="Repeat / Loop", variable=self.var_repeat,
                                         bg=self.C_CARD, fg="#a3e635", selectcolor=self.C_ENTRY,
                                         font=("Segoe UI", 8, "bold"),
                                         activebackground=self.C_CARD, command=self._on_inspector_change)
        self.chk_repeat.pack(side=tk.LEFT, padx=2)

        self.var_invert = tk.BooleanVar(value=False)
        self.chk_invert = tk.Checkbutton(f_effects, text="Invert", variable=self.var_invert,
                                         bg=self.C_CARD, fg="#fbbf24", selectcolor=self.C_ENTRY,
                                         font=("Segoe UI", 8),
                                         activebackground=self.C_CARD, command=self._on_inspector_change)
        self.chk_invert.pack(side=tk.LEFT, padx=2)

        self.var_invert_on_repeat = tk.BooleanVar(value=False)
        self.chk_invert_on_repeat = tk.Checkbutton(f_effects, text="Invert [0 1]", variable=self.var_invert_on_repeat,
                                                  bg=self.C_CARD, fg="#f472b6", selectcolor=self.C_ENTRY,
                                                  font=("Segoe UI", 8, "bold"),
                                                  activebackground=self.C_CARD, command=self._on_inspector_change)
        self.chk_invert_on_repeat.pack(side=tk.LEFT, padx=2)

        f_trims = tk.Frame(right_inner, bg=self.C_CARD)
        f_trims.pack(fill=tk.X, pady=2)

        self.var_trim_base = tk.BooleanVar(value=False)
        self.chk_trim_base = tk.Checkbutton(f_trims, text="Trim Base Dur", variable=self.var_trim_base,
                                        bg=self.C_CARD, fg=self.C_HOVER, selectcolor=self.C_ENTRY,
                                        font=("Segoe UI", 8, "bold"),
                                        activebackground=self.C_CARD, command=self._on_inspector_change)
        self.chk_trim_base.pack(side=tk.LEFT, padx=2)

        self.var_is_master = tk.BooleanVar(value=False)
        self.chk_is_master = tk.Checkbutton(f_trims, text="Stop Video Here", variable=self.var_is_master,
                                        bg=self.C_CARD, fg="#f43f5e", selectcolor=self.C_ENTRY,
                                        font=("Segoe UI", 8, "bold"),
                                        activebackground=self.C_CARD, command=self._on_inspector_change)
        self.chk_is_master.pack(side=tk.LEFT, padx=4)

        f_actions = tk.Frame(right_inner, bg=self.C_CARD)
        f_actions.pack(fill=tk.X, pady=(6, 8))
        self._create_button(f_actions, "Apply to All", self._apply_to_all_tiles).pack(side=tk.LEFT, padx=1)
        self._create_button(f_actions, "Reset Tile", self._reset_current_tile).pack(side=tk.RIGHT, padx=1)

        self._rebuild_visual_grid()

    def _create_slider_entry_row(self, parent, label_text, from_, to, default, is_int=False, is_speed=False, is_tint=False, is_vol=False, color=None):
        f_header = tk.Frame(parent, bg=self.C_CARD)
        f_header.pack(fill=tk.X, pady=(2, 0))

        tk.Label(f_header, text=label_text, bg=self.C_CARD, fg=color or self.C_TEXT, font=("Segoe UI", 8)).pack(side=tk.LEFT)

        ent = tk.Entry(f_header, width=20, bg=self.C_ENTRY, fg=color or self.C_HOVER,
                       insertbackground=self.C_TEXT, relief="flat", justify=tk.RIGHT, font=("Segoe UI", 8, "bold"))
        ent.pack(side=tk.RIGHT)

        scale_var = tk.DoubleVar(value=default)
        scale = tk.Scale(parent, from_=from_, to=to, orient=tk.HORIZONTAL,
                         variable=scale_var,
                         bg=self.C_CARD, fg=self.C_TEXT, troughcolor=self.C_ENTRY,
                         activebackground=color or self.C_ACCENT, highlightthickness=0, showvalue=0)
        scale.pack(fill=tk.X, pady=(0, 2))

        # Safe programmatic setter that updates the slider visual thumb within bounds
        # without firing callbacks or capping the actual variable/entry values.
        def safe_scale_set(val):
            min_v = min(from_, to)
            max_v = max(from_, to)
            try:
                numeric_val = float(val)
            except (ValueError, TypeError):
                numeric_val = min_v
            clamped = max(min_v, min(max_v, numeric_val))
            scale_var.set(clamped)

        scale.set = safe_scale_set

        def on_scale_move(val):
            if self.is_updating_ui:
                return
            self.is_updating_ui = True
            try:
                numeric_val = float(val)
                if is_int:
                    ent.delete(0, tk.END)
                    ent.insert(0, str(int(round(numeric_val))))
                elif is_speed or is_tint:
                    ent.delete(0, tk.END)
                    ent.insert(0, format_num(numeric_val / 100.0, 4))
                elif is_vol:
                    ent.delete(0, tk.END)
                    ent.insert(0, f"{format_num(numeric_val, 4)}%")
            finally:
                self.is_updating_ui = False
            self._on_inspector_change()

        scale.config(command=on_scale_move)

        def on_entry_commit(event=None):
            if self.is_updating_ui:
                return
            txt = ent.get()
            try:
                val = eval_math(txt)
            except Exception:
                return
            self.is_updating_ui = True
            try:
                if is_int:
                    val = max(0, int(round(val)))
                    scale.set(val)
                    ent.delete(0, tk.END)
                    ent.insert(0, str(val))
                elif is_speed:
                    val = max(0.0001, round(val, 4))
                    scale.set(int(round(val * 100.0)))
                    ent.delete(0, tk.END)
                    ent.insert(0, format_num(val, 4))
                elif is_tint:
                    val = max(0.0, round(val, 4))
                    scale.set(int(round(val * 100.0)))
                    ent.delete(0, tk.END)
                    ent.insert(0, format_num(val, 4))
                elif is_vol:
                    val = max(0.0, round(val, 4))
                    scale.set(int(round(val)))
                    ent.delete(0, tk.END)
                    ent.insert(0, f"{format_num(val, 4)}%")
            finally:
                self.is_updating_ui = False
            self._on_inspector_change()

        def on_entry_key(event=None):
            if self.is_updating_ui:
                return
            txt = ent.get().strip()
            if not txt or txt in ("x", "X", "-", "+", ".", "%"):
                return
            try:
                val = eval_math(txt)
                if val > 0 or (is_tint and val >= 0):
                    self._on_inspector_change()
            except Exception:
                pass

        ent.bind("<Return>", on_entry_commit)
        ent.bind("<FocusOut>", on_entry_commit)
        ent.bind("<KeyRelease>", on_entry_key)

        return ent, scale

    def _rebuild_visual_grid(self):
        for w in self.grid_inner.winfo_children():
            w.destroy()
        self.tile_widgets.clear()

        try:
            cols = max(1, min(12, int(self.spn_cols.get())))
            rows = max(1, min(12, int(self.spn_rows.get())))
        except ValueError:
            cols, rows = 2, 2

        num_tiles = cols * rows
        old_data = self.tiles_data
        self.tiles_data = []

        is_high_density = (cols > 4 or rows > 4)
        box_pad = 1 if is_high_density else 2

        for i in range(num_tiles):
            if i < len(old_data):
                t_data = old_data[i]
            else:
                t_data = {
                    "delay": i,
                    "delay_rand": "",
                    "delay_fps": 0.0,
                    "speed": 1.0,
                    "tint_r": 1.0,
                    "tint_g": 1.0,
                    "tint_b": 1.0,
                    "fliph": False,
                    "flipv": False,
                    "volume": 1.0,
                    "trim_base": False,
                    "is_master": False,
                    "repeat": False,
                    "invert": False,
                    "invert_on_repeat": False
                }
            self.tiles_data.append(t_data)

            r = i // cols
            c = i % cols

            tile_box = tk.Frame(self.grid_inner, bg=self.C_CARD, bd=1, relief="solid")
            tile_box.grid(row=r, column=c, padx=box_pad, pady=box_pad, sticky="nsew")

            swatch_strip = tk.Label(tile_box, text="", bg="#ffffff", height=1)
            swatch_strip.pack(fill=tk.X)

            font_title = ("Segoe UI", 7, "bold") if is_high_density else ("Segoe UI", 8, "bold")
            font_sub = ("Segoe UI", 6) if is_high_density else ("Segoe UI", 7)

            lbl_title = tk.Label(tile_box, text=f"#{i+1} ({r},{c})", bg=self.C_CARD, fg=self.C_ACCENT, font=font_title)
            lbl_title.pack(anchor="w", padx=2)

            speed_disp = format_num(t_data.get('speed', 1.0), 4)
            delay_tag = ("🎲" if t_data.get("delay_rand", "") else "") + ("⏱" if (t_data.get("delay_fps", 0) or 0) else "")
            lbl_info1 = tk.Label(tile_box, text=f"+{t_data['delay']}f{delay_tag} | {speed_disp}x", bg=self.C_CARD, fg=self.C_MUTED, font=font_sub)
            lbl_info1.pack(anchor="w", padx=2)

            vol_disp = format_num(t_data.get('volume', 1.0) * 100.0, 2)
            lbl_info2 = tk.Label(tile_box, text=f"Vol: {vol_disp}%", bg=self.C_CARD, fg=self.C_HOVER, font=font_sub)
            lbl_info2.pack(anchor="w", padx=2)

            def make_click_handler(idx):
                return lambda event: self._select_tile(idx)

            handler = make_click_handler(i)
            tile_box.bind("<Button-1>", handler)
            swatch_strip.bind("<Button-1>", handler)
            lbl_title.bind("<Button-1>", handler)
            lbl_info1.bind("<Button-1>", handler)
            lbl_info2.bind("<Button-1>", handler)

            self.tile_widgets.append({
                "frame": tile_box,
                "swatch": swatch_strip,
                "title": lbl_title,
                "info1": lbl_info1,
                "info2": lbl_info2
            })

        self.selected_tile_idx = min(self.selected_tile_idx, num_tiles - 1)
        self._select_tile(self.selected_tile_idx)
        self._refresh_all_visual_tiles()

    def _select_tile(self, idx):
        # Commit pending inspector inputs before switching tiles or refreshing selection
        if hasattr(self, 'selected_tile_idx') and self.tiles_data and not self.is_updating_ui:
            try:
                self._on_inspector_change()
            except Exception:
                pass

        self.selected_tile_idx = idx

        for i, tw in enumerate(self.tile_widgets):
            if i == idx:
                tw["frame"].config(highlightbackground=self.C_SELECTED, highlightcolor=self.C_SELECTED, highlightthickness=2)
            else:
                tw["frame"].config(highlightbackground=self.C_BORDER, highlightcolor=self.C_BORDER, highlightthickness=1)

        t = self.tiles_data[idx]
        cols = int(self.spn_cols.get() or 2)
        r = idx // cols
        c = idx % cols
        self.lbl_selected_title.config(text=f"Selected: Tile #{idx+1} (Row {r}, Col {c})")

        self.is_updating_ui = True
        try:
            self.scale_delay.set(t["delay"])
            self.ent_delay.delete(0, tk.END)
            self.ent_delay.insert(0, str(t["delay"]))

            self.ent_delay_rand.delete(0, tk.END)
            self.ent_delay_rand.insert(0, t.get("delay_rand", ""))

            self.ent_delay_fps.delete(0, tk.END)
            df = t.get("delay_fps", 0.0) or 0.0
            self.ent_delay_fps.insert(0, format_num(df, 12) if df else "0")

            self.scale_speed.set(int(round(t["speed"] * 100.0)))
            self.ent_speed.delete(0, tk.END)
            self.ent_speed.insert(0, format_num(t['speed'], 4))

            self.scale_r.set(int(round(t["tint_r"] * 100.0)))
            self.ent_r.delete(0, tk.END)
            self.ent_r.insert(0, format_num(t['tint_r'], 4))

            self.scale_g.set(int(round(t["tint_g"] * 100.0)))
            self.ent_g.delete(0, tk.END)
            self.ent_g.insert(0, format_num(t['tint_g'], 4))

            self.scale_b.set(int(round(t["tint_b"] * 100.0)))
            self.ent_b.delete(0, tk.END)
            self.ent_b.insert(0, format_num(t['tint_b'], 4))

            self.scale_vol.set(int(round(t["volume"] * 100.0)))
            self.ent_vol.delete(0, tk.END)
            self.ent_vol.insert(0, f"{format_num(t['volume'] * 100.0, 4)}%")

            self.var_fliph.set(t.get("fliph", False))
            self.var_flipv.set(t.get("flipv", False))
            self.var_trim_base.set(t.get("trim_base", False))
            self.var_is_master.set(t.get("is_master", False))
            self.var_repeat.set(t.get("repeat", False))
            self.var_invert.set(t.get("invert", False))
            self.var_invert_on_repeat.set(t.get("invert_on_repeat", False))
        finally:
            self.is_updating_ui = False

        hex_c = self._tint_to_hex(t["tint_r"], t["tint_g"], t["tint_b"])
        self.swatch_preview.config(bg=hex_c)

    def _on_inspector_change(self):
        if self.is_updating_ui or not self.tiles_data:
            return

        idx = self.selected_tile_idx
        t = self.tiles_data[idx]

        txt_d = self.ent_delay.get().strip()
        if txt_d and txt_d not in ("-", "+"):
            try:
                t["delay"] = max(0, int(round(eval_math(txt_d))))
            except Exception:
                pass

        t["delay_rand"] = self.ent_delay_rand.get().strip()

        txt_df = self.ent_delay_fps.get().strip()
        if txt_df and txt_df not in ("-", "+", "."):
            try:
                t["delay_fps"] = max(0.0, eval_math(txt_df))
            except Exception:
                pass
        else:
            t["delay_fps"] = 0.0

        txt_s = self.ent_speed.get().strip()
        if txt_s and txt_s not in ("x", "X", "-", "+", "."):
            try:
                s_val = eval_math(txt_s)
                if s_val > 0:
                    t["speed"] = round(s_val, 4)
            except Exception:
                pass

        txt_r = self.ent_r.get().strip()
        if txt_r and txt_r not in ("-", "+", "."):
            try:
                t["tint_r"] = max(0.0, round(eval_math(txt_r), 4))
            except Exception:
                pass

        txt_g = self.ent_g.get().strip()
        if txt_g and txt_g not in ("-", "+", "."):
            try:
                t["tint_g"] = max(0.0, round(eval_math(txt_g), 4))
            except Exception:
                pass

        txt_b = self.ent_b.get().strip()
        if txt_b and txt_b not in ("-", "+", "."):
            try:
                t["tint_b"] = max(0.0, round(eval_math(txt_b), 4))
            except Exception:
                pass

        txt_v = self.ent_vol.get().strip()
        if txt_v and txt_v not in ("-", "+", "%", "."):
            try:
                t["volume"] = max(0.0, round(eval_math(txt_v) / 100.0, 4))
            except Exception:
                pass

        t["fliph"] = self.var_fliph.get()
        t["flipv"] = self.var_flipv.get()
        t["trim_base"] = self.var_trim_base.get()
        t["is_master"] = self.var_is_master.get()
        t["repeat"] = self.var_repeat.get()
        t["invert"] = self.var_invert.get()
        t["invert_on_repeat"] = self.var_invert_on_repeat.get()

        hex_c = self._tint_to_hex(t["tint_r"], t["tint_g"], t["tint_b"])
        self.swatch_preview.config(bg=hex_c)
        self._refresh_visual_tile(idx)

    def _tint_to_hex(self, r_mul, g_mul, b_mul):
        r = min(255, int(round(255.0 * (r_mul / 2.0))))
        g = min(255, int(round(255.0 * (g_mul / 2.0))))
        b = min(255, int(round(255.0 * (b_mul / 2.0))))
        max_c = max(r, g, b, 1)
        r_disp = min(255, int(round(r * 255.0 / max_c)))
        g_disp = min(255, int(round(g * 255.0 / max_c)))
        b_disp = min(255, int(round(b * 255.0 / max_c)))
        return f"#{r_disp:02x}{g_disp:02x}{b_disp:02x}"

    def _refresh_visual_tile(self, idx):
        if idx >= len(self.tile_widgets):
            return
        t = self.tiles_data[idx]
        tw = self.tile_widgets[idx]

        hex_c = self._tint_to_hex(t["tint_r"], t["tint_g"], t["tint_b"])
        tw["swatch"].config(bg=hex_c)

        flips = ""
        if t["fliph"] and t["flipv"]:
            flips += " [HV]"
        elif t["fliph"]:
            flips += " [H]"
        elif t["flipv"]:
            flips += " [V]"
        if t.get("repeat", False):
            flips += " [↻]"
        if t.get("invert_on_repeat", False):
            flips += " [0 1]"
        elif t.get("invert", False):
            flips += " [INV]"
        if t.get("trim_base", False):
            flips += " [✂]"
        if t.get("is_master", False):
            flips += " [🛑 Stop]"

        speed_str = format_num(t['speed'], 4)
        delay_tag = ("🎲" if t.get("delay_rand", "") else "") + ("⏱" if (t.get("delay_fps", 0) or 0) else "")
        tw["info1"].config(text=f"+{t['delay']}f{delay_tag} | {speed_str}x{flips}")
        tw["info2"].config(text=f"Vol: {format_num(t['volume'] * 100.0, 2)}%")

    def _refresh_all_visual_tiles(self):
        for i in range(len(self.tiles_data)):
            self._refresh_visual_tile(i)

    def _apply_to_all_tiles(self):
        cur = self.tiles_data[self.selected_tile_idx]
        for i in range(len(self.tiles_data)):
            self.tiles_data[i]["speed"] = cur["speed"]
            self.tiles_data[i]["tint_r"] = cur["tint_r"]
            self.tiles_data[i]["tint_g"] = cur["tint_g"]
            self.tiles_data[i]["tint_b"] = cur["tint_b"]
            self.tiles_data[i]["volume"] = cur["volume"]
            self.tiles_data[i]["fliph"] = cur["fliph"]
            self.tiles_data[i]["flipv"] = cur["flipv"]
            self.tiles_data[i]["trim_base"] = cur.get("trim_base", False)
            self.tiles_data[i]["is_master"] = cur.get("is_master", False)
            self.tiles_data[i]["repeat"] = cur.get("repeat", False)
            self.tiles_data[i]["invert"] = cur.get("invert", False)
            self.tiles_data[i]["invert_on_repeat"] = cur.get("invert_on_repeat", False)
        self._refresh_all_visual_tiles()
        self.log_msg(f"[Visual Grid] Applied Tile #{self.selected_tile_idx+1} settings to all tiles.")

    def _reset_current_tile(self):
        idx = self.selected_tile_idx
        self.tiles_data[idx] = {
            "delay": idx,
            "delay_rand": "",
            "delay_fps": 0.0,
            "speed": 1.0,
            "tint_r": 1.0,
            "tint_g": 1.0,
            "tint_b": 1.0,
            "fliph": False,
            "flipv": False,
            "volume": 1.0,
            "trim_base": False,
            "is_master": False,
            "repeat": False,
            "invert": False,
            "invert_on_repeat": False
        }
        self._select_tile(idx)
        self._refresh_visual_tile(idx)

    def _apply_tile_preset(self, preset):
        if preset == "sierpinski":
            # NewFall Sierpinski repeats layout
            self.spn_cols.delete(0, tk.END)
            self.spn_cols.insert(0, "2")
            self.spn_rows.delete(0, tk.END)
            self.spn_rows.insert(0, "2")
            self._rebuild_visual_grid()

            # Tile 0: Top-left (1x speed, locks video duration)
            self.tiles_data[0].update({
                "delay": 0, "speed": 1.0, "volume": 1.0,
                "repeat": False, "invert": False, "invert_on_repeat": False,
                "trim_base": False, "is_master": True,
                "tint_r": 1.0, "tint_g": 1.0, "tint_b": 1.0, "fliph": False, "flipv": False
            })
            # Tile 1: Top-right (2x speed, repeat with [0 1] invert)
            self.tiles_data[1].update({
                "delay": 0, "speed": 2.0, "volume": 1.0,
                "repeat": True, "invert": False, "invert_on_repeat": True,
                "trim_base": False, "is_master": False,
                "tint_r": 1.0, "tint_g": 1.0, "tint_b": 1.0, "fliph": False, "flipv": False
            })
            # Tile 2: Bottom-left (4/3 = 1.3333x speed, repeat with [0 1] invert)
            self.tiles_data[2].update({
                "delay": 0, "speed": round(4.0 / 3.0, 4), "volume": 1.0,
                "repeat": True, "invert": False, "invert_on_repeat": True,
                "trim_base": False, "is_master": False,
                "tint_r": 1.0, "tint_g": 1.0, "tint_b": 1.0, "fliph": False, "flipv": False
            })
            # Tile 3: Bottom-right (0.5x speed)
            self.tiles_data[3].update({
                "delay": 0, "speed": 0.5, "volume": 1.0,
                "repeat": False, "invert": False, "invert_on_repeat": False,
                "trim_base": False, "is_master": False,
                "tint_r": 1.0, "tint_g": 1.0, "tint_b": 1.0, "fliph": False, "flipv": False
            })

            self._select_tile(0)
            self._refresh_all_visual_tiles()
            self.log_msg("[Visual Grid] Applied NewFall Sierpinski Repeats Preset (1x, 2x [0 1], 1.3333x [0 1], 0.5x).")
            return

        n = len(self.tiles_data)
        for i in range(n):
            if preset == "cascade":
                self.tiles_data[i]["delay"] = i
            elif preset == "zero":
                self.tiles_data[i]["delay"] = 0
            elif preset == "rainbow":
                hue = (i / max(1, n))
                r, g, b = colorsys.hsv_to_rgb(hue, 1.0, 1.0)
                self.tiles_data[i]["tint_r"] = round(r * 2.0, 4)
                self.tiles_data[i]["tint_g"] = round(g * 2.0, 4)
                self.tiles_data[i]["tint_b"] = round(b * 2.0, 4)
            elif preset == "reset":
                self.tiles_data[i] = {
                    "delay": i,
                    "delay_rand": "",
                    "delay_fps": 0.0,
                    "speed": 1.0,
                    "tint_r": 1.0,
                    "tint_g": 1.0,
                    "tint_b": 1.0,
                    "fliph": False,
                    "flipv": False,
                    "volume": 1.0,
                    "trim_base": False,
                    "is_master": False,
                    "repeat": False,
                    "invert": False,
                    "invert_on_repeat": False
                }

        self._select_tile(self.selected_tile_idx)
        self._refresh_all_visual_tiles()
        self.log_msg(f"[Visual Grid] Applied preset: {preset.upper()}")

    # -------------------------------------------------------------------------
    # Python Formula Window
    # -------------------------------------------------------------------------
    def _open_formula_window(self):
        win = tk.Toplevel(self.root)
        win.title("Python Formula Grid Generator")
        win.geometry("680x570")
        win.configure(bg=self.C_BG)

        in_path = self.ent_input.get().strip()
        v_info = get_video_info(self.ffmpeg_path, in_path)

        meta_str = (
            f"📹 Video: {v_info['width']}x{v_info['height']} | "
            f"Frames: {v_info['frame_count']} | "
            f"FPS: {v_info['fps']:.2f} | "
            f"Duration: {format_time(v_info['duration'])}"
        )
        tk.Label(win, text=meta_str, bg=self.C_CARD, fg=self.C_SUCCESS, font=("Segoe UI", 9, "bold"), pady=4).pack(fill=tk.X)

        docs = (
            "Variables available in formula:\n"
            "  • total_frames, frames : Total input video frames\n"
            "  • video_fps, fps       : Framerate (e.g. 30.0)\n"
            "  • duration             : Duration in seconds\n"
            "  • i, r, c, cols, rows, total : Grid coordinates\n"
            "  • print(...)           : Logs messages directly to the live console!\n"
            "Assign dictionary to 'result' with keys: 'delay', 'delay_rand' ('1-4' or '2&3'), 'delay_fps' (0=off), "
            "'speed', 'tint' ([r,g,b]), 'volume', 'fliph', 'flipv', 'repeat', 'invert', 'invert_on_repeat', 'trim_base', 'is_master'."
        )
        tk.Label(win, text=docs, bg=self.C_BG, fg=self.C_MUTED, justify=tk.LEFT, font=("Segoe UI", 8)).pack(fill=tk.X, padx=12, pady=4)

        txt = tk.Text(win, bg=self.C_ENTRY, fg="#f8fafc", insertbackground=self.C_TEXT,
                      font=("Consolas", 9), bd=1, relief="solid")
        txt.pack(fill=tk.BOTH, expand=True, padx=12, pady=4)
        txt.insert("1.0", self.formula_code)

        btn_bar = tk.Frame(win, bg=self.C_BG)
        btn_bar.pack(fill=tk.X, padx=12, pady=6)

        def apply_formula():
            code_str = txt.get("1.0", tk.END).strip()
            self.formula_code = code_str
            cols = int(self.spn_cols.get() or 2)
            rows = int(self.spn_rows.get() or 2)
            total = cols * rows

            def script_print(*args, **kwargs):
                sep = kwargs.get("sep", " ")
                msg = sep.join(str(a) for a in args)
                self.log_msg(f"[Formula Print] {msg}")

            safe_scope = {
                "math": math, "random": __import__("random"), "os": __import__("os"), "colorsys": colorsys,
                "sin": math.sin, "cos": math.cos, "tan": math.tan, "sqrt": math.sqrt,
                "pi": math.pi, "floor": math.floor, "ceil": math.ceil, "abs": abs,
                "print": script_print,
                "total_frames": v_info["frame_count"],
                "frames": v_info["frame_count"],
                "video_fps": v_info["fps"],
                "fps": v_info["fps"],
                "video_duration": v_info["duration"],
                "duration": v_info["duration"],
            }

            try:
                compiled = compile(code_str, "<formula>", "exec")
                for i in range(total):
                    r = i // cols
                    c = i % cols
                    local_scope = {
                        "i": i, "r": r, "c": c, "cols": cols, "rows": rows, "total": total,
                        "total_frames": v_info["frame_count"], "frames": v_info["frame_count"],
                        "video_fps": v_info["fps"], "fps": v_info["fps"],
                        "video_duration": v_info["duration"], "duration": v_info["duration"],
                        "result": None
                    }
                    exec(compiled, safe_scope, local_scope)
                    res = local_scope.get("result")
                    if isinstance(res, dict):
                        if "delay" in res: self.tiles_data[i]["delay"] = int(res["delay"])
                        if "delay_rand" in res: self.tiles_data[i]["delay_rand"] = str(res["delay_rand"])
                        if "delay_fps" in res: self.tiles_data[i]["delay_fps"] = float(res["delay_fps"] or 0.0)
                        if "speed" in res: self.tiles_data[i]["speed"] = round(float(res["speed"]), 4)
                        if "volume" in res: self.tiles_data[i]["volume"] = round(float(res["volume"]), 4)
                        if "fliph" in res: self.tiles_data[i]["fliph"] = bool(res["fliph"])
                        if "flipv" in res: self.tiles_data[i]["flipv"] = bool(res["flipv"])
                        if "trim_base" in res: self.tiles_data[i]["trim_base"] = bool(res["trim_base"])
                        if "is_master" in res: self.tiles_data[i]["is_master"] = bool(res["is_master"])
                        if "repeat" in res: self.tiles_data[i]["repeat"] = bool(res["repeat"])
                        if "invert" in res: self.tiles_data[i]["invert"] = bool(res["invert"])
                        if "invert_on_repeat" in res: self.tiles_data[i]["invert_on_repeat"] = bool(res["invert_on_repeat"])
                        if "tint" in res and len(res["tint"]) == 3:
                            self.tiles_data[i]["tint_r"] = round(float(res["tint"][0]), 4)
                            self.tiles_data[i]["tint_g"] = round(float(res["tint"][1]), 4)
                            self.tiles_data[i]["tint_b"] = round(float(res["tint"][2]), 4)

                self._select_tile(self.selected_tile_idx)
                self._refresh_all_visual_tiles()
                self.log_msg("[Formula Engine] Successfully executed and applied formula across all tiles!")
                win.destroy()
            except Exception as e:
                messagebox.showerror("Formula Error", f"Script error: {str(e)}")

        self._create_button(btn_bar, "🚀 Execute & Apply to Grid", apply_formula).pack(side=tk.RIGHT, padx=4)
        self._create_button(btn_bar, "Close", win.destroy).pack(side=tk.RIGHT, padx=4)

    # -------------------------------------------------------------------------
    # Dynamic Script Override Window (VibeCode Engine)
    # -------------------------------------------------------------------------
    def _open_override_editor_window(self):
        win = tk.Toplevel(self.root)
        win.title("Dynamic Script Override (VibeCode Engine)")
        win.geometry("740x600")
        win.configure(bg=self.C_BG)

        in_path = self.ent_input.get().strip()
        v_info = get_video_info(self.ffmpeg_path, in_path)

        meta_str = (
            f"📹 Input Video: {v_info['width']}x{v_info['height']} | "
            f"Frames: {v_info['frame_count']} | "
            f"FPS: {v_info['fps']:.2f} | "
            f"Duration: {format_time(v_info['duration'])}"
        )
        tk.Label(win, text=meta_str, bg=self.C_CARD, fg=self.C_HOVER, font=("Segoe UI", 9, "bold"), pady=4).pack(fill=tk.X)

        docs = (
            "Define 'get_tile(i, r, c, cols, rows, iteration, total_iterations, total_frames, fps, duration)'.\n"
            "This function is evaluated dynamically before each iteration. Keys in return dict:\n"
            "  • delay, delay_rand ('1-4' or '2&3'), delay_fps (0=off), speed, tint, volume, fliph, flipv, "
            "repeat, invert, invert_on_repeat, trim_base, is_master"
        )
        tk.Label(win, text=docs, bg=self.C_BG, fg=self.C_MUTED, justify=tk.LEFT, font=("Segoe UI", 8)).pack(fill=tk.X, padx=12, pady=4)

        txt = tk.Text(win, bg=self.C_ENTRY, fg="#f8fafc", insertbackground=self.C_TEXT,
                      font=("Consolas", 9), bd=1, relief="solid")
        txt.pack(fill=tk.BOTH, expand=True, padx=12, pady=4)
        txt.insert("1.0", self.override_code)

        btn_bar = tk.Frame(win, bg=self.C_BG)
        btn_bar.pack(fill=tk.X, padx=12, pady=6)

        def save_script():
            self.override_code = txt.get("1.0", tk.END).strip()
            self.var_use_override.set(True)
            self.log_msg("[Dynamic Script] Updated override script and enabled dynamic iteration override.")
            win.destroy()

        self._create_button(btn_bar, "Save & Enable Override", save_script).pack(side=tk.RIGHT, padx=4)
        self._create_button(btn_bar, "Close", win.destroy).pack(side=tk.RIGHT, padx=4)

    # -------------------------------------------------------------------------
    # Export & Import Preset JSON
    # -------------------------------------------------------------------------
    def _export_preset_json(self):
        path = filedialog.asksaveasfilename(
            title="Export Illion Preset JSON",
            defaultextension=".json",
            filetypes=[("JSON Files", "*.json"), ("All Files", "*.*")]
        )
        if not path:
            return

        cfg = {
            "active_mode": self.active_mode,
            "pattern": self.ent_pattern.get(),
            "sample_trim": eval_math(self.ent_sample_trim.get()),
            "prepend_original": self.var_prepend_original.get(),
            "grid_cols": int(self.spn_cols.get() or 2),
            "grid_rows": int(self.spn_rows.get() or 2),
            "antialiasing": self.cmb_aa.get(),
            "pre_roll": self.cmb_preroll.get(),
            "post_roll": self.cmb_postroll.get(),
            "normalize_rgb": self.var_normalize_rgb.get(),
            "tiles_data": self.tiles_data,
            "use_dynamic_override": self.var_use_override.get(),
            "override_code": self.override_code,
            "formula_code": self.formula_code,
            "speeding": {
                "speed_factor": eval_math(self.spn_speed_factor.get() or 2.0),
                "repeat_count": int(eval_math(self.spn_repeat_count.get() or 2)),
                "audio_method": self.cmb_speed_audio.get()
            },
            "omega": {
                "speed_factor": eval_math(self.spn_omega_speed.get() or 2.0),
                "omega_variant": self.cmb_omega_variant.get().split()[0].lower(),
                "audio_method": self.cmb_omega_audio.get()
            },
            "audio": {
                "master_volume": eval_math(self.spn_master_vol.get() or 1.0),
                "balance": self.cmb_balance.get(),
                "mute": self.var_mute.get(),
                "remove_dc_offset": self.var_dc_offset.get(),
                "highpass": self.var_highpass.get(),
                "highpass_hz": self.ent_hp_hz.get(),
                "auto_boost": self.var_auto_boost.get(),
                "boost_threshold_db": self.ent_boost_threshold.get(),
                "boost_target_db": self.ent_boost_target.get(),
                "boost_max_gain_db": self.ent_boost_max.get(),
                "filmora_boost": self.var_fboost.get(),
                "filmora_boost_db": self.ent_fboost_db.get(),
                "filmora_gap": self.var_fgap.get(),
                "filmora_gap_ms": self.ent_fgap_ms.get(),
                "filmora_gap_mode": self.cmb_fgap_mode.get(),
                "join_click": self.cmb_join_click.get()
            },
            "counter": {
                "enabled": self.var_counter_on.get(),
                "font": self.var_counter_font.get(),
                "position": self.var_counter_pos.get(),
                "base": self.var_counter_base.get(),
                "digit_limit": self.var_counter_digits.get(),
                "size_pct": self.var_counter_size.get(),
                "every": self.var_counter_every.get(),
                "color": self.var_counter_color.get(),
                "outline": self.var_counter_outline.get(),
                "commas": self.var_counter_commas.get(),
                "hide_base": self.var_counter_hide_base.get(),
                "start": self.var_counter_start.get()
            },
            "iterations": int(self.spn_iterations.get() or 1),
            "merge_all": self.var_merge_all.get(),
            "delete_iter_files": self.var_delete_iter_files.get(),
            "force_audio_lock": self.var_audio_lock.get(),
            "sep_av_merge": self.var_sep_av_merge.get(),
            "show_ffmpeg_logs": self.var_show_ffmpeg_logs.get(),
            "codec": self.cmb_codec.get(),
            "preset": self.cmb_preset.get(),
            "crf": int(self.spn_crf.get() or 22),
            "custom_args": self.ent_custom_ff.get()
        }

        try:
            with open(path, "w", encoding="utf-8") as f:
                json.dump(cfg, f, indent=2)
            self.log_msg(f"[Preset] Exported preset JSON to: {path}")
            messagebox.showinfo("Preset Exported", "Configuration exported successfully!")
        except Exception as e:
            messagebox.showerror("Export Error", str(e))

    def _import_preset_json(self):
        path = filedialog.askopenfilename(
            title="Import Illion Preset JSON",
            filetypes=[("JSON Files", "*.json"), ("All Files", "*.*")]
        )
        if not path:
            return

        try:
            with open(path, "r", encoding="utf-8") as f:
                cfg = json.load(f)

            if "pattern" in cfg:
                self.ent_pattern.delete(0, tk.END)
                self.ent_pattern.insert(0, cfg["pattern"])
            if "sample_trim" in cfg:
                self.ent_sample_trim.delete(0, tk.END)
                self.ent_sample_trim.insert(0, str(cfg["sample_trim"]))
            if "prepend_original" in cfg:
                self.var_prepend_original.set(cfg["prepend_original"])
            if "grid_cols" in cfg:
                self.spn_cols.delete(0, tk.END)
                self.spn_cols.insert(0, str(cfg["grid_cols"]))
            if "grid_rows" in cfg:
                self.spn_rows.delete(0, tk.END)
                self.spn_rows.insert(0, str(cfg["grid_rows"]))
            if "antialiasing" in cfg: self.cmb_aa.set(cfg["antialiasing"])
            if "pre_roll" in cfg: self.cmb_preroll.set(cfg["pre_roll"])
            if "post_roll" in cfg: self.cmb_postroll.set(cfg["post_roll"])
            if "normalize_rgb" in cfg: self.var_normalize_rgb.set(cfg["normalize_rgb"])
            if "tiles_data" in cfg: 
                self.tiles_data = cfg["tiles_data"]

            if "use_dynamic_override" in cfg: self.var_use_override.set(cfg["use_dynamic_override"])
            if "override_code" in cfg: self.override_code = cfg["override_code"]
            if "formula_code" in cfg: self.formula_code = cfg["formula_code"]

            if "speeding" in cfg:
                self.spn_speed_factor.delete(0, tk.END)
                self.spn_speed_factor.insert(0, format_num(cfg["speeding"].get("speed_factor", 2.0), 4))
                self.spn_repeat_count.delete(0, tk.END)
                self.spn_repeat_count.insert(0, str(cfg["speeding"].get("repeat_count", 2)))
                if "audio_method" in cfg["speeding"]: self.cmb_speed_audio.set(cfg["speeding"]["audio_method"])

            if "omega" in cfg:
                self.spn_omega_speed.delete(0, tk.END)
                self.spn_omega_speed.insert(0, format_num(cfg["omega"].get("speed_factor", 2.0), 4))
                if "omega_variant" in cfg["omega"]:
                    ov = cfg["omega"]["omega_variant"]
                    self.cmb_omega_variant.current(1 if "long" in ov else 0)
                if "audio_method" in cfg["omega"]: self.cmb_omega_audio.set(cfg["omega"]["audio_method"])

            if "audio" in cfg:
                self.spn_master_vol.delete(0, tk.END)
                self.spn_master_vol.insert(0, format_num(cfg["audio"].get("master_volume", 1.0), 4))
                if "balance" in cfg["audio"]: self.cmb_balance.set(cfg["audio"]["balance"])
                if "mute" in cfg["audio"]: self.var_mute.set(cfg["audio"]["mute"])
                if "remove_dc_offset" in cfg["audio"]: self.var_dc_offset.set(cfg["audio"]["remove_dc_offset"])
                a_cfg = cfg["audio"]
                if "highpass" in a_cfg: self.var_highpass.set(a_cfg["highpass"])
                if "auto_boost" in a_cfg: self.var_auto_boost.set(a_cfg["auto_boost"])
                if "filmora_boost" in a_cfg: self.var_fboost.set(a_cfg["filmora_boost"])
                if "filmora_gap" in a_cfg: self.var_fgap.set(a_cfg["filmora_gap"])
                if "filmora_gap_mode" in a_cfg: self.cmb_fgap_mode.set(a_cfg["filmora_gap_mode"])
                if "join_click" in a_cfg: self.cmb_join_click.set(a_cfg["join_click"])
                for _w, _k in ((self.ent_fboost_db, "filmora_boost_db"), (self.ent_fgap_ms, "filmora_gap_ms"),
                               (self.ent_hp_hz, "highpass_hz"), (self.ent_boost_threshold, "boost_threshold_db"),
                               (self.ent_boost_target, "boost_target_db"), (self.ent_boost_max, "boost_max_gain_db")):
                    if _k in a_cfg:
                        _w.delete(0, tk.END)
                        _w.insert(0, str(a_cfg[_k]))

            if "counter" in cfg:
                cc = cfg["counter"]
                self.var_counter_on.set(cc.get("enabled", False))
                for key, var in (("font", self.var_counter_font), ("position", self.var_counter_pos),
                                 ("base", self.var_counter_base), ("digit_limit", self.var_counter_digits),
                                 ("size_pct", self.var_counter_size), ("every", self.var_counter_every),
                                 ("color", self.var_counter_color), ("start", self.var_counter_start)):
                    if key in cc:
                        var.set(str(cc[key]))
                self.var_counter_outline.set(cc.get("outline", True))
                self.var_counter_commas.set(cc.get("commas", False))
                self.var_counter_hide_base.set(cc.get("hide_base", False))

            if "iterations" in cfg:
                self.spn_iterations.delete(0, tk.END)
                self.spn_iterations.insert(0, str(cfg["iterations"]))
            if "merge_all" in cfg: self.var_merge_all.set(cfg["merge_all"])
            if "delete_iter_files" in cfg: self.var_delete_iter_files.set(cfg["delete_iter_files"])
            if "force_audio_lock" in cfg: self.var_audio_lock.set(cfg["force_audio_lock"])
            if "sep_av_merge" in cfg: self.var_sep_av_merge.set(cfg["sep_av_merge"])
            if "show_ffmpeg_logs" in cfg: self.var_show_ffmpeg_logs.set(cfg["show_ffmpeg_logs"])
            if "codec" in cfg: self.cmb_codec.set(cfg["codec"])
            if "preset" in cfg: self.cmb_preset.set(cfg["preset"])
            if "crf" in cfg:
                self.spn_crf.delete(0, tk.END)
                self.spn_crf.insert(0, str(cfg["crf"]))
            if "custom_args" in cfg:
                self.ent_custom_ff.delete(0, tk.END)
                self.ent_custom_ff.insert(0, cfg["custom_args"])

            self._rebuild_visual_grid()
            if "active_mode" in cfg:
                self.active_mode = cfg["active_mode"]
                self._switch_tab(self.active_mode)

            self.log_msg(f"[Preset] Successfully loaded preset from: {path}")
            messagebox.showinfo("Preset Loaded", "Configuration loaded successfully!")
        except Exception as e:
            messagebox.showerror("Import Error", f"Failed to parse preset JSON: {str(e)}")

    # -------------------------------------------------------------------------
    # UI Tab 2: Speeding
    # -------------------------------------------------------------------------
    def _build_tab_speeding(self, parent):
        desc = ("⚡ Speeding Mode: Speeds up the video by Factor X, then repeats it X times.\n"
                "Engineered with mathematical precision to prevent duration drift or boundary audio clicks.")
        tk.Label(parent, text=desc, bg=self.C_CARD, fg=self.C_HOVER, justify=tk.LEFT).pack(anchor="w", pady=6)

        grid_f = tk.Frame(parent, bg=self.C_CARD)
        grid_f.pack(fill=tk.X, pady=8)

        tk.Label(grid_f, text="Speed Factor (e.g., 2.0 = 2x faster):", bg=self.C_CARD, fg=self.C_TEXT).grid(row=0, column=0, sticky="w", pady=6)
        self.spn_speed_factor = tk.Spinbox(grid_f, from_=0.0001, to=999999.0, increment=0.5, width=10, bg=self.C_ENTRY, fg=self.C_TEXT, relief="flat")
        self.spn_speed_factor.delete(0, tk.END)
        self.spn_speed_factor.insert(0, "2.0")
        self.spn_speed_factor.grid(row=0, column=1, sticky="w", padx=8)

        tk.Label(grid_f, text="Repeat Count (X times):", bg=self.C_CARD, fg=self.C_TEXT).grid(row=1, column=0, sticky="w", pady=6)
        self.spn_repeat_count = tk.Spinbox(grid_f, from_=1, to=99999, width=10, bg=self.C_ENTRY, fg=self.C_TEXT, relief="flat")
        self.spn_repeat_count.delete(0, tk.END)
        self.spn_repeat_count.insert(0, "2")
        self.spn_repeat_count.grid(row=1, column=1, sticky="w", padx=8)

        tk.Label(grid_f, text="Audio Speed Method:", bg=self.C_CARD, fg=self.C_TEXT).grid(row=2, column=0, sticky="w", pady=6)
        self.cmb_speed_audio = ttk.Combobox(grid_f, values=[
            "resample (Pitch Shift / Vinyl / Gapless & Crisp)",
            "atempo (Pitch Preserved / Time Stretch)",
            "rubberband (Filmora-style Pitch Preserved)"
        ], state="readonly", width=42)
        self.cmb_speed_audio.current(0)
        self.cmb_speed_audio.grid(row=2, column=1, sticky="w", padx=8)

    # -------------------------------------------------------------------------
    # UI Tab 3: Omega (Standard & Long Variants)
    # -------------------------------------------------------------------------
    def _build_tab_omega(self, parent):
        desc = ("🌀 Omega Mode: Geometric fractal video acceleration.\n"
                "• Standard: Starts at 2x speed (cardinal sequence, output length ≈ N/2).\n"
                "• Long: Starts at 1x speed and doubles overall video length every iteration (N -> 2N -> 4N).")
        tk.Label(parent, text=desc, bg=self.C_CARD, fg=self.C_HOVER, justify=tk.LEFT).pack(anchor="w", pady=6)

        grid_f = tk.Frame(parent, bg=self.C_CARD)
        grid_f.pack(fill=tk.X, pady=8)

        tk.Label(grid_f, text="Omega Mode Variant:", bg=self.C_CARD, fg=self.C_TEXT).grid(row=0, column=0, sticky="w", pady=6)
        self.cmb_omega_variant = ttk.Combobox(grid_f, values=[
            "Standard (Cardinal 2x-start / Length ≈ N/2)",
            "Long (1x-start / Doubling to 2x N length)"
        ], state="readonly", width=36)
        self.cmb_omega_variant.current(0)
        self.cmb_omega_variant.grid(row=0, column=1, sticky="w", padx=8)

        tk.Label(grid_f, text="Geometric Acceleration Base (> 1.0):", bg=self.C_CARD, fg=self.C_TEXT).grid(row=1, column=0, sticky="w", pady=6)
        self.spn_omega_speed = tk.Spinbox(grid_f, from_=1.0001, to=999999.0, increment=0.1, width=10, bg=self.C_ENTRY, fg=self.C_TEXT, relief="flat")
        self.spn_omega_speed.delete(0, tk.END)
        self.spn_omega_speed.insert(0, "2.0")
        self.spn_omega_speed.grid(row=1, column=1, sticky="w", padx=8)

        tk.Label(grid_f, text="Audio Pitching Method:", bg=self.C_CARD, fg=self.C_TEXT).grid(row=2, column=0, sticky="w", pady=6)
        self.cmb_omega_audio = ttk.Combobox(grid_f, values=[
            "resample (Pitch Shift / Vinyl Fractal)",
            "atempo (Pitch Preserved)",
            "rubberband (Filmora-style Pitch Preserved)"
        ], state="readonly", width=42)
        self.cmb_omega_audio.current(0)
        self.cmb_omega_audio.grid(row=2, column=1, sticky="w", padx=8)

    # -------------------------------------------------------------------------
    # UI Tab 4: Audio Settings (Global)
    # -------------------------------------------------------------------------
    def _build_tab_audio(self, parent):
        ttk.Label(parent, text="Master Audio Output Controls", style="Header.TLabel").pack(anchor="w", pady=6)

        grid_f = tk.Frame(parent, bg=self.C_CARD)
        grid_f.pack(fill=tk.X, pady=6)

        tk.Label(grid_f, text="Master Volume Multiplier:", bg=self.C_CARD, fg=self.C_TEXT).grid(row=0, column=0, sticky="w", pady=6)
        self.spn_master_vol = tk.Spinbox(grid_f, from_=0.0, to=999999.0, increment=0.1, width=8, bg=self.C_ENTRY, fg=self.C_TEXT, relief="flat")
        self.spn_master_vol.delete(0, tk.END)
        self.spn_master_vol.insert(0, "1.0")
        self.spn_master_vol.grid(row=0, column=1, sticky="w", padx=8)

        tk.Label(grid_f, text="Balance / Limiter Mode:", bg=self.C_CARD, fg=self.C_TEXT).grid(row=1, column=0, sticky="w", pady=6)
        self.cmb_balance = ttk.Combobox(grid_f, values=[
            "normalize (Peak Normalize to 0dB)",
            "clip (Hard Clamp -1.0 to 1.0)",
            "none (Raw Master Sum)"
        ], state="readonly", width=30)
        self.cmb_balance.current(0)
        self.cmb_balance.grid(row=1, column=1, sticky="w", padx=8)

        self.var_dc_offset = tk.BooleanVar(value=False)
        tk.Checkbutton(grid_f, text="Remove DC Offset (Centers waveform to absolute zero)", variable=self.var_dc_offset,
                       bg=self.C_CARD, fg=self.C_TEXT, selectcolor=self.C_ENTRY,
                       activebackground=self.C_CARD).grid(row=2, column=0, columnspan=2, sticky="w", pady=6)

        # ---- Sub-bass cut (high-pass) ----
        self.var_highpass = tk.BooleanVar(value=False)
        hp_row = tk.Frame(grid_f, bg=self.C_CARD)
        hp_row.grid(row=3, column=0, columnspan=2, sticky="w", pady=6)
        tk.Checkbutton(hp_row, text="Remove sub-bass 0-20 Hz (high-pass; cleans rumble DC offsets leave behind)",
                       variable=self.var_highpass, bg=self.C_CARD, fg="#38bdf8", selectcolor=self.C_ENTRY,
                       activebackground=self.C_CARD, font=("Segoe UI", 9, "bold")).pack(side=tk.LEFT)
        tk.Label(hp_row, text="Cutoff Hz:", bg=self.C_CARD, fg=self.C_TEXT).pack(side=tk.LEFT, padx=(10, 2))
        self.ent_hp_hz = tk.Entry(hp_row, width=6, bg=self.C_ENTRY, fg=self.C_TEXT,
                                  insertbackground=self.C_TEXT, relief="flat")
        self.ent_hp_hz.insert(0, "20")
        self.ent_hp_hz.pack(side=tk.LEFT)

        # ---- Auto-boost mixer ----
        self.var_auto_boost = tk.BooleanVar(value=False)
        tk.Checkbutton(grid_f, text="Auto-Boost quiet audio (mixer: if it gets too quiet, bring it up loud - soft-limited, no harsh clipping)",
                       variable=self.var_auto_boost, bg=self.C_CARD, fg="#facc15", selectcolor=self.C_ENTRY,
                       activebackground=self.C_CARD, font=("Segoe UI", 9, "bold")).grid(row=4, column=0, columnspan=2, sticky="w", pady=(6, 0))

        boost_row = tk.Frame(grid_f, bg=self.C_CARD)
        boost_row.grid(row=5, column=0, columnspan=2, sticky="w", pady=(0, 6), padx=(22, 0))

        def _boost_entry(label, default, width=6):
            tk.Label(boost_row, text=label, bg=self.C_CARD, fg=self.C_TEXT).pack(side=tk.LEFT, padx=(0, 2))
            e = tk.Entry(boost_row, width=width, bg=self.C_ENTRY, fg=self.C_TEXT,
                         insertbackground=self.C_TEXT, relief="flat")
            e.insert(0, default)
            e.pack(side=tk.LEFT, padx=(0, 12))
            return e

        self.ent_boost_threshold = _boost_entry("Trigger below (dBFS RMS):", "-30")
        self.ent_boost_target = _boost_entry("Boost to (dBFS RMS):", "-16")
        self.ent_boost_max = _boost_entry("Max boost (dB):", "40")
        tk.Label(grid_f, text="RMS loudness is measured on the non-silent parts. -16 dBFS is loud-but-clean; push toward -12 for louder. Peaks are soft-limited to ~0.98.",
                 bg=self.C_CARD, fg=self.C_MUTED, font=("Segoe UI", 7, "italic"), wraplength=620,
                 justify=tk.LEFT).grid(row=6, column=0, columnspan=2, sticky="w", padx=(22, 0))

        self.var_mute = tk.BooleanVar(value=False)
        tk.Checkbutton(grid_f, text="Mute / Strip Audio entirely", variable=self.var_mute,
                       bg=self.C_CARD, fg=self.C_TEXT, selectcolor=self.C_ENTRY,
                       activebackground=self.C_CARD).grid(row=7, column=0, columnspan=2, sticky="w", pady=6)

        # ---- Filmora match options ----
        tk.Label(grid_f, text="Filmora 10 match options", bg=self.C_CARD, fg="#f472b6",
                 font=("Segoe UI", 9, "bold")).grid(row=8, column=0, columnspan=2, sticky="w", pady=(10, 0))

        fb_row = tk.Frame(grid_f, bg=self.C_CARD)
        fb_row.grid(row=9, column=0, columnspan=2, sticky="w", pady=(2, 0), padx=(22, 0))
        self.var_fboost = tk.BooleanVar(value=False)
        tk.Checkbutton(fb_row, text="Filmora EQ boost + limiter. Gain (dB):", variable=self.var_fboost, bg=self.C_CARD, fg=self.C_TEXT,
                       selectcolor=self.C_ENTRY, activebackground=self.C_CARD).pack(side=tk.LEFT)
        self.ent_fboost_db = tk.Entry(fb_row, width=5, bg=self.C_ENTRY, fg=self.C_TEXT,
                                      insertbackground=self.C_TEXT, relief="flat")
        self.ent_fboost_db.insert(0, "12")
        self.ent_fboost_db.pack(side=tk.LEFT, padx=(2, 0))
        tk.Label(grid_f, text="Same as turning Filmora's EQ up +12 dB: the audio is boosted, then a look-ahead limiter catches the peaks "
                              "(smooth, not hard clipping). Applies in every mode.",
                 bg=self.C_CARD, fg=self.C_MUTED, font=("Segoe UI", 7, "italic"), wraplength=620,
                 justify=tk.LEFT).grid(row=10, column=0, columnspan=2, sticky="w", padx=(22, 0))

        fg_row = tk.Frame(grid_f, bg=self.C_CARD)
        fg_row.grid(row=11, column=0, columnspan=2, sticky="w", pady=(8, 0), padx=(22, 0))
        self.var_fgap = tk.BooleanVar(value=False)
        tk.Checkbutton(fg_row, text="Filmora start delay per iteration (rubberband method only). Delay (ms):", variable=self.var_fgap, bg=self.C_CARD, fg=self.C_TEXT,
                       selectcolor=self.C_ENTRY, activebackground=self.C_CARD).pack(side=tk.LEFT)
        self.ent_fgap_ms = tk.Entry(fg_row, width=5, bg=self.C_ENTRY, fg=self.C_TEXT,
                                    insertbackground=self.C_TEXT, relief="flat")
        self.ent_fgap_ms.insert(0, "79")
        self.ent_fgap_ms.pack(side=tk.LEFT, padx=(2, 12))
        tk.Label(fg_row, text="Start fill:", bg=self.C_CARD, fg=self.C_TEXT).pack(side=tk.LEFT, padx=(0, 4))
        self.cmb_fgap_mode = ttk.Combobox(fg_row, values=[
            "silence (like the reference render)",
            "repeat (1-frame stutter fill)",
            "rubberband (engine start-up fill)"
        ], state="readonly", width=34)
        self.cmb_fgap_mode.current(0)
        self.cmb_fgap_mode.pack(side=tk.LEFT)
        tk.Label(grid_f, text="Filmora 10 starts the sound ~79 ms (about 2.4 frames at 30 fps) late on EVERY iteration: "
                              "[x2 sample + 79 ms] [x2 sample + 79 ms] ... Each cycle gets its own delay and is cut back to its normal length. "
                              "Start fill: 'silence' = empty gap; 'repeat' = looped raw 1-frame snippet; "
                              "'rubberband' = the gap is made by Rubber Band itself (the first 79 ms of the sample is run through the stretcher "
                              "just before the real start), so it is smooth and matches the engine's own start-up sound.",
                 bg=self.C_CARD, fg=self.C_MUTED, font=("Segoe UI", 7, "italic"), wraplength=620,
                 justify=tk.LEFT).grid(row=12, column=0, columnspan=2, sticky="w", padx=(22, 0))

        jc_row = tk.Frame(grid_f, bg=self.C_CARD)
        jc_row.grid(row=13, column=0, columnspan=2, sticky="w", pady=(8, 0), padx=(22, 0))
        tk.Label(jc_row, text="Join click (repeat / Omega joins):", bg=self.C_CARD, fg=self.C_TEXT).pack(side=tk.LEFT, padx=(0, 6))
        self.cmb_join_click = ttk.Combobox(jc_row, values=[
            "natural (hard splice, like Filmora)",
            "soft (1.5 ms de-click fade)"
        ], state="readonly", width=32)
        self.cmb_join_click.current(0)
        self.cmb_join_click.pack(side=tk.LEFT)
        tk.Label(grid_f, text="Filmora cuts the end of one cycle straight into the start of the next, which makes a short broadband click "
                              "(the 'click stutter' in the highs). Iterations copy and speed it up, which stacks it into a pattern. "
                              "'natural' keeps that; 'soft' removes it.",
                 bg=self.C_CARD, fg=self.C_MUTED, font=("Segoe UI", 7, "italic"), wraplength=620,
                 justify=tk.LEFT).grid(row=14, column=0, columnspan=2, sticky="w", padx=(22, 0))

    # -------------------------------------------------------------------------
    # UI Tab 5: Iteration & Video Codec
    # -------------------------------------------------------------------------
    def _build_tab_iteration(self, parent):
        ttk.Label(parent, text="Iterative Feedback Rendering (Fractal Stacking)", style="Header.TLabel").pack(anchor="w", pady=4)
        tk.Label(parent, text="Takes the output of iteration N and feeds it as input for iteration N+1.",
                 bg=self.C_CARD, fg=self.C_MUTED).pack(anchor="w", pady=(0, 6))

        grid_f = tk.Frame(parent, bg=self.C_CARD)
        grid_f.pack(fill=tk.X, pady=4)

        tk.Label(grid_f, text="Iteration Count (Renders N times):", bg=self.C_CARD, fg=self.C_TEXT).grid(row=0, column=0, sticky="w", pady=6)
        self.spn_iterations = tk.Spinbox(grid_f, from_=1, to=99999, width=8, bg=self.C_ENTRY, fg=self.C_TEXT, relief="flat")
        self.spn_iterations.delete(0, tk.END)
        self.spn_iterations.insert(0, "1")
        self.spn_iterations.grid(row=0, column=1, sticky="w", padx=8)

        self.var_merge_all = tk.BooleanVar(value=False)
        tk.Checkbutton(grid_f, text="Merge all rendered iterations into one final compilation video",
                       variable=self.var_merge_all, bg=self.C_CARD, fg=self.C_TEXT,
                       selectcolor=self.C_ENTRY, activebackground=self.C_CARD).grid(row=1, column=0, columnspan=2, sticky="w", pady=2)

        self.var_delete_iter_files = tk.BooleanVar(value=True)
        tk.Checkbutton(grid_f, text="Delete intermediate iteration files when merged (Keeps folder clean)",
                       variable=self.var_delete_iter_files, bg=self.C_CARD, fg=self.C_HOVER,
                       font=("Segoe UI", 9, "bold"), selectcolor=self.C_ENTRY,
                       activebackground=self.C_CARD).grid(row=2, column=0, columnspan=2, sticky="w", pady=2)

        self.var_audio_lock = tk.BooleanVar(value=True)
        tk.Checkbutton(grid_f, text="Force Sample-Locked Concat (Fixes compounding audio drift on high iterations)",
                       variable=self.var_audio_lock, bg=self.C_CARD, fg="#38bdf8",
                       font=("Segoe UI", 9, "bold"), selectcolor=self.C_ENTRY,
                       activebackground=self.C_CARD).grid(row=3, column=0, columnspan=2, sticky="w", pady=2)

        self.var_sep_av_merge = tk.BooleanVar(value=False)
        tk.Checkbutton(grid_f, text="Separate Audio/Video Merge Passes (Fixes ffmpeg concat audio gaps/desync, e.g. Sierpinski)",
                       variable=self.var_sep_av_merge, bg=self.C_CARD, fg="#a3e635",
                       font=("Segoe UI", 9, "bold"), selectcolor=self.C_ENTRY,
                       activebackground=self.C_CARD).grid(row=4, column=0, columnspan=2, sticky="w", pady=2)
        tk.Label(grid_f, text="Concats video and audio as two independent, frame-locked passes then muxes them — slower but eliminates residual audio gaps ffmpeg's own concat filter leaves behind.",
                 bg=self.C_CARD, fg=self.C_MUTED, font=("Segoe UI", 7, "italic"), wraplength=560, justify=tk.LEFT).grid(row=5, column=0, columnspan=2, sticky="w", pady=(0, 4))

        # ---- Merge counter (settings live in a popup; vars persist here) ----
        def _default_counter_font():
            for p in (r"C:\Windows\Fonts\arialbd.ttf", r"C:\Windows\Fonts\arial.ttf",
                      "/Library/Fonts/Arial Bold.ttf", "/System/Library/Fonts/Supplemental/Arial Bold.ttf",
                      "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"):
                if os.path.isfile(p):
                    return p
            return ""

        self.var_counter_on = tk.BooleanVar(value=False)
        self.var_counter_font = tk.StringVar(value=_default_counter_font())
        self.var_counter_pos = tk.StringVar(value="Top Left")
        self.var_counter_base = tk.StringVar(value="auto")
        self.var_counter_digits = tk.StringVar(value="20")
        self.var_counter_size = tk.StringVar(value="8")
        self.var_counter_every = tk.StringVar(value="3")
        self.var_counter_color = tk.StringVar(value="#FFFFFF")
        self.var_counter_outline = tk.BooleanVar(value=True)
        self.var_counter_commas = tk.BooleanVar(value=False)
        self.var_counter_hide_base = tk.BooleanVar(value=False)
        self.var_counter_start = tk.StringVar(value="1")

        counter_row = tk.Frame(parent, bg=self.C_CARD)
        counter_row.pack(fill=tk.X, pady=(4, 0))
        tk.Checkbutton(counter_row, text="🔢 Add iteration counter to merged compilation (1, 4, 16... / 1, 9, 81...)",
                       variable=self.var_counter_on, bg=self.C_CARD, fg="#facc15",
                       font=("Segoe UI", 9, "bold"), selectcolor=self.C_ENTRY,
                       activebackground=self.C_CARD).pack(side=tk.LEFT)
        self._create_button(counter_row, "⚙ Counter Settings...", self._open_counter_window).pack(side=tk.LEFT, padx=8)

        recover_row = tk.Frame(parent, bg=self.C_CARD)
        recover_row.pack(fill=tk.X, pady=(6, 0))
        self._create_button(recover_row, "🧩 Merge Existing Iterations...", self._merge_existing_iterations).pack(side=tk.LEFT)
        tk.Label(recover_row, text="Detects iter files in a folder and merges them - no re-rendering. "
                                   "(START RENDER also auto-resumes an interrupted run.)",
                 bg=self.C_CARD, fg=self.C_MUTED, font=("Segoe UI", 8, "italic"),
                 wraplength=520, justify=tk.LEFT).pack(side=tk.LEFT, padx=8)

        sep = tk.Frame(parent, height=1, bg=self.C_BORDER)
        sep.pack(fill=tk.X, pady=8)

        ttk.Label(parent, text="FFmpeg Encoding Parameters", style="Header.TLabel").pack(anchor="w", pady=4)
        c_frame = tk.Frame(parent, bg=self.C_CARD)
        c_frame.pack(fill=tk.X, pady=4)

        tk.Label(c_frame, text="Video Codec:", bg=self.C_CARD, fg=self.C_TEXT).grid(row=0, column=0, sticky="w", pady=4)
        self.cmb_codec = ttk.Combobox(c_frame, values=["libx264", "libx265", "h264_nvenc", "hevc_nvenc", "copy"], width=12, state="readonly")
        self.cmb_codec.current(0)
        self.cmb_codec.grid(row=0, column=1, sticky="w", padx=6)

        tk.Label(c_frame, text="Preset:", bg=self.C_CARD, fg=self.C_TEXT).grid(row=0, column=2, sticky="w", padx=6)
        self.cmb_preset = ttk.Combobox(c_frame, values=["ultrafast", "superfast", "veryfast", "faster", "fast", "medium"], width=10, state="readonly")
        self.cmb_preset.current(2)
        self.cmb_preset.grid(row=0, column=3, sticky="w", padx=6)

        tk.Label(c_frame, text="CRF (Quality):", bg=self.C_CARD, fg=self.C_TEXT).grid(row=0, column=4, sticky="w", padx=6)
        self.spn_crf = tk.Spinbox(c_frame, from_=0, to=51, width=6, bg=self.C_ENTRY, fg=self.C_TEXT, relief="flat")
        self.spn_crf.delete(0, tk.END)
        self.spn_crf.insert(0, "22")
        self.spn_crf.grid(row=0, column=5, sticky="w", padx=6)

        tk.Label(c_frame, text="Custom FFmpeg Flags:", bg=self.C_CARD, fg=self.C_TEXT).grid(row=1, column=0, sticky="w", pady=6)
        self.ent_custom_ff = tk.Entry(c_frame, bg=self.C_ENTRY, fg=self.C_TEXT, insertbackground=self.C_TEXT, relief="flat", width=45)
        self.ent_custom_ff.grid(row=1, column=1, columnspan=5, sticky="we", padx=6, pady=6)

        self.var_show_ffmpeg_logs = tk.BooleanVar(value=False)
        tk.Checkbutton(c_frame, text="Show Real-time FFmpeg Logs (Verbose Progress)",
                       variable=self.var_show_ffmpeg_logs, bg=self.C_CARD, fg=self.C_MUTED,
                       selectcolor=self.C_ENTRY, activebackground=self.C_CARD).grid(row=2, column=0, columnspan=6, sticky="w", pady=4)

    # -------------------------------------------------------------------------
    # Dialogs & Browsing
    # -------------------------------------------------------------------------
    def _browse_input(self):
        path = filedialog.askopenfilename(
            title="Select Input Video",
            filetypes=[("Video Files", "*.mp4 *.mkv *.avi *.mov *.webm *.wmv"), ("All Files", "*.*")]
        )
        if path:
            self.ent_input.delete(0, tk.END)
            self.ent_input.insert(0, path)
            info = get_video_info(self.ffmpeg_path, path)
            self.log_msg(f"Loaded input video: {os.path.basename(path)} ({info['width']}x{info['height']}, {info['frame_count']} frames @ {info['fps']:.2f} fps, {format_size(info['file_size'])})")

    def _browse_out_dir(self):
        path = filedialog.askdirectory(title="Select Output Directory")
        if path:
            self.ent_out_dir.delete(0, tk.END)
            self.ent_out_dir.insert(0, path)

    def _browse_ffmpeg(self):
        path = filedialog.askopenfilename(
            title="Select ffmpeg.exe",
            filetypes=[("FFmpeg Executable", "ffmpeg.exe ffmpeg"), ("All Files", "*.*")]
        )
        if path:
            self.ffmpeg_path = path
            self.lbl_ffmpeg_status.config(text="FFmpeg: Found", fg=self.C_SUCCESS)
            self.log_msg(f"FFmpeg path updated to: {path}")

    def log_msg(self, text):
        self.console.insert(tk.END, f"[{time.strftime('%H:%M:%S')}] {text}\n")
        self.console.see(tk.END)

    def set_progress(self, percent, status_text="", stats=None):
        self.progress_var.set(percent)
        if status_text:
            self.lbl_status.config(text=f"{status_text} ({percent:.1f}%)")
        if stats:
            cur_dur = stats.get("cur_duration", 0)
            cur_f = stats.get("cur_frames", 0)
            tot_dur = stats.get("total_duration", 0)
            tot_f = stats.get("total_frames", 0)
            cur_sz = stats.get("cur_size", 0)
            tot_sz = stats.get("total_size", 0)

            self.lbl_stats_video.config(
                text=f"⏱️ Video Length: {format_time(cur_dur)} ({cur_f:,}f) | Total: {format_time(tot_dur)} ({tot_f:,}f)"
            )
            self.lbl_stats_files.config(
                text=f"💾 Current Size: {format_size(cur_sz)} | Total Output Size: {format_size(tot_sz)}"
            )

    # -------------------------------------------------------------------------
    # Rendering Orchestrator
    # -------------------------------------------------------------------------
    def _start_render(self):
        in_path = self.ent_input.get().strip()
        out_dir = self.ent_out_dir.get().strip()

        if not in_path or not os.path.isfile(in_path):
            messagebox.showerror("Error", "Please select a valid input video file.")
            return

        if not self.ffmpeg_path or not os.path.isfile(self.ffmpeg_path):
            messagebox.showerror("Error", "FFmpeg executable not found. Please locate it via the 'FFmpeg Executable...' button.")
            return

        os.makedirs(out_dir, exist_ok=True)

        self.btn_render.config(state=tk.DISABLED, bg="#4c1d95")
        self.btn_cancel.config(state=tk.NORMAL)

        self.engine = FractalEngine(self.ffmpeg_path, self.log_msg, self.set_progress)
        self.worker_thread = threading.Thread(target=self._run_render_pipeline, daemon=True)
        self.worker_thread.start()

    def _audio_fx_settings(self):
        """Snapshot of the v7 audio options (sub-bass cut + auto-boost)."""
        def _f(widget, default):
            try:
                return float(eval_math(widget.get()))
            except Exception:
                return default
        return {
            "highpass_hz": _f(self.ent_hp_hz, 20.0) if self.var_highpass.get() else 0.0,
            "auto_boost": self.var_auto_boost.get(),
            "boost_threshold_db": _f(self.ent_boost_threshold, -30.0),
            "boost_target_db": _f(self.ent_boost_target, -16.0),
            "boost_max_gain_db": max(0.0, _f(self.ent_boost_max, 40.0)),
            "filmora_boost_db": max(0.0, _f(self.ent_fboost_db, 12.0)) if self.var_fboost.get() else 0.0,
            "filmora_gap_ms": max(0.0, _f(self.ent_fgap_ms, 79.0)) if self.var_fgap.get() else 0.0,
            "filmora_gap_mode": ("rubberband" if self.cmb_fgap_mode.get().startswith("rubberband")
                                 else "repeat" if self.cmb_fgap_mode.get().startswith("repeat") else "silence"),
            "join_click": "soft" if self.cmb_join_click.get().startswith("soft") else "natural",
        }

    def _work_dir_for(self, out_dir, in_file, mode):
        base = os.path.splitext(os.path.basename(in_file))[0] if in_file else "video"
        base = re.sub(r'[<>:"/\\|?*\s]+', "_", base).strip("_") or "video"
        return os.path.join(out_dir, f"_illion_work_{base}_{mode}")

    def _cancel_render(self):
        if self.engine:
            self.engine.is_cancelled = True
            self.log_msg("[ABORT] Cancelling render pipeline...")
            self.lbl_status.config(text="Cancelling...")

    def _evaluate_dynamic_tiles(self, iteration, total_iterations, info):
        cols = int(self.spn_cols.get() or 2)
        rows = int(self.spn_rows.get() or 2)
        total = cols * rows

        total_frames = info["frame_count"]
        fps = info["fps"]
        duration = info["duration"]

        def script_print(*args, **kwargs):
            sep = kwargs.get("sep", " ")
            msg = sep.join(str(a) for a in args)
            self.log_msg(f"[Script iter {iteration}] {msg}")

        safe_scope = {
            "math": math, "random": __import__("random"), "os": __import__("os"), "colorsys": colorsys,
            "sin": math.sin, "cos": math.cos, "tan": math.tan, "sqrt": math.sqrt,
            "pi": math.pi, "floor": math.floor, "ceil": math.ceil, "abs": abs,
            "print": script_print,
            "total_frames": total_frames,
            "frames": total_frames,
            "video_fps": fps,
            "fps": fps,
            "video_duration": duration,
            "duration": duration,
        }

        exec_scope = {}
        exec(self.override_code, safe_scope, exec_scope)
        func = exec_scope.get("get_tile")
        if not callable(func):
            raise RuntimeError("Dynamic script must define a callable 'get_tile(...)'.")

        sig = inspect.signature(func)
        param_count = len(sig.parameters)

        dynamic_tiles = []
        for i in range(total):
            r = i // cols
            c = i % cols

            if param_count >= 10:
                res = func(i, r, c, cols, rows, iteration, total_iterations, total_frames, fps, duration)
            elif param_count == 7:
                res = func(i, r, c, cols, rows, iteration, total_iterations)
            else:
                res = func(i, r, c, cols, rows, iteration, total_iterations, total_frames, fps, duration)

            if not isinstance(res, dict):
                res = {}

            tint = res.get("tint", [1.0, 1.0, 1.0])
            dynamic_tiles.append({
                "delay": int(res.get("delay", 0)),
                "delay_rand": str(res.get("delay_rand", "")),
                "delay_fps": float(res.get("delay_fps", 0.0) or 0.0),
                "speed": round(float(res.get("speed", 1.0)), 4),
                "tint_r": round(float(tint[0]), 4),
                "tint_g": round(float(tint[1]), 4),
                "tint_b": round(float(tint[2]), 4),
                "volume": round(float(res.get("volume", 1.0)), 4),
                "fliph": bool(res.get("fliph", False)),
                "flipv": bool(res.get("flipv", False)),
                "trim_base": bool(res.get("trim_base", False)),
                "is_master": bool(res.get("is_master", False)),
                "repeat": bool(res.get("repeat", False)),
                "invert": bool(res.get("invert", False)),
                "invert_on_repeat": bool(res.get("invert_on_repeat", False))
            })
        return dynamic_tiles

    def _run_render_pipeline(self):
        start_time = time.time()
        temp_dir = None
        keep_work = True      # the work folder survives crashes so the run can resume
        try:
            in_file = self.ent_input.get().strip()
            out_dir = self.ent_out_dir.get().strip()
            pattern = self.ent_pattern.get().strip() or "{name}_{mode}_iter{iter}"
            sample_trim_val = eval_math(self.ent_sample_trim.get())
            base_name = os.path.splitext(os.path.basename(in_file))[0]

            mode = self.active_mode

            try:
                iterations = int(eval_math(self.spn_iterations.get()))
            except Exception:
                iterations = 1

            self.log_msg(f"--- Starting Render Pipeline: Mode = {mode.upper()}, Iterations = {iterations} ---")

            # ---- Work folder + resume detection ----
            temp_dir = self._work_dir_for(out_dir, in_file, mode)
            os.makedirs(temp_dir, exist_ok=True)
            for fn in os.listdir(temp_dir):          # half-written leftovers from a crash
                if fn.endswith(".tmp.mp4"):
                    try:
                        os.remove(os.path.join(temp_dir, fn))
                    except Exception:
                        pass

            resumed_upto = 0
            existing, _note = detect_iteration_files(temp_dir)
            existing = {n: p for n, p in existing if _PURE_NAME_RE.match(os.path.basename(p))}
            n_ok = 0
            while (n_ok + 1) in existing:
                inf = get_video_info(self.ffmpeg_path, existing[n_ok + 1])
                if inf["duration"] <= 0 or inf["frame_count"] <= 0:
                    break
                n_ok += 1
            if n_ok > 0:
                done_all = n_ok >= iterations
                answer = messagebox.askyesnocancel(
                    "Resume previous run?",
                    f"Found {n_ok} finished iteration(s) from an earlier run:\n{temp_dir}\n\n"
                    f"YES  = Resume ({'go straight to the merge' if done_all else f'continue from iteration {n_ok + 1}'})\n"
                    f"NO   = Start fresh (delete them and re-render)\n"
                    f"CANCEL = Abort (nothing is deleted)")
                if answer is None:
                    self.log_msg("[Resume] Aborted by user. Finished iterations were left untouched.")
                    return
                if answer:
                    resumed_upto = min(n_ok, iterations)
                    self.log_msg(f"[Resume] Reusing {resumed_upto} finished iteration(s) - skipping their rendering.")
                else:
                    shutil.rmtree(temp_dir, ignore_errors=True)
                    os.makedirs(temp_dir, exist_ok=True)
                    self.log_msg("[Resume] Starting fresh; old iterations deleted.")

            # Validate counter settings up front so a bad font fails now, not after hours of rendering
            counter_cfg = None
            if self.var_counter_on.get():
                if self.var_merge_all.get():
                    counter_cfg = self._get_counter_cfg(mode)
                else:
                    self.log_msg("[Counter] Enabled, but 'Merge all rendered iterations' is off - the counter only applies to the merged compilation. Skipping.")

            current_input = in_file
            rendered_pure_files = []
            final_exported_files = []
            prev_duration = 0.0
            prev_frames = 0

            for it in range(1, iterations + 1):
                self.log_msg(f"\n>> Commencing Iteration {it} of {iterations}...")

                out_filename = pattern.format(
                    name=base_name,
                    video_name=base_name,
                    iter=it,
                    iteration=it,
                    mode=mode,
                    grid=f"{self.spn_cols.get()}x{self.spn_rows.get()}"
                ) + ".mp4"
                out_path = os.path.join(out_dir, out_filename)

                pure_iter_path = os.path.join(temp_dir, f"iter_{it}_pure.mp4")

                settings = {
                    "codec": self.cmb_codec.get(),
                    "preset": self.cmb_preset.get(),
                    "crf": int(self.spn_crf.get() or 22),
                    "custom_args": self.ent_custom_ff.get().strip(),
                    "master_volume": eval_math(self.spn_master_vol.get() or 1.0),
                    "balance_mode": self.cmb_balance.get().split()[0],
                    "mute_audio": self.var_mute.get(),
                    "remove_dc_offset": self.var_dc_offset.get(),
                    "show_ffmpeg_logs": self.var_show_ffmpeg_logs.get(),
                    "sample_trim": sample_trim_val if it == 1 else 0.0,
                }

                settings.update(self._audio_fx_settings())

                if it <= resumed_upto:
                    self.log_msg(f"[Resume] Iteration {it} already rendered - skipping.")
                    rendered_pure_files.append(pure_iter_path)
                    r_info = get_video_info(self.ffmpeg_path, pure_iter_path)
                    prev_duration += r_info["duration"]
                    prev_frames += r_info["frame_count"]
                    if not self.var_merge_all.get() and not os.path.exists(out_path):
                        if self.var_prepend_original.get():
                            self._merge_video_files([in_file, pure_iter_path], out_path, settings)
                        else:
                            shutil.copy2(pure_iter_path, out_path)
                    final_exported_files.append(out_path)
                    current_input = pure_iter_path
                    self.set_progress(min(90.0, it * (90.0 / max(1, iterations))), f"[Resume] Iteration {it}/{iterations} reused")
                    continue

                render_path = pure_iter_path[:-4] + ".tmp.mp4"
                prev_files_size = sum(os.path.getsize(rf) for rf in rendered_pure_files if os.path.exists(rf))
                stats_context = {
                    "prev_files_size": prev_files_size,
                    "prev_duration": prev_duration,
                    "prev_frames": prev_frames
                }

                def iter_progress(sub_pct, status_text="", stats=None):
                    if iterations > 1:
                        weight_total = 90.0 if self.var_merge_all.get() else 100.0
                        step_weight = weight_total / iterations
                        overall_pct = (it - 1) * step_weight + (sub_pct / 100.0) * step_weight
                        prefix = f"[Iter {it}/{iterations}] "
                    else:
                        weight_total = 90.0 if self.var_merge_all.get() else 100.0
                        overall_pct = (sub_pct / 100.0) * weight_total
                        prefix = ""
                    self.set_progress(overall_pct, prefix + status_text, stats)

                self.engine.progress = iter_progress
                current_info = get_video_info(self.ffmpeg_path, current_input)

                if mode == "layering":
                    if self.var_use_override.get():
                        self.log_msg(f"[VibeCode Engine] Generating dynamic iteration {it} parameters...")
                        active_tiles = self._evaluate_dynamic_tiles(it, iterations, current_info)
                    else:
                        active_tiles = self.tiles_data

                    settings.update({
                        "grid_cols": int(self.spn_cols.get() or 2),
                        "grid_rows": int(self.spn_rows.get() or 2),
                        "antialiasing": self.cmb_aa.get(),
                        "pre_roll": self.cmb_preroll.get(),
                        "post_roll": self.cmb_postroll.get(),
                        "normalize_rgb": self.var_normalize_rgb.get(),
                        "tiles": active_tiles
                    })
                    self.engine.process_layering(current_input, render_path, settings, stats_context)

                elif mode == "speeding":
                    settings.update({
                        "speed_factor": max(0.0001, eval_math(self.spn_speed_factor.get() or 2.0)),
                        "repeat_count": max(1, int(round(eval_math(self.spn_repeat_count.get() or 2)))),
                        "audio_method": self.cmb_speed_audio.get().split()[0]
                    })
                    self.engine.process_speeding(current_input, render_path, settings, stats_context)

                elif mode == "omega":
                    settings.update({
                        "speed_factor": max(1.0001, eval_math(self.spn_omega_speed.get() or 2.0)),
                        "omega_variant": self.cmb_omega_variant.get().split()[0].lower(),
                        "audio_method": self.cmb_omega_audio.get().split()[0]
                    })
                    self.engine.process_omega(current_input, render_path, settings, stats_context)

                os.replace(render_path, pure_iter_path)   # only complete iterations get the final name
                rendered_pure_files.append(pure_iter_path)
                out_info = get_video_info(self.ffmpeg_path, pure_iter_path)
                prev_duration += out_info["duration"]
                prev_frames += out_info["frame_count"]

                if iterations == 1:
                    if self.var_prepend_original.get():
                        self.log_msg(f"[Output] Prepending raw input video at start: {os.path.basename(out_path)}...")
                        self._merge_video_files([in_file, pure_iter_path], out_path, settings)
                    else:
                        shutil.copy2(pure_iter_path, out_path)
                    final_exported_files.append(out_path)
                else:
                    if not self.var_merge_all.get():
                        if self.var_prepend_original.get():
                            self._merge_video_files([in_file, pure_iter_path], out_path, settings)
                        else:
                            shutil.copy2(pure_iter_path, out_path)
                    else:
                        shutil.copy2(pure_iter_path, out_path)
                    final_exported_files.append(out_path)

                final_iter_info = get_video_info(self.ffmpeg_path, out_path if os.path.exists(out_path) else pure_iter_path)
                self.log_msg(f"Iteration {it} ready: {format_size(final_iter_info['file_size'])}, {format_time(final_iter_info['duration'])}")

                current_input = pure_iter_path

            if self.var_merge_all.get() and len(rendered_pure_files) >= 1:
                self.log_msg("\n[Merge] Combining iterations into a single compilation...")
                self.set_progress(92.0, "[Merge] Combining iterations into compilation...")
                merge_out = os.path.join(out_dir, f"{base_name}_{mode}_ALL_MERGED.mp4")

                files_to_merge = []
                if self.var_prepend_original.get():
                    self.log_msg("[Merge] Prepending original input video at the very beginning (Iteration 0)...")
                    files_to_merge.append(in_file)
                files_to_merge.extend(rendered_pure_files)

                counter_info = None
                if counter_cfg:
                    first_iter = 0 if self.var_prepend_original.get() else 1
                    counter_info = {"cfg": counter_cfg,
                                    "iters": list(range(first_iter, first_iter + len(files_to_merge)))}
                self._merge_video_files(files_to_merge, merge_out, settings, counter=counter_info)
                self.log_msg(f"Compilation merged successfully: {merge_out}")

                if self.var_delete_iter_files.get():
                    self.log_msg("[Cleanup] Removing intermediate iteration files to keep folder clean...")
                    for f in final_exported_files:
                        if os.path.exists(f) and f != merge_out:
                            try:
                                os.remove(f)
                            except Exception:
                                pass

            keep_work = False   # everything finished - the work folder can go
            elapsed = time.time() - start_time
            self.set_progress(100.0, "Render Complete!")
            self.log_msg(f"\n✨ Render session finished in {elapsed:.2f} seconds! ✨")
            messagebox.showinfo("Success", f"Render complete in {elapsed:.2f}s!\nSaved to: {out_dir}")

        except Exception as e:
            self.log_msg(f"[ERROR] Pipeline aborted: {str(e)}")
            if temp_dir and os.path.isdir(temp_dir):
                self.log_msg(f"[Resume] Your finished iterations are safe in: {temp_dir}\n"
                             f"         Press START RENDER again to resume, or use 'Merge Existing Iterations...'.")
            messagebox.showerror("Render Error", f"{e}\n\nFinished iterations were kept - press START RENDER again to resume.")
        finally:
            if temp_dir and not keep_work:
                shutil.rmtree(temp_dir, ignore_errors=True)
            self.btn_render.config(state=tk.NORMAL, bg=self.C_ACCENT)
            self.btn_cancel.config(state=tk.DISABLED)

    # -------------------------------------------------------------------------
    # Merge Counter: settings window, config, overlay generation
    # -------------------------------------------------------------------------
    def _open_counter_window(self):
        win = tk.Toplevel(self.root)
        win.title("Merge Counter Settings")
        win.geometry("640x560")
        win.configure(bg=self.C_BG)

        card = tk.Frame(win, bg=self.C_CARD, padx=14, pady=10)
        card.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)

        tk.Label(card, text="Counter value at iteration N = Start x Base ^ N   (Start 1: 1, 4, 16... for a 2x2 grid; 1, 9, 81... for 3x3)",
                 bg=self.C_CARD, fg=self.C_HOVER, font=("Segoe UI", 8, "italic"), wraplength=540, justify=tk.LEFT
                 ).grid(row=0, column=0, columnspan=3, sticky="w", pady=(0, 8))

        tk.Checkbutton(card, text="Enable counter on merged compilation", variable=self.var_counter_on,
                       bg=self.C_CARD, fg="#facc15", font=("Segoe UI", 9, "bold"),
                       selectcolor=self.C_ENTRY, activebackground=self.C_CARD
                       ).grid(row=1, column=0, columnspan=3, sticky="w", pady=2)

        def entry(var, width=10):
            return tk.Entry(card, textvariable=var, width=width, bg=self.C_ENTRY, fg=self.C_TEXT,
                            insertbackground=self.C_TEXT, relief="flat")

        def lbl(text, row):
            tk.Label(card, text=text, bg=self.C_CARD, fg=self.C_TEXT).grid(row=row, column=0, sticky="w", pady=4)

        lbl("Font file (required):", 2)
        entry(self.var_counter_font, 38).grid(row=2, column=1, sticky="we", padx=6)

        def browse_font():
            p = filedialog.askopenfilename(
                title="Select counter font",
                filetypes=[("Fonts", "*.ttf *.otf *.ttc"), ("All Files", "*.*")])
            if p:
                self.var_counter_font.set(p)
        self._create_button(card, "Browse...", browse_font).grid(row=2, column=2, padx=2)

        lbl("Position:", 3)
        cmb = ttk.Combobox(card, textvariable=self.var_counter_pos, values=COUNTER_POSITIONS,
                           state="readonly", width=16)
        cmb.grid(row=3, column=1, sticky="w", padx=6)

        lbl("Base (auto or number):", 4)
        entry(self.var_counter_base).grid(row=4, column=1, sticky="w", padx=6)
        tk.Label(card, text="auto = tiles in grid (Layering) / repeat count (Speeding)", bg=self.C_CARD,
                 fg=self.C_MUTED, font=("Segoe UI", 7, "italic")).grid(row=4, column=2, sticky="w")

        lbl("Digit limit before Illion:", 5)
        entry(self.var_counter_digits).grid(row=5, column=1, sticky="w", padx=6)
        tk.Label(card, text="past this many digits: 1.18 Sextillion", bg=self.C_CARD,
                 fg=self.C_MUTED, font=("Segoe UI", 7, "italic")).grid(row=5, column=2, sticky="w")

        lbl("Font size (% of video height):", 6)
        entry(self.var_counter_size).grid(row=6, column=1, sticky="w", padx=6)
        tk.Label(card, text="starting size; shrinks automatically", bg=self.C_CARD,
                 fg=self.C_MUTED, font=("Segoe UI", 7, "italic")).grid(row=6, column=2, sticky="w")

        lbl("Re-fit size every N iterations:", 7)
        entry(self.var_counter_every).grid(row=7, column=1, sticky="w", padx=6)
        tk.Label(card, text="size only steps down, never out of frame", bg=self.C_CARD,
                 fg=self.C_MUTED, font=("Segoe UI", 7, "italic")).grid(row=7, column=2, sticky="w")

        lbl("Text color (hex):", 8)
        entry(self.var_counter_color).grid(row=8, column=1, sticky="w", padx=6)

        tk.Checkbutton(card, text="Black outline (keeps text readable on any footage)", variable=self.var_counter_outline,
                       bg=self.C_CARD, fg=self.C_TEXT, selectcolor=self.C_ENTRY, activebackground=self.C_CARD
                       ).grid(row=9, column=0, columnspan=3, sticky="w", pady=2)
        tk.Checkbutton(card, text="Thousands separators (1,048,576)", variable=self.var_counter_commas,
                       bg=self.C_CARD, fg=self.C_TEXT, selectcolor=self.C_ENTRY, activebackground=self.C_CARD
                       ).grid(row=10, column=0, columnspan=3, sticky="w", pady=2)

        tk.Checkbutton(card, text="Hide the counter on the base video (iteration 0) - numbers only show on iterations",
                       variable=self.var_counter_hide_base,
                       bg=self.C_CARD, fg=self.C_TEXT, selectcolor=self.C_ENTRY, activebackground=self.C_CARD
                       ).grid(row=11, column=0, columnspan=3, sticky="w", pady=2)

        lbl("Starting number (math ok, ^ too):", 12)
        entry(self.var_counter_start).grid(row=12, column=1, sticky="w", padx=6)
        tk.Label(card, text="shown on the base video; e.g. 4^55 -> 1.29 Decillion, iter 1 = 5.19 Decillion",
                 bg=self.C_CARD, fg=self.C_MUTED, font=("Segoe UI", 7, "italic")).grid(row=12, column=2, sticky="w")

        tk.Label(card, text="Only applies when 'Merge all rendered iterations' is on. Requires Pillow (pip install pillow). "
                            "The starting number only changes the counter text, not the video iterations. "
                            "Hide-base needs 'Prepend original video' on (the base video is iteration 0).",
                 bg=self.C_CARD, fg=self.C_MUTED, font=("Segoe UI", 8, "italic"), wraplength=580, justify=tk.LEFT
                 ).grid(row=13, column=0, columnspan=3, sticky="w", pady=(10, 4))

        card.columnconfigure(1, weight=1)
        self._create_button(card, "Done", win.destroy).grid(row=14, column=2, sticky="e", pady=6)

    def _resolve_counter_base(self, mode):
        if mode == "layering":
            return int(self.spn_cols.get() or 2) * int(self.spn_rows.get() or 2)
        if mode == "speeding":
            return max(1, int(round(eval_math(self.spn_repeat_count.get() or 2))))
        return max(2, int(round(eval_math(self.spn_omega_speed.get() or 2.0))))

    def _get_counter_cfg(self, mode):
        """Validate and snapshot counter settings. Raises with a clear message if unusable."""
        if not HAS_PIL:
            raise RuntimeError("The counter needs Pillow for font rendering.\nPlease run: pip install pillow")
        font = self.var_counter_font.get().strip()
        if not font or not os.path.isfile(font):
            raise RuntimeError("Counter is enabled but no valid font file is set.\n"
                               "Open 'Counter Settings...' and pick a .ttf / .otf font.")
        try:
            ImageFont.truetype(font, 20)
        except Exception as e:
            raise RuntimeError(f"Counter font could not be loaded: {e}")

        base_txt = self.var_counter_base.get().strip()
        if base_txt and base_txt.lower() != "auto":
            base = int(round(eval_math(base_txt)))
        else:
            base = self._resolve_counter_base(mode)

        try:
            start = eval_big_int(self.var_counter_start.get())
        except ValueError as e:
            raise RuntimeError(f"Counter starting number is invalid: {e}")

        def _num(var, default, lo, hi):
            try:
                return max(lo, min(hi, eval_math(var.get())))
            except Exception:
                return default

        return {
            "font": font,
            "position": self.var_counter_pos.get() or "Top Left",
            "base": max(1, base),
            "digit_limit": int(_num(self.var_counter_digits, 20, 3, COUNTER_MAX_EXACT_DIGITS)),
            "size_pct": float(_num(self.var_counter_size, 8.0, 0.5, 100.0)),
            "every": int(_num(self.var_counter_every, 3, 1, 99999)),
            "color": parse_hex_color(self.var_counter_color.get()),
            "outline": bool(self.var_counter_outline.get()),
            "commas": bool(self.var_counter_commas.get()),
            "start": start,
            "hide_base": bool(self.var_counter_hide_base.get()),
        }

    def _build_counter_overlays(self, file_list, iters, cfg):
        """Render one transparent PNG per merged segment. Returns (temp_dir, [png paths])."""
        infos = [get_video_info(self.ffmpeg_path, f) for f in file_list]
        W = min(i["width"] for i in infos)
        H = min(i["height"] for i in infos)
        margin = max(2, int(round(min(W, H) * 0.03)))
        base_size = max(COUNTER_MIN_FONT_PX, int(round(H * cfg["size_pct"] / 100.0)))

        hide_base = cfg.get("hide_base", False)
        start = cfg.get("start", 1)
        texts = [("" if (hide_base and k == 0) else
                  format_counter_value(cfg["base"], k, cfg["digit_limit"], cfg["commas"], start))
                 for k in iters]
        sizes = plan_counter_font_sizes(texts, W, H, cfg["font"], base_size, cfg["every"], margin, cfg["outline"])

        preview = ", ".join(f"iter{k} = {t if t else '(hidden)'}" for k, t in list(zip(iters, texts))[:5])
        start_note = f" | Start {start}" if start != 1 and len(str(start)) <= 40 else (" | custom Start" if start != 1 else "")
        self.log_msg(f"[Counter] Base {cfg['base']}{start_note} | {cfg['position']} | {preview}"
                     f"{' ...' if len(texts) > 5 else ''}")
        self.log_msg(f"[Counter] Font size {sizes[0]}px -> {sizes[-1]}px across {len(texts)} segments "
                     f"(re-fit every {cfg['every']}, last: iter{iters[-1]} = {texts[-1]})")

        tmp = tempfile.mkdtemp(prefix="illion_counter_")
        paths = []
        for idx, (k, text, size) in enumerate(zip(iters, texts, sizes)):
            p = os.path.join(tmp, f"counter_{idx}.png")
            render_counter_overlay(p, infos[idx]["width"], infos[idx]["height"], text, cfg["font"],
                                   size, cfg["position"], cfg["color"], margin, cfg["outline"])
            paths.append(p)
        return tmp, paths

    def _counter_overlay_graph(self, n, overlays, inputs):
        """
        Returns (filter_prefix, concat_input_labels). With overlays, appends each PNG as an
        extra ffmpeg input (indices n..2n-1) and stamps it onto its segment before concat.
        """
        if not overlays:
            return "", "".join(f"[{i}:v:0]" for i in range(n))
        pre, chain = [], []
        for i in range(n):
            inputs.extend(["-i", overlays[i]])
            pre.append(f"[{i}:v:0][{n + i}:v]overlay=0:0:format=auto[vo{i}];")
            chain.append(f"[vo{i}]")
        return "".join(pre), "".join(chain)

    def _merge_video_files(self, file_list, out_path, settings, counter=None):
        """Merge with optional counter overlay. counter = {'cfg': {...}, 'iters': [iteration numbers]}."""
        if not file_list:
            return
        ov_dir, overlays = None, []
        try:
            if counter and counter.get("cfg"):
                ov_dir, overlays = self._build_counter_overlays(file_list, counter["iters"], counter["cfg"])
            if len(file_list) > MERGE_SCALABLE_THRESHOLD:
                self.log_msg(f"[Merge] {len(file_list)} segments - using the scalable merge "
                             f"(per-segment stamping + stream join) to avoid opening hundreds of inputs at once.")
                self._merge_scalable(file_list, out_path, settings, overlays)
            else:
                try:
                    self._merge_video_files_impl(file_list, out_path, settings, overlays)
                except FFmpegError as e:
                    self.log_msg(f"[Merge] Single-pass merge failed:\n{e}\n[Merge] Retrying with the scalable merge...")
                    self._merge_scalable(file_list, out_path, settings, overlays)
        finally:
            if ov_dir:
                shutil.rmtree(ov_dir, ignore_errors=True)

    def _merge_scalable(self, file_list, out_path, settings, overlays=None):
        """
        Merge any number of segments without a giant filter graph.
          1) Each segment is stamped with its counter on its own (one small ffmpeg call each).
          2) Segment videos are joined with the concat demuxer (stream copy).
          3) Audio is stitched sample-locked into a WAV incrementally (low RAM), then muxed.
        """
        import wave
        show = settings.get("show_ffmpeg_logs", False)
        codec = settings.get("codec", "libx264")
        if codec == "copy":
            codec = "libx264"
        preset = settings.get("preset", "veryfast")
        crf = str(settings.get("crf", 20))
        n = len(file_list)
        infos = [get_video_info(self.ffmpeg_path, f) for f in file_list]
        any_audio = any(i["has_audio"] for i in infos) and not settings.get("mute_audio", False)
        p0, p1 = getattr(self, "_merge_prog", (92.0, 98.0))

        work = tempfile.mkdtemp(prefix="illion_scalemerge_")
        try:
            # ---- Pass 1: per-segment stamping / normalising ----
            seg_videos = []
            for idx, fl in enumerate(file_list):
                self.engine.check_cancel()
                self.set_progress(p0 + (p1 - p0) * 0.7 * idx / n, f"[Merge] Preparing segment {idx + 1}/{n}")
                internal = bool(_PURE_NAME_RE.match(os.path.basename(fl)))
                if not overlays and internal:
                    seg_videos.append(fl)       # our own encode: safe to stream-copy
                    continue
                seg = os.path.join(work, f"seg_{idx}.mp4")
                fps_i = infos[idx]["fps"] if infos[idx]["fps"] > 0 else 30.0
                if overlays:
                    graph = f"[0:v:0][1:v]overlay=0:0:format=auto,setpts=N/({fps_i}*TB)[v]"
                    cmd = [self.ffmpeg_path, "-y", "-i", fl, "-i", overlays[idx], "-filter_complex", graph]
                else:
                    graph = f"[0:v:0]setpts=N/({fps_i}*TB)[v]"
                    cmd = [self.ffmpeg_path, "-y", "-i", fl, "-filter_complex", graph]
                cmd += ["-map", "[v]", "-an", "-r", f"{fps_i}", "-c:v", codec, "-preset", preset,
                        "-crf", crf, "-pix_fmt", "yuv420p", seg]
                self.engine.run_cmd_with_logging(cmd, show, f"Merge segment {idx + 1}/{n}")
                seg_videos.append(seg)

            # ---- Pass 2: join video streams ----
            self.set_progress(p0 + (p1 - p0) * 0.75, "[Merge] Joining video segments...")
            list_path = os.path.join(work, "list.txt")
            with open(list_path, "w", encoding="utf-8") as f:
                for p in seg_videos:
                    safe = os.path.abspath(p).replace("\\", "/").replace("'", "'\\''")
                    f.write(f"file '{safe}'\n")
            temp_v = os.path.join(work, "merged_video.mp4")
            self.engine.run_cmd_with_logging(
                [self.ffmpeg_path, "-y", "-f", "concat", "-safe", "0", "-i", list_path,
                 "-map", "0:v:0", "-c:v", "copy", "-an", temp_v],
                show, "Join video")

            if not any_audio:
                shutil.move(temp_v, out_path)
                return

            # ---- Pass 3: sample-locked audio, streamed to disk ----
            self.set_progress(p0 + (p1 - p0) * 0.85, "[Merge] Stitching sample-locked audio...")
            sr = next((i["sample_rate"] for i in infos if i["has_audio"]), 48000)
            ch = next((i["channels"] for i in infos if i["has_audio"]), 2)
            temp_a = os.path.join(work, "merged_audio.wav")
            with wave.open(temp_a, "wb") as wf:
                wf.setnchannels(ch)
                wf.setsampwidth(2)
                wf.setframerate(sr)
                for idx, (fl, info) in enumerate(zip(file_list, infos)):
                    self.engine.check_cancel()
                    fps_i = info["fps"] if info["fps"] > 0 else 30.0
                    exact = int(round((info["frame_count"] / fps_i) * sr)) if info["frame_count"] > 0 \
                        else int(round(info["duration"] * sr))
                    pcm = extract_pcm_audio(self.ffmpeg_path, fl, sr, ch) if info["has_audio"] \
                        else np.zeros((0, ch), dtype=np.float32)
                    if len(pcm) > exact:
                        pcm = pcm[:exact]
                    elif len(pcm) < exact:
                        pad = np.zeros((exact - len(pcm), ch), dtype=np.float32)
                        pcm = np.vstack((pcm, pad)) if len(pcm) > 0 else pad
                    wf.writeframes(np.clip(pcm * 32767.0, -32768, 32767).astype(np.int16).tobytes())
                    del pcm

            self.set_progress(p0 + (p1 - p0) * 0.95, "[Merge] Muxing audio + video...")
            self.engine.run_cmd_with_logging(
                [self.ffmpeg_path, "-y", "-i", temp_v, "-i", temp_a,
                 "-c:v", "copy", "-c:a", "aac", "-b:a", "320k", "-shortest", out_path],
                show, "Merge A/V Mux")
        finally:
            shutil.rmtree(work, ignore_errors=True)

    # -------------------------------------------------------------------------
    # Merge Existing Iterations (no re-rendering)
    # -------------------------------------------------------------------------
    def _merge_existing_iterations(self):
        if self.worker_thread and self.worker_thread.is_alive():
            messagebox.showinfo("Busy", "A render/merge is already running.")
            return
        if not self.ffmpeg_path or not os.path.isfile(self.ffmpeg_path):
            messagebox.showerror("Error", "FFmpeg executable not found. Please locate it via the 'FFmpeg Executable...' button.")
            return

        out_dir = self.ent_out_dir.get().strip()
        in_file = self.ent_input.get().strip()
        init = out_dir if os.path.isdir(out_dir) else os.getcwd()
        guess = self._work_dir_for(out_dir, in_file, self.active_mode) if out_dir else ""
        if guess and os.path.isdir(guess):
            init = guess
        folder = filedialog.askdirectory(title="Select the folder that holds the iteration files", initialdir=init)
        if not folder:
            return

        found, note = detect_iteration_files(folder)
        if not found:
            messagebox.showerror("Nothing found", "No iteration files (iter_5_pure.mp4, name_iter5.mp4 ...) were found in that folder.")
            return
        nums = [n for n, _ in found]
        missing = sorted(set(range(nums[0], nums[-1] + 1)) - set(nums))
        msg = f"Detected {len(found)} iterations: {nums[0]} to {nums[-1]}."
        if note:
            msg += f"\
{note}"
        if missing:
            shown = ", ".join(map(str, missing[:20])) + (" ..." if len(missing) > 20 else "")
            msg += f"\
\
WARNING - missing iteration numbers: {shown}\
The merge will skip over them."
        msg += "\
\
Merge them now using the current counter / codec / audio settings?"
        if not messagebox.askyesno("Merge existing iterations", msg):
            return

        os.makedirs(out_dir, exist_ok=True)
        self.btn_render.config(state=tk.DISABLED, bg="#4c1d95")
        self.btn_cancel.config(state=tk.NORMAL)
        self.engine = FractalEngine(self.ffmpeg_path, self.log_msg, self.set_progress)
        self.worker_thread = threading.Thread(target=self._run_merge_existing, args=(found, folder), daemon=True)
        self.worker_thread.start()

    def _run_merge_existing(self, found, folder):
        start = time.time()
        try:
            mode = self.active_mode
            out_dir = self.ent_out_dir.get().strip()
            in_file = self.ent_input.get().strip()
            base_name = os.path.splitext(os.path.basename(in_file))[0] if os.path.isfile(in_file) \
                else (os.path.basename(folder.rstrip("/\\\\")) or "merged")
            merge_out = os.path.join(out_dir, f"{base_name}_{mode}_ALL_MERGED.mp4")

            files = [p for _, p in found]
            iters = [n for n, _ in found]
            if self.var_prepend_original.get() and os.path.isfile(in_file):
                self.log_msg("[Merge] Prepending original input video (Iteration 0)...")
                files.insert(0, in_file)
                iters.insert(0, 0)

            settings = {
                "codec": self.cmb_codec.get(),
                "preset": self.cmb_preset.get(),
                "crf": int(self.spn_crf.get() or 22),
                "custom_args": self.ent_custom_ff.get().strip(),
                "mute_audio": self.var_mute.get(),
                "show_ffmpeg_logs": self.var_show_ffmpeg_logs.get(),
            }
            counter_info = None
            if self.var_counter_on.get():
                counter_info = {"cfg": self._get_counter_cfg(mode), "iters": iters}

            self.log_msg(f"\
[Merge] Merging {len(files)} existing segments from: {folder}")
            self._merge_prog = (3.0, 97.0)
            self.set_progress(3.0, "[Merge] Starting...")
            self._merge_video_files(files, merge_out, settings, counter=counter_info)

            self.set_progress(100.0, "Merge Complete!")
            self.log_msg(f"Compilation merged successfully: {merge_out}")
            self.log_msg(f"✨ Done in {time.time() - start:.2f} seconds. The iteration folder was left untouched.")
            messagebox.showinfo("Success", f"Merged {len(files)} segments!\
Saved to: {merge_out}")
        except Exception as e:
            self.log_msg(f"[ERROR] Merge aborted: {e}")
            messagebox.showerror("Merge Error", str(e))
        finally:
            self._merge_prog = (92.0, 98.0)
            self.btn_render.config(state=tk.NORMAL, bg=self.C_ACCENT)
            self.btn_cancel.config(state=tk.DISABLED)

    def _merge_video_files_impl(self, file_list, out_path, settings, overlays=None):
        """Robust sample-locked concatenation with optional real-time logging."""
        if not file_list:
            return

        if getattr(self, "var_sep_av_merge", None) and self.var_sep_av_merge.get():
            self._merge_separate_av_files(file_list, out_path, settings, overlays)
            return

        infos = [get_video_info(self.ffmpeg_path, f) for f in file_list]
        fps = infos[0]["fps"] if infos[0]["fps"] > 0 else 30.0

        # The counter needs a re-encode, so it always takes the filter-graph path
        if self.var_audio_lock.get() or overlays:
            inputs = []
            filter_v = []
            filter_a = []
            has_audio_any = False

            for idx, fl in enumerate(file_list):
                inputs.extend(["-i", fl])
                filter_v.append(f"[{idx}:v:0]")
                if infos[idx]["has_audio"] and not settings.get("mute_audio", False):
                    filter_a.append(f"[{idx}:a:0]")
                    has_audio_any = True
                else:
                    filter_a.append(f"[{idx}:a:0]")

            n = len(file_list)
            v_pre, v_in_str = self._counter_overlay_graph(len(file_list), overlays, inputs)

            if has_audio_any:
                a_in_str = "".join(filter_a)
                complex_filter = (
                    f"{v_pre}{v_in_str}concat=n={n}:v=1:a=0,setpts=N/({fps}*TB)[v_out];"
                    f"{a_in_str}concat=n={n}:v=0:a=1[a_raw];"
                    f"[a_raw]aresample=async=1000:first_pts=0[a_out]"
                )
                cmd = [
                    self.ffmpeg_path, "-y",
                    *inputs,
                    "-filter_complex", complex_filter,
                    "-map", "[v_out]", "-map", "[a_out]",
                    "-c:v", settings.get("codec", "libx264"),
                    "-preset", settings.get("preset", "veryfast"),
                    "-crf", str(settings.get("crf", 20)),
                    "-c:a", "aac", "-b:a", "320k",
                    "-pix_fmt", "yuv420p",
                    out_path
                ]
            else:
                complex_filter = f"{v_pre}{v_in_str}concat=n={n}:v=1:a=0,setpts=N/({fps}*TB)[v_out]"
                cmd = [
                    self.ffmpeg_path, "-y",
                    *inputs,
                    "-filter_complex", complex_filter,
                    "-map", "[v_out]",
                    "-c:v", settings.get("codec", "libx264"),
                    "-preset", settings.get("preset", "veryfast"),
                    "-crf", str(settings.get("crf", 20)),
                    "-pix_fmt", "yuv420p",
                    out_path
                ]
            self.engine.run_cmd_with_logging(cmd, settings.get("show_ffmpeg_logs", False), "Merge Video")
        else:
            tmp_list = tempfile.mktemp(suffix=".txt")
            with open(tmp_list, "w", encoding="utf-8") as f:
                for item in file_list:
                    f.write(f"file '{os.path.abspath(item).replace(chr(92), '/')}'\n")

            cmd = [
                self.ffmpeg_path, "-y", "-f", "concat", "-safe", "0",
                "-i", tmp_list, "-c", "copy", out_path
            ]
            self.engine.run_cmd_with_logging(cmd, settings.get("show_ffmpeg_logs", False), "Fast Concat")
            if os.path.exists(tmp_list):
                os.remove(tmp_list)

    def _merge_separate_av_files(self, file_list, out_path, settings, overlays=None):
        """
        Frame-accurate merge that concatenates video and audio as two fully
        independent passes, then muxes the results together at the end.

        ffmpeg's own concat filter/demuxer ties audio and video segments
        together stream-for-stream, and each segment's real audio length
        rarely matches its video length exactly (encoder padding, AAC
        priming samples, etc.) — this is what causes the residual gaps and
        creeping desync seen on repeat-heavy layouts like the Sierpinski
        preset. Instead, every segment's audio is trimmed/padded with
        silence to *exactly* match its video's frame-derived duration
        (frame_count / fps * sample_rate) before being stitched into one
        continuous PCM buffer, so there is no per-segment slack left to
        accumulate drift.
        """
        infos = [get_video_info(self.ffmpeg_path, f) for f in file_list]
        fps = infos[0]["fps"] if infos[0]["fps"] > 0 else 30.0
        any_audio = any(i["has_audio"] for i in infos) and not settings.get("mute_audio", False)
        sr = next((i["sample_rate"] for i in infos if i["has_audio"]), 48000)
        channels = next((i["channels"] for i in infos if i["has_audio"]), 2)

        temp_dir = tempfile.mkdtemp(prefix="illion_avmerge_")
        temp_v = os.path.join(temp_dir, "merged_video.mp4")

        try:
            self.log_msg("[Merge] Pass 1/2: Concatenating video streams (frame-accurate)...")
            inputs = []
            filter_v = []
            for idx, fl in enumerate(file_list):
                inputs.extend(["-i", fl])
                filter_v.append(f"[{idx}:v:0]")
            n = len(file_list)
            v_pre, v_in_str = self._counter_overlay_graph(len(file_list), overlays, inputs)
            complex_filter = f"{v_pre}{v_in_str}concat=n={n}:v=1:a=0,setpts=N/({fps}*TB)[v_out]"
            cmd_v = [
                self.ffmpeg_path, "-y",
                *inputs,
                "-filter_complex", complex_filter,
                "-map", "[v_out]",
                "-c:v", settings.get("codec", "libx264"),
                "-preset", settings.get("preset", "veryfast"),
                "-crf", str(settings.get("crf", 20)),
                "-pix_fmt", "yuv420p",
                temp_v
            ]
            self.engine.run_cmd_with_logging(cmd_v, settings.get("show_ffmpeg_logs", False), "Merge Video Pass")

            if not any_audio:
                shutil.move(temp_v, out_path)
                return

            self.log_msg("[Merge] Pass 2/2: Stitching sample-locked audio (no gaps/desync)...")
            segments = []
            for fl, info in zip(file_list, infos):
                if info["frame_count"] > 0:
                    exact_samples = int(round((info["frame_count"] / fps) * sr))
                else:
                    exact_samples = int(round(info["duration"] * sr))

                if info["has_audio"]:
                    pcm = extract_pcm_audio(self.ffmpeg_path, fl, sr, channels)
                else:
                    pcm = np.zeros((0, channels), dtype=np.float32)

                if len(pcm) > exact_samples:
                    pcm = pcm[:exact_samples]
                elif len(pcm) < exact_samples:
                    pad = np.zeros((exact_samples - len(pcm), channels), dtype=np.float32)
                    pcm = np.vstack((pcm, pad)) if len(pcm) > 0 else pad
                segments.append(pcm)

            out_pcm = np.concatenate(segments, axis=0) if segments else np.zeros((0, channels), dtype=np.float32)

            temp_a = os.path.join(temp_dir, "merged_audio.wav")
            self.engine._write_wav(temp_a, out_pcm, sr, channels)

            mux_cmd = [
                self.ffmpeg_path, "-y",
                "-i", temp_v, "-i", temp_a,
                "-c:v", "copy", "-c:a", "aac", "-b:a", "320k",
                "-shortest",
                out_path
            ]
            self.engine.run_cmd_with_logging(mux_cmd, settings.get("show_ffmpeg_logs", False), "Merge A/V Mux")
        finally:
            shutil.rmtree(temp_dir, ignore_errors=True)


# =============================================================================
# Application Entry Point
# =============================================================================

def _silence_exit_noise():
    """
    pylibrb (a nanobind extension) prints harmless 'nanobind: leaked N instances' warnings
    to the console while Python is shutting down. Point stderr at the null device right
    before exit so the console stays clean. Only runs after the window has been closed.
    """
    try:
        sys.stdout.flush()
        sys.stderr.flush()
    except Exception:
        pass
    try:
        devnull = os.open(os.devnull, os.O_WRONLY)
        os.dup2(devnull, 2)
    except Exception:
        pass


if __name__ == "__main__":
    root = tk.Tk()
    app = IllionUtilsApp(root)
    try:
        root.mainloop()
    finally:
        _silence_exit_noise()