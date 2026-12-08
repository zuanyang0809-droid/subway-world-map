// Metro engine. crop(): cut the one Japan-wide network (grown once by grow_japan.js) to a frame.
// schematic(): redraw what the frame holds as a system map (0/45/90 degree runs, interchanges kept).
// grow(): the older per-frame growth (the frame treated as one city), kept for comparison.
// Everything here is in km, in a local frame centred on the frame's middle.
"use strict";
const Metro = (() => {
  // Vignelli 24-colour palette (as schematic.py): the nine core hues first, then their deeper and
  // lighter partners; the greys only when a map runs out
  const PAL = ["#EE352E", "#0039A6", "#00933C", "#FCCC0A", "#FF6319", "#B933AD", "#DA39AF", "#00ADD0",
    "#996633", "#8E1B3A", "#1E6FD9", "#1F5C34", "#C99A00", "#F2826A", "#5B3FA8", "#F06B9B"];
  const RING = "#6CBE45";
  // more colours for one map, so up to 23 lines each get their own
  const MAP_PAL = PAL.concat(["#00827F", "#8A8B1F", "#6B1F5E", "#14275E", "#3CC29A", "#A7A9AC", "#808183"]);

  function rngOf(seed) {
    let s = (seed >>> 0) || 1;
    return () => { s = (s + 0x6D2B79F5) >>> 0; let t = s; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
  }
  const interp = (xs, ys, x) => {
    if (x <= xs[0]) return ys[0];
    for (let i = 1; i < xs.length; i++) if (x <= xs[i]) { const t = (x - xs[i - 1]) / (xs[i] - xs[i - 1]); return ys[i - 1] + t * (ys[i] - ys[i - 1]); }
    return ys[ys.length - 1];
  };
  const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
  const rot = (h, a) => [h[0] * Math.cos(a) - h[1] * Math.sin(a), h[0] * Math.sin(a) + h[1] * Math.cos(a)];
  const norm = v => { const n = Math.hypot(v[0], v[1]) || 1e-9; return [v[0] / n, v[1] / n]; };

  // a bucket grid of points for "what is near here"
  class Hash {
    constructor(c) { this.c = c; this.b = new Map(); }
    key(i, j) { return i * 100003 + j; }
    add(o) { const k = this.key(Math.floor(o.x / this.c), Math.floor(o.y / this.c)); let a = this.b.get(k); if (!a) this.b.set(k, a = []); a.push(o); }
    near(x, y, r) {
      const out = [], n = Math.ceil(r / this.c), i0 = Math.floor(x / this.c), j0 = Math.floor(y / this.c);
      for (let i = i0 - n; i <= i0 + n; i++) for (let j = j0 - n; j <= j0 + n; j++) {
        const a = this.b.get(this.key(i, j)); if (!a) continue;
        for (const o of a) if ((o.x - x) ** 2 + (o.y - y) ** 2 <= r * r) out.push(o);
      }
      return out;
    }
  }

  // ---------------------------------------------------------------- grow
  // W: world {gw, gh, land(Uint8), build(Uint8), kpc(row), seen (cell coords)}; F: frame {cx, cy, S (km)}
  function grow(W, R_, F, opt) {
    const rnd = rngOf(opt.seed);
    const gauss = () => { let u = 0, v = 0; while (!u) u = rnd(); v = rnd(); return Math.sqrt(-2 * Math.log(u)) * Math.cos(2 * Math.PI * v); };
    const k = W.kpc[clamp(Math.round(F.cy), 0, W.gh - 1)];   // km per cell here
    const S = F.S, half = S / 2;
    const cellAt = (x, y) => { const cx = Math.round(F.cx + x / k), cy = Math.round(F.cy + y / k); return (cx < 0 || cy < 0 || cx >= W.gw || cy >= W.gh) ? -1 : cy * W.gw + cx; };
    const isBuild = (x, y) => { const c = cellAt(x, y); return c >= 0 && W.build[c] > 0; };
    const isLand = (x, y) => { const c = cellAt(x, y); return c >= 0 && W.land[c] > 0; };
    const rc = R_.r_edges.slice(0, -1).map((a, i) => (a + R_.r_edges[i + 1]) / 2);
    const fill = a => { const m = Math.max(...a.filter(v => v != null)); return a.map(v => v == null ? m : v); };
    const SPACING = fill(R_.spacing_by_r), RADIAL = R_.radial_by_r, REACH = R_.reach_by_r;

    // today's lines (what the model saw), in local km
    const seen = [];
    for (const l of W.seen) {
      const q = l.map(p => [(p[0] - F.cx) * k, (p[1] - F.cy) * k]);
      if (q.some(p => Math.abs(p[0]) < half + 3 && Math.abs(p[1]) < half + 3)) seen.push(q);
    }
    const seenH = new Hash(1);
    for (const l of seen) for (let i = 1; i < l.length; i++) {
      const a = l[i - 1], b = l[i], n = Math.max(1, Math.ceil(Math.hypot(b[0] - a[0], b[1] - a[1]) / 0.3));
      for (let t = 0; t <= n; t++) seenH.add({ x: a[0] + (b[0] - a[0]) * t / n, y: a[1] + (b[1] - a[1]) * t / n });
    }

    // places to serve: buildable cells in the frame
    const D = [];
    const step = Math.max(1, Math.round(S / 80));
    const n = Math.ceil(half / k);
    for (let j = -n; j <= n; j += step) for (let i = -n; i <= n; i += step) {
      const x = i * k, y = j * k;
      if (Math.abs(x) > half || Math.abs(y) > half) continue;
      if (isBuild(x, y)) D.push({ x, y, d: Infinity, t: 0, w: 1 });
    }
    const buildShare = D.length / Math.pow(2 * n / step + 1, 2);
    // the city's middle: built land with today's lines on it, near the frame's middle
    let C = [0, 0], best = -1;
    const DH = new Hash(2); D.forEach(o => DH.add(o));
    for (let i = 0; i < D.length; i += 3) {
      const o = D[i];
      const around = DH.near(o.x, o.y, 4).length;
      const rails = seenH.near(o.x, o.y, 3).length;
      const sc = (around + 6 * Math.min(rails, 60)) * Math.exp(-((o.x ** 2 + o.y ** 2) / (2 * (0.33 * S) ** 2)));
      if (sc > best) { best = sc; C = [o.x, o.y]; }
    }
    const R = 0.45 * S;
    for (const o of D) {
      const rr = Math.hypot(o.x - C[0], o.y - C[1]) / R;
      o.rr = rr;
      o.t = Math.min(interp(rc, REACH, rr), 3);
      if (seenH.near(o.x, o.y, 0.7).length) o.w = 3;      // rail is already here: lines like to follow it
    }

    const N = opt.lines || clamp(Math.round(3 + 15 * Math.sqrt(buildShare) * Math.min(1.3, S / 40)), 2, 18);
    const net = new Hash(1);           // stations of the new network
    const stations = [];               // {x, y, lines:Set}
    const lines = [];

    function serve(a, b) {
      const L = Math.hypot(b[0] - a[0], b[1] - a[1]), m = Math.max(1, Math.ceil(L / 0.3));
      for (let s = 0; s <= m; s++) {
        const x = a[0] + (b[0] - a[0]) * s / m, y = a[1] + (b[1] - a[1]) * s / m;
        for (const o of DH.near(x, y, 4)) { const d = Math.hypot(o.x - x, o.y - y); if (d < o.d) o.d = d; }
      }
    }
    const newStation = (x, y) => { const s = { x, y, lines: new Set(), id: stations.length }; stations.push(s); return s; };

    function tip(p, h, lid, budget, bend) {
      const out = [], h0 = h.slice();
      let offB = 0, offL = 0, idle = 0, lastSnap = -9;
      const met = new Set();
      for (let st = 0; st < 200; st++) {
        const rr = Math.hypot(p.x - C[0], p.y - C[1]) / R;
        const sp = clamp(interp(rc, SPACING, Math.min(rr, 1.45)) * (1 + 0.15 * gauss()), 0.35, 2.5);
        // pull: places not yet near a line, in a cone ahead
        let pull = [0, 0];
        for (const o of DH.near(p.x + h[0] * 4, p.y + h[1] * 4, 6)) {
          const def = o.d - o.t; if (def <= 0) continue;
          const vx = o.x - p.x, vy = o.y - p.y, dv = Math.hypot(vx, vy) + 1e-9;
          if (vx * h[0] + vy * h[1] > 0.5 * dv) { const w = Math.min(def, 3) * o.w; pull[0] += vx / dv * w; pull[1] += vy / dv * w; }
        }
        const pn = Math.hypot(pull[0], pull[1]);
        if (pn < 1e-6) { idle += sp; if (idle > 5 && st > 2) break; } else idle = 0;
        // rule: further out, lines run more radially
        let od = norm([p.x - C[0], p.y - C[1]]);
        const rw = Math.max(0, (interp(rc, RADIAL, Math.min(rr, 1.45)) - 0.64) / 0.36);
        if (od[0] * h[0] + od[1] * h[1] < 0) od = [-od[0], -od[1]];
        // keep a gap to other lines, unless crossing them
        let push = [0, 0];
        for (const q of net.near(p.x, p.y, 0.8)) if (!q.lines.has(lid)) { const v = norm([p.x - q.x, p.y - q.y]); push[0] += v[0]; push[1] += v[1]; }
        const want = norm([3 * h[0] + (pn ? pull[0] / pn : 0) + 0.8 * rw * od[0] + 0.6 * push[0],
          3 * h[1] + (pn ? pull[1] / pn : 0) + 0.8 * rw * od[1] + 0.6 * push[1]]);
        const cap = bend * sp * Math.PI / 180;
        let ang = Math.atan2(want[1], want[0]) - Math.atan2(h[1], h[0]);
        ang = (ang + 3 * Math.PI) % (2 * Math.PI) - Math.PI;
        let pick = null;
        for (const e of [0, 1, -1, 2, -2]) {
          const hh = rot(h, clamp(ang, -cap, cap) + e * Math.PI / 18);
          if (hh[0] * h0[0] + hh[1] * h0[1] < 0.2) continue;      // a line does not turn back
          const q = [p.x + hh[0] * sp, p.y + hh[1] * sp];
          const b = isBuild(q[0], q[1]), l = isLand(q[0], q[1]);
          if (b || (l && offB < 3) || (!l && offL < 1)) { pick = { q, hh, b, l }; break; }
        }
        if (!pick) break;
        h = pick.hh; offB = pick.b ? 0 : offB + 1; offL = pick.l ? 0 : offL + 1;
        // meeting another line: share its station (an interchange), once per meeting, so two
        // lines cross or touch at one station instead of running together through a string of them
        let s = null;
        if (st - lastSnap > 3)
          for (const q of net.near(pick.q[0], pick.q[1], 0.55))
            if (!q.lines.has(lid) && ![...q.lines].some(o => met.has(o))) { s = q; break; }
        if (s) { lastSnap = st; s.lines.forEach(o => met.add(o)); }
        else s = newStation(pick.q[0], pick.q[1]);
        out.push(s); p = s;
        budget -= sp;
        if (budget <= 0) break;
        if (Math.abs(p.x) > half * 1.02 || Math.abs(p.y) > half * 1.02) break;   // runs off the map
      }
      return out;
    }

    const DIRS = Array.from({ length: 16 }, (_, i) => [Math.cos(i * Math.PI / 16), Math.sin(i * Math.PI / 16)]);
    function axis(s) {
      let best = null, bs = 0;
      const pts = DH.near(s.x, s.y, half * 1.2);
      for (const d of DIRS) {
        let sc = 0;
        for (const o of pts) {
          const def = o.d - o.t; if (def <= 0) continue;
          const off = Math.abs((o.x - s.x) * -d[1] + (o.y - s.y) * d[0]);
          if (off < 1.6) sc += Math.min(def, 3) * o.w;
        }
        if (sc > bs) { bs = sc; best = d; }
      }
      return best;
    }

    let fails = 0;
    while (lines.length < N && fails < 60) {
      const open = D.filter(o => o.d > o.t);
      if (!open.length) break;
      let start;
      if (!lines.length) start = newStation(C[0], C[1]);
      else {
        let tot = 0; const ws = open.map(o => { const w = Math.min(o.d - o.t, 8) * o.w / (1 + o.rr) ** 3; tot += w; return w; });
        let r = rnd() * tot, j = 0; while (r > ws[j] && j < ws.length - 1) r -= ws[j++];
        const tg = open[j];
        const cand = net.near(tg.x, tg.y, 3);
        if (cand.length) {
          start = cand.reduce((a, b) => {
            const ca = Math.hypot(a.x - tg.x, a.y - tg.y) + 2.5 * Math.max(0, a.lines.size - 1);
            const cb = Math.hypot(b.x - tg.x, b.y - tg.y) + 2.5 * Math.max(0, b.lines.size - 1);
            return ca <= cb ? a : b;
          });
        } else start = newStation(tg.x, tg.y);
        if (!cand.length && !isBuild(tg.x, tg.y)) { tg.d = tg.t; fails++; continue; }
      }
      const h = axis(start);
      if (!h) { fails++; for (const o of DH.near(start.x, start.y, 1)) o.d = Math.min(o.d, o.t); continue; }
      const lid = lines.length;
      const bend = clamp(R_.turn_samples[Math.floor(rnd() * R_.turn_samples.length)], 2, 8);
      const budget = S * (0.9 + 0.7 * rnd());
      const a = tip(start, h, lid, budget, bend), b = tip(start, [-h[0], -h[1]], lid, budget, bend);
      const st = b.reverse().concat([start], a);
      // drop repeats (a station visited twice by one line)
      const seenIds = new Set(), path = [];
      for (const s of st) if (!seenIds.has(s.id)) { seenIds.add(s.id); path.push(s); }
      if (path.length < 4) { fails++; for (const o of DH.near(start.x, start.y, 1.5)) o.d = Math.min(o.d, o.t); continue; }
      fails = 0;
      for (const s of path) { s.lines.add(lid); net.add(s); }
      for (let i = 1; i < path.length; i++) serve([path[i - 1].x, path[i - 1].y], [path[i].x, path[i].y]);
      lines.push({ id: lid, st: path, colour: null });
    }
    // remove stations no line kept (a start that failed)
    // colours: neighbours differ
    for (const l of lines) {
      const used = new Set();
      for (const s of l.st) for (const o of s.lines) if (o !== l.id && lines[o] && lines[o].colour) used.add(lines[o].colour);
      const free = PAL.filter(c => !used.has(c));
      const pool = free.length ? free : PAL;
      l.colour = pool[Math.floor(rnd() * Math.min(pool.length, 6))];
    }
    // ring: most real cities have none. Of the 53 networks about one in five has a metro ring
    // (London, Moscow, Madrid, Beijing, Shanghai, Seoul, Taipei, Singapore, Nagoya, Copenhagen, Tokyo's Oedo),
    // nearly all of them big. So: never under 10 lines, then a chance that grows with the network
    let ring = null;
    const pRing = lines.length < 10 ? 0 : Math.min(0.4, 0.12 + 0.04 * (lines.length - 10));
    const wantRing = opt.ring === "on" || (opt.ring !== "off" && rnd() < pRing);
    if (wantRing && lines.length >= 4) {
      const r = 0.32 * R, oct = [];
      for (let i = 0; i < 8; i++) { const a = Math.PI / 8 + i * Math.PI / 4; oct.push([C[0] + r * Math.cos(a) / Math.cos(Math.PI / 8), C[1] + r * Math.sin(a) / Math.cos(Math.PI / 8)]); }
      let ok = 0, all = 0;
      for (let i = 0; i < 8; i++) for (let t = 0; t < 10; t++) {
        const a = oct[i], b = oct[(i + 1) % 8];
        all++; if (isBuild(a[0] + (b[0] - a[0]) * t / 10, a[1] + (b[1] - a[1]) * t / 10)) ok++;
      }
      if (ok / all > 0.8 || opt.ring === "on") ring = oct;
    }
    return { k, C, R, S, lines, stations, seen, ring, buildShare, isBuild, isLand };
  }


  // ---------------------------------------------------------------- crop
  // N: the one network grown for all of Japan (net.json, cell coords). The frame is only a window:
  // each national line that passes through it becomes one or more pieces, cut a little past the edge.
  function crop(W, N, F) {
    const k = W.kpc[clamp(Math.round(F.cy), 0, W.gh - 1)];
    // the frame may be any proportion: S its width, SY its height (km)
    const S = F.S, SY = F.SY || F.S, half = S / 2, halfY = SY / 2, pad = Math.max(1.5, 0.06 * Math.max(S, SY));
    const lim = half + pad, limY = halfY + pad;
    const cellAt = (x, y) => { const cx = Math.round(F.cx + x / k), cy = Math.round(F.cy + y / k); return (cx < 0 || cy < 0 || cx >= W.gw || cy >= W.gh) ? -1 : cy * W.gw + cx; };
    const isBuild = (x, y) => { const c = cellAt(x, y); return c >= 0 && W.build[c] > 0; };
    const isLand = (x, y) => { const c = cellAt(x, y); return c >= 0 && W.land[c] > 0; };
    const loc = i => [(N.st[2 * i] - F.cx) * k, (N.st[2 * i + 1] - F.cy) * k];
    const inside = p => Math.abs(p[0]) <= lim && Math.abs(p[1]) <= limY;
    const stations = [], byIdx = new Map(), lines = [], num = new Map();
    const stOf = i => { let s = byIdx.get(i); if (!s) { const p = loc(i); s = { x: p[0], y: p[1], lines: new Set(), id: stations.length, gi: i }; byIdx.set(i, s); stations.push(s); } return s; };
    N.lines.forEach((L, li) => {
      const P = L.s.map(loc), inn = P.map(inside);
      if (!inn.some(Boolean)) return;
      let run = [];
      const flush = () => {
        if (run.length >= 2) {
          if (!num.has(li)) num.set(li, num.size + 1);
          const st = run.map(stOf), id = lines.length;
          // a ring piece that comes back to where it started stays closed
          for (const s of st) s.lines.add(id);
          // an end is a real terminus only if the national line ends there (not where the crop cut it)
          lines.push({ id, nat: li, num: num.get(li), ring: !!L.r, colour: L.r ? RING : PAL[L.c % PAL.length], st,
                       endA: !L.r && run[0] === L.s[0], endB: !L.r && run[run.length - 1] === L.s[L.s.length - 1] });
        }
        run = [];
      };
      for (let i = 0; i < P.length; i++) {
        if (inn[i] || inn[i - 1] || inn[i + 1]) run.push(L.s[i]); else flush();
      }
      flush();
    });
    const seen = [];
    for (const l of W.seen) {
      const q = l.map(p => [(p[0] - F.cx) * k, (p[1] - F.cy) * k]);
      if (q.some(p => Math.abs(p[0]) < half + 3 && Math.abs(p[1]) < halfY + 3)) seen.push(q);
    }
    // colours: within the frame, lines that touch never share one (pieces of one line keep its colour)
    const natCol = new Map(), touch = new Map();
    for (const s of stations) { const ns = [...new Set([...s.lines].map(i => lines[i].nat))]; for (const a of ns) for (const b of ns) if (a !== b) (touch.get(a) || touch.set(a, new Set()).get(a)).add(b); }
    const order = [...new Set(lines.map(l => l.nat))].sort((a, b) => (touch.get(b)?.size || 0) - (touch.get(a)?.size || 0));
    for (const n of order) {
      if (N.lines[n].r) { natCol.set(n, RING); continue; }
      // as on a real map, every line in the frame its own colour while there are enough of them;
      // past that, lines that touch still differ
      const used = new Set([...(touch.get(n) || [])].map(o => natCol.get(o)));
      const taken = new Set(natCol.values());
      const pref = PAL[N.lines[n].c % PAL.length];
      const fresh = !taken.has(pref) ? pref : MAP_PAL.find(c => !taken.has(c));
      natCol.set(n, fresh || (!used.has(pref) ? pref : (MAP_PAL.find(c => !used.has(c)) || pref)));
    }
    for (const l of lines) l.colour = natCol.get(l.nat);
    return { k, C: [0, 0], S, SY, lines, stations, seen, ring: null, isBuild, isLand };
  }

  // ---------------------------------------------------------------- system map
  const segDist = (p, a, b) => {
    const ab = [b[0] - a[0], b[1] - a[1]], L = ab[0] ** 2 + ab[1] ** 2;
    const t = L ? clamp(((p[0] - a[0]) * ab[0] + (p[1] - a[1]) * ab[1]) / L, 0, 1) : 0;
    return Math.hypot(p[0] - a[0] - t * ab[0], p[1] - a[1] - t * ab[1]);
  };
  // fewest straight 0/45/90 runs from P[0] to P[n-1] with the skipped points within tol (as schematic.py)
  // dirs: 8 = 0/45/90 (default), 4 = 0/90 only, 0 = any angle (plain straightening, Douglas-Peucker)
  // prev: the direction the line arrives in (unit vector); with it, of two equally good leg orders the one that
  // carries straight on is taken, so a line does not bend at every interchange or every step of a staircase
  function fewestRuns(P, tol, dirs, jog, prev) {
    if (dirs === 0) {
      const keep = new Array(P.length).fill(false); keep[0] = keep[P.length - 1] = true;
      const dp = (i, j) => { let m = 0, k = -1; for (let q = i + 1; q < j; q++) { const d = segDist(P[q], P[i], P[j]); if (d > m) { m = d; k = q; } } if (m > tol) { keep[k] = true; dp(i, k); dp(k, j); } };
      dp(0, P.length - 1);
      return P.filter((p, i) => keep[i]).map(p => p.slice());
    }
    const out = [P[0]];
    let i = 0;
    while (i < P.length - 1) {
      let done = false;
      for (let j = P.length - 1; j > i && !done; j--) {
        const a = P[i], b = P[j], d = [b[0] - a[0], b[1] - a[1]], m = Math.min(Math.abs(d[0]), Math.abs(d[1]));
        const dg = [Math.sign(d[0]) * m, Math.sign(d[1]) * m];
        // a run within jog radians of 0/45/90 is drawn as one straight piece, not a long leg and a tiny jog
        if (jog && j === P.length - 1 && i === 0) {
          const L = Math.hypot(d[0], d[1]), st = dirs === 4 ? Math.PI / 2 : Math.PI / 4, an = Math.atan2(d[1], d[0]);
          const off = Math.abs(an - Math.round(an / st) * st);
          let dev = 0; for (let q = 1; q < j; q++) dev = Math.max(dev, segDist(P[q], a, b));
          if (L && off <= jog && dev <= tol) { out.push(b); i = j; done = true; break; }
        }
        const opts = dirs === 4 ? [[a, [b[0], a[1]], b], [a, [a[0], b[1]], b]] : [[a, [a[0] + dg[0], a[1] + dg[1]], b], [a, [b[0] - dg[0], b[1] - dg[1]], b]];
        const fits = opts.filter(legs => {
          if (j === i + 1) return true;
          let dev = 0;
          for (let q = i + 1; q < j; q++) dev = Math.max(dev, Math.min(segDist(P[q], legs[0], legs[1]), segDist(P[q], legs[1], legs[2])));
          return dev <= tol;
        });
        if (fits.length) {
          let legs = fits[0];
          if (prev && fits.length > 1) {
            const go = l => { const v = [l[1][0] - l[0][0], l[1][1] - l[0][1]], n = Math.hypot(v[0], v[1]); return n < 1e-9 ? -1 : (v[0] * prev[0] + v[1] * prev[1]) / n; };
            legs = go(fits[1]) > go(fits[0]) + 1e-6 ? fits[1] : fits[0];
          }
          out.push(legs[1], legs[2]); i = j; done = true;
          if (prev) { const v = [legs[2][0] - legs[1][0], legs[2][1] - legs[1][1]], n = Math.hypot(v[0], v[1]); if (n > 1e-9) prev = [v[0] / n, v[1] / n]; else { const w = [legs[1][0] - legs[0][0], legs[1][1] - legs[0][1]], k = Math.hypot(w[0], w[1]); if (k > 1e-9) prev = [w[0] / k, w[1] / k]; } }
        }
      }
    }
    const o = [out[0]];
    for (const p of out.slice(1)) { const q = o[o.length - 1]; if (Math.hypot(p[0] - q[0], p[1] - q[1]) > 1e-6) o.push(p); }
    // merge collinear runs
    const m = [o[0]];
    for (let t = 1; t < o.length - 1; t++) {
      const a = m[m.length - 1], b = o[t], c = o[t + 1];
      const cr = (b[0] - a[0]) * (c[1] - b[1]) - (b[1] - a[1]) * (c[0] - b[0]);
      if (Math.abs(cr) > 1e-6) m.push(b);
    }
    m.push(o[o.length - 1]);
    return m;
  }

  // each line redrawn as runs; interchanges and ends stay put so lines still meet there.
  // opt.fish: enlarge the centre and compress the edges before snapping (separable, so the frame stays square);
  // opt.gap: lines that share a corridor run side by side this far apart (km), as in Vignelli's ribbons.
  function schematic(G, tol, opt) {
    opt = opt || {};
    const halfX = G.S / 2, halfY = (G.SY || G.S) / 2, kf = opt.fish || 0;
    const fish = (t, half) => { if (!kf) return t; const u = Math.abs(t) / half; return Math.sign(t) * half * u * (1 + kf) / (1 + kf * u); };
    const F = s => [fish(s.x, halfX), fish(s.y, halfY)];
    const pieces = new Map();   // corridor key -> [{l, a, b, flip}]
    const anchorsOf = l => { const a = [0]; for (let i = 1; i < l.st.length - 1; i++) if (l.st[i].lines.size > 1) a.push(i); a.push(l.st.length - 1); return a; };
    // Before drawing, move the interchanges and ends themselves (as a designer would) so the run between
    // two of them lies on 0/45/90 and a line passing through bends as little as it can. Without this every
    // interchange stays where it is on the ground and lines zigzag between them.
    const pos = new Map(), home = new Map(), E = [], seqs = [];
    for (const l of G.lines) {
      const an = anchorsOf(l), seq = an.map(i => l.st[i]);
      for (const s of seq) if (!pos.has(s)) { pos.set(s, F(s)); home.set(s, F(s)); }
      for (let a = 0; a < an.length - 1; a++) if (l.st[an[a]] !== l.st[an[a + 1]]) E.push([l.st[an[a]], l.st[an[a + 1]], an[a + 1] - an[a]]);
      seqs.push(seq);
    }
    const DIRS = opt.dirs == null ? 8 : opt.dirs, STEP = DIRS ? 2 * Math.PI / DIRS : 0;
    const STR = opt.straighten == null ? 0.08 : opt.straighten;   // how hard a line is pulled straight through an interchange
    const THRU = !!opt.through, SETTLE = opt.settle || 0;
    const minSp = 0.012 * G.S, ITER = opt.relax == null ? 220 : opt.relax;
    for (let it = 0; it < ITER; it++) {
      for (const [A, B, n] of E) {
        const pa = pos.get(A), pb = pos.get(B), d = [pb[0] - pa[0], pb[1] - pa[1]], L = Math.hypot(d[0], d[1]);
        if (L < 1e-9) continue;
        const a0 = Math.atan2(d[1], d[0]), o = STEP ? Math.round(a0 / STEP) * STEP : a0, Lt = Math.max(L, n * minSp);
        const c = [(Math.cos(o) * Lt - d[0]) * 0.25, (Math.sin(o) * Lt - d[1]) * 0.25];
        pa[0] -= c[0]; pa[1] -= c[1]; pb[0] += c[0]; pb[1] += c[1];
      }
      for (const seq of seqs) for (let k = 1; k < seq.length - 1; k++) {
        const a = pos.get(seq[k - 1]), b = pos.get(seq[k]), c = pos.get(seq[k + 1]);
        const v = [c[0] - a[0], c[1] - a[1]], vv = v[0] * v[0] + v[1] * v[1]; if (vv < 1e-9) continue;
        if (THRU && STEP) {
          // through: a line keeps one 0/45/90 direction through the interchange when it nearly does already
          const o = Math.round(Math.atan2(v[1], v[0]) / STEP) * STEP, u = [Math.cos(o), Math.sin(o)];
          const ta = (b[0] - a[0]) * u[0] + (b[1] - a[1]) * u[1], tc = (b[0] - c[0]) * u[0] + (b[1] - c[1]) * u[1];
          const ga = [a[0] + u[0] * ta, a[1] + u[1] * ta], gc = [c[0] + u[0] * tc, c[1] + u[1] * tc];
          const g = [(ga[0] + gc[0]) / 2, (ga[1] + gc[1]) / 2];
          b[0] += (g[0] - b[0]) * STR; b[1] += (g[1] - b[1]) * STR;
          continue;
        }
        const t = Math.max(0, Math.min(1, ((b[0] - a[0]) * v[0] + (b[1] - a[1]) * v[1]) / vv));
        b[0] += (a[0] + v[0] * t - b[0]) * STR; b[1] += (a[1] + v[1] * t - b[1]) * STR;
      }
      // the pull home fades out over the last SETTLE share of the steps, so the angles can settle exactly
      const hw = it < ITER * (1 - SETTLE) ? 0.02 : 0.02 * (ITER - it) / (ITER * SETTLE + 1e-9);
      for (const [s, p] of pos) { const h = home.get(s); p[0] += (h[0] - p[0]) * hw; p[1] += (h[1] - p[1]) * hw; }
    }
    for (const l of G.lines) {
      const st = l.st, anchors = anchorsOf(l);
      const path = [], at = new Array(st.length);
      for (let a = 0; a < anchors.length - 1; a++) {
        const i0 = anchors[a], i1 = anchors[a + 1];
        // the stations in between follow their two anchors to where those moved
        const n = i1 - i0, dA = [pos.get(st[i0])[0] - F(st[i0])[0], pos.get(st[i0])[1] - F(st[i0])[1]], dB = [pos.get(st[i1])[0] - F(st[i1])[0], pos.get(st[i1])[1] - F(st[i1])[1]];
        const P = st.slice(i0, i1 + 1).map((s, q) => { const p = F(s), t = n ? q / n : 0; return [p[0] + dA[0] * (1 - t) + dB[0] * t, p[1] + dA[1] * (1 - t) + dB[1] * t]; });
        P[0] = pos.get(st[i0]).slice(); P[n] = pos.get(st[i1]).slice();
        let prev = null;
        if (opt.cont && path.length > 1) { const a = path[path.length - 2], b = path[path.length - 1], n = Math.hypot(b[0] - a[0], b[1] - a[1]); if (n > 1e-9) prev = [(b[0] - a[0]) / n, (b[1] - a[1]) / n]; }
        if (opt.cont && !prev) prev = [0, 0];   // still pick the leg order inside the run
        const runs = opt.raw ? P.map(p => p.slice()) : fewestRuns(P, tol, DIRS, (opt.jog || 0) * Math.PI / 180, prev);
        const base = path.length ? path.length - 1 : 0;
        if (path.length) runs.shift();
        path.push(...runs);
        const key = st.slice(i0, i1 + 1).map(s => s.id);
        const fw = key[0] < key[key.length - 1];
        const ks = (fw ? key : key.slice().reverse()).join(",");
        (pieces.get(ks) || pieces.set(ks, []).get(ks)).push({ l, a: base, b: path.length - 1, flip: !fw });
        // stations in between: spaced as they are on the ground (true distance, mixed with a little of the even
        // spacing a diagram would use), so close stations stay close and long gaps stay long; never closer than
        // 45% of the even gap, so no two stations touch
        const piece = path.slice(base);
        const cum = [0]; for (let q = 1; q < piece.length; q++) cum.push(cum[q - 1] + Math.hypot(piece[q][0] - piece[q - 1][0], piece[q][1] - piece[q - 1][1]));
        const geo = [0]; for (let q = 1; q < P.length; q++) geo.push(geo[q - 1] + Math.hypot(st[i0 + q].x - st[i0 + q - 1].x, st[i0 + q].y - st[i0 + q - 1].y));
        const ORG = opt.organic == null ? 0.8 : opt.organic, fr = [];
        for (let q = 0; q < P.length; q++) fr.push(n ? ORG * (geo[n] ? geo[q] / geo[n] : q / n) + (1 - ORG) * q / n : 0);
        if (n) { const m = 0.45 / n; for (let q = 1; q <= n; q++) fr[q] = Math.max(fr[q], fr[q - 1] + m); for (let q = 1; q <= n; q++) fr[q] /= fr[n]; }
        for (let q = 0; q < P.length; q++) {
          const L = fr[q] * cum[cum.length - 1];
          let z = 1; while (z < cum.length - 1 && cum[z] < L) z++;
          const t = cum[z] - cum[z - 1] ? (L - cum[z - 1]) / (cum[z] - cum[z - 1]) : 0;
          const A = piece[z - 1], B = piece[z] || A;
          at[i0 + q] = { p: [A[0] + (B[0] - A[0]) * t, A[1] + (B[1] - A[1]) * t], dir: norm([B[0] - A[0], B[1] - A[1]]) };
        }
      }
      l.path = path; l.at = at;
    }
    // ribbons: the same corridor drawn once per line, side by side
    if (opt.gap) for (const list of pieces.values()) {
      if (list.length < 2) continue;
      list.sort((x, y) => x.l.id - y.l.id);
      list.forEach((pc, j) => {
        let off = (j - (list.length - 1) / 2) * opt.gap; if (pc.flip) off = -off;
        const P = pc.l.path, moved = [];
        for (let q = pc.a; q <= pc.b; q++) {
          const pr = P[Math.max(pc.a, q - 1)], nx = P[Math.min(pc.b, q + 1)], c = P[q];
          const d1 = norm([c[0] - pr[0], c[1] - pr[1]]), d2 = norm([nx[0] - c[0], nx[1] - c[1]]);
          const n1 = q > pc.a ? [-d1[1], d1[0]] : [-d2[1], d2[0]], n2 = q < pc.b ? [-d2[1], d2[0]] : n1;
          const nm = norm([n1[0] + n2[0], n1[1] + n2[1]]), m = 1 / Math.max(0.5, nm[0] * n1[0] + nm[1] * n1[1]);
          moved.push([c[0] + nm[0] * off * m, c[1] + nm[1] * off * m]);
        }
        moved.forEach((p, i) => { P[pc.a + i] = p; });
      });
    }
    return G;
  }

  return { grow, crop, schematic, PAL, RING };
})();
