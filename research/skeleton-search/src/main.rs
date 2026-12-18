// Skeleton wall-breaker search for j <= 5 using 256-bit sets.
// Valid T (0..0 in T, |T| <= smax): N(x) = |T ∩ A(x)| in {0,2} for all x.
// For each valid T with S = |T| and c = 2^j - S <= |H|:
//   ABHK filter: if the support U = {N = 2} has a partition into <= S-1 proper
//   boxes, then p(U) + c >= 2^j forces S + c >= 2^j + 1, so T is no breaker.
//   Otherwise test directly whether H has a partition into <= c proper boxes.
use std::collections::{HashMap, HashSet};
use std::env;
type B = [u64; 4];
fn bit(b: &B, i: usize) -> bool { b[i >> 6] >> (i & 63) & 1 == 1 }
fn set(b: &mut B, i: usize) { b[i >> 6] |= 1u64 << (i & 63); }
fn clr(b: &mut B, i: usize) { b[i >> 6] &= !(1u64 << (i & 63)); }
fn pop(b: &B) -> usize { b.iter().map(|w| w.count_ones() as usize).sum() }
fn subset(a: &B, b: &B) -> bool { (0..4).all(|k| a[k] & !b[k] == 0) }
fn minus(a: &B, b: &B) -> B { [a[0] & !b[0], a[1] & !b[1], a[2] & !b[2], a[3] & !b[3]] }
fn first(b: &B) -> Option<usize> { for k in 0..4 { if b[k] != 0 { return Some(k * 64 + b[k].trailing_zeros() as usize); } } None }
fn decode(mut v: usize, j: usize) -> Vec<usize> { let mut d = vec![0; j]; for i in 0..j { d[i] = v % 3; v /= 3; } d }
struct S { j: usize, np: usize, adj: Vec<Vec<usize>>, cnt: Vec<u8>, t: B, smax: usize,
  boxes_by_pt: Vec<Vec<B>>, all_boxes: Vec<B>, fail: HashMap<B, usize>, seen: HashSet<B>, valid: HashSet<B>,
  valid_by_size: Vec<u64>, breakers: u64, filtered: u64, hard: u64, hard_cap: u64, nopart: bool, nodes: u64, node_cap: u64, capped: bool, undecided: u64, pmin: bool, hist: std::collections::BTreeMap<(usize, usize), u64> }
impl S {
  fn can_partition(&mut self, h: B, budget: usize) -> bool {
    if first(&h).is_none() { return true; }
    if budget == 0 { return false; }
    if self.nodes >= self.node_cap { self.capped = true; return false; }
    self.nodes += 1;
    if let Some(&m) = self.fail.get(&h) { if m >= budget { return false; } }
    // fractional bound sum_x 1/m(x) and most constrained point (smallest m(x), then fewest boxes)
    let mut tot = 0.0f64; let mut f = usize::MAX; let mut key = (usize::MAX, usize::MAX);
    for p in 0..self.np { if bit(&h, p) {
      let mut m = 0usize; let mut k = 0usize;
      for b in &self.boxes_by_pt[p] { if subset(b, &h) { k += 1; let z = pop(b); if z > m { m = z; } } }
      tot += 1.0 / m as f64; if (m, k) < key { key = (m, k); f = p; } } }
    if tot > budget as f64 + 1e-9 { let e = self.fail.entry(h).or_insert(0); if *e < budget { *e = budget; } return false; }
    let cands: Vec<B> = self.boxes_by_pt[f].iter().cloned().filter(|b| subset(b, &h)).collect();
    // size bound: every box used has size <= the largest candidate box at any point; cheap check
    let mb = self.all_boxes.iter().find(|b| subset(b, &h)).map(pop).unwrap_or(1);
    if pop(&h) > budget * mb { let e = self.fail.entry(h).or_insert(0); if *e < budget { *e = budget; } return false; }
    for b in cands { if self.can_partition(minus(&h, &b), budget - 1) { return true; } }
    let e = self.fail.entry(h).or_insert(0); if *e < budget { *e = budget; }
    false
  }
  fn frac_lb(&self, x: &B) -> f64 {
    let mut tot = 0.0; for p in 0..self.np { if bit(x, p) { let m = self.boxes_by_pt[p].iter().find(|b| subset(b, x)).map(pop).unwrap_or(1); tot += 1.0 / m as f64; } } tot
  }
  fn pmin_stat(&mut self) {
    let s = pop(&self.t); let mut h: B = [0; 4]; for x in 0..self.np { if self.cnt[x] == 0 { set(&mut h, x); } }
    let mut b = 0usize; while !self.can_partition(h, b) { b += 1; }
    *self.hist.entry((s, s + b)).or_insert(0) += 1;
  }
  fn addable(&self, w: usize) -> bool { !bit(&self.t, w) && self.adj[w].iter().all(|&x| self.cnt[x] < 2) }
  fn add(&mut self, w: usize) { set(&mut self.t, w); for i in 0..self.adj[w].len() { let x = self.adj[w][i]; self.cnt[x] += 1; } }
  fn del(&mut self, w: usize) { clr(&mut self.t, w); for i in 0..self.adj[w].len() { let x = self.adj[w][i]; self.cnt[x] -= 1; } }
  fn rec(&mut self) {
    if !self.seen.insert(self.t) { return; }
    let s = pop(&self.t);
    let mut best: Option<(usize, usize)> = None; let mut ndef = 0usize;
    for x in 0..self.np { if self.cnt[x] == 1 { ndef += 1;
      let opts = self.adj[x].iter().filter(|&&w| self.addable(w)).count();
      if opts == 0 { return; }
      if best.map_or(true, |(_, o)| opts < o) { best = Some((x, opts)); } } }
    if ndef > 0 {
      let per = 1usize << self.j; if s + (ndef + per - 1) / per > self.smax { return; }
      let x = best.unwrap().0;
      let ws: Vec<usize> = self.adj[x].iter().cloned().filter(|&w| self.addable(w)).collect();
      for w in ws { self.add(w); self.rec(); self.del(w); }
      return;
    }
    if self.valid.insert(self.t) { self.valid_by_size[s] += 1; if self.pmin { self.pmin_stat(); } else if !self.nopart { self.check(); } }
    if s < self.smax { for w in 0..self.np { if self.addable(w) { self.add(w); self.rec(); self.del(w); } } }
  }
  fn check(&mut self) {
    let s = pop(&self.t); let target = 1usize << self.j; if s >= target { return; }
    let c = target - s;
    let mut h: B = [0; 4]; let mut u: B = [0; 4];
    for x in 0..self.np { if self.cnt[x] == 0 { set(&mut h, x); } else { set(&mut u, x); } }
    if c > pop(&h) { return; }
    if self.frac_lb(&h) > c as f64 + 1e-9 { self.filtered += 1; return; }
    if self.can_partition(u, s - 1) { self.filtered += 1; return; }
    self.hard += 1;
    eprintln!("HARD S={} |H|={} c={} T={:?}", s, pop(&h), c, (0..self.np).filter(|&w| bit(&self.t, w)).collect::<Vec<_>>());
    let saved = std::mem::take(&mut self.fail); self.nodes = 0; self.capped = false; self.node_cap = self.hard_cap;
    let found = self.can_partition(h, c);
    if self.capped { self.undecided += 1; eprintln!("UNDECIDED S={} nodes={}", s, self.nodes); }
    self.fail = if self.capped { saved } else { let mut f = saved; for (k, v) in std::mem::take(&mut self.fail) { let e = f.entry(k).or_insert(0); if *e < v { *e = v; } } f };
    self.node_cap = u64::MAX;
    if found { self.breakers += 1;
      let ws: Vec<Vec<usize>> = (0..self.np).filter(|&w| bit(&self.t, w)).map(|w| decode(w, self.j)).collect();
      println!("BREAKER j={} S={} c={} T={:?}", self.j, s, c, ws); }
  }
}
fn main() {
  let a: Vec<String> = env::args().collect();
  let j: usize = a[1].parse().unwrap(); let smax: usize = a[2].parse().unwrap(); let nopart = a.len() > 3 && a[3] == "nopart";
  let np = 3usize.pow(j as u32); assert!(np <= 256);
  let pts: Vec<Vec<usize>> = (0..np).map(|v| decode(v, j)).collect();
  let adj: Vec<Vec<usize>> = (0..np).map(|x| (0..np).filter(|&t| (0..j).all(|i| pts[x][i] != pts[t][i])).collect()).collect();
  let subs: Vec<Vec<usize>> = vec![vec![0], vec![1], vec![2], vec![0, 1], vec![0, 2], vec![1, 2]];
  let mut boxes: Vec<(usize, B)> = vec![];
  for code in 0..6usize.pow(j as u32) { let mut c = code; let mut sides = vec![]; for _ in 0..j { sides.push(&subs[c % 6]); c /= 6; }
    let mut m: B = [0; 4]; for x in 0..np { if (0..j).all(|i| sides[i].contains(&pts[x][i])) { set(&mut m, x); } }
    boxes.push((pop(&m), m)); }
  boxes.sort_by(|p, q| q.0.cmp(&p.0));
  let boxes_by_pt: Vec<Vec<B>> = (0..np).map(|x| boxes.iter().filter(|b| bit(&b.1, x)).map(|b| b.1).collect()).collect();
  let all_boxes: Vec<B> = boxes.iter().map(|b| b.1).collect();
  let mut s = S { j, np, adj, cnt: vec![0; np], t: [0; 4], smax, boxes_by_pt, all_boxes, fail: HashMap::new(), seen: HashSet::new(), valid: HashSet::new(),
    valid_by_size: vec![0; np + 1], breakers: 0, filtered: 0, hard: 0, hard_cap: std::env::var("CAP").ok().and_then(|v| v.parse().ok()).unwrap_or(u64::MAX), nopart, nodes: 0, node_cap: u64::MAX, capped: false, undecided: 0, pmin: a.len() > 3 && a[3] == "pmin", hist: Default::default() };
  s.add(0); s.rec();
  for k in 0..=np { if s.valid_by_size[k] > 0 { println!("valid(with 0) |T|={} count={}", k, s.valid_by_size[k]); } }
  for (k, v) in &s.hist { println!("S={} S+p(H)={} count={}", k.0, k.1, v); }
  println!("j={} smax={} states={} filtered={} hard={} undecided={} breakers={}", j, smax, s.seen.len(), s.filtered, s.hard, s.undecided, s.breakers);
}
