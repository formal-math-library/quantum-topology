import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IA.TropicalValue

/-!
# Strands of an `A`-point in a flipped chart

The point in the flipped chart and its strands: each passage of a strand through the two
triangles at the flipped edge is a passage in the new chart.

## Main results

* `flipPass_passDarts`: the passages in the two charts.
-/

namespace ConjectureProofs.FGDuality.IA

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

section FlipStrands


variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}

/-- The tropical point `l` in the chart of the graph flipped at the edge `k`: the tropical point
of the flipped graph whose coordinates are those of `l` changed by the tropical flip. -/
def flipped (l : ATropicalPoint Γ) (k : E) : ATropicalPoint (Γ.flip k) :=
  .ofCoord (tropAFlip Γ k l.coord)

/-- The coordinates of the flipped point are the coordinates of the point in the chart reached
by the flip. -/
theorem flipped_coord (l : ATropicalPoint Γ) (k : E) :
    (flipped l k).coord = l.chart (∅, [k]) := by
  have h := chart_concat l ∅ [] k
  rw [chart_empty_nil] at h
  exact h.symm

/-- The loop around the hole on the left of an oriented edge other than the flipped one has the
same weight in the flipped chart. -/
theorem loopWeight_flipped (l : ATropicalPoint Γ) (k : E) (d : E × Bool) (hd : d.1 ≠ k) :
    (flipped l k).loopWeight d = l.loopWeight d := by
  have h := loopWeight_chart_flip l k d hd
  rwa [← flipped_coord] at h

/-- The same number of strands runs along an edge other than the flipped one in the flipped
chart. -/
theorem width_flipped (l : ATropicalPoint Γ) (k : E) (d : E × Bool) (hd : d.1 ≠ k) :
    (flipped l k).width d = l.width d := by
  have h1 := width_add_loopWeight l d
  have h2 := width_add_loopWeight (flipped l k) d
  have hd' : (otherEnd d).1 ≠ k := hd
  rw [loopWeight_flipped l k d hd, loopWeight_flipped l k _ hd'] at h2
  have h3 : (flipped l k).coord d.1 = l.coord d.1 := tropAFlip_of_ne Γ k l.coord d.1 hd
  rw [h3] at h2
  exact_mod_cast (by linarith : ((flipped l k).width d : ℤ) = l.width d)

/-- The strands along the edges other than the flipped one are the same in the flipped chart. -/
theorem mem_strands_flipped (l : ATropicalPoint Γ) (k : E) (s : (E × Bool) × ℕ)
    (hs : s.1.1 ≠ k) : s ∈ (flipped l k).strands ↔ s ∈ l.strands := by
  rw [mem_strands, mem_strands, width_flipped l k s.1 hs]

/-- The strand at which the curve through the strand `s` next runs along an edge other than `k`:
the strand that follows `s`, or the one after it when that one runs along `k`. -/
def nextOff (l : ATropicalPoint Γ) (k : E) (s : (E × Bool) × ℕ) : (E × Bool) × ℕ :=
  if (l.next s).1.1 = k then l.next (l.next s) else l.next s

/-- The oriented edges along which the curve through the strand `s` runs from `s` to
`nextOff l k s`, both included: two of them, or three when the curve runs along `k` in
between. -/
def passDarts (l : ATropicalPoint Γ) (k : E) (s : (E × Bool) × ℕ) : List (E × Bool) :=
  if (l.next s).1.1 = k then [s.1, (l.next s).1, (l.next (l.next s)).1] else [s.1, (l.next s).1]

omit [Fintype E] in
/-- The paths before and after the flip of the edge `k` that correspond to each other. Let the
ends at the two vertices of `k` be `(k, false), p, q` and `(k, true), r, s` counterclockwise.
`FlipPass Γ k d e ρ ρ'` says that `ρ` is a path of `Γ` and `ρ'` a path of `Γ.flip k` from the
oriented edge `d`, not along `k`, to the oriented edge `e`, of this kind: either `d` arrives at
one of the four ends `p, q, r, s` and `e` is another of them, and the paths run along `k` in
between, or not, as listed; or `d` arrives at another vertex, and both paths are the turn from
`d` to `e`. -/
inductive FlipPass (Γ : TrivalentRibbonGraph E) (k : E) :
    E × Bool → E × Bool → List (E × Bool) → List (E × Bool) → Prop
  | away (d e : E × Bool) (hd : d.1 ≠ k) (hp : otherEnd d ≠ Γ.rot (k, false))
      (hq : otherEnd d ≠ Γ.rot (Γ.rot (k, false))) (hr : otherEnd d ≠ Γ.rot (k, true))
      (hs : otherEnd d ≠ Γ.rot (Γ.rot (k, true))) (he : e = Γ.left d ∨ e = Γ.right d) :
      FlipPass Γ k d e [d, e] [d, e]
  | pq (d : E × Bool) (h : otherEnd d = Γ.rot (k, false)) :
      FlipPass Γ k d (Γ.rot (Γ.rot (k, false))) [d, Γ.rot (Γ.rot (k, false))]
        [d, (k, true), Γ.rot (Γ.rot (k, false))]
  | ps (d : E × Bool) (h : otherEnd d = Γ.rot (k, false)) :
      FlipPass Γ k d (Γ.rot (Γ.rot (k, true))) [d, (k, false), Γ.rot (Γ.rot (k, true))]
        [d, Γ.rot (Γ.rot (k, true))]
  | pr (d : E × Bool) (h : otherEnd d = Γ.rot (k, false)) :
      FlipPass Γ k d (Γ.rot (k, true)) [d, (k, false), Γ.rot (k, true)]
        [d, (k, true), Γ.rot (k, true)]
  | qp (d : E × Bool) (h : otherEnd d = Γ.rot (Γ.rot (k, false))) :
      FlipPass Γ k d (Γ.rot (k, false)) [d, Γ.rot (k, false)]
        [d, (k, false), Γ.rot (k, false)]
  | qs (d : E × Bool) (h : otherEnd d = Γ.rot (Γ.rot (k, false))) :
      FlipPass Γ k d (Γ.rot (Γ.rot (k, true))) [d, (k, false), Γ.rot (Γ.rot (k, true))]
        [d, (k, false), Γ.rot (Γ.rot (k, true))]
  | qr (d : E × Bool) (h : otherEnd d = Γ.rot (Γ.rot (k, false))) :
      FlipPass Γ k d (Γ.rot (k, true)) [d, (k, false), Γ.rot (k, true)] [d, Γ.rot (k, true)]
  | rs (d : E × Bool) (h : otherEnd d = Γ.rot (k, true)) :
      FlipPass Γ k d (Γ.rot (Γ.rot (k, true))) [d, Γ.rot (Γ.rot (k, true))]
        [d, (k, false), Γ.rot (Γ.rot (k, true))]
  | rq (d : E × Bool) (h : otherEnd d = Γ.rot (k, true)) :
      FlipPass Γ k d (Γ.rot (Γ.rot (k, false))) [d, (k, true), Γ.rot (Γ.rot (k, false))]
        [d, Γ.rot (Γ.rot (k, false))]
  | rp (d : E × Bool) (h : otherEnd d = Γ.rot (k, true)) :
      FlipPass Γ k d (Γ.rot (k, false)) [d, (k, true), Γ.rot (k, false)]
        [d, (k, false), Γ.rot (k, false)]
  | sr (d : E × Bool) (h : otherEnd d = Γ.rot (Γ.rot (k, true))) :
      FlipPass Γ k d (Γ.rot (k, true)) [d, Γ.rot (k, true)] [d, (k, true), Γ.rot (k, true)]
  | sq (d : E × Bool) (h : otherEnd d = Γ.rot (Γ.rot (k, true))) :
      FlipPass Γ k d (Γ.rot (Γ.rot (k, false))) [d, (k, true), Γ.rot (Γ.rot (k, false))]
        [d, (k, true), Γ.rot (Γ.rot (k, false))]
  | sp (d : E × Bool) (h : otherEnd d = Γ.rot (Γ.rot (k, true))) :
      FlipPass Γ k d (Γ.rot (k, false)) [d, (k, true), Γ.rot (k, false)] [d, Γ.rot (k, false)]

/-- The number of strands that arrive at the edge end `y` and turn left, to the end `x` before
`y` at the vertex, as an integer: the coordinates of the edges of `y` and `x`, minus the
coordinate of the third edge at the vertex and the weight of the loop on the left of `x`. -/
theorem bundle_of_rot (l : ATropicalPoint Γ) {x y z : E × Bool} (hx : Γ.rot x = y)
    (hz : Γ.rot y = z) :
    (l.bundle (otherEnd y) : ℤ) =
      l.coord y.1 + l.coord x.1 - l.coord z.1 - l.loopWeight x := by
  obtain ⟨h1, h2⟩ := turns_of_rot Γ hx hz
  have h3 := bundle_eq l (otherEnd y)
  have h4 : l.loopWeight x = l.loopWeight (otherEnd y) := by
    rw [← h1]
    exact loopWeight_eq_of_hole_eq l (hole_left_eq Γ _)
  rw [h3, h4]
  unfold ATropicalPoint.corner
  rw [h1, h2]
  rfl

/-- The strands along an edge, counted at its end `y`: those that arrive at `y` and turn left,
and those that arrive at the next end of the vertex and turn left. -/
theorem width_eq_bundle_add_bundle (l : ATropicalPoint Γ) (y : E × Bool) :
    l.width y = l.bundle (otherEnd y) + l.bundle (otherEnd (Γ.rot y)) := by
  rw [← width_otherEnd]
  unfold ATropicalPoint.width
  rw [right_apply, otherEnd_otherEnd_eq]

/-- The strand that follows a strand arriving at the edge end `y`, which lies between the ends
`x` and `z` at its vertex. -/
theorem next_of_rot (l : ATropicalPoint Γ) {x y z : E × Bool} (hx : Γ.rot x = y)
    (hz : Γ.rot y = z) (j : ℕ) :
    l.next (otherEnd y, j) =
      if j < l.bundle (otherEnd y) then (x, j) else (z, l.width z + j - l.width y) := by
  obtain ⟨h1, h2⟩ := turns_of_rot Γ hx hz
  unfold ATropicalPoint.next
  simp only [h1, h2, width_otherEnd]

/-- The next strand off the edge `k` and the path to it, when the strand that follows is not
along `k`. -/
theorem nextOff_of_ne (l : ATropicalPoint Γ) (k : E) {s x : (E × Bool) × ℕ}
    (h : l.next s = x) (hx : x.1.1 ≠ k) :
    nextOff l k s = x ∧ passDarts l k s = [s.1, x.1] := by
  subst h
  exact ⟨if_neg hx, if_neg hx⟩

/-- The next strand off the edge `k` and the path to it, when the strand that follows is along
`k`. -/
theorem nextOff_of_eq (l : ATropicalPoint Γ) (k : E) {s x y : (E × Bool) × ℕ}
    (h : l.next s = x) (hx : x.1.1 = k) (hy : l.next x = y) :
    nextOff l k s = y ∧ passDarts l k s = [s.1, x.1, y.1] := by
  subst h hy
  exact ⟨if_pos hx, if_pos hx⟩

omit [Fintype E] [DecidableEq E] in
/-- The four other ends at the two vertices of an edge that is not a loop, read from either end
`u` of the edge, are ends of other edges. -/
theorem fst_ne_of_fst_eq (Γ : TrivalentRibbonGraph E) (k : E) (h : ¬ Γ.IsLoop k)
    (u : E × Bool) (hu : u.1 = k) :
    (Γ.rot u).1 ≠ k ∧ (Γ.rot (Γ.rot u)).1 ≠ k ∧ (Γ.rot (otherEnd u)).1 ≠ k ∧
      (Γ.rot (Γ.rot (otherEnd u))).1 ≠ k := by
  obtain ⟨e, b⟩ := u
  obtain rfl : e = k := hu
  obtain ⟨h1, h2, h3, h4⟩ := fst_ne_of_not_isLoop Γ e h
  cases b
  · exact ⟨h1, h2, h3, h4⟩
  · exact ⟨h3, h4, h1, h2⟩

/-- The coordinate of the flipped edge in the flipped chart, read from either end `u` of the
edge: with the old coordinate it adds up to the greater of the two sums of the coordinates of
opposite sides of the quadrilateral. -/
theorem flipped_coord_add (l : ATropicalPoint Γ) (k : E) (h : ¬ Γ.IsLoop k) (u : E × Bool)
    (hu : u.1 = k) :
    (flipped l k).coord k + l.coord k =
      max (l.coord (Γ.rot u).1 + l.coord (Γ.rot (otherEnd u)).1)
        (l.coord (Γ.rot (Γ.rot u)).1 + l.coord (Γ.rot (Γ.rot (otherEnd u))).1) := by
  obtain ⟨e, b⟩ := u
  obtain rfl : e = k := hu
  have h0 : (flipped l e).coord e = _ := tropAFlip_self Γ e h l.coord
  cases b
  · change _ = max (l.coord (Γ.rot (e, false)).1 + l.coord (Γ.rot (e, true)).1)
      (l.coord (Γ.rot (Γ.rot (e, false))).1 + l.coord (Γ.rot (Γ.rot (e, true))).1)
    omega
  · change _ = max (l.coord (Γ.rot (e, true)).1 + l.coord (Γ.rot (e, false)).1)
      (l.coord (Γ.rot (Γ.rot (e, true))).1 + l.coord (Γ.rot (Γ.rot (e, false))).1)
    omega

/-- The coordinates of the edges other than the flipped one are the same in the flipped
chart. -/
theorem flipped_coord_of_ne (l : ATropicalPoint Γ) (k : E) (e : E) (he : e ≠ k) :
    (flipped l k).coord e = l.coord e :=
  tropAFlip_of_ne Γ k l.coord e he

/-- The curves near a flipped edge, at one of its two vertices: if `Γ` has the vertices
`u, p, q` and `v, r, t` at the ends `u` and `v` of the edge `k`, if `Γ'` has the vertices
`u, q, r` and `v, t, p`, and if `l'` is a tropical point of `Γ'` with the coordinates and the
loop weights of `l` off `k` and the flipped coordinate on `k`, then a position on the edge
arriving at `p`, and one on the edge arriving at `q`, comes to the same next position off `k`
for `l` and for `l'`, along paths of one of three kinds each, so that every property `C` of the
last oriented edge and the two paths that holds for the three kinds holds for them. -/
theorem flipPass_of_rot {Γ' : TrivalentRibbonGraph E} (l : ATropicalPoint Γ)
    (l' : ATropicalPoint Γ') (k : E) {u v p q r t : E × Bool} (hu : u.1 = k)
    (hv : otherEnd u = v) (hp : p.1 ≠ k) (hq : q.1 ≠ k) (hr : r.1 ≠ k) (ht : t.1 ≠ k)
    (r1 : Γ.rot u = p) (r2 : Γ.rot p = q) (r3 : Γ.rot q = u)
    (r4 : Γ.rot v = r) (r5 : Γ.rot r = t) (r6 : Γ.rot t = v)
    (f1 : Γ'.rot u = q) (f2 : Γ'.rot q = r) (f3 : Γ'.rot r = u)
    (f4 : Γ'.rot v = t) (f5 : Γ'.rot t = p) (f6 : Γ'.rot p = v)
    (ha : ∀ e, e ≠ k → l'.coord e = l.coord e)
    (hA : l'.coord k + l.coord k =
      max (l.coord p.1 + l.coord r.1) (l.coord q.1 + l.coord t.1))
    (hw : ∀ d : E × Bool, d.1 ≠ k → l'.loopWeight d = l.loopWeight d) (j : ℕ) :
    (∀ C : E × Bool → List (E × Bool) → List (E × Bool) → Prop,
      C t [otherEnd p, u, t] [otherEnd p, t] → C r [otherEnd p, u, r] [otherEnd p, v, r] →
      C q [otherEnd p, q] [otherEnd p, v, q] →
      C (nextOff l k (otherEnd p, j)).1 (passDarts l k (otherEnd p, j))
          (passDarts l' k (otherEnd p, j)) ∧
        nextOff l' k (otherEnd p, j) = nextOff l k (otherEnd p, j)) ∧
    (∀ C : E × Bool → List (E × Bool) → List (E × Bool) → Prop,
      C p [otherEnd q, p] [otherEnd q, u, p] → C t [otherEnd q, u, t] [otherEnd q, u, t] →
      C r [otherEnd q, u, r] [otherEnd q, r] →
      C (nextOff l k (otherEnd q, j)).1 (passDarts l k (otherEnd q, j))
          (passDarts l' k (otherEnd q, j)) ∧
        nextOff l' k (otherEnd q, j) = nextOff l k (otherEnd q, j)) := by
  have hvk : v.1 = k := by
    rw [← hv]
    exact hu
  have ov : otherEnd v = u := by rw [← hv, otherEnd_otherEnd_eq]
  -- the loops around the four holes at the edge
  have w1 : l.loopWeight u = l.loopWeight t := by
    have h := loopWeight_eq_of_hole_eq l (hole_left_eq Γ u)
    rw [← ov, (turns_of_rot Γ r6 r4).1, ov] at h
    exact h.symm
  have w3 : l.loopWeight v = l.loopWeight q := by
    have h := loopWeight_eq_of_hole_eq l (hole_left_eq Γ v)
    rw [← hv, (turns_of_rot Γ r3 r1).1, hv] at h
    exact h.symm
  have w2 : l'.loopWeight u = l.loopWeight p := by
    have h := loopWeight_eq_of_hole_eq l' (hole_left_eq Γ' u)
    rw [← ov, (turns_of_rot Γ' f6 f4).1, ov, hw p hp] at h
    exact h.symm
  have w4 : l'.loopWeight v = l.loopWeight r := by
    have h := loopWeight_eq_of_hole_eq l' (hole_left_eq Γ' v)
    rw [← hv, (turns_of_rot Γ' f3 f1).1, hv, hw r hr] at h
    exact h.symm
  -- the numbers of strands through the six corners, before and after
  have b1 := bundle_of_rot l r1 r2
  have b2 := bundle_of_rot l r2 r3
  have b3 := bundle_of_rot l r3 r1
  have b4 := bundle_of_rot l r4 r5
  have b5 := bundle_of_rot l r5 r6
  have b6 := bundle_of_rot l r6 r4
  have c1 := bundle_of_rot l' f1 f2
  have c2 := bundle_of_rot l' f2 f3
  have c3 := bundle_of_rot l' f3 f1
  have c4 := bundle_of_rot l' f4 f5
  have c5 := bundle_of_rot l' f5 f6
  have c6 := bundle_of_rot l' f6 f4
  rw [hu, w1] at b1
  rw [hu] at b2
  rw [hv, hu] at b3
  rw [hvk, w3] at b4
  rw [hvk] at b5
  rw [ov, hvk] at b6
  rw [ha _ hq, ha _ hr, hu, w2] at c1
  rw [ha _ hq, ha _ hr, hu, hw q hq] at c2
  rw [hv, ha _ hq, ha _ hr, hu, hw r hr] at c3
  rw [ha _ hp, ha _ ht, hvk, w4] at c4
  rw [ha _ hp, ha _ ht, hvk, hw t ht] at c5
  rw [ov, ha _ hp, ha _ ht, hvk, hw p hp] at c6
  -- the numbers of strands along the edges
  have dp := width_eq_bundle_add_bundle l p
  have dq := width_eq_bundle_add_bundle l q
  have du := width_eq_bundle_add_bundle l u
  have dr := width_eq_bundle_add_bundle l r
  have dt := width_eq_bundle_add_bundle l t
  have dv := width_eq_bundle_add_bundle l v
  have dp' := width_eq_bundle_add_bundle l' p
  have dq' := width_eq_bundle_add_bundle l' q
  have du' := width_eq_bundle_add_bundle l' u
  have dr' := width_eq_bundle_add_bundle l' r
  have dt' := width_eq_bundle_add_bundle l' t
  have dv' := width_eq_bundle_add_bundle l' v
  rw [r2] at dp
  rw [r3, hv] at dq
  rw [r1, hv] at du
  rw [r5] at dr
  rw [r6, ov] at dt
  rw [r4, ov] at dv
  rw [f6, ov] at dp'
  rw [f2] at dq'
  rw [f1, hv] at du'
  rw [f3, hv] at dr'
  rw [f5] at dt'
  rw [f4, ov] at dv'
  -- the strands that follow the strands along `k`
  have nu : ∀ i, l.next (u, i) =
      if i < l.bundle u then (t, i) else (r, l.width r + i - l.width v) := by
    intro i
    have h := next_of_rot l r6 r4 i
    rwa [ov] at h
  have nu' : ∀ i, l'.next (u, i) =
      if i < l'.bundle u then (p, i) else (t, l'.width t + i - l'.width v) := by
    intro i
    have h := next_of_rot l' f6 f4 i
    rwa [ov] at h
  have nv' : ∀ i, l'.next (v, i) =
      if i < l'.bundle v then (r, i) else (q, l'.width q + i - l'.width u) := by
    intro i
    have h := next_of_rot l' f3 f1 i
    rwa [hv] at h
  have np := next_of_rot l r1 r2 j
  have np' := next_of_rot l' f5 f6 j
  have nq := next_of_rot l r2 r3 j
  have nq' := next_of_rot l' f1 f2 j
  -- from here on only the arithmetic matters
  clear w1 w2 w3 w4 ha hw
  generalize l.width p = dP, l.width q = dQ, l.width u = dU at *
  generalize l.width r = dR, l.width t = dT, l.width v = dV at *
  generalize l'.width p = dP', l'.width q = dQ', l'.width u = dU' at *
  generalize l'.width r = dR', l'.width t = dT', l'.width v = dV' at *
  generalize l.bundle (otherEnd p) = bP, l.bundle (otherEnd q) = bQ, l.bundle u = bU at *
  generalize l.bundle (otherEnd r) = bR, l.bundle (otherEnd t) = bT, l.bundle v = bV at *
  generalize l'.bundle (otherEnd p) = bP', l'.bundle (otherEnd q) = bQ', l'.bundle u = bU' at *
  generalize l'.bundle (otherEnd r) = bR', l'.bundle (otherEnd t) = bT', l'.bundle v = bV' at *
  generalize l.loopWeight t = W1, l.loopWeight p = W2 at *
  generalize l.loopWeight q = W3, l.loopWeight r = W4 at *
  generalize l.coord p.1 = aP, l.coord q.1 = aQ, l.coord r.1 = aR, l.coord t.1 = aT at *
  generalize l.coord k = aK, l'.coord k = aK' at *
  refine ⟨fun C hCt hCr hCq => ?_, fun C hCp hCt hCr => ?_⟩
  · have n1 := np
    have n1' := np'
    by_cases h1 : j < bP
    · rw [if_pos h1] at n1
      have n2 := nu j
      by_cases h2 : j < bU
      · rw [if_pos h2] at n2
        have h3 : j < bP' := by omega
        rw [if_pos h3] at n1'
        obtain ⟨e1, e2⟩ := nextOff_of_eq l k n1 hu n2
        obtain ⟨e1', e2'⟩ := nextOff_of_ne l' k n1' ht
        rw [e1, e2, e1', e2']
        exact ⟨hCt, rfl⟩
      · rw [if_neg h2] at n2
        have h3 : ¬ j < bP' := by omega
        rw [if_neg h3] at n1'
        have n2' := nv' (dV' + j - dP')
        have h4 : dV' + j - dP' < bV' := by omega
        rw [if_pos h4] at n2'
        obtain ⟨e1, e2⟩ := nextOff_of_eq l k n1 hu n2
        obtain ⟨e1', e2'⟩ := nextOff_of_eq l' k n1' hvk n2'
        rw [e1, e2, e1', e2']
        have h5 : dV' + j - dP' = dR + j - dV := by omega
        exact ⟨hCr, congrArg (Prod.mk r) h5⟩
    · rw [if_neg h1] at n1
      have h3 : ¬ j < bP' := by omega
      rw [if_neg h3] at n1'
      have n2' := nv' (dV' + j - dP')
      have h4 : ¬ dV' + j - dP' < bV' := by omega
      rw [if_neg h4] at n2'
      obtain ⟨e1, e2⟩ := nextOff_of_ne l k n1 hq
      obtain ⟨e1', e2'⟩ := nextOff_of_eq l' k n1' hvk n2'
      rw [e1, e2, e1', e2']
      have h5 : dQ' + (dV' + j - dP') - dU' =
          dQ + j - dP := by omega
      exact ⟨hCq, congrArg (Prod.mk q) h5⟩
  · have n1 := nq
    have n1' := nq'
    by_cases h1 : j < bQ
    · rw [if_pos h1] at n1
      have h3 : j < bQ' := by omega
      rw [if_pos h3] at n1'
      have n2' := nu' j
      have h4 : j < bU' := by omega
      rw [if_pos h4] at n2'
      obtain ⟨e1, e2⟩ := nextOff_of_ne l k n1 hp
      obtain ⟨e1', e2'⟩ := nextOff_of_eq l' k n1' hu n2'
      rw [e1, e2, e1', e2']
      exact ⟨hCp, rfl⟩
    · rw [if_neg h1] at n1
      have n2 := nu (dU + j - dQ)
      by_cases h2 : dU + j - dQ < bU
      · rw [if_pos h2] at n2
        have h3 : j < bQ' := by omega
        rw [if_pos h3] at n1'
        have n2' := nu' j
        have h4 : ¬ j < bU' := by omega
        rw [if_neg h4] at n2'
        obtain ⟨e1, e2⟩ := nextOff_of_eq l k n1 hu n2
        obtain ⟨e1', e2'⟩ := nextOff_of_eq l' k n1' hu n2'
        rw [e1, e2, e1', e2']
        have h5 : dT' + j - dV' = dU + j - dQ := by omega
        exact ⟨hCt, congrArg (Prod.mk t) h5⟩
      · rw [if_neg h2] at n2
        have h3 : ¬ j < bQ' := by omega
        rw [if_neg h3] at n1'
        obtain ⟨e1, e2⟩ := nextOff_of_eq l k n1 hu n2
        obtain ⟨e1', e2'⟩ := nextOff_of_ne l' k n1' hr
        rw [e1, e2, e1', e2']
        have h5 : dR' + j - dQ' =
            dR + (dU + j - dQ) - dV := by omega
        exact ⟨hCr, congrArg (Prod.mk r) h5⟩

/-- The curves of a tropical point are the same in the flipped chart, for every position along
an edge other than the flipped one: the statement of `flipPass_passDarts` without the
hypothesis that the position is that of a strand, which is not needed. -/
theorem flipPass_passDarts_of_fst_ne (l : ATropicalPoint Γ) (k : E) (hk : ¬ Γ.IsLoop k)
    {s : (E × Bool) × ℕ} (hsk : s.1.1 ≠ k) :
    FlipPass Γ k s.1 (nextOff l k s).1 (passDarts l k s) (passDarts (flipped l k) k s) ∧
      nextOff (flipped l k) k s = nextOff l k s := by
  obtain ⟨d, j⟩ := s
  change d.1 ≠ k at hsk
  have key : ∀ u : E × Bool, u.1 = k →
      (∀ C : E × Bool → List (E × Bool) → List (E × Bool) → Prop,
        C (Γ.rot (Γ.rot (otherEnd u)))
          [otherEnd (Γ.rot u), u, Γ.rot (Γ.rot (otherEnd u))]
          [otherEnd (Γ.rot u), Γ.rot (Γ.rot (otherEnd u))] →
        C (Γ.rot (otherEnd u)) [otherEnd (Γ.rot u), u, Γ.rot (otherEnd u)]
          [otherEnd (Γ.rot u), otherEnd u, Γ.rot (otherEnd u)] →
        C (Γ.rot (Γ.rot u)) [otherEnd (Γ.rot u), Γ.rot (Γ.rot u)]
          [otherEnd (Γ.rot u), otherEnd u, Γ.rot (Γ.rot u)] →
        C (nextOff l k (otherEnd (Γ.rot u), j)).1 (passDarts l k (otherEnd (Γ.rot u), j))
            (passDarts (flipped l k) k (otherEnd (Γ.rot u), j)) ∧
          nextOff (flipped l k) k (otherEnd (Γ.rot u), j) =
            nextOff l k (otherEnd (Γ.rot u), j)) ∧
      (∀ C : E × Bool → List (E × Bool) → List (E × Bool) → Prop,
        C (Γ.rot u) [otherEnd (Γ.rot (Γ.rot u)), Γ.rot u]
          [otherEnd (Γ.rot (Γ.rot u)), u, Γ.rot u] →
        C (Γ.rot (Γ.rot (otherEnd u)))
          [otherEnd (Γ.rot (Γ.rot u)), u, Γ.rot (Γ.rot (otherEnd u))]
          [otherEnd (Γ.rot (Γ.rot u)), u, Γ.rot (Γ.rot (otherEnd u))] →
        C (Γ.rot (otherEnd u)) [otherEnd (Γ.rot (Γ.rot u)), u, Γ.rot (otherEnd u)]
          [otherEnd (Γ.rot (Γ.rot u)), Γ.rot (otherEnd u)] →
        C (nextOff l k (otherEnd (Γ.rot (Γ.rot u)), j)).1
            (passDarts l k (otherEnd (Γ.rot (Γ.rot u)), j))
            (passDarts (flipped l k) k (otherEnd (Γ.rot (Γ.rot u)), j)) ∧
          nextOff (flipped l k) k (otherEnd (Γ.rot (Γ.rot u)), j) =
            nextOff l k (otherEnd (Γ.rot (Γ.rot u)), j)) := by
    intro u hu
    obtain ⟨⟨g1, g2, g3⟩, g4, g5, g6⟩ := flip_vertices Γ k hu hk
    obtain ⟨hp, hq, hr, ht⟩ := fst_ne_of_fst_eq Γ k hk u hu
    exact flipPass_of_rot l (flipped l k) k hu rfl hp hq hr ht rfl rfl (Γ.rot_rot_rot u) rfl
      rfl (Γ.rot_rot_rot _) g1 g2 g3 g4 g5 g6 (flipped_coord_of_ne l k)
      (flipped_coord_add l k hk u hu) (loopWeight_flipped l k) j
  have hd : ∀ y : E × Bool, otherEnd d = y → d = otherEnd y := by
    rintro y rfl
    exact (otherEnd_otherEnd_eq d).symm
  by_cases h1 : otherEnd d = Γ.rot (k, false)
  · obtain rfl := hd _ h1
    exact (key (k, false) rfl).1 (FlipPass Γ k _) (FlipPass.ps _ h1) (FlipPass.pr _ h1)
      (FlipPass.pq _ h1)
  by_cases h2 : otherEnd d = Γ.rot (Γ.rot (k, false))
  · obtain rfl := hd _ h2
    exact (key (k, false) rfl).2 (FlipPass Γ k _) (FlipPass.qp _ h2) (FlipPass.qs _ h2)
      (FlipPass.qr _ h2)
  by_cases h3 : otherEnd d = Γ.rot (k, true)
  · obtain rfl := hd _ h3
    exact (key (k, true) rfl).1 (FlipPass Γ k _) (FlipPass.rq _ h3) (FlipPass.rp _ h3)
      (FlipPass.rs _ h3)
  by_cases h4 : otherEnd d = Γ.rot (Γ.rot (k, true))
  · obtain rfl := hd _ h4
    exact (key (k, true) rfl).2 (FlipPass Γ k _) (FlipPass.sr _ h4) (FlipPass.sq _ h4)
      (FlipPass.sp _ h4)
  -- away from the flipped edge nothing changes
  obtain ⟨e1, n1, e2, n2⟩ := flip_left_of_ne Γ k d hsk h1 h2 h3 h4
  have hb : (flipped l k).bundle d = l.bundle d := by
    have b := bundle_eq l d
    have b' := bundle_eq (flipped l k) d
    unfold ATropicalPoint.corner at b b'
    rw [e1, e2, flipped_coord_of_ne l k _ hsk, flipped_coord_of_ne l k _ n1,
      flipped_coord_of_ne l k _ n2, loopWeight_flipped l k d hsk] at b'
    exact_mod_cast b'.trans b.symm
  have hw1 := width_flipped l k d hsk
  have hw2 := width_flipped l k (Γ.right d) n2
  have hn : (flipped l k).next (d, j) = l.next (d, j) := by
    unfold ATropicalPoint.next
    simp only [e1, e2, hb, hw1, hw2]
  have hne : (l.next (d, j)).1.1 ≠ k := by
    unfold ATropicalPoint.next
    split_ifs
    · exact n1
    · exact n2
  obtain ⟨a1, a2⟩ := nextOff_of_ne l k rfl hne
  obtain ⟨a1', a2'⟩ := nextOff_of_ne (flipped l k) k hn hne
  rw [a1, a2, a1', a2']
  refine ⟨FlipPass.away d _ hsk h1 h2 h3 h4 ?_, rfl⟩
  unfold ATropicalPoint.next
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **The curves of a tropical point are the same in the flipped chart.** For an edge
`k` that is not a loop, the curve through a strand along another edge comes to the same next
strand along an edge other than `k` before and after the flip, and its paths to that strand
before and after the flip correspond as `FlipPass` lists. -/
theorem flipPass_passDarts (l : ATropicalPoint Γ) (k : E) (hk : ¬ Γ.IsLoop k)
    {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) (hsk : s.1.1 ≠ k) :
    FlipPass Γ k s.1 (nextOff l k s).1 (passDarts l k s) (passDarts (flipped l k) k s) ∧
      nextOff (flipped l k) k s = nextOff l k s := by
  -- the hypothesis `hs` is not needed: the lemma before holds for every position
  have _ := hs
  exact flipPass_passDarts_of_fst_ne l k hk hsk

end FlipStrands

end ConjectureProofs.FGDuality.IA
