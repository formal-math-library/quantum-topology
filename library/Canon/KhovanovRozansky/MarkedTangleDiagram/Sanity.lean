import Canon.KhovanovRozansky.MarkedTangleDiagram
import Canon.Lemmas.KhovanovRozansky.BallCurves
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.Compact

/-!
# Tests for marked diagrams of tangles in a ball

Examples of tangles in the ball (a chord, two arcs whose projections cross once, twice, or touch,
a round circle, an arc through a round circle, the empty tangle);
curves that are not tangles (an arc touching the sphere, arcs starting or ending inside the ball,
an arc ending off the great circle, two arcs that meet, an arc through a circle, an arc run through with
vanishing velocity, an arc with a corner, a circle run through twice, half a circle); and
consequences of the definition: a tangle is a compact subset of the closed ball that meets the
sphere exactly in the `2k` end points of its `k` arcs.

For marked diagrams: the marked diagrams of the chord are the finite sets of points of its
projection that contain both ends; the four end points mark two arcs that cross once; two arcs
that cross twice need a mark on each of the two segments between the crossings; an arc through a
circle needs a mark on each half of the circle, also on the half that passes the parameter `1`; a
round circle needs no mark; two arcs whose projections touch have no marked diagram.
The marks of a marked diagram include the `2k` end points and lie in the closed unit disc. No
mark is a crossing: exactly one point of the tangle lies over a mark, and the crossing of the two
arcs that cross once is a mark of none of their marked diagrams. Any point of the diagram that is
not a crossing may be added to the marks.
-/

namespace KhovanovRozansky.MarkedTangleDiagramSanity

open Set TangleInBall
open scoped ContDiff

variable {k l : ℕ}

/-! ### The curves of the examples -/

/-- The parabolic arc `t ↦ (a u, b (1 - u²), c + e u + d u²)` with `u = 2 t - 1`, which runs from
`(-a, 0, c - e + d)` at `t = 0` to `(a, 0, c + e + d)` at `t = 1`. -/
def quadArc (a b c e d : ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (a * (2 * t - 1), b * (1 - (2 * t - 1) ^ 2), c + e * (2 * t - 1) + d * (2 * t - 1) ^ 2)

/-- The round circle of radius `1 / 2` around the centre of the ball in the plane `y = 0`, run
once as `t` runs over an interval of length `1`. -/
noncomputable def ring (t : ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos (2 * Real.pi * t) / 2, 0, Real.sin (2 * Real.pi * t) / 2)

/-- The chord from `(-1, 0, 0)` to `(1, 0, 0)` and the arc `u ↦ (3 u / 5, (1 - u²) / 4, 4 u / 5)`,
which passes behind it once. -/
noncomputable def crossArcs : Fin 2 → ℝ → ℝ × ℝ × ℝ :=
  ![quadArc 1 0 0 0 0, quadArc (3 / 5) (1 / 4) 0 (4 / 5) 0]

/-- The chord and the arc `u ↦ (4 u / 5, (1 - u²) / 5, (1 - 4 u²) / 5)`, which passes behind it
twice, over the points `(-2 / 5, 0)` and `(2 / 5, 0)` of the plane. -/
noncomputable def claspArcs : Fin 2 → ℝ → ℝ × ℝ × ℝ :=
  ![quadArc 1 0 0 0 0, quadArc (4 / 5) (1 / 5) (1 / 5) 0 (-4 / 5)]

/-- The chord and the arc `u ↦ (4 u / 5, (1 - u²) / 5, -3 u² / 5)`, whose projection touches that
of the chord at the centre. -/
noncomputable def touchArcs : Fin 2 → ℝ → ℝ × ℝ × ℝ :=
  ![quadArc 1 0 0 0 0, quadArc (4 / 5) (1 / 5) 0 0 (-3 / 5)]

/-! ### Examples of tangles -/

/-- Curves that satisfy the conditions collected in `BallCurves.IsTangle` are the arcs and the
closed components of a tangle. -/
private theorem exists_of_isTangle {arc : Fin k → ℝ → ℝ × ℝ × ℝ} {circle : Fin l → ℝ → ℝ × ℝ × ℝ}
    (h : BallCurves.IsTangle arc circle) :
    ∃ L : TangleInBall k l, L.arc = arc ∧ L.circle = circle :=
  ⟨⟨arc, circle, h.arc_contDiff, h.circle_contDiff, h.circle_periodic, h.arc_deriv_ne_zero,
    h.circle_deriv_ne_zero, h.arc_injective, h.circle_injective, h.arc_ne_circle,
    h.arc_mem_openBall, h.circle_mem_openBall, h.arc_zero_mem, h.arc_one_mem⟩, rfl, rfl⟩

/-- The empty tangle. -/
theorem nonempty_tangleInBall_zero : Nonempty (TangleInBall 0 0) :=
  ⟨⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun j => j.elim0, fun j => j.elim0, fun i => i.elim0,
    fun j => j.elim0, fun i => i.elim0, fun j => j.elim0, fun i => i.elim0, fun i => i.elim0,
    fun j => j.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩

/-- The straight chord from `(-1, 0, 0)` to `(1, 0, 0)` is a tangle with one arc. -/
theorem exists_chord : ∃ L : TangleInBall 1 0, L.arc = fun _ => quadArc 1 0 0 0 0 := by
  obtain ⟨L, h, -⟩ := exists_of_isTangle (BallCurves.isTangle_chord (circle := Fin.elim0))
  exact ⟨L, h⟩

/-- The chord and an arc that passes behind it once form a tangle with two arcs. -/
theorem exists_crossArcs : ∃ L : TangleInBall 2 0, L.arc = crossArcs := by
  obtain ⟨L, h, -⟩ := exists_of_isTangle (BallCurves.isTangle_cross (circle := Fin.elim0))
  exact ⟨L, h⟩

/-- The chord and an arc that passes behind it twice form a tangle with two arcs. -/
theorem exists_claspArcs : ∃ L : TangleInBall 2 0, L.arc = claspArcs := by
  obtain ⟨L, h, -⟩ := exists_of_isTangle (BallCurves.isTangle_clasp (circle := Fin.elim0))
  exact ⟨L, h⟩

/-- The chord and an arc behind it whose projection touches that of the chord form a tangle. -/
theorem exists_touchArcs : ∃ L : TangleInBall 2 0, L.arc = touchArcs := by
  obtain ⟨L, h, -⟩ := exists_of_isTangle (BallCurves.isTangle_touch (circle := Fin.elim0))
  exact ⟨L, h⟩

/-- The round circle of radius `1 / 2` is a tangle with one closed component and no arc. -/
theorem exists_ring : ∃ L : TangleInBall 0 1, L.circle = fun _ => ring := by
  obtain ⟨L, -, h⟩ := exists_of_isTangle (BallCurves.isTangle_ring (arc := Fin.elim0))
  exact ⟨L, h⟩

/-- The arc `u ↦ (u, (1 - u²) / 4, 0)` and the round circle of radius `1 / 2`, through which it
passes, form a tangle with one arc and one closed component. -/
theorem exists_arc_through_ring :
    ∃ L : TangleInBall 1 1, L.arc = (fun _ => quadArc 1 (1 / 4) 0 0 0) ∧
      L.circle = fun _ => ring :=
  exists_of_isTangle BallCurves.isTangle_ringChord

/-! ### Curves that are not tangles -/

/-- The arc `u ↦ (4 u / 5, 0, 4 / 5 + 3 u / 5 - 4 u² / 5)` from `(-4 / 5, 0, -3 / 5)` to
`(4 / 5, 0, 3 / 5)`, which stays in the closed ball and touches the sphere at the point
`(3 / 5, 0, 4 / 5)`, is not a tangle: the points other than the end points go to the open ball. -/
theorem not_exists_arc_touching_sphere :
    ¬ ∃ L : TangleInBall 1 0, L.arc = fun _ => quadArc (4 / 5) 0 (4 / 5) (3 / 5) (-4 / 5) := by
  rintro ⟨L, hL⟩
  have h := L.arc_mem_openBall 0 (7 / 8) (by norm_num)
  rw [hL] at h
  norm_num [quadArc, openBall] at h

/-- The straight arc from the centre of the ball to the point `(3 / 5, 0, 4 / 5)` of the great
circle is not a tangle: it starts inside the ball. -/
theorem not_exists_arc_starting_inside :
    ¬ ∃ L : TangleInBall 1 0, ∀ t, L.arc 0 t = (3 / 5 * t, 0, 4 / 5 * t) := by
  rintro ⟨L, hL⟩
  have h := (L.arc_zero_mem 0).2
  rw [hL] at h
  norm_num at h

/-- The straight arc from the point `(3 / 5, 0, 4 / 5)` of the great circle to the centre of the
ball is not a tangle: it ends inside the ball. -/
theorem not_exists_arc_ending_inside :
    ¬ ∃ L : TangleInBall 1 0, ∀ t, L.arc 0 t = (3 / 5 * (1 - t), 0, 4 / 5 * (1 - t)) := by
  rintro ⟨L, hL⟩
  have h := (L.arc_one_mem 0).2
  rw [hL] at h
  norm_num at h

/-- The straight arc from `(0, -1, 0)` to `(0, 1, 0)` is not a tangle: its end points lie on the
sphere, but not on the great circle. -/
theorem not_exists_arc_off_greatCircle :
    ¬ ∃ L : TangleInBall 1 0, ∀ t, L.arc 0 t = (0, 2 * t - 1, 0) := by
  rintro ⟨L, hL⟩
  have h := (L.arc_zero_mem 0).1
  rw [hL] at h
  norm_num at h

/-- Two chords that meet at the centre of the ball are not a tangle. -/
theorem not_exists_meeting_arcs :
    ¬ ∃ L : TangleInBall 2 0, L.arc = ![quadArc 1 0 0 0 0, quadArc (3 / 5) 0 0 (4 / 5) 0] := by
  rintro ⟨L, hL⟩
  have h := L.arc_injective 0 1 (1 / 2) (by norm_num) (1 / 2) (by norm_num)
    (by rw [hL]; norm_num [quadArc])
  exact absurd h.1 (by decide)

/-- The chord and the round circle of radius `1 / 2` in the same plane, which meet, are not a
tangle. -/
theorem not_exists_chord_through_ring :
    ¬ ∃ L : TangleInBall 1 1, L.arc = (fun _ => quadArc 1 0 0 0 0) ∧
      L.circle = fun _ => ring := by
  rintro ⟨L, hL, hL'⟩
  refine L.arc_ne_circle 0 0 (3 / 4) (by norm_num) 0 ?_
  rw [hL, hL']
  norm_num [quadArc, ring]

/-- The chord run through with vanishing velocity at its middle point is not a tangle. -/
theorem not_exists_arc_at_rest :
    ¬ ∃ L : TangleInBall 1 0, ∀ t, L.arc 0 t = ((2 * t - 1) ^ 3, 0, 0) := by
  rintro ⟨L, hL⟩
  refine L.arc_deriv_ne_zero 0 (1 / 2) (by norm_num) ?_
  have harc : L.arc 0 = fun t : ℝ => ((2 * t - 1) ^ 3, (0 : ℝ), (0 : ℝ)) := funext hL
  have hu : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 (1 / 2 : ℝ) := by
    simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).sub_const 1
  have h3 : HasDerivAt (fun t : ℝ => (2 * t - 1) ^ 3) 0 (1 / 2 : ℝ) :=
    (hu.pow 3).congr_deriv (by norm_num)
  rw [harc]
  exact (h3.prodMk ((hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ)).prodMk
    (hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ)))).deriv

/-- An arc with a corner is not a tangle: the components are smooth. -/
theorem not_exists_arc_with_corner :
    ¬ ∃ L : TangleInBall 1 0, ∀ t, L.arc 0 t = (2 * t - 1, 0, |t - 1 / 2| - 1 / 2) := by
  rintro ⟨L, hL⟩
  have hd : DifferentiableAt ℝ (L.arc 0) (1 / 2) :=
    ((L.arc_contDiff 0).differentiable (by simp)).differentiableAt
  have h1 : DifferentiableAt ℝ (fun t : ℝ => |t - 1 / 2| - 1 / 2)
      ((fun s : ℝ => s + 1 / 2) 0) := by
    have h := hd.snd.snd
    have he : (fun t : ℝ => (L.arc 0 t).2.2) = fun t : ℝ => |t - 1 / 2| - 1 / 2 := by
      funext t
      rw [hL]
    rw [he] at h
    simpa using h
  have h2 := (h1.comp (0 : ℝ) (differentiableAt_id.add_const (1 / 2 : ℝ))).add_const (1 / 2)
  have h3 : DifferentiableAt ℝ (fun y : ℝ => |y|) 0 := by
    simpa [Function.comp_def] using h2
  exact not_differentiableAt_abs_zero h3

/-- The round circle run through twice is not a closed component of a tangle. -/
theorem not_exists_ring_twice :
    ¬ ∃ L : TangleInBall 0 1, ∀ t, L.circle 0 t = ring (2 * t) := by
  rintro ⟨L, hL⟩
  have h := L.circle_injective 0 0 0 (by norm_num) (1 / 2) (by norm_num)
    (by rw [hL, hL]; norm_num [ring])
  norm_num at h

/-- Half of the round circle is not a closed component of a tangle: the map has not period
`1`. -/
theorem not_exists_half_ring :
    ¬ ∃ L : TangleInBall 0 1, ∀ t, L.circle 0 t = ring (t / 2) := by
  rintro ⟨L, hL⟩
  have h := L.circle_periodic 0 0
  rw [hL, hL] at h
  have h1 : Real.cos (2 * Real.pi * ((0 + 1) / 2)) / 2 = Real.cos (2 * Real.pi * (0 / 2)) / 2 :=
    congrArg Prod.fst h
  have h2 : 2 * Real.pi * ((0 + 1) / 2) = Real.pi := by ring
  rw [h2, Real.cos_pi] at h1
  norm_num at h1

/-! ### Consequences of the definition of a tangle -/

/-- A tangle lies in the closed unit ball. -/
theorem carrier_subset_closedBall (L : TangleInBall k l) :
    L.carrier ⊆ {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1} := by
  rintro p (hp | hp)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    obtain ⟨t, ht, rfl⟩ := hi
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0]
      exact (L.arc_zero_mem i).2.le
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · rw [h1]
      exact (L.arc_one_mem i).2.le
    exact le_of_lt (show (L.arc i t).1 ^ 2 + (L.arc i t).2.1 ^ 2 + (L.arc i t).2.2 ^ 2 < 1 from
      L.arc_mem_openBall i t ⟨h0, h1⟩)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
    obtain ⟨t, rfl⟩ := hj
    exact le_of_lt (show (L.circle j t).1 ^ 2 + (L.circle j t).2.1 ^ 2 + (L.circle j t).2.2 ^ 2 < 1
      from L.circle_mem_openBall j t)

/-- The embedding is proper: the points of a tangle on the unit sphere are the end points of its
arcs, and these lie on the unit circle of the plane `y = 0`. -/
theorem mem_carrier_and_sphere_iff (L : TangleInBall k l) (p : ℝ × ℝ × ℝ) :
    (p ∈ L.carrier ∧ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1) ↔
      (∃ i, p = L.arc i 0 ∨ p = L.arc i 1) ∧ p.2.1 = 0 ∧ p.1 ^ 2 + p.2.2 ^ 2 = 1 := by
  have hgc : ∀ q ∈ greatCircle, q.2.1 = 0 ∧ q.1 ^ 2 + q.2.2 ^ 2 = 1 := by
    rintro q ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h1] at h2
    linarith
  constructor
  · rintro ⟨hp | hp, hs⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      obtain ⟨t, ht, rfl⟩ := hi
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · subst h0
        exact ⟨⟨i, Or.inl rfl⟩, hgc _ (L.arc_zero_mem i)⟩
      rcases eq_or_lt_of_le ht.2 with h1 | h1
      · subst h1
        exact ⟨⟨i, Or.inr rfl⟩, hgc _ (L.arc_one_mem i)⟩
      exact absurd hs (ne_of_lt (L.arc_mem_openBall i t ⟨h0, h1⟩))
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
      obtain ⟨t, rfl⟩ := hj
      exact absurd hs (ne_of_lt (L.circle_mem_openBall j t))
  · rintro ⟨⟨i, rfl | rfl⟩, -⟩
    · exact ⟨Or.inl (mem_iUnion.2 ⟨i, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩), (L.arc_zero_mem i).2⟩
    · exact ⟨Or.inl (mem_iUnion.2 ⟨i, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩), (L.arc_one_mem i).2⟩

/-- The end points of the arcs of a tangle with `k` arcs are `2k` different points. -/
theorem ncard_ends (L : TangleInBall k l) :
    {p | ∃ i, p = L.arc i 0 ∨ p = L.arc i 1}.ncard = 2 * k := by
  have hinj : Function.Injective
      (fun e : Fin k × Bool => L.arc e.1 (if e.2 then (1 : ℝ) else 0)) := by
    rintro ⟨i, b⟩ ⟨i', b'⟩ e
    have hmem : ∀ b : Bool, (if b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by
      intro b
      cases b <;> simp
    obtain ⟨hi, ht⟩ := L.arc_injective i i' _ (hmem b) _ (hmem b') e
    subst hi
    cases b <;> cases b' <;> simp_all
  have hset : {p | ∃ i, p = L.arc i 0 ∨ p = L.arc i 1} =
      range (fun e : Fin k × Bool => L.arc e.1 (if e.2 then (1 : ℝ) else 0)) := by
    ext p
    constructor
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨(i, false), by simp⟩
      · exact ⟨(i, true), by simp⟩
    · rintro ⟨⟨i, b⟩, rfl⟩
      cases b
      · exact ⟨i, Or.inl (by simp)⟩
      · exact ⟨i, Or.inr (by simp)⟩
  rw [hset, ncard_range_of_injective hinj]
  simp [mul_comm]

/-- A tangle is a compact subset of the ball. -/
theorem isCompact_carrier (L : TangleInBall k l) : IsCompact L.carrier := by
  refine IsCompact.union (isCompact_iUnion fun i => ?_) (isCompact_iUnion fun j => ?_)
  · exact isCompact_Icc.image (L.arc_contDiff i).continuous
  · rw [← (L.circle_periodic j).image_Icc one_pos 0]
    exact isCompact_Icc.image (L.circle_contDiff j).continuous

/-! ### Diagrams and their crossings -/

/-- No other point of a tangle lies over a point of the great circle. -/
private theorem eq_of_proj_eq (L : TangleInBall k l) {e r : ℝ × ℝ × ℝ} (he : e ∈ greatCircle)
    (hr : r ∈ L.carrier) (h : proj r = proj e) : r = e := by
  have hb : r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2 ≤ 1 := carrier_subset_closedBall L hr
  have h' : (r.1, r.2.2) = (e.1, e.2.2) := h
  have h1 : r.1 = e.1 := (Prod.ext_iff.1 h').1
  have h2 : r.2.2 = e.2.2 := (Prod.ext_iff.1 h').2
  have he1 : e.2.1 = 0 := he.1
  have he2 : e.1 ^ 2 + e.2.1 ^ 2 + e.2.2 ^ 2 = 1 := he.2
  have h3 : r.2.1 = 0 := by
    rw [h1, h2] at hb
    rw [he1] at he2
    have h4 : r.2.1 ^ 2 ≤ 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _))
  exact Prod.ext h1 (Prod.ext (h3.trans he1.symm) h2)

/-- The end points of the diagram of a tangle are not crossings. -/
theorem end_notMem_crossings (L : TangleInBall k l) (i : Fin k) :
    proj (L.arc i 0) ∉ L.crossings ∧ proj (L.arc i 1) ∉ L.crossings := by
  constructor
  · rintro ⟨p, hp, q, hq, hne, h1, h2⟩
    exact hne ((eq_of_proj_eq L (L.arc_zero_mem i) hp h1).trans
      (eq_of_proj_eq L (L.arc_zero_mem i) hq h2).symm)
  · rintro ⟨p, hp, q, hq, hne, h1, h2⟩
    exact hne ((eq_of_proj_eq L (L.arc_one_mem i) hp h1).trans
      (eq_of_proj_eq L (L.arc_one_mem i) hq h2).symm)

/-- The projection of the two arcs that cross once is generic, with one crossing, the centre. -/
theorem crossings_crossArcs (L : TangleInBall 2 0) (hL : L.arc = crossArcs) :
    L.HasGenericProjection ∧ L.crossings = {((0 : ℝ), (0 : ℝ))} := by
  have h1 : BallCurves.IsGeneric L.arc L.circle := by
    rw [hL]
    exact BallCurves.isGeneric_cross
  have h2 : BallCurves.crossings L.arc L.circle = {((0 : ℝ), (0 : ℝ))} := by
    rw [hL]
    exact BallCurves.crossings_cross
  exact ⟨h1, h2⟩

/-- The projection of the two arcs that cross twice is generic, with the two crossings
`(-2 / 5, 0)` and `(2 / 5, 0)`. -/
theorem crossings_claspArcs (L : TangleInBall 2 0) (hL : L.arc = claspArcs) :
    L.HasGenericProjection ∧ L.crossings = {((-2 / 5 : ℝ), (0 : ℝ)), (2 / 5, 0)} := by
  have h1 : BallCurves.IsGeneric L.arc L.circle := by
    rw [hL]
    exact BallCurves.isGeneric_clasp
  have h2 : BallCurves.crossings L.arc L.circle = {((-2 / 5 : ℝ), (0 : ℝ)), (2 / 5, 0)} := by
    rw [hL]
    exact BallCurves.crossings_clasp
  exact ⟨h1, h2⟩

/-- The projection of the two arcs that touch is not generic: the two branches through the
centre have the same tangent. -/
theorem not_hasGenericProjection_touchArcs (L : TangleInBall 2 0) (hL : L.arc = touchArcs) :
    ¬ L.HasGenericProjection := by
  intro h
  have h1 : BallCurves.IsGeneric L.arc L.circle := h
  rw [hL] at h1
  exact BallCurves.not_isGeneric_touch h1

/-! ### Marked diagrams -/

/-- Marks that satisfy the conditions collected in `BallCurves.IsMarking` and are not crossings
are the marks of a marked diagram. -/
private theorem exists_of_isMarking {L : TangleInBall k l} {m : Set (ℝ × ℝ)}
    (h : BallCurves.IsMarking L.arc L.circle m)
    (hm : ∀ p ∈ m, p ∉ BallCurves.crossings L.arc L.circle) :
    ∃ D : L.MarkedDiagram, D.marks = m :=
  ⟨⟨h.generic, m, h.finite_marks, h.marks_subset, hm, h.boundary_mem, h.exists_mark⟩, rfl⟩

/-- A marked diagram is determined by its marks. -/
theorem markedDiagram_eq_of_marks_eq (L : TangleInBall k l) (D D' : L.MarkedDiagram)
    (h : D.marks = D'.marks) : D = D' := by
  cases D
  cases D'
  simp_all

/-- The marked diagrams of the chord: a set of points of the plane is the set of marks of one
exactly when it is a finite set of points of the segment from `(-1, 0)` to `(1, 0)` that contains
the two ends of the segment. -/
theorem exists_markedDiagram_chord_iff (L : TangleInBall 1 0)
    (hL : L.arc = fun _ => quadArc 1 0 0 0 0) (m : Set (ℝ × ℝ)) :
    (∃ D : L.MarkedDiagram, D.marks = m) ↔
      m.Finite ∧ m ⊆ {p | p.2 = 0 ∧ p.1 ∈ Icc (-1 : ℝ) 1} ∧
        ((-1 : ℝ), (0 : ℝ)) ∈ m ∧ ((1 : ℝ), (0 : ℝ)) ∈ m := by
  have hc : proj '' L.carrier = {p | p.2 = 0 ∧ p.1 ∈ Icc (-1 : ℝ) 1} := by
    change BallCurves.proj '' BallCurves.carrier L.arc L.circle = _
    rw [hL]
    exact BallCurves.proj_image_carrier_chord
  have h0 : proj (L.arc 0 0) = (-1, 0) := by
    rw [hL]
    norm_num [proj, quadArc]
  have h1 : proj (L.arc 0 1) = (1, 0) := by
    rw [hL]
    norm_num [proj, quadArc]
  constructor
  · rintro ⟨D, rfl⟩
    exact ⟨D.finite_marks, hc ▸ D.marks_subset, h0 ▸ (D.boundary_mem 0).1,
      h1 ▸ (D.boundary_mem 0).2⟩
  · rintro ⟨hfin, hsub, hm0, hm1⟩
    refine exists_of_isMarking ?_ ?_
    · have h := BallCurves.isMarking_single (a := 1) (b := 0) (c := 0) (e := 0) (d := 0)
        (circle := L.circle) one_ne_zero hfin
        (hsub.trans (BallCurves.proj_image_carrier_chord (circle := L.circle)).superset)
        (by norm_num [BallCurves.proj, BallCurves.quadArc]; exact hm0)
        (by norm_num [BallCurves.proj, BallCurves.quadArc]; exact hm1)
      rw [hL]
      exact h
    · rw [hL]
      exact fun p _ => BallCurves.notMem_crossings_single one_ne_zero

/-- One crossing: the four end points alone mark the diagram of the two arcs that cross once. -/
theorem exists_markedDiagram_crossArcs (L : TangleInBall 2 0) (hL : L.arc = crossArcs) :
    ∃ D : L.MarkedDiagram,
      D.marks = {((-1 : ℝ), (0 : ℝ)), (1, 0), (-3 / 5, -4 / 5), (3 / 5, 4 / 5)} := by
  refine exists_of_isMarking ?_ ?_
  · rw [hL]
    exact BallCurves.isMarking_cross
  · rw [hL]
    exact BallCurves.cross_ends_notMem_crossings

/-- Two crossings: every marked diagram of the two arcs that cross twice, over `(-2 / 5, 0)` and
`(2 / 5, 0)`, has a mark on the chord between the crossings and a mark on the part of the other
arc between the crossings, which lies above the chord. -/
theorem markedDiagram_claspArcs (L : TangleInBall 2 0) (hL : L.arc = claspArcs)
    (D : L.MarkedDiagram) :
    (∃ p ∈ D.marks, p.2 = 0 ∧ |p.1| < 2 / 5) ∧ ∃ p ∈ D.marks, 0 < p.2 := by
  have h : ∀ (x : Fin 2 ⊕ Fin 0), ∀ s ∈ BallCurves.parameters x, ∀ t ∈ BallCurves.parameters x,
      s < t →
      BallCurves.proj (BallCurves.curve L.arc L.circle x s) ∈ BallCurves.crossings L.arc L.circle →
      BallCurves.proj (BallCurves.curve L.arc L.circle x t) ∈ BallCurves.crossings L.arc L.circle →
      (∀ u ∈ Ioo s t, BallCurves.proj (BallCurves.curve L.arc L.circle x u) ∉
        BallCurves.crossings L.arc L.circle) →
      ∃ u ∈ Ioo s t, BallCurves.proj (BallCurves.curve L.arc L.circle x u) ∈ D.marks :=
    D.exists_mark
  rw [hL] at h
  exact BallCurves.exists_mark_clasp h

/-- The four end points alone do not mark the diagram of the two arcs that cross twice. -/
theorem not_exists_markedDiagram_claspArcs_ends (L : TangleInBall 2 0) (hL : L.arc = claspArcs) :
    ¬ ∃ D : L.MarkedDiagram,
      D.marks = {((-1 : ℝ), (0 : ℝ)), (1, 0), (-4 / 5, -3 / 5), (4 / 5, -3 / 5)} := by
  rintro ⟨D, hD⟩
  obtain ⟨p, hp, hp2⟩ := (markedDiagram_claspArcs L hL D).2
  rw [hD] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num at hp2

/-- The four end points, the centre `(0, 0)` of the chord and the top `(0, 1 / 5)` of the other
arc mark the diagram of the two arcs that cross twice. -/
theorem exists_markedDiagram_claspArcs (L : TangleInBall 2 0) (hL : L.arc = claspArcs) :
    ∃ D : L.MarkedDiagram, D.marks =
      {((-1 : ℝ), (0 : ℝ)), (1, 0), (-4 / 5, -3 / 5), (4 / 5, -3 / 5), (0, 0), (0, 1 / 5)} := by
  refine exists_of_isMarking ?_ ?_
  · rw [hL]
    exact BallCurves.isMarking_clasp
  · rw [hL]
    exact BallCurves.claspMarks_notMem_crossings

/-- Two arcs whose projections touch have no marked diagram: the projection is not generic. -/
theorem isEmpty_markedDiagram_touchArcs (L : TangleInBall 2 0) (hL : L.arc = touchArcs) :
    IsEmpty L.MarkedDiagram :=
  ⟨fun D => not_hasGenericProjection_touchArcs L hL D.generic⟩

/-- A closed component without crossings needs no mark: the diagram of the round circle is marked
by the empty set. -/
theorem exists_markedDiagram_ring (L : TangleInBall 0 1) (hL : L.circle = fun _ => ring) :
    ∃ D : L.MarkedDiagram, D.marks = ∅ := by
  refine exists_of_isMarking ?_ ?_
  · rw [hL]
    exact BallCurves.isMarking_ring
  · exact fun p hp => absurd hp (notMem_empty p)

/-- The diagram of the arc through the round circle has the two crossings `(-1 / 2, 0)` and
`(1 / 2, 0)`, which cut the circle into its upper and its lower half. Every marked diagram has a
mark on each half, although the lower half is run through from the parameter `1 / 2` to the
parameter `1`, where the next turn begins. -/
theorem markedDiagram_arc_through_ring (L : TangleInBall 1 1)
    (hL : L.arc = fun _ => quadArc 1 (1 / 4) 0 0 0) (hL' : L.circle = fun _ => ring)
    (D : L.MarkedDiagram) :
    (∃ p ∈ D.marks, 0 < p.2) ∧ ∃ p ∈ D.marks, p.2 < 0 := by
  have h : ∀ (x : Fin 1 ⊕ Fin 1), ∀ s ∈ BallCurves.parameters x, ∀ t ∈ BallCurves.parameters x,
      s < t →
      BallCurves.proj (BallCurves.curve L.arc L.circle x s) ∈ BallCurves.crossings L.arc L.circle →
      BallCurves.proj (BallCurves.curve L.arc L.circle x t) ∈ BallCurves.crossings L.arc L.circle →
      (∀ u ∈ Ioo s t, BallCurves.proj (BallCurves.curve L.arc L.circle x u) ∉
        BallCurves.crossings L.arc L.circle) →
      ∃ u ∈ Ioo s t, BallCurves.proj (BallCurves.curve L.arc L.circle x u) ∈ D.marks :=
    D.exists_mark
  rw [hL, hL'] at h
  exact BallCurves.exists_mark_ringChord h

/-- The end points of the arc, its middle point and the top and the bottom of the circle mark the
diagram of the arc through the round circle. -/
theorem exists_markedDiagram_arc_through_ring (L : TangleInBall 1 1)
    (hL : L.arc = fun _ => quadArc 1 (1 / 4) 0 0 0) (hL' : L.circle = fun _ => ring) :
    ∃ D : L.MarkedDiagram,
      D.marks = {((-1 : ℝ), (0 : ℝ)), (1, 0), (0, 0), (0, 1 / 2), (0, -1 / 2)} := by
  refine exists_of_isMarking ?_ ?_
  · rw [hL, hL']
    exact BallCurves.isMarking_ringChord
  · rw [hL, hL']
    exact BallCurves.ringChordMarks_notMem_crossings

/-- The marks of a marked diagram of a tangle with `k` arcs include the `2k` end points. -/
theorem two_mul_le_ncard_marks (L : TangleInBall k l) (D : L.MarkedDiagram) :
    2 * k ≤ D.marks.ncard := by
  have hinj : Function.Injective
      (fun e : Fin k × Bool => proj (L.arc e.1 (if e.2 then (1 : ℝ) else 0))) := by
    rintro ⟨i, b⟩ ⟨i', b'⟩ e
    have hmem : ∀ b : Bool, (if b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by
      intro b
      cases b <;> simp
    have hgc : ∀ (i : Fin k) (b : Bool), L.arc i (if b then (1 : ℝ) else 0) ∈ greatCircle := by
      intro i b
      cases b
      · simpa using L.arc_zero_mem i
      · simpa using L.arc_one_mem i
    have he : L.arc i (if b then (1 : ℝ) else 0) = L.arc i' (if b' then (1 : ℝ) else 0) :=
      eq_of_proj_eq L (hgc i' b')
        (Or.inl (mem_iUnion.2 ⟨i, _, hmem b, rfl⟩)) e
    obtain ⟨hi, ht⟩ := L.arc_injective i i' _ (hmem b) _ (hmem b') he
    subst hi
    cases b <;> cases b' <;> simp_all
  have hsub : range (fun e : Fin k × Bool => proj (L.arc e.1 (if e.2 then (1 : ℝ) else 0))) ⊆
      D.marks := by
    rintro _ ⟨⟨i, b⟩, rfl⟩
    cases b
    · simpa using (D.boundary_mem i).1
    · simpa using (D.boundary_mem i).2
  have h := ncard_le_ncard hsub D.finite_marks
  rw [ncard_range_of_injective hinj] at h
  simpa [mul_comm] using h

/-- The marks of a marked diagram lie in the closed unit disc of the plane. -/
theorem marks_subset_closedDisc (L : TangleInBall k l) (D : L.MarkedDiagram) :
    D.marks ⊆ {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := D.marks_subset hp
  have h : q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 ≤ 1 := carrier_subset_closedBall L hq
  simp only [proj, mem_ofPred_eq]
  nlinarith [sq_nonneg q.2.1]

/-- A mark picks a strand: exactly one point of the tangle lies over a mark of a marked
diagram. -/
theorem existsUnique_mem_carrier_of_mem_marks (L : TangleInBall k l) (D : L.MarkedDiagram)
    (p : ℝ × ℝ) (hp : p ∈ D.marks) : ∃! q, q ∈ L.carrier ∧ proj q = p := by
  obtain ⟨q, hq, rfl⟩ := D.marks_subset hp
  refine ⟨q, ⟨hq, rfl⟩, fun r hr => ?_⟩
  by_contra hne
  exact D.notMem_crossings _ hp ⟨r, hr.1, q, hq, hne, hr.2, rfl⟩

/-- A crossing is not a mark: the centre, over which the two arcs that cross once pass, is a mark
of none of their marked diagrams. -/
theorem not_exists_markedDiagram_crossArcs_centre (L : TangleInBall 2 0) (hL : L.arc = crossArcs) :
    ¬ ∃ D : L.MarkedDiagram, ((0 : ℝ), (0 : ℝ)) ∈ D.marks := by
  rintro ⟨D, hD⟩
  refine D.notMem_crossings _ hD ?_
  rw [(crossings_crossArcs L hL).2]
  exact mem_singleton _

/-- The four end points and the crossing together do not mark the diagram of the two arcs that
cross once, although the four end points alone do. -/
theorem not_exists_markedDiagram_crossArcs_ends_centre (L : TangleInBall 2 0)
    (hL : L.arc = crossArcs) :
    ¬ ∃ D : L.MarkedDiagram,
      D.marks = {((0 : ℝ), (0 : ℝ)), (-1, 0), (1, 0), (-3 / 5, -4 / 5), (3 / 5, 4 / 5)} := by
  rintro ⟨D, hD⟩
  exact not_exists_markedDiagram_crossArcs_centre L hL ⟨D, hD ▸ mem_insert _ _⟩

/-- Any point of the diagram that is not a crossing may be added to the marks of a marked
diagram. -/
theorem exists_markedDiagram_insert (L : TangleInBall k l) (D : L.MarkedDiagram) (p : ℝ × ℝ)
    (hp : p ∈ proj '' L.carrier) (hp' : p ∉ L.crossings) :
    ∃ D' : L.MarkedDiagram, D'.marks = insert p D.marks :=
  ⟨{ generic := D.generic
     marks := insert p D.marks
     finite_marks := D.finite_marks.insert p
     marks_subset := insert_subset hp D.marks_subset
     notMem_crossings := fun q hq => by
       rcases hq with rfl | hq
       · exact hp'
       · exact D.notMem_crossings q hq
     boundary_mem := fun i => ⟨mem_insert_of_mem p (D.boundary_mem i).1,
       mem_insert_of_mem p (D.boundary_mem i).2⟩
     exists_mark := fun x s hs t ht hst hcs hct hno => by
       obtain ⟨u, hu, hm⟩ := D.exists_mark x s hs t ht hst hcs hct hno
       exact ⟨u, hu, mem_insert_of_mem p hm⟩ }, rfl⟩

end KhovanovRozansky.MarkedTangleDiagramSanity
