/-
Tests for tangles in a ball and for their isotopy relative to the boundary sphere.
-/
import Canon.Knot.BallTangle
import Canon.Lemmas.Knot.BallTangleCurves

/-!
# Tests for tangles in a ball

The examples are the empty tangle, a diameter of a ball, the first diameter of the unit ball
together with a circle around it, two parallel chords, and the swirl, a diameter whose middle
part is twisted by a quarter turn.  A great circle of the sphere, a radius of the ball and a curve
with a cusp are not tangles.  The curves and the differential rotations behind the examples are in
`Canon.Lemmas.Knot.BallTangleCurves`.
-/

namespace Knot.BallTangleSanity

open Set Metric Knot.BallCurve
open scoped ContDiff

variable {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ}

/-! ### A tangle is a compact subset of the ball, properly embedded -/

/-- The arcs of a tangle lie in the closed ball. -/
theorem arc_mem_closedBall (T : BallTangle c r) (i : Fin T.arcs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : T.arc i t ∈ closedBall c r := by
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0]
    exact sphere_subset_closedBall (T.arc_zero_mem_sphere i)
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · rw [h1]
    exact sphere_subset_closedBall (T.arc_one_mem_sphere i)
  · exact ball_subset_closedBall (T.arc_mem_ball i t ⟨h0, h1⟩)

/-- A tangle in a ball is a subset of the ball. -/
theorem carrier_subset_closedBall (T : BallTangle c r) : T.carrier ⊆ closedBall c r := by
  rintro p (hp | hp)
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    exact arc_mem_closedBall T i ht
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    exact ball_subset_closedBall (T.circle_mem_ball j t)

/-- A tangle is compact. -/
theorem isCompact_carrier (T : BallTangle c r) : IsCompact T.carrier := by
  refine (isCompact_iUnion fun i => ?_).union (isCompact_iUnion fun j => ?_)
  · exact isCompact_Icc.image (T.arc_contDiff i).continuous
  · have h : range (T.circle j) = T.circle j '' Icc 0 (0 + 1) :=
      ((T.circle_periodic j).image_Icc one_pos 0).symm
    rw [h]
    exact isCompact_Icc.image (T.circle_contDiff j).continuous

/-- The boundary of a tangle is its intersection with the sphere: the points of a tangle on the
sphere are the two ends of its arcs. -/
theorem carrier_inter_sphere (T : BallTangle c r) :
    T.carrier ∩ sphere c r = {p | ∃ i, p = T.arc i 0 ∨ p = T.arc i 1} := by
  ext p
  constructor
  · rintro ⟨hp | hp, hs⟩
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      refine ⟨i, ?_⟩
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · exact Or.inl (by rw [h0])
      rcases eq_or_lt_of_le ht.2 with h1 | h1
      · exact Or.inr (by rw [h1])
      · exact absurd hs (ne_of_lt (T.arc_mem_ball i t ⟨h0, h1⟩))
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
      exact absurd hs (ne_of_lt (T.circle_mem_ball j t))
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨Or.inl (mem_iUnion.2 ⟨i, 0, left_mem_Icc.2 zero_le_one, rfl⟩),
        T.arc_zero_mem_sphere i⟩
    · exact ⟨Or.inl (mem_iUnion.2 ⟨i, 1, right_mem_Icc.2 zero_le_one, rfl⟩),
        T.arc_one_mem_sphere i⟩

/-- A tangle with `k` arcs has exactly `2 k` boundary points. -/
theorem ncard_carrier_inter_sphere (T : BallTangle c r) :
    (T.carrier ∩ sphere c r).ncard = 2 * T.arcs := by
  have hinj : Function.Injective fun q : Fin T.arcs × Bool => T.arc q.1 (if q.2 then 1 else 0) := by
    rintro ⟨i, b⟩ ⟨i', b'⟩ h
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hb : ∀ b : Bool, (if b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := fun b => by
      cases b <;> simp
    obtain ⟨hi, ht⟩ := T.arc_injective i i' _ (hb b) _ (hb b') h
    refine Prod.ext hi ?_
    cases b <;> cases b' <;> simp_all
  have hrange : T.carrier ∩ sphere c r =
      range fun q : Fin T.arcs × Bool => T.arc q.1 (if q.2 then 1 else 0) := by
    rw [carrier_inter_sphere]
    ext p
    constructor
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨(i, false), by simp⟩
      · exact ⟨(i, true), by simp⟩
    · rintro ⟨⟨i, b⟩, rfl⟩
      cases b
      · exact ⟨i, Or.inl (by simp)⟩
      · exact ⟨i, Or.inr (by simp)⟩
  rw [hrange, ← image_univ, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_prod,
    Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm]

/-- A tangle meets the sphere transversally: at its start an arc enters the ball. -/
theorem inner_deriv_arc_zero_neg (T : BallTangle c r) (i : Fin T.arcs) :
    inner ℝ (deriv (T.arc i) 0) (T.arc i 0 - c) < 0 :=
  lt_of_le_of_ne
    (inner_hasDerivAt_zero_nonpos (fun _ ht => arc_mem_closedBall T i ht)
      (T.arc_zero_mem_sphere i)
      (((T.arc_contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt))
    (T.arc_zero_transverse i)

/-- A tangle meets the sphere transversally: at its end an arc leaves the ball. -/
theorem inner_deriv_arc_one_pos (T : BallTangle c r) (i : Fin T.arcs) :
    0 < inner ℝ (deriv (T.arc i) 1) (T.arc i 1 - c) :=
  lt_of_le_of_ne
    (inner_hasDerivAt_one_nonneg (fun _ ht => arc_mem_closedBall T i ht)
      (T.arc_one_mem_sphere i)
      (((T.arc_contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt))
    (T.arc_one_transverse i).symm

/-- What is left of a tangle when its closed components are removed, the union of its arcs, is
compact: the closed components are unions of connected components of the tangle. -/
theorem isCompact_carrier_diff_circles (T : BallTangle c r) :
    IsCompact (T.carrier \ ⋃ j, range (T.circle j)) := by
  have h : T.carrier \ ⋃ j, range (T.circle j) = ⋃ i, T.arc i '' Icc (0 : ℝ) 1 := by
    ext p
    constructor
    · rintro ⟨hp | hp, hn⟩
      · exact hp
      · exact absurd hp hn
    · intro hp
      refine ⟨Or.inl hp, fun hq => ?_⟩
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      obtain ⟨j, t', h'⟩ := mem_iUnion.1 hq
      exact T.arc_ne_circle i j t ht t' h'.symm
  rw [h]
  exact isCompact_iUnion fun i => isCompact_Icc.image (T.arc_contDiff i).continuous

/-- In a ball of radius at most zero the only tangle is the empty one. -/
theorem arcs_eq_zero_of_nonpos (hr : r ≤ 0) (T : BallTangle c r) :
    T.arcs = 0 ∧ T.circles = 0 := by
  have hball : ball c r = ∅ := ball_eq_empty.2 hr
  constructor
  · by_contra h
    have := T.arc_mem_ball ⟨0, Nat.pos_of_ne_zero h⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [hball] at this
    exact this
  · by_contra h
    have := T.circle_mem_ball ⟨0, Nat.pos_of_ne_zero h⟩ 0
    rw [hball] at this
    exact this

/-! ### Examples -/

/-- The empty tangle. -/
def emptyTangle (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) : BallTangle c r where
  arcs := 0
  circles := 0
  arc := fun i => i.elim0
  circle := fun j => j.elim0
  arc_contDiff := fun i => i.elim0
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun i => i.elim0
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective := fun i => i.elim0
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun i => i.elim0
  arc_mem_ball := fun i => i.elim0
  circle_mem_ball := fun j => j.elim0
  arc_zero_mem_sphere := fun i => i.elim0
  arc_one_mem_sphere := fun i => i.elim0
  arc_zero_transverse := fun i => i.elim0
  arc_one_transverse := fun i => i.elim0

/-- The empty tangle has no points. -/
theorem emptyTangle_carrier (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    (emptyTangle c r).carrier = ∅ := by
  simp [BallTangle.carrier, emptyTangle]

/-- A diameter of a ball, in the direction of the unit vector `v`, is a tangle with one arc. -/
noncomputable def chordTangle (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) : BallTangle c r where
  arcs := 1
  circles := 0
  arc := fun _ => chord c r v
  circle := fun j => j.elim0
  arc_contDiff := fun _ => contDiff_chord
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun _ t _ => by
    rw [deriv_chord]
    exact smul_ne_zero (by positivity) (fun h => by simp [h] at hv)
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective := fun i i' t _ t' _ h => ⟨Subsingleton.elim i i', chord_injective hr hv h⟩
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun _ j => j.elim0
  arc_mem_ball := fun _ _ ht => chord_mem_ball hr hv ht
  circle_mem_ball := fun j => j.elim0
  arc_zero_mem_sphere := fun _ => chord_zero_mem_sphere hr hv
  arc_one_mem_sphere := fun _ => chord_one_mem_sphere hr hv
  arc_zero_transverse := fun _ => by
    rw [inner_deriv_chord_zero hv]
    exact neg_ne_zero.2 (by positivity)
  arc_one_transverse := fun _ => by
    rw [inner_deriv_chord_one hv]
    positivity

/-- The points of the diameter tangle are those of the segment between its two ends. -/
theorem chordTangle_carrier (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) :
    (chordTangle c hr hv).carrier = segment ℝ (c - r • v) (c + r • v) := by
  have h : chord c r v = fun t => (c - r • v) + t • ((c + r • v) - (c - r • v)) := by
    funext t
    simp only [chord]
    module
  simp only [BallTangle.carrier, chordTangle, iUnion_const, iUnion_of_empty, union_empty]
  rw [segment_eq_image', h]

/-- The first diameter of the unit ball together with the circle of radius `1 / 2` around it: a
tangle with a component without boundary. -/
noncomputable def axisRingTangle : BallTangle (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  arcs := 1
  circles := 1
  arc := fun _ => chord 0 1 (vec 1 0 0)
  circle := fun _ => ring (1 / 2)
  arc_contDiff := fun _ => contDiff_chord
  circle_contDiff := fun _ => contDiff_ring _
  circle_periodic := fun _ => ring_periodic _
  arc_deriv_ne_zero := fun _ t _ => by
    rw [deriv_chord, smul_vec, ← vec_zero, Ne, vec_eq_iff]
    norm_num
  circle_deriv_ne_zero := fun _ t => deriv_ring_ne_zero (by norm_num) t
  arc_injective := fun i i' t _ t' _ h =>
    ⟨Subsingleton.elim i i', chord_injective one_pos norm_vec_one_zero_zero h⟩
  circle_injective := fun j j' t ht t' ht' h =>
    ⟨Subsingleton.elim j j', ring_injOn (by norm_num) ht ht' h⟩
  arc_ne_circle := fun _ _ t _ t' h => by
    rw [chord_zero_one_vec, ring, vec_eq_iff] at h
    have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * t')
    nlinarith [h.2.1, h.2.2]
  arc_mem_ball := fun _ _ ht => chord_mem_ball one_pos norm_vec_one_zero_zero ht
  circle_mem_ball := fun _ t => ring_mem_ball (by rw [abs_of_pos] <;> norm_num) t
  arc_zero_mem_sphere := fun _ => chord_zero_mem_sphere one_pos norm_vec_one_zero_zero
  arc_one_mem_sphere := fun _ => chord_one_mem_sphere one_pos norm_vec_one_zero_zero
  arc_zero_transverse := fun _ => by
    rw [inner_deriv_chord_zero norm_vec_one_zero_zero]
    norm_num
  arc_one_transverse := fun _ => by
    rw [inner_deriv_chord_one norm_vec_one_zero_zero]
    norm_num

/-- The circle is part of the tangle. -/
theorem range_ring_subset_axisRingTangle : range (ring (1 / 2)) ⊆ axisRingTangle.carrier :=
  fun _ hp => Or.inr (mem_iUnion.2 ⟨⟨0, one_pos⟩, hp⟩)

/-- The boundary of the diameter with a circle around it consists of the two ends of the
diameter: the closed component has no boundary. -/
theorem axisRingTangle_inter_sphere :
    axisRingTangle.carrier ∩ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =
      {vec (-1) 0 0, vec 1 0 0} := by
  rw [carrier_inter_sphere]
  ext p
  simp only [axisRingTangle, chord_zero_one_vec, mem_ofPred_eq, mem_insert_iff,
    mem_singleton_iff, exists_const]
  norm_num

/-- The swirl, a diameter of the unit ball whose middle part is turned by a quarter turn, is a
tangle with one arc. -/
noncomputable def swirlTangle : BallTangle (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  arcs := 1
  circles := 0
  arc := fun _ => swirl
  circle := fun j => j.elim0
  arc_contDiff := fun _ => contDiff_swirl
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun _ t _ => deriv_swirl_ne_zero t
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective := fun i i' t _ t' _ h => ⟨Subsingleton.elim i i', swirl_injective h⟩
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun _ j => j.elim0
  arc_mem_ball := fun _ t ht => by
    rw [mem_ball, dist_swirl]
    exact chord_mem_ball one_pos norm_vec_one_zero_zero ht
  circle_mem_ball := fun j => j.elim0
  arc_zero_mem_sphere := fun _ => by
    rw [mem_sphere, dist_swirl]
    exact chord_zero_mem_sphere one_pos norm_vec_one_zero_zero
  arc_one_mem_sphere := fun _ => by
    rw [mem_sphere, dist_swirl]
    exact chord_one_mem_sphere one_pos norm_vec_one_zero_zero
  arc_zero_transverse := fun _ => by
    rw [deriv_swirl_zero, swirl_eq_chord (by norm_num),
      inner_deriv_chord_zero norm_vec_one_zero_zero]
    norm_num
  arc_one_transverse := fun _ => by
    rw [deriv_swirl_one, swirl_eq_chord (by norm_num),
      inner_deriv_chord_one norm_vec_one_zero_zero]
    norm_num

/-- Two parallel chords of the ball of radius `5` about the origin, at the heights `3` and `-3`
in its equatorial disc: a tangle with two arcs. -/
noncomputable def parallelTangle : BallTangle (0 : EuclideanSpace ℝ (Fin 3)) 5 where
  arcs := 2
  circles := 0
  arc := fun i => chord (vec 0 (if i = 0 then 3 else -3) 0) 4 (vec 1 0 0)
  circle := fun j => j.elim0
  arc_contDiff := fun _ => contDiff_chord
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun _ t _ => by
    rw [deriv_chord, smul_vec, ← vec_zero, Ne, vec_eq_iff]
    norm_num
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective := fun i i' t _ t' _ h => by
    rw [chord_vec, chord_vec, vec_eq_iff] at h
    obtain ⟨h1, h2, -⟩ := h
    refine ⟨?_, by linarith⟩
    fin_cases i <;> fin_cases i' <;> simp_all <;> norm_num at h2
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun _ j => j.elim0
  arc_mem_ball := fun i t ht => by
    have hi : ((if i = 0 then 3 else -3 : ℝ)) ^ 2 = 9 := by split_ifs <;> norm_num
    rw [mem_ball]
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [dist_chord_vec_sq, hi]
    nlinarith [ht.1, ht.2]
  circle_mem_ball := fun j => j.elim0
  arc_zero_mem_sphere := fun i => by
    have hi : ((if i = 0 then 3 else -3 : ℝ)) ^ 2 = 9 := by split_ifs <;> norm_num
    rw [mem_sphere]
    refine (sq_eq_sq₀ dist_nonneg (by norm_num)).1 ?_
    rw [dist_chord_vec_sq, hi]
    norm_num
  arc_one_mem_sphere := fun i => by
    have hi : ((if i = 0 then 3 else -3 : ℝ)) ^ 2 = 9 := by split_ifs <;> norm_num
    rw [mem_sphere]
    refine (sq_eq_sq₀ dist_nonneg (by norm_num)).1 ?_
    rw [dist_chord_vec_sq, hi]
    norm_num
  arc_zero_transverse := fun i => by
    rw [deriv_chord, chord_vec, smul_vec, sub_zero, inner_vec]
    norm_num
  arc_one_transverse := fun i => by
    rw [deriv_chord, chord_vec, smul_vec, sub_zero, inner_vec]
    norm_num

/-- The two parallel chords have four boundary points. -/
theorem parallelTangle_ncard_inter_sphere :
    (parallelTangle.carrier ∩ sphere (0 : EuclideanSpace ℝ (Fin 3)) 5).ncard = 4 :=
  ncard_carrier_inter_sphere parallelTangle

/-! ### Sets that are not tangles -/

/-- A great circle of the unit sphere is not a tangle in the unit ball: it lies in the sphere. -/
theorem not_exists_carrier_eq_ring_one :
    ¬ ∃ T : BallTangle (0 : EuclideanSpace ℝ (Fin 3)) 1, T.carrier = range (ring 1) := by
  rintro ⟨T, hT⟩
  have hfin : (T.carrier ∩ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).Finite := by
    rw [carrier_inter_sphere]
    refine ((finite_range fun i => T.arc i 0).union (finite_range fun i => T.arc i 1)).subset ?_
    rintro p ⟨i, rfl | rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
  have hsub : range (ring 1) ⊆ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rintro _ ⟨t, rfl⟩
    have h := dist_ring_sq 1 t
    have h0 := dist_nonneg (x := ring 1 t) (y := 0)
    rw [mem_sphere]
    nlinarith
  rw [hT, inter_eq_left.2 hsub] at hfin
  exact ((Ico_infinite (zero_lt_one' ℝ)).image (ring_injOn one_ne_zero)).mono
    (image_subset_range _ _) hfin

/-- A radius of a ball is not a tangle in the ball: one of its ends is not on the sphere. -/
theorem not_exists_carrier_eq_radius (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) :
    ¬ ∃ T : BallTangle c r, T.carrier = segment ℝ c (c + r • v) := by
  rintro ⟨T, hT⟩
  have h := ncard_carrier_inter_sphere T
  have hs : segment ℝ c (c + r • v) ∩ sphere c r = {c + r • v} := by
    ext p
    constructor
    · rintro ⟨hp, hps⟩
      rw [segment_eq_image'] at hp
      obtain ⟨θ, hθ, rfl⟩ := hp
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, add_sub_cancel_left, norm_smul,
        norm_smul, hv, mul_one, Real.norm_of_nonneg hθ.1, Real.norm_of_nonneg hr.le] at hps
      have hθ1 : θ = 1 := by
        have : θ * r = 1 * r := by rw [hps, one_mul]
        exact mul_right_cancel₀ hr.ne' this
      simp [hθ1]
    · rintro rfl
      refine ⟨right_mem_segment ℝ c _, ?_⟩
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one,
        Real.norm_of_nonneg hr.le]
  rw [hT, hs, ncard_singleton] at h
  omega

/-- A curve with a cusp is not a tangle in the unit ball, although it is the image of a smooth
injective curve that meets the unit sphere transversally in its two ends: a tangle is a
submanifold, and no parametrisation of the curve is an immersion at the cusp. -/
theorem not_exists_carrier_eq_cusp :
    ¬ ∃ T : BallTangle (0 : EuclideanSpace ℝ (Fin 3)) 1, T.carrier = cusp '' Icc (0 : ℝ) 1 := by
  rintro ⟨T, hT⟩
  have hC : ∀ p ∈ T.carrier, 0 ≤ p 0 ∧ p 1 ^ 2 = 80 / 27 * p 0 ^ 3 ∧ p 2 = 0 := by
    intro p hp
    rw [hT] at hp
    obtain ⟨t, -, rfl⟩ := hp
    exact cusp_mem_cubic t
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ T.carrier := by
    rw [hT, ← cusp_half]
    exact mem_image_of_mem cusp ⟨by norm_num, by norm_num⟩
  rcases h0 with h0 | h0
  · obtain ⟨i, t₀, ht₀, e⟩ := mem_iUnion.1 h0
    have hne : ∀ p ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, p ≠ 0 := fun p hp hp0 => by
      rw [hp0, mem_sphere, dist_self] at hp
      exact zero_ne_one hp
    have h00 : t₀ ≠ 0 := fun h => hne _ (T.arc_zero_mem_sphere i) (h ▸ e)
    have h01 : t₀ ≠ 1 := fun h => hne _ (T.arc_one_mem_sphere i) (h ▸ e)
    have hnhds : Icc (0 : ℝ) 1 ∈ nhds t₀ :=
      Icc_mem_nhds (lt_of_le_of_ne ht₀.1 (Ne.symm h00)) (lt_of_le_of_ne ht₀.2 h01)
    refine T.arc_deriv_ne_zero i t₀ ht₀ (deriv_eq_zero_of_mem_cubic
      ((T.arc_contDiff i).differentiable (by simp)).differentiableAt e ?_)
    filter_upwards [hnhds] with t ht
    exact hC _ (Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩))
  · obtain ⟨j, t₀, e⟩ := mem_iUnion.1 h0
    exact T.circle_deriv_ne_zero j t₀ (deriv_eq_zero_of_mem_cubic
      ((T.circle_contDiff j).differentiable (by simp)).differentiableAt e
      (Filter.Eventually.of_forall fun t => hC _ (Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩))))

/-! ### Isotopy -/

variable {T T' T'' : BallTangle c r}

/-- A tangent vector of a tangle is attached to a point of the tangle. -/
theorem fst_mem_carrier_of_mem_tangents {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ T.tangents) : q.1 ∈ T.carrier := by
  rcases hq with ⟨i, t, ht, a, -, rfl⟩ | ⟨j, t, a, -, rfl⟩
  · exact Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
  · exact Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩)

/-- A tangle with a tangent vector lies in a ball of positive radius. -/
theorem radius_pos_of_mem_tangents {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ T.tangents) : 0 < r := by
  by_contra hr
  obtain ⟨ha, hc⟩ := arcs_eq_zero_of_nonpos (not_lt.1 hr) T
  rcases hq with ⟨i, -⟩ | ⟨j, -⟩
  · exact (ha ▸ i).elim0
  · exact (hc ▸ j).elim0

/-- Tangles with the same points and the same oriented tangent directions are isotopic: the
numbering of the components and the choice of their parametrisations do not matter. -/
theorem isotopic_of_carrier_eq_of_tangents_eq (h₁ : T.carrier = T'.carrier)
    (h₂ : T.tangents = T'.tangents) : T.Isotopic T' := by
  refine ⟨Prod.fst, contDiff_fst.contDiffOn, fun u _ => ⟨contDiff_id.contDiffOn, fun x hx => hx,
    id, contDiff_id.contDiffOn, fun x hx => hx, fun x _ => rfl, fun x _ => rfl⟩, fun x _ => rfl,
    fun u _ x _ => rfl, ?_, fun q hq => ?_⟩
  · rw [← h₁]
    exact image_id _
  · have hqc : q.1 ∈ closedBall c r :=
      carrier_subset_closedBall T (fst_mem_carrier_of_mem_tangents hq)
    have hid : (fun x : EuclideanSpace ℝ (Fin 3) => (x, (1 : ℝ)).1) = id := rfl
    rw [hid, fderivWithin_id (uniqueDiffWithinAt_closedBall (radius_pos_of_mem_tangents hq) hqc)]
    exact h₂ ▸ hq

/-- Every tangle is isotopic to itself. -/
theorem isotopic_refl (T : BallTangle c r) : T.Isotopic T :=
  isotopic_of_carrier_eq_of_tangents_eq rfl rfl

/-- The composite of two diffeomorphisms of the ball is a diffeomorphism of the ball. -/
theorem isBallDiffeomorphism_comp {h h' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hh : IsBallDiffeomorphism c r h) (hh' : IsBallDiffeomorphism c r h') :
    IsBallDiffeomorphism c r (h' ∘ h) := by
  obtain ⟨h1, h2, g, h3, h4, h5, h6⟩ := hh
  obtain ⟨h1', h2', g', h3', h4', h5', h6'⟩ := hh'
  refine ⟨h1'.comp h1 h2, h2'.comp h2, g ∘ g', h3.comp h3' h4', h4.comp h4', fun x hx => ?_,
    fun x hx => ?_⟩
  · show g (g' (h' (h x))) = x
    rw [h5' (h2 hx), h5 hx]
  · show h' (h (g (g' x))) = x
    rw [h6 (h4' hx), h6' hx]

/-- A diffeomorphism of the ball is injective on the ball. -/
theorem injOn_of_isBallDiffeomorphism {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hh : IsBallDiffeomorphism c r h) : InjOn h (closedBall c r) := by
  obtain ⟨-, -, g, -, -, h5, -⟩ := hh
  exact h5.injOn

/-- A diffeomorphism of the ball does not identify two points of a tangle in the ball. -/
theorem injOn_carrier_of_isBallDiffeomorphism (T : BallTangle c r)
    {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hh : IsBallDiffeomorphism c r h) : InjOn h T.carrier :=
  (injOn_of_isBallDiffeomorphism hh).mono (carrier_subset_closedBall T)

/-- A diffeomorphism of the ball maps the ball onto itself. -/
theorem image_closedBall_of_isBallDiffeomorphism
    {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hh : IsBallDiffeomorphism c r h) : h '' closedBall c r = closedBall c r := by
  obtain ⟨-, h2, g, -, h4, -, h6⟩ := hh
  exact Subset.antisymm h2.image_subset fun y hy => ⟨g y, h4 hy, h6 hy⟩

/-- A diffeomorphism of the ball maps the sphere onto itself, and so the open ball onto itself:
it is a diffeomorphism of a manifold with boundary. -/
theorem image_sphere_of_isBallDiffeomorphism
    {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hh : IsBallDiffeomorphism c r h) : h '' sphere c r = sphere c r := by
  obtain ⟨h1, h2, g, h3, h4, h5, h6⟩ := hh
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_sphere_of_leftInvOn h1 h2 h3 h4 h5 hx
  · exact ⟨g y, mem_sphere_of_leftInvOn h3 h4 h1 h2 h6 hy, h6 (sphere_subset_closedBall hy)⟩

/-- Isotopy of tangles is transitive. -/
theorem isotopic_trans (h : T.Isotopic T') (h' : T'.Isotopic T'') : T.Isotopic T'' := by
  obtain ⟨H, hH, hd, h0, hs, hc, ht⟩ := h
  obtain ⟨H', hH', hd', h0', hs', hc', ht'⟩ := h'
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨fun p => H' (H p, p.2), ?_, fun u hu => isBallDiffeomorphism_comp (hd u hu) (hd' u hu),
    fun x hx => ?_, fun u hu x hx => ?_, ?_, fun q hq => ?_⟩
  · refine hH'.comp (hH.prodMk contDiff_snd.contDiffOn) ?_
    rintro ⟨x, u⟩ ⟨hx, hu⟩
    exact ⟨(hd u hu).2.1 hx, hu⟩
  · show H' (H (x, 0), 0) = x
    rw [h0 x hx, h0' x hx]
  · show H' (H (x, u), u) = x
    rw [hs u hu x hx, hs' u hu x hx]
  · show (fun x => H' (H (x, 1), 1)) '' T.carrier = T''.carrier
    rw [← hc', ← hc, image_image]
  · have hqc : q.1 ∈ closedBall c r :=
      carrier_subset_closedBall T (fst_mem_carrier_of_mem_tangents hq)
    have hchain : fderivWithin ℝ ((fun y => H' (y, 1)) ∘ fun x => H (x, 1)) (closedBall c r) q.1 =
        (fderivWithin ℝ (fun y => H' (y, 1)) (closedBall c r) (H (q.1, 1))).comp
          (fderivWithin ℝ (fun x => H (x, 1)) (closedBall c r) q.1) :=
      fderivWithin_comp q.1
        ((hd' 1 h11).1.differentiableOn (by simp) _ ((hd 1 h11).2.1 hqc))
        ((hd 1 h11).1.differentiableOn (by simp) _ hqc) (hd 1 h11).2.1
        (uniqueDiffWithinAt_closedBall (radius_pos_of_mem_tangents hq) hqc)
    show (H' (H (q.1, 1), 1), fderivWithin ℝ ((fun y => H' (y, 1)) ∘ fun x => H (x, 1))
      (closedBall c r) q.1 q.2) ∈ T''.tangents
    rw [hchain]
    exact ht' _ (ht q hq)

/-- Every point of a tangle carries a tangent vector in the direction of the orientation. -/
theorem exists_mem_tangents {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ T.carrier) :
    ∃ w, (p, w) ∈ T.tangents := by
  rcases hp with hp | hp
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    exact ⟨_, Or.inl ⟨i, t, ht, 1, one_pos, by rw [one_smul]⟩⟩
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    exact ⟨_, Or.inr ⟨j, t, 1, one_pos, by rw [one_smul]⟩⟩

/-- A positive multiple of a tangent vector in the direction of the orientation is one. -/
theorem smul_mem_tangents {p w : EuclideanSpace ℝ (Fin 3)} {a : ℝ} (ha : 0 < a)
    (h : (p, w) ∈ T.tangents) : (p, a • w) ∈ T.tangents := by
  rcases h with ⟨i, t, ht, b, hb, e⟩ | ⟨j, t, b, hb, e⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact Or.inl ⟨i, t, ht, a * b, mul_pos ha hb, by rw [smul_smul]⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact Or.inr ⟨j, t, a * b, mul_pos ha hb, by rw [smul_smul]⟩

/-- The velocity of a closed component at a parameter is its velocity at the fractional part of
the parameter. -/
theorem deriv_circle_fract (T : BallTangle c r) (j : Fin T.circles) (t : ℝ) :
    deriv (T.circle j) (Int.fract t) = deriv (T.circle j) t := by
  have h : (fun x => T.circle j (x - ⌊t⌋)) = T.circle j := by
    funext x
    have := (T.circle_periodic j).sub_int_mul_eq (x := x) ⌊t⌋
    rwa [mul_one] at this
  have h2 := deriv_comp_sub_const (f := T.circle j) (a := (⌊t⌋ : ℝ)) (x := t)
  rw [h] at h2
  rw [h2, Int.fract]

/-- A closed component takes at a parameter the value that it takes at the fractional part of
the parameter. -/
theorem circle_fract (T : BallTangle c r) (j : Fin T.circles) (t : ℝ) :
    T.circle j (Int.fract t) = T.circle j t := by
  have := (T.circle_periodic j).sub_int_mul_eq (x := t) ⌊t⌋
  rwa [mul_one] at this

/-- The orientation of a tangle is well defined: two tangent vectors at one point in the
direction of the orientation are positive multiples of each other. -/
theorem exists_smul_eq_of_mem_tangents {p w₁ w₂ : EuclideanSpace ℝ (Fin 3)}
    (h₁ : (p, w₁) ∈ T.tangents) (h₂ : (p, w₂) ∈ T.tangents) : ∃ a : ℝ, 0 < a ∧ w₂ = a • w₁ := by
  rcases h₁ with ⟨i, t, ht, a, ha, e⟩ | ⟨j, t, a, ha, e⟩ <;>
    rcases h₂ with ⟨i', t', ht', a', ha', e'⟩ | ⟨j', t', a', ha', e'⟩
  · obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    obtain ⟨e1', rfl⟩ := Prod.mk.inj e'
    obtain ⟨rfl, rfl⟩ := T.arc_injective i i' t ht t' ht' (e1.symm.trans e1')
    exact ⟨a' / a, div_pos ha' ha, by rw [smul_smul, div_mul_cancel₀ _ ha.ne']⟩
  · obtain ⟨e1, -⟩ := Prod.mk.inj e
    obtain ⟨e1', -⟩ := Prod.mk.inj e'
    exact absurd (e1.symm.trans e1') (T.arc_ne_circle i j' t ht t')
  · obtain ⟨e1, -⟩ := Prod.mk.inj e
    obtain ⟨e1', -⟩ := Prod.mk.inj e'
    exact absurd (e1'.symm.trans e1) (T.arc_ne_circle i' j t' ht' t)
  · obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    obtain ⟨e1', rfl⟩ := Prod.mk.inj e'
    have hf : ∀ x : ℝ, Int.fract x ∈ Ico (0 : ℝ) 1 := fun x =>
      ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
    have e2 : T.circle j (Int.fract t) = T.circle j' (Int.fract t') := by
      rw [circle_fract, circle_fract, ← e1, ← e1']
    obtain ⟨rfl, e3⟩ := T.circle_injective j j' _ (hf t) _ (hf t') e2
    refine ⟨a' / a, div_pos ha' ha, ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ ha.ne', ← deriv_circle_fract T j t, e3, deriv_circle_fract]

/-- The orientation of an arc runs from its start: there the vectors in the direction of the
orientation point into the ball. -/
theorem inner_neg_of_mem_tangents_arc_zero (T : BallTangle c r) (i : Fin T.arcs)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : (T.arc i 0, w) ∈ T.tangents) :
    inner ℝ w (T.arc i 0 - c) < 0 := by
  have h0 : (T.arc i 0, deriv (T.arc i) 0) ∈ T.tangents :=
    Or.inl ⟨i, 0, left_mem_Icc.2 zero_le_one, 1, one_pos, by rw [one_smul]⟩
  obtain ⟨a, ha, rfl⟩ := exists_smul_eq_of_mem_tangents h0 hw
  rw [real_inner_smul_left]
  exact mul_neg_of_pos_of_neg ha (inner_deriv_arc_zero_neg T i)

/-- The orientation of an arc runs to its end: there the vectors in the direction of the
orientation point out of the ball. -/
theorem inner_pos_of_mem_tangents_arc_one (T : BallTangle c r) (i : Fin T.arcs)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : (T.arc i 1, w) ∈ T.tangents) :
    0 < inner ℝ w (T.arc i 1 - c) := by
  have h1 : (T.arc i 1, deriv (T.arc i) 1) ∈ T.tangents :=
    Or.inl ⟨i, 1, right_mem_Icc.2 zero_le_one, 1, one_pos, by rw [one_smul]⟩
  obtain ⟨a, ha, rfl⟩ := exists_smul_eq_of_mem_tangents h1 hw
  rw [real_inner_smul_left]
  exact mul_pos ha (inner_deriv_arc_one_pos T i)

/-- A closed component is oriented by its increasing parameter: at each of its points the
vectors in the direction of the orientation make an acute angle with its velocity. -/
theorem inner_pos_of_mem_tangents_circle (T : BallTangle c r) (j : Fin T.circles) (t : ℝ)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : (T.circle j t, w) ∈ T.tangents) :
    0 < inner ℝ w (deriv (T.circle j) t) := by
  have h0 : (T.circle j t, deriv (T.circle j) t) ∈ T.tangents :=
    Or.inr ⟨j, t, 1, one_pos, by rw [one_smul]⟩
  obtain ⟨a, ha, rfl⟩ := exists_smul_eq_of_mem_tangents h0 hw
  rw [real_inner_smul_left]
  exact mul_pos ha (real_inner_self_pos.2 (T.circle_deriv_ne_zero j t))

/-- Isotopy of tangles is symmetric. -/
theorem isotopic_symm (h : T.Isotopic T') : T'.Isotopic T := by
  obtain ⟨H, hH, hd, h0, hs, hc, ht⟩ := h
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨h1, h2, g, h3, h4, h5, h6⟩ := hd 1 h11
  have hsub : ∀ u ∈ Icc (0 : ℝ) 1, 1 - u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hg : IsBallDiffeomorphism c r g := ⟨h3, h4, fun x => H (x, 1), h1, h2, h6, h5⟩
  have hK : ∀ x ∈ closedBall c r, H (g x, 1 - 1) = g x := fun x hx => by
    rw [sub_self]
    exact h0 _ (h4 hx)
  refine ⟨fun p => H (g p.1, 1 - p.2), ?_,
    fun u hu => isBallDiffeomorphism_comp hg (hd _ (hsub u hu)),
    fun x hx => ?_, fun u hu x hx => ?_, ?_, fun q hq => ?_⟩
  · refine hH.comp ((h3.comp contDiff_fst.contDiffOn fun p hp => hp.1).prodMk
      (contDiff_const.sub contDiff_snd).contDiffOn) ?_
    rintro ⟨x, u⟩ ⟨hx, hu⟩
    exact ⟨h4 hx, hsub u hu⟩
  · show H (g x, 1 - 0) = x
    rw [sub_zero]
    exact h6 hx
  · show H (g x, 1 - u) = x
    have hgx : g x = x := by
      have e : g (H (x, 1)) = x := h5 (sphere_subset_closedBall hx)
      rwa [hs 1 h11 x hx] at e
    rw [hgx]
    exact hs _ (hsub u hu) x hx
  · show (fun x => H (g x, 1 - 1)) '' T'.carrier = T.carrier
    rw [← hc, image_image]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxB := carrier_subset_closedBall T hx
      show H (g (H (x, 1)), 1 - 1) ∈ T.carrier
      rw [hK _ (h2 hxB), h5 hxB]
      exact hx
    · intro hy
      have hyB := carrier_subset_closedBall T hy
      refine ⟨y, hy, ?_⟩
      show H (g (H (y, 1)), 1 - 1) = y
      rw [hK _ (h2 hyB), h5 hyB]
  · have hr := radius_pos_of_mem_tangents hq
    obtain ⟨p', w'⟩ := q
    have hq1 : p' ∈ T'.carrier := fst_mem_carrier_of_mem_tangents hq
    rw [← hc] at hq1
    obtain ⟨p, hp, rfl⟩ := hq1
    have hpB := carrier_subset_closedBall T hp
    obtain ⟨w, hw⟩ := exists_mem_tangents hp
    have hw' : (H (p, 1), fderivWithin ℝ (fun x => H (x, 1)) (closedBall c r) p w) ∈
        T'.tangents := ht _ hw
    obtain ⟨a, ha, e⟩ := exists_smul_eq_of_mem_tangents hw' hq
    have hup := uniqueDiffWithinAt_closedBall hr hpB
    have hchain : fderivWithin ℝ (g ∘ fun x => H (x, 1)) (closedBall c r) p =
        (fderivWithin ℝ g (closedBall c r) (H (p, 1))).comp
          (fderivWithin ℝ (fun x => H (x, 1)) (closedBall c r) p) :=
      fderivWithin_comp p (h3.differentiableOn (by simp) _ (h2 hpB))
        (h1.differentiableOn (by simp) _ hpB) h2 hup
    have hid : fderivWithin ℝ (g ∘ fun x => H (x, 1)) (closedBall c r) p =
        ContinuousLinearMap.id ℝ _ := by
      rw [← fderivWithin_id hup]
      exact fderivWithin_congr (fun x hx => h5 hx) (h5 hpB)
    have hcongr : fderivWithin ℝ (fun x => H (g x, 1 - 1)) (closedBall c r) (H (p, 1)) =
        fderivWithin ℝ g (closedBall c r) (H (p, 1)) :=
      fderivWithin_congr hK (hK _ (h2 hpB))
    have hgw : fderivWithin ℝ g (closedBall c r) (H (p, 1))
        (fderivWithin ℝ (fun x => H (x, 1)) (closedBall c r) p w) = w := by
      have := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L w)
        (hchain.symm.trans hid)
      simpa using this
    have hp1 : H (g (H (p, 1)), 1 - 1) = p := by
      rw [hK _ (h2 hpB)]
      exact h5 hpB
    show (H (g (H (p, 1)), 1 - 1),
      fderivWithin ℝ (fun x => H (g x, 1 - 1)) (closedBall c r) (H (p, 1)) w') ∈ T.tangents
    rw [hcongr, hp1, e, map_smul, hgw]
    exact smul_mem_tangents ha hw

/-- An isotopy fixes the boundary and keeps the orientation: isotopic tangles have the same
starting points of arcs. -/
theorem exists_arc_zero_eq_of_isotopic {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    {T T' : BallTangle c r} (h : T.Isotopic T') (i : Fin T.arcs) :
    ∃ i', T'.arc i' 0 = T.arc i 0 := by
  obtain ⟨H, -, hd, -, hs, hc, ht⟩ := h
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hP : T.arc i 0 ∈ sphere c r := T.arc_zero_mem_sphere i
  have hfix : H (T.arc i 0, 1) = T.arc i 0 := hs 1 h11 _ hP
  have hPT' : T.arc i 0 ∈ T'.carrier ∩ sphere c r := by
    refine ⟨?_, hP⟩
    rw [← hc]
    exact ⟨T.arc i 0, Or.inl (mem_iUnion.2 ⟨i, 0, h01, rfl⟩), hfix⟩
  rw [carrier_inter_sphere] at hPT'
  obtain ⟨i', h' | h'⟩ := hPT'
  · exact ⟨i', h'.symm⟩
  exfalso
  have hq : (T.arc i 0, deriv (T.arc i) 0) ∈ T.tangents :=
    Or.inl ⟨i, 0, h01, 1, one_pos, by rw [one_smul]⟩
  have hD := ((hd 1 h11).1.differentiableOn (by simp) _
    (sphere_subset_closedBall hP)).hasFDerivWithinAt
  have hle := inner_hasFDerivWithinAt_nonpos (hd 1 h11).2.1 hP hfix hD
    (inner_deriv_arc_zero_neg T i)
  rcases ht _ hq with ⟨i'', t, ht', a, ha, heq⟩ | ⟨j, t, a, -, heq⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj heq
    have e3 : T'.arc i'' t = T'.arc i' 1 := by rw [← e1, ← h']; exact hfix
    obtain ⟨rfl, rfl⟩ := T'.arc_injective i'' i' t ht' 1 h11 e3
    have hpos := inner_deriv_arc_one_pos T' i''
    rw [← h'] at hpos
    rw [e2, inner_smul_left] at hle
    simp only [RCLike.conj_to_real] at hle
    nlinarith
  · obtain ⟨e1, -⟩ := Prod.mk.inj heq
    refine T'.arc_ne_circle i' j 1 h11 t ?_
    rw [← e1, ← h']
    exact hfix.symm

/-- An isotopy fixes the boundary: isotopic tangles have the same boundary points. -/
theorem carrier_inter_sphere_eq_of_isotopic (h : T.Isotopic T') :
    T.carrier ∩ sphere c r = T'.carrier ∩ sphere c r := by
  have key : ∀ {T T' : BallTangle c r}, T.Isotopic T' →
      T.carrier ∩ sphere c r ⊆ T'.carrier ∩ sphere c r := by
    rintro T T' ⟨H, -, -, -, hs, hc, -⟩ p ⟨hp, hps⟩
    refine ⟨?_, hps⟩
    rw [← hc]
    exact ⟨p, hp, hs 1 (right_mem_Icc.2 zero_le_one) p hps⟩
  exact (key h).antisymm (key (isotopic_symm h))

/-- Isotopic tangles have the same number of arcs. -/
theorem arcs_eq_of_isotopic (h : T.Isotopic T') : T.arcs = T'.arcs := by
  have e := ncard_carrier_inter_sphere T
  rw [carrier_inter_sphere_eq_of_isotopic h, ncard_carrier_inter_sphere T'] at e
  omega

/-- The two parallel chords are not isotopic to a tangle with one arc. -/
theorem not_isotopic_parallelTangle {T : BallTangle (0 : EuclideanSpace ℝ (Fin 3)) 5}
    (hT : T.arcs = 1) : ¬ parallelTangle.Isotopic T := fun h => by
  have e := arcs_eq_of_isotopic h
  rw [hT] at e
  exact absurd e (by decide)

/-- An isotopy carries arcs to arcs, so isotopy sees more than the boundary: a tangle that is
isotopic to one without closed components has no closed components. -/
theorem circles_eq_zero_of_isotopic (h : T.Isotopic T') (h0 : T.circles = 0) :
    T'.circles = 0 := by
  obtain ⟨H, -, hd, -, hs, hc, -⟩ := h
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  by_contra hne
  have hp : T'.circle ⟨0, Nat.pos_of_ne_zero hne⟩ 0 ∈ T'.carrier :=
    Or.inr (mem_iUnion.2 ⟨_, 0, rfl⟩)
  rw [← hc] at hp
  obtain ⟨x, hx | hx, hxp⟩ := hp
  swap
  · obtain ⟨j, -⟩ := mem_iUnion.1 hx
    exact (h0 ▸ j).elim0
  obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
  have hS : IsPreconnected ((fun x => H (x, 1)) '' (T.arc i '' Icc (0 : ℝ) 1)) := by
    refine (isPreconnected_Icc.image _ (T.arc_contDiff i).continuous.continuousOn).image _
      ((hd 1 h11).1.continuousOn.mono ?_)
    rintro _ ⟨t', ht', rfl⟩
    exact arc_mem_closedBall T i ht'
  have hA : IsClosed (⋃ i', T'.arc i' '' Icc (0 : ℝ) 1) :=
    (isCompact_iUnion fun i' => isCompact_Icc.image (T'.arc_contDiff i').continuous).isClosed
  have hC : IsClosed (⋃ j, range (T'.circle j)) := by
    refine (isCompact_iUnion fun j => ?_).isClosed
    have hr : range (T'.circle j) = T'.circle j '' Icc 0 (0 + 1) :=
      ((T'.circle_periodic j).image_Icc one_pos 0).symm
    rw [hr]
    exact isCompact_Icc.image (T'.circle_contDiff j).continuous
  have hsub : (fun x => H (x, 1)) '' (T.arc i '' Icc (0 : ℝ) 1) ⊆
      (⋃ i', T'.arc i' '' Icc (0 : ℝ) 1) ∪ ⋃ j, range (T'.circle j) := by
    rintro _ ⟨y, hy, rfl⟩
    have hmem : H (y, 1) ∈ T'.carrier := by
      rw [← hc]
      exact ⟨y, Or.inl (mem_iUnion.2 ⟨i, hy⟩), rfl⟩
    exact hmem
  have hstart : T.arc i 0 ∈ T'.carrier ∩ sphere c r := by
    refine ⟨?_, T.arc_zero_mem_sphere i⟩
    rw [← hc]
    exact ⟨T.arc i 0, Or.inl (mem_iUnion.2 ⟨i, 0, h01, rfl⟩),
      hs 1 h11 _ (T.arc_zero_mem_sphere i)⟩
  rw [carrier_inter_sphere] at hstart
  obtain ⟨i', hi'⟩ := hstart
  have hSA : ((fun x => H (x, 1)) '' (T.arc i '' Icc (0 : ℝ) 1) ∩
      ⋃ i', T'.arc i' '' Icc (0 : ℝ) 1).Nonempty := by
    refine ⟨T.arc i 0, ⟨T.arc i 0, ⟨0, h01, rfl⟩, hs 1 h11 _ (T.arc_zero_mem_sphere i)⟩, ?_⟩
    rcases hi' with e | e
    · exact mem_iUnion.2 ⟨i', 0, h01, e.symm⟩
    · exact mem_iUnion.2 ⟨i', 1, h11, e.symm⟩
  have hSC : ((fun x => H (x, 1)) '' (T.arc i '' Icc (0 : ℝ) 1) ∩
      ⋃ j, range (T'.circle j)).Nonempty :=
    ⟨_, ⟨T.arc i t, ⟨t, ht, rfl⟩, hxp⟩, mem_iUnion.2 ⟨_, 0, rfl⟩⟩
  obtain ⟨q, -, hqA, hqC⟩ := isPreconnected_closed_iff.1 hS _ _ hA hC hsub hSA hSC
  obtain ⟨i'', t'', ht'', rfl⟩ := mem_iUnion.1 hqA
  obtain ⟨j, t', e⟩ := mem_iUnion.1 hqC
  exact T'.arc_ne_circle i'' j t'' ht'' t' e.symm

/-- The diameter is not isotopic to the diameter with a circle around it, although the two
tangles have the same boundary points and the same orientation there. -/
theorem not_isotopic_chordTangle_axisRingTangle :
    ¬ (chordTangle 0 one_pos norm_vec_one_zero_zero).Isotopic axisRingTangle := fun h =>
  absurd (circles_eq_zero_of_isotopic h rfl) one_ne_zero

/-- Two diameters of a ball are isotopic, as tangles, only if they are equal: the diameter in
another direction has other ends, and the diameter run backwards has the other orientation. -/
theorem chordTangle_isotopic_iff (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r)
    {v w : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (chordTangle c hr hv).Isotopic (chordTangle c hr hw) ↔ v = w := by
  constructor
  · intro h
    obtain ⟨i', hi'⟩ := exists_arc_zero_eq_of_isotopic h ⟨0, one_pos⟩
    have e : chord c r w 0 = chord c r v 0 := hi'
    simp only [chord, mul_zero, zero_sub, mul_neg, mul_one, neg_smul, add_right_inj,
      neg_inj] at e
    exact (smul_right_injective _ hr.ne' e).symm
  · rintro rfl
    exact isotopic_refl _

/-- The diameter and the swirl are isotopic: the differential rotation that twists the middle of
the ball carries the one onto the other. -/
theorem chordTangle_isotopic_swirlTangle :
    (chordTangle 0 one_pos norm_vec_one_zero_zero).Isotopic swirlTangle := by
  have hs : ∀ u : ℝ, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => spin twistProfile (x, u) :=
    fun u => (contDiff_spin contDiff_twistProfile).comp (contDiff_id.prodMk contDiff_const)
  have hmaps : ∀ u : ℝ, MapsTo (fun x => spin twistProfile (x, u))
      (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (closedBall 0 1) := by
    intro u x hx
    rw [mem_closedBall, dist_zero_right] at hx ⊢
    rwa [norm_spin]
  refine ⟨spin twistProfile, (contDiff_spin contDiff_twistProfile).contDiffOn,
    fun u _ => ⟨(hs u).contDiffOn, hmaps u, fun x => spin twistProfile (x, -u),
      (hs (-u)).contDiffOn, hmaps (-u), fun x _ => spin_neg_spin _ x u, fun x _ => ?_⟩,
    fun x _ => spin_zero _ x, fun u _ x hx => ?_, ?_, ?_⟩
  · have h := spin_neg_spin twistProfile x (-u)
    rwa [neg_neg] at h
  · refine spin_of_eq_zero (twistProfile_of_ge ?_) u
    rw [mem_sphere, dist_zero_right] at hx
    rw [hx]
    norm_num
  · simp only [BallTangle.carrier, chordTangle, swirlTangle, iUnion_const, iUnion_of_empty,
      union_empty]
    rw [image_image]
    rfl
  · rintro q (⟨i, t, ht, a, ha, rfl⟩ | ⟨j, -⟩)
    · refine Or.inl ⟨i, t, ht, a, ha, ?_⟩
      have hmem : chord 0 1 (vec 1 0 0) t ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
        arc_mem_closedBall (chordTangle 0 one_pos norm_vec_one_zero_zero) i ht
      have hdiff : DifferentiableAt ℝ (fun x => spin twistProfile (x, 1))
          (chord 0 1 (vec 1 0 0) t) := ((hs 1).differentiable (by simp)).differentiableAt
      show (swirl t, fderivWithin ℝ (fun x => spin twistProfile (x, 1)) (closedBall 0 1)
        (chord 0 1 (vec 1 0 0) t) (a • deriv (chord 0 1 (vec 1 0 0)) t)) =
        (swirl t, a • deriv swirl t)
      rw [hdiff.fderivWithin (uniqueDiffWithinAt_closedBall one_pos hmem), map_smul, deriv_swirl]
      rfl
    · exact j.elim0

/-- The swirl is not the diameter: it passes through a point off the first coordinate axis.  So
isotopic tangles need not have the same points. -/
theorem swirlTangle_carrier_ne :
    swirlTangle.carrier ≠ (chordTangle 0 one_pos norm_vec_one_zero_zero).carrier := by
  intro h
  have hmem : vec 0 (1 / 4) 0 ∈ swirlTangle.carrier :=
    Or.inl (mem_iUnion.2 ⟨⟨0, one_pos⟩, 5 / 8, ⟨by norm_num, by norm_num⟩, swirl_five_eighths⟩)
  rw [h] at hmem
  rcases hmem with hmem | hmem
  · obtain ⟨i, t, -, ht⟩ := mem_iUnion.1 hmem
    have e : chord 0 1 (vec 1 0 0) t = vec 0 (1 / 4) 0 := ht
    rw [chord_zero_one_vec, vec_eq_iff] at e
    norm_num at e
  · obtain ⟨j, -⟩ := mem_iUnion.1 hmem
    exact j.elim0

/-- The orientation is part of a tangle: the diameter run backwards has the same points as the
diameter, but the two tangles are not isotopic. -/
theorem not_isotopic_chordTangle_neg (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) (hv' : ‖-v‖ = 1) :
    (chordTangle c hr hv').carrier = (chordTangle c hr hv).carrier ∧
      ¬ (chordTangle c hr hv).Isotopic (chordTangle c hr hv') := by
  refine ⟨?_, fun h => ?_⟩
  · rw [chordTangle_carrier, chordTangle_carrier, segment_symm]
    congr 1 <;> module
  · have e : v = -v := (chordTangle_isotopic_iff c hr hv hv').1 h
    have h0 : (2 : ℝ) • v = 0 := by
      rw [two_smul]
      nth_rewrite 2 [e]
      exact add_neg_cancel v
    rw [smul_eq_zero_iff_right two_ne_zero] at h0
    simp [h0] at hv

end Knot.BallTangleSanity
