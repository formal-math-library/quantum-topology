/-
Tests for framed oriented tangles in a ball with inputs and outputs.
-/
import Canon.Knot.BallTangle.Framed
import Canon.Knot.BallTangle.Sanity

/-!
# Tests for framed oriented tangles in a ball

The marked points of a framed tangle are the points where it meets the sphere; there are as many
inputs as outputs, namely as many as arcs, and the orientation enters the ball at the inputs and
leaves it at the outputs.  A framing is nowhere zero and has a normal part that is nowhere zero;
the velocity of a component is not a framing of it.  The examples are a diameter with a constant
and with a twisted framing, a diameter with a framed circle around it, and the three tangles of a
skein triple in one ball with the same four marked points: a crossing, its mirror image and their
smoothing.
-/

namespace Knot.FramedBallTangleSanity

open Set Metric Knot.BallCurve Knot.BallTangleSanity
open scoped ContDiff

variable {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ} {PI PO : Set (EuclideanSpace ℝ (Fin 3))}

/-! ### The marked points -/

/-- Every arc starts at an input. -/
theorem arc_zero_mem (T : FramedBallTangle c r PI PO) (i : Fin T.arcs) : T.arc i 0 ∈ PI :=
  T.range_arc_zero.subset (mem_range_self i)

/-- Every arc ends at an output. -/
theorem arc_one_mem (T : FramedBallTangle c r PI PO) (i : Fin T.arcs) : T.arc i 1 ∈ PO :=
  T.range_arc_one.subset (mem_range_self i)

/-- Every input is the starting point of exactly one arc. -/
theorem existsUnique_arc_zero_eq (T : FramedBallTangle c r PI PO)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ PI) : ∃! i, T.arc i 0 = p := by
  rw [← T.range_arc_zero] at hp
  obtain ⟨i, rfl⟩ := hp
  exact ⟨i, rfl, fun i' h =>
    (T.arc_injective i' i 0 (left_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one) h).1⟩

/-- Every output is the end point of exactly one arc. -/
theorem existsUnique_arc_one_eq (T : FramedBallTangle c r PI PO)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ PO) : ∃! i, T.arc i 1 = p := by
  rw [← T.range_arc_one] at hp
  obtain ⟨i, rfl⟩ := hp
  exact ⟨i, rfl, fun i' h =>
    (T.arc_injective i' i 1 (right_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one) h).1⟩

/-- The inputs lie on the sphere. -/
theorem inputs_subset_sphere (T : FramedBallTangle c r PI PO) : PI ⊆ sphere c r := by
  rw [← T.range_arc_zero]
  rintro _ ⟨i, rfl⟩
  exact T.arc_zero_mem_sphere i

/-- The outputs lie on the sphere. -/
theorem outputs_subset_sphere (T : FramedBallTangle c r PI PO) : PO ⊆ sphere c r := by
  rw [← T.range_arc_one]
  rintro _ ⟨i, rfl⟩
  exact T.arc_one_mem_sphere i

/-- No point is both an input and an output. -/
theorem disjoint_inputs_outputs (T : FramedBallTangle c r PI PO) : Disjoint PI PO := by
  rw [Set.disjoint_left]
  intro p hp hp'
  obtain ⟨i, rfl⟩ := T.range_arc_zero.superset hp
  obtain ⟨i', h⟩ := T.range_arc_one.superset hp'
  exact one_ne_zero
    (T.arc_injective i' i 1 (right_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one) h).2

/-- There are as many inputs as arcs. -/
theorem ncard_inputs (T : FramedBallTangle c r PI PO) : PI.ncard = T.arcs := by
  refine (congrArg Set.ncard T.range_arc_zero).symm.trans ?_
  rw [← image_univ, ncard_image_of_injective, ncard_univ, Nat.card_fin]
  intro i i' h
  exact (T.arc_injective i i' 0 (left_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one) h).1

/-- There are as many outputs as arcs. -/
theorem ncard_outputs (T : FramedBallTangle c r PI PO) : PO.ncard = T.arcs := by
  refine (congrArg Set.ncard T.range_arc_one).symm.trans ?_
  rw [← image_univ, ncard_image_of_injective, ncard_univ, Nat.card_fin]
  intro i i' h
  exact (T.arc_injective i i' 1 (right_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one) h).1

/-- The tangle meets the sphere exactly in the marked points. -/
theorem carrier_inter_sphere_eq (T : FramedBallTangle c r PI PO) :
    T.carrier ∩ sphere c r = PI ∪ PO := by
  rw [carrier_inter_sphere]
  ext p
  constructor
  · rintro ⟨i, rfl | rfl⟩
    · exact Or.inl (arc_zero_mem T i)
    · exact Or.inr (arc_one_mem T i)
  · rintro (hp | hp)
    · obtain ⟨i, rfl⟩ := T.range_arc_zero.superset hp
      exact ⟨i, Or.inl rfl⟩
    · obtain ⟨i, rfl⟩ := T.range_arc_one.superset hp
      exact ⟨i, Or.inr rfl⟩

/-- With `n` arcs there are `2 n` marked points. -/
theorem ncard_marked (T : FramedBallTangle c r PI PO) : (PI ∪ PO).ncard = 2 * T.arcs := by
  rw [← carrier_inter_sphere_eq T]
  exact ncard_carrier_inter_sphere T.toBallTangle

/-- At an input the orientation of the tangle points into the ball. -/
theorem inner_neg_of_mem_inputs (T : FramedBallTangle c r PI PO)
    {p w : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ PI) (hw : (p, w) ∈ T.tangents) :
    inner ℝ w (p - c) < 0 := by
  rw [← T.range_arc_zero] at hp
  obtain ⟨i, rfl⟩ := hp
  exact inner_neg_of_mem_tangents_arc_zero T.toBallTangle i hw

/-- At an output the orientation of the tangle points out of the ball. -/
theorem inner_pos_of_mem_outputs (T : FramedBallTangle c r PI PO)
    {p w : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ PO) (hw : (p, w) ∈ T.tangents) :
    0 < inner ℝ w (p - c) := by
  rw [← T.range_arc_one] at hp
  obtain ⟨i, rfl⟩ := hp
  exact inner_pos_of_mem_tangents_arc_one T.toBallTangle i hw

/-- There is no framed tangle when a marked point is not on the sphere. -/
theorem isEmpty_of_not_subset_sphere (h : ¬ PI ∪ PO ⊆ sphere c r) :
    IsEmpty (FramedBallTangle c r PI PO) :=
  ⟨fun T => h (union_subset (inputs_subset_sphere T) (outputs_subset_sphere T))⟩

/-- There is no framed tangle when the numbers of inputs and of outputs differ. -/
theorem isEmpty_of_ncard_ne (h : PI.ncard ≠ PO.ncard) : IsEmpty (FramedBallTangle c r PI PO) :=
  ⟨fun T => h ((ncard_inputs T).trans (ncard_outputs T).symm)⟩

/-- In a ball of radius at most zero, which has no interior, the only framed tangle is the empty
one: it has no arcs and no closed components, and there are no marked points. -/
theorem eq_empty_of_nonpos (hr : r ≤ 0) (T : FramedBallTangle c r PI PO) :
    T.arcs = 0 ∧ T.circles = 0 ∧ PI = ∅ ∧ PO = ∅ := by
  obtain ⟨ha, hc⟩ := arcs_eq_zero_of_nonpos hr T.toBallTangle
  have hI : IsEmpty (Fin T.arcs) := by
    rw [ha]
    infer_instance
  exact ⟨ha, hc, T.range_arc_zero.symm.trans (range_eq_empty _),
    T.range_arc_one.symm.trans (range_eq_empty _)⟩

/-! ### The framing -/

/-- The framing of an arc vanishes nowhere. -/
theorem arcFrame_ne_zero (T : FramedBallTangle c r PI PO) (i : Fin T.arcs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : T.arcFrame i t ≠ 0 := fun h => by
  have := T.arcFrame_ne_smul i t ht 0
  rw [zero_smul] at this
  exact this h

/-- The framing of a closed component vanishes nowhere. -/
theorem circleFrame_ne_zero (T : FramedBallTangle c r PI PO) (j : Fin T.circles) (t : ℝ) :
    T.circleFrame j t ≠ 0 := fun h => by
  have := T.circleFrame_ne_smul j t 0
  rw [zero_smul] at this
  exact this h

/-- The velocity of an arc is not a framing of it. -/
theorem arcFrame_ne_deriv (T : FramedBallTangle c r PI PO) (i : Fin T.arcs) :
    T.arcFrame i ≠ deriv (T.arc i) := fun h => by
  have := T.arcFrame_ne_smul i 0 (left_mem_Icc.2 zero_le_one) 1
  rw [one_smul, h] at this
  exact this rfl

/-- The framing is a normal direction: the part of the framing of an arc that is orthogonal to
the arc vanishes nowhere. -/
theorem arcFrame_sub_ne_zero (T : FramedBallTangle c r PI PO) (i : Fin T.arcs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    T.arcFrame i t - (inner ℝ (deriv (T.arc i) t) (T.arcFrame i t) / ‖deriv (T.arc i) t‖ ^ 2) •
      deriv (T.arc i) t ≠ 0 := fun h =>
  T.arcFrame_ne_smul i t ht _ (sub_eq_zero.1 h)

/-- The part of the framing of a closed component that is orthogonal to the component vanishes
nowhere. -/
theorem circleFrame_sub_ne_zero (T : FramedBallTangle c r PI PO) (j : Fin T.circles) (t : ℝ) :
    T.circleFrame j t -
      (inner ℝ (deriv (T.circle j) t) (T.circleFrame j t) / ‖deriv (T.circle j) t‖ ^ 2) •
        deriv (T.circle j) t ≠ 0 := fun h =>
  T.circleFrame_ne_smul j t _ (sub_eq_zero.1 h)

/-- The framing of a closed component is a field of vectors on the component: parameters that
give the same point of the component give the same vector. -/
theorem circleFrame_eq_of_circle_eq (T : FramedBallTangle c r PI PO) (j : Fin T.circles)
    {t t' : ℝ} (h : T.circle j t = T.circle j t') : T.circleFrame j t = T.circleFrame j t' := by
  have hf : ∀ s : ℝ, T.circleFrame j (Int.fract s) = T.circleFrame j s := fun s => by
    have := (T.circleFrame_periodic j).sub_int_mul_eq (x := s) ⌊s⌋
    rwa [mul_one] at this
  have e : Int.fract t = Int.fract t' :=
    (T.circle_injective j j _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ _
      ⟨Int.fract_nonneg t', Int.fract_lt_one t'⟩
      (by rw [circle_fract T.toBallTangle, circle_fract T.toBallTangle]; exact h)).2
  rw [← hf t, ← hf t', e]

/-- The velocity and the framing of an arc span a plane at every point of the arc. -/
theorem linearIndependent_deriv_arcFrame (T : FramedBallTangle c r PI PO) (i : Fin T.arcs)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (T.arc i) t, T.arcFrame i t] := by
  rw [LinearIndependent.pair_iff' (T.arc_deriv_ne_zero i t ht)]
  exact fun a h => T.arcFrame_ne_smul i t ht a h.symm

/-! ### Examples -/

/-- A diameter of a ball, framed by a constant vector `w` that is not a multiple of its direction
`v`: a framed tangle with one input and one output. -/
noncomputable def framedChord (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r)
    {v w : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) (hw : ∀ a : ℝ, w ≠ a • v) :
    FramedBallTangle c r {chord c r v 0} {chord c r v 1} where
  toBallTangle := chordTangle c hr hv
  range_arc_zero := show range (fun _ : Fin 1 => chord c r v 0) = _ from range_const
  range_arc_one := show range (fun _ : Fin 1 => chord c r v 1) = _ from range_const
  arcFrame := fun _ _ => w
  circleFrame := fun j => j.elim0
  arcFrame_contDiff := fun _ => contDiff_const
  circleFrame_contDiff := fun j => j.elim0
  circleFrame_periodic := fun j => j.elim0
  arcFrame_ne_smul := fun _ t _ a => by
    show w ≠ a • deriv (chord c r v) t
    rw [deriv_chord, smul_smul]
    exact hw _
  circleFrame_ne_smul := fun j => j.elim0

/-- The first diameter of the unit ball with a framing that makes one full turn around it. -/
noncomputable def twistedChord :
    FramedBallTangle (0 : EuclideanSpace ℝ (Fin 3)) 1 {chord 0 1 (vec 1 0 0) 0}
      {chord 0 1 (vec 1 0 0) 1} where
  toBallTangle := chordTangle 0 one_pos norm_vec_one_zero_zero
  range_arc_zero := show range (fun _ : Fin 1 => chord 0 1 (vec 1 0 0) 0) = _ from range_const
  range_arc_one := show range (fun _ : Fin 1 => chord 0 1 (vec 1 0 0) 1) = _ from range_const
  arcFrame := fun _ => ring 1
  circleFrame := fun j => j.elim0
  arcFrame_contDiff := fun _ => contDiff_ring 1
  circleFrame_contDiff := fun j => j.elim0
  circleFrame_periodic := fun j => j.elim0
  arcFrame_ne_smul := fun _ t _ a => by
    show ring 1 t ≠ a • deriv (chord 0 1 (vec 1 0 0)) t
    rw [deriv_chord, smul_smul, smul_vec, ring, Ne, vec_eq_iff]
    rintro ⟨-, h2, h3⟩
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    simp only [one_mul, mul_zero] at h2 h3
    rw [h2, h3] at this
    norm_num at this
  circleFrame_ne_smul := fun j => j.elim0

/-- The twisted framing turns: it starts in the second coordinate direction and is in the third
coordinate direction after a quarter of the way. -/
theorem twistedChord_arcFrame :
    twistedChord.arcFrame ⟨0, one_pos⟩ 0 = vec 0 1 0 ∧
      twistedChord.arcFrame ⟨0, one_pos⟩ (1 / 4) = vec 0 0 1 := by
  refine ⟨?_, ?_⟩
  · show ring 1 0 = vec 0 1 0
    simp [ring]
  · show ring 1 (1 / 4) = vec 0 0 1
    have h : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
    rw [ring, h, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one]

/-- The first diameter of the unit ball and the circle of radius `1 / 2` around it, the diameter
framed by the third coordinate vector and the circle by the direction of the diameter. -/
noncomputable def framedAxisRing :
    FramedBallTangle (0 : EuclideanSpace ℝ (Fin 3)) 1 {chord 0 1 (vec 1 0 0) 0}
      {chord 0 1 (vec 1 0 0) 1} where
  toBallTangle := axisRingTangle
  range_arc_zero := show range (fun _ : Fin 1 => chord 0 1 (vec 1 0 0) 0) = _ from range_const
  range_arc_one := show range (fun _ : Fin 1 => chord 0 1 (vec 1 0 0) 1) = _ from range_const
  arcFrame := fun _ _ => vec 0 0 1
  circleFrame := fun _ _ => vec 1 0 0
  arcFrame_contDiff := fun _ => contDiff_const
  circleFrame_contDiff := fun _ => contDiff_const
  circleFrame_periodic := fun _ _ => rfl
  arcFrame_ne_smul := fun _ t _ a => by
    show vec 0 0 1 ≠ a • deriv (chord 0 1 (vec 1 0 0)) t
    rw [deriv_chord, smul_smul, smul_vec, Ne, vec_eq_iff]
    norm_num
  circleFrame_ne_smul := fun _ t a => by
    show vec 1 0 0 ≠ a • deriv (ring (1 / 2)) t
    rw [deriv_ring, smul_vec, Ne, vec_eq_iff]
    norm_num

/-- A tangle with a closed component can be framed: the circle is part of the example. -/
theorem framedAxisRing_circles : framedAxisRing.circles = 1 := rfl

/-! ### A skein triple: a crossing, its mirror image and their smoothing -/

/-- Two arcs of the ball of radius `5` about the origin that cross: the first runs from
`(-4, 3, 0)` to `(4, -3, 0)` through `(0, 0, h)`, the second from `(-4, -3, 0)` to `(4, 3, 0)`
through `(0, 0, -h)`. For `h = 1` the first arc passes over the second, for `h = -1` under it. -/
noncomputable def crossTangle (h : ℝ) (hh : h ^ 2 = 1) :
    BallTangle (0 : EuclideanSpace ℝ (Fin 3)) 5 where
  arcs := 2
  circles := 0
  arc := fun i => bridge (if i = 0 then h else -h) (if i = 0 then -3 else 3)
  circle := fun j => j.elim0
  arc_contDiff := fun _ => contDiff_bridge _ _
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun _ t _ => deriv_bridge_ne_zero _ _ t
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective := fun i i' t _ t' _ e => by
    have h0 : h ≠ 0 := fun h0 => by rw [h0] at hh; norm_num at hh
    fin_cases i <;> fin_cases i'
    · exact ⟨rfl, bridge_injective _ _ e⟩
    · exact absurd e (by simpa using bridge_ne_bridge_neg h0 t t')
    · exact absurd e.symm (by simpa using bridge_ne_bridge_neg h0 t' t)
    · exact ⟨rfl, bridge_injective _ _ e⟩
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun _ j => j.elim0
  arc_mem_ball := fun i t ht =>
    bridge_mem_ball (by split_ifs <;> norm_num) (by split_ifs <;> simp [hh]) ht
  circle_mem_ball := fun j => j.elim0
  arc_zero_mem_sphere := fun i => bridge_zero_mem_sphere _ (by split_ifs <;> norm_num)
  arc_one_mem_sphere := fun i => bridge_one_mem_sphere _ (by split_ifs <;> norm_num)
  arc_zero_transverse := fun i => by
    rw [inner_deriv_bridge_zero _ (by split_ifs <;> norm_num)]
    norm_num
  arc_one_transverse := fun i => by
    rw [inner_deriv_bridge_one _ (by split_ifs <;> norm_num)]
    norm_num

/-- The crossing, framed by the third coordinate vector: a framed tangle with the two inputs
`(-4, 3, 0)`, `(-4, -3, 0)` and the two outputs `(4, 3, 0)`, `(4, -3, 0)`. -/
noncomputable def crossing (h : ℝ) (hh : h ^ 2 = 1) :
    FramedBallTangle (0 : EuclideanSpace ℝ (Fin 3)) 5 {vec (-4) 3 0, vec (-4) (-3) 0}
      {vec 4 3 0, vec 4 (-3) 0} where
  toBallTangle := crossTangle h hh
  range_arc_zero := by
    show range (fun i : Fin 2 => bridge (if i = 0 then h else -h) (if i = 0 then -3 else 3) 0) = _
    ext p
    simp only [mem_range, Fin.exists_fin_two, bridge_zero, mem_insert_iff, mem_singleton_iff]
    simp [eq_comm]
  range_arc_one := by
    show range (fun i : Fin 2 => bridge (if i = 0 then h else -h) (if i = 0 then -3 else 3) 1) = _
    ext p
    simp only [mem_range, Fin.exists_fin_two, bridge_one, mem_insert_iff, mem_singleton_iff]
    simp [eq_comm, or_comm]
  arcFrame := fun _ _ => vec 0 0 1
  circleFrame := fun j => j.elim0
  arcFrame_contDiff := fun _ => contDiff_const
  circleFrame_contDiff := fun j => j.elim0
  circleFrame_periodic := fun j => j.elim0
  arcFrame_ne_smul := fun i t _ a => by
    show vec 0 0 1 ≠ a • deriv (bridge _ _) t
    rw [deriv_bridge, smul_vec, Ne, vec_eq_iff]
    rintro ⟨h1, -, h3⟩
    have ha : a = 0 := by linarith
    rw [ha] at h3
    norm_num at h3
  circleFrame_ne_smul := fun j => j.elim0

/-- The smoothing of the crossing: the two parallel chords, framed by the third coordinate
vector, with the same inputs and outputs as the crossing. -/
noncomputable def smoothing :
    FramedBallTangle (0 : EuclideanSpace ℝ (Fin 3)) 5 {vec (-4) 3 0, vec (-4) (-3) 0}
      {vec 4 3 0, vec 4 (-3) 0} where
  toBallTangle := parallelTangle
  range_arc_zero := by
    show range (fun i : Fin 2 => chord (vec 0 (if i = 0 then 3 else -3) 0) 4 (vec 1 0 0) 0) = _
    ext p
    simp only [mem_range, Fin.exists_fin_two, (chord_vec_zero_one _).1, mem_insert_iff,
      mem_singleton_iff]
    simp [eq_comm]
  range_arc_one := by
    show range (fun i : Fin 2 => chord (vec 0 (if i = 0 then 3 else -3) 0) 4 (vec 1 0 0) 1) = _
    ext p
    simp only [mem_range, Fin.exists_fin_two, (chord_vec_zero_one _).2, mem_insert_iff,
      mem_singleton_iff]
    simp [eq_comm]
  arcFrame := fun _ _ => vec 0 0 1
  circleFrame := fun j => j.elim0
  arcFrame_contDiff := fun _ => contDiff_const
  circleFrame_contDiff := fun j => j.elim0
  circleFrame_periodic := fun j => j.elim0
  arcFrame_ne_smul := fun i t _ a => by
    show vec 0 0 1 ≠ a • deriv (chord _ 4 (vec 1 0 0)) t
    rw [deriv_chord, smul_smul, smul_vec, Ne, vec_eq_iff]
    norm_num
  circleFrame_ne_smul := fun j => j.elim0

/-- In the crossing of height `1` the first arc passes over the second at the centre of the ball,
and in its mirror image, of height `-1`, under it. -/
theorem crossing_arc_half (h : ℝ) (hh : h ^ 2 = 1) :
    (crossing h hh).arc (0 : Fin 2) (1 / 2) = vec 0 0 h ∧
      (crossing h hh).arc (1 : Fin 2) (1 / 2) = vec 0 0 (-h) := by
  refine ⟨?_, ?_⟩
  · show bridge h (-3) (1 / 2) = vec 0 0 h
    rw [bridge, vec_eq_iff]
    norm_num
  · show bridge (-h) 3 (1 / 2) = vec 0 0 (-h)
    rw [bridge, vec_eq_iff]
    norm_num

/-- The crossing and the smoothing join the marked points differently: the arc from the input
`(-4, 3, 0)` ends at `(4, -3, 0)` in the crossing and at `(4, 3, 0)` in the smoothing. -/
theorem crossing_smoothing_arc_one (h : ℝ) (hh : h ^ 2 = 1) :
    ((crossing h hh).arc (0 : Fin 2) 0 = vec (-4) 3 0 ∧
        (crossing h hh).arc (0 : Fin 2) 1 = vec 4 (-3) 0) ∧
      smoothing.arc (0 : Fin 2) 0 = vec (-4) 3 0 ∧ smoothing.arc (0 : Fin 2) 1 = vec 4 3 0 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · show bridge h (-3) 0 = _
    rw [bridge_zero, neg_neg]
  · show bridge h (-3) 1 = _
    rw [bridge_one]
  · exact (chord_vec_zero_one 3).1
  · exact (chord_vec_zero_one 3).2

end Knot.FramedBallTangleSanity
