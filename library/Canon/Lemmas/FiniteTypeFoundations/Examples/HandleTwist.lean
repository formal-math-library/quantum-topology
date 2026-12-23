/-
The twist of one handle of the standard surface.
-/
import Canon.Lemmas.FiniteTypeFoundations.StandardSurface

/-!
# A twist of a handle

The surface of the tube of a handle is an annulus.  Turning its circles by an angle which grows
from `0` at one foot to a full turn at the other, and fixing the rest of `F_g`, gives a
homeomorphism of `F_g`, a Dehn twist along the meridian of the handle.

## Main definitions

* `FiniteTypeFoundations.handleTwist i`: the homeomorphism.
-/

open Set Topology

noncomputable section

namespace FiniteTypeFoundations.HandleTwist

variable {g : ℕ}

/-- The distance from the centre of handle `i` in the plane of its core. -/
def radius (i : Fin g) (q : Space) : ℝ :=
  √(handleCoord g i q ^ 2 + q 2 ^ 2)

/-- The angle of the turn at a point of the tube: `0` at the left foot, `2π` at the right one. -/
def angle (i : Fin g) (q : Space) : ℝ :=
  Real.pi * (1 + handleCoord g i q / radius i q)

/-- The distance from the centre after turning by `σ` times the angle. -/
def turnedRadius (i : Fin g) (σ : ℝ) (q : Space) : ℝ :=
  1 / 4 + ((radius i q - 1 / 4) * Real.cos (σ * angle i q) - q 1 * Real.sin (σ * angle i q))

/-- The second coordinate after turning by `σ` times the angle. -/
def turnedDepth (i : Fin g) (σ : ℝ) (q : Space) : ℝ :=
  (radius i q - 1 / 4) * Real.sin (σ * angle i q) + q 1 * Real.cos (σ * angle i q)

/-- The turned point. -/
def turn (i : Fin g) (σ : ℝ) (q : Space) : Space :=
  handlePoint i (handleCoord g i q / radius i q * turnedRadius i σ q) (turnedDepth i σ q)
    (q 2 / radius i q * turnedRadius i σ q)

theorem coreDistSq_eq (i : Fin g) (q : Space) :
    coreDistSq g i q = (radius i q - 1 / 4) ^ 2 + q 1 ^ 2 :=
  rfl

theorem turned_sq (i : Fin g) (σ : ℝ) (q : Space) :
    (turnedRadius i σ q - 1 / 4) ^ 2 + turnedDepth i σ q ^ 2 = coreDistSq g i q := by
  rw [coreDistSq_eq, turnedRadius, turnedDepth]
  linear_combination ((radius i q - 1 / 4) ^ 2 + q 1 ^ 2) *
    Real.sin_sq_add_cos_sq (σ * angle i q)

section Tube

variable {i : Fin g} {σ : ℝ} {q : Space} (hq : coreDistSq g i q = (1 / 12) ^ 2)

include hq

theorem radius_pos : 0 < radius i q :=
  lt_of_lt_of_le (by norm_num) (bounds_of_coreDistSq_le hq.le).1

theorem turnedRadius_bounds :
    1 / 6 ≤ turnedRadius i σ q ∧ turnedRadius i σ q ≤ 1 / 3 ∧ |turnedDepth i σ q| ≤ 1 / 12 := by
  have h := turned_sq i σ q
  rw [hq] at h
  have h1 := abs_le_of_sq_le_sq' (a := turnedRadius i σ q - 1 / 4) (b := 1 / 12)
    (by nlinarith [sq_nonneg (turnedDepth i σ q)]) (by norm_num)
  have h2 := abs_le_of_sq_le_sq' (a := turnedDepth i σ q) (b := 1 / 12)
    (by nlinarith [sq_nonneg (turnedRadius i σ q - 1 / 4)]) (by norm_num)
  exact ⟨by linarith [h1.1], by linarith [h1.2], abs_le.2 h2⟩

theorem radius_turn : radius i (turn i σ q) = turnedRadius i σ q := by
  have hr := radius_pos hq
  have hsq : radius i q ^ 2 = handleCoord g i q ^ 2 + q 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hd : (handleCoord g i q / radius i q) ^ 2 + (q 2 / radius i q) ^ 2 = 1 := by
    field_simp; linarith
  rw [radius, turn, handleCoord_handlePoint]
  show √(_ ^ 2 + (q 2 / radius i q * turnedRadius i σ q) ^ 2) = _
  rw [sub_self, add_zero, mul_pow, mul_pow, ← add_mul, hd, one_mul,
    Real.sqrt_sq (le_trans (by norm_num) (turnedRadius_bounds hq).1)]

theorem coreDistSq_turn : coreDistSq g i (turn i σ q) = (1 / 12) ^ 2 := by
  rw [coreDistSq_eq, radius_turn hq]
  show _ + turnedDepth i σ q ^ 2 = _
  rw [turned_sq, hq]

theorem handleCoord_turn : handleCoord g i (turn i σ q) =
    handleCoord g i q / radius i q * turnedRadius i σ q := by
  rw [turn, handleCoord_handlePoint, sub_self, add_zero]

theorem turn_mem (hz : 0 ≤ q 2) : turn i σ q ∈ standardSurface g := by
  have hr := radius_pos hq
  have hR := turnedRadius_bounds (σ := σ) hq
  have hc : |handleCoord g i q / radius i q| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_one hr]
    exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  refine ⟨abs_handlePoint_zero_le i ?_ _ _, ?_, ?_, Or.inr ⟨i, coreDistSq_turn hq⟩⟩
  · rw [abs_mul, abs_of_nonneg (by linarith [hR.1] : 0 ≤ turnedRadius i σ q)]
    nlinarith [hR.1, hR.2.1, hc, abs_nonneg (handleCoord g i q / radius i q)]
  · show |turnedDepth i σ q| ≤ 1
    linarith [hR.2.2]
  · show 0 ≤ q 2 / radius i q * turnedRadius i σ q
    exact mul_nonneg (div_nonneg hz hr.le) (by linarith [hR.1])

theorem turn_of_eq_zero {n : ℤ} (hn : σ = n) (hz : q 2 = 0) : turn i σ q = q := by
  have hr := radius_pos hq
  have hR : radius i q = |handleCoord g i q| := by
    rw [radius, hz, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
  have hs : Real.sin (σ * angle i q) = 0 ∧ Real.cos (σ * angle i q) = 1 := by
    have hne : handleCoord g i q ≠ 0 := fun h => by rw [hR, h, abs_zero] at hr; exact lt_irrefl _ hr
    rcases hne.lt_or_gt with h | h
    · have : handleCoord g i q / radius i q = -1 := by rw [hR, abs_of_neg h]; field_simp
      simp [angle, this]
    · have : handleCoord g i q / radius i q = 1 := by rw [hR, abs_of_pos h]; field_simp
      rw [angle, this, hn]
      have e : (n : ℝ) * (Real.pi * (1 + 1)) = n * (2 * Real.pi) := by ring
      rw [e, Real.cos_int_mul_two_pi, ← zero_add ((n : ℝ) * (2 * Real.pi)),
        Real.sin_add_int_mul_two_pi, Real.sin_zero]
      exact ⟨rfl, rfl⟩
  have hT : turnedRadius i σ q = radius i q ∧ turnedDepth i σ q = q 1 := by
    constructor <;> simp [turnedRadius, turnedDepth, hs.1, hs.2]
  rw [turn, hT.1, hT.2, div_mul_cancel₀ _ hr.ne', div_mul_cancel₀ _ hr.ne',
    handlePoint_handleCoord]

theorem turn_turn : turn i σ (turn i (-σ) q) = q := by
  have hr := radius_pos hq
  have hT : turnedRadius i (-σ) q ≠ 0 := by linarith [(turnedRadius_bounds (σ := -σ) hq).1]
  have h2 : turn i (-σ) q 2 = q 2 / radius i q * turnedRadius i (-σ) q := rfl
  have h1 : turn i (-σ) q 1 = turnedDepth i (-σ) q := rfl
  have ha : angle i (turn i (-σ) q) = angle i q := by
    simp only [angle, radius_turn hq, handleCoord_turn hq]
    field_simp
  have hcs := Real.sin_sq_add_cos_sq (σ * angle i q)
  have hu : turnedRadius i σ (turn i (-σ) q) = radius i q := by
    rw [turnedRadius, ha, radius_turn hq, h1, turnedRadius, turnedDepth, neg_mul, Real.cos_neg,
      Real.sin_neg]
    linear_combination (radius i q - 1 / 4) * hcs
  have hv : turnedDepth i σ (turn i (-σ) q) = q 1 := by
    rw [turnedDepth, ha, radius_turn hq, h1, turnedRadius, turnedDepth, neg_mul, Real.cos_neg,
      Real.sin_neg]
    linear_combination q 1 * hcs
  rw [show turn i σ (turn i (-σ) q) = handlePoint i _ _ _ from rfl, hu, hv, radius_turn hq,
    handleCoord_turn hq, h2]
  simp only [mul_div_assoc, div_self hT, mul_one, div_mul_cancel₀ _ hr.ne']
  exact handlePoint_handleCoord i q

end Tube

/-- The twist by `σ` turns: the turn on the tube of handle `i`, the identity elsewhere. -/
def map (i : Fin g) (σ : ℤ) (x : standardSurface g) : standardSurface g :=
  if h : coreDistSq g i x = (1 / 12) ^ 2 then ⟨turn i (σ : ℝ) x, turn_mem h x.2.2.2.1⟩ else x

theorem map_of_eq_zero (i : Fin g) (σ : ℤ) {x : standardSurface g} (hz : (x : Space) 2 = 0) :
    map i σ x = x := by
  rw [map]
  split_ifs with h
  · exact Subtype.ext (turn_of_eq_zero h rfl hz)
  · rfl

theorem map_map (i : Fin g) (σ : ℤ) (x : standardSurface g) : map i σ (map i (-σ) x) = x := by
  by_cases h : coreDistSq g i x = (1 / 12) ^ 2
  · have e : (map i (-σ) x : Space) = turn i ((-σ : ℤ) : ℝ) x := by rw [map, dif_pos h]
    have h' : coreDistSq g i (map i (-σ) x : Space) = (1 / 12) ^ 2 := by
      rw [e]; exact coreDistSq_turn h
    refine Subtype.ext ?_
    rw [map, dif_pos h']
    show turn i (σ : ℝ) (map i (-σ) x : Space) = x
    rw [e, Int.cast_neg]
    exact turn_turn h
  · rw [map, map, dif_neg h, dif_neg h]

theorem continuous_map (i : Fin g) (σ : ℤ) : Continuous (map i σ) := by
  let A : Set (standardSurface g) := {x | coreDistSq g i x = (1 / 12) ^ 2}
  let B : Set (standardSurface g) :=
    {x | (x : Space) 2 = 0} ∪ ⋃ (j : Fin g) (_ : j ≠ i), {x | coreDistSq g j x = (1 / 12) ^ 2}
  have hz : Continuous fun x : standardSurface g => (x : Space) 2 :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val
  have hd : ∀ j, Continuous fun x : standardSurface g => coreDistSq g j x :=
    fun j => (continuous_coreDistSq j).comp continuous_subtype_val
  have hA : IsClosed A := isClosed_eq (hd i) continuous_const
  have hB : IsClosed B := (isClosed_eq hz continuous_const).union
    (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
      isClosed_eq (hd j) continuous_const)
  have hcov : A ∪ B = univ := eq_univ_of_forall fun x => by
    rcases x.2.2.2.2 with ⟨h, -⟩ | ⟨j, hj⟩
    · exact Or.inr (Or.inl h)
    · by_cases hji : j = i
      · subst hji; exact Or.inl hj
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩))
  have hAB : ∀ x ∈ B, map i σ x = x := fun x hx => by
    rcases hx with hx | hx
    · exact map_of_eq_zero i σ hx
    · obtain ⟨j, hji, hj⟩ := mem_iUnion₂.1 hx
      rw [map, dif_neg]
      intro h
      have hX := abs_handleCoord_le_of_coreDistSq_le h.le
      exact (lt_coreDistSq_of_ne hji (by linarith : |handleCoord g i x| < 1 / 2)).ne hj.symm
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr hAB) hA hB
  rw [IsInducing.subtypeVal.continuousOn_iff]
  refine ContinuousOn.congr (f := fun x : standardSurface g => turn i (σ : ℝ) x) ?_
    fun x (hx : x ∈ A) => by
      show ((map i σ x : standardSurface g) : Space) = _
      rw [map, dif_pos (show coreDistSq g i x = (1 / 12) ^ 2 from hx)]
  have hr : ∀ x ∈ A, radius i (x : Space) ≠ 0 := fun x hx => (radius_pos hx).ne'
  have hX : ContinuousOn (fun x : standardSurface g => handleCoord g i x) A :=
    ((continuous_handleCoord i).comp continuous_subtype_val).continuousOn
  have hR : ContinuousOn (fun x : standardSurface g => radius i x) A :=
    ((hX.pow 2).add (hz.continuousOn.pow 2)).sqrt
  have h1 : ContinuousOn (fun x : standardSurface g => (x : Space) 1) A :=
    ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_subtype_val).continuousOn
  have ha : ContinuousOn (fun x : standardSurface g => (σ : ℝ) * angle i x) A :=
    continuousOn_const.mul (continuousOn_const.mul (continuousOn_const.add (hX.div hR hr)))
  have hs := Real.continuous_sin.comp_continuousOn ha
  have hc := Real.continuous_cos.comp_continuousOn ha
  have hT : ContinuousOn (fun x : standardSurface g => turnedRadius i σ x) A :=
    continuousOn_const.add (((hR.sub continuousOn_const).mul hc).sub (h1.mul hs))
  have hD : ContinuousOn (fun x : standardSurface g => turnedDepth i σ x) A :=
    ((hR.sub continuousOn_const).mul hs).add (h1.mul hc)
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun k => ?_)
  fin_cases k
  · exact ((continuousOn_const.mul (continuousOn_const.add ((hX.div hR hr).mul hT))).div_const
      _).sub continuousOn_const
  · exact hD
  · exact (hz.continuousOn.div hR hr).mul hT

end HandleTwist

/-- **The twist of handle `i`**: the homeomorphism of `F_g` turning the tube of the handle by a
full turn from one foot to the other and fixing the rest. -/
def handleTwist {g : ℕ} (i : Fin g) : standardSurface g ≃ₜ standardSurface g where
  toFun := HandleTwist.map i 1
  invFun := HandleTwist.map i (-1)
  left_inv x := by
    have h := HandleTwist.map_map i (-1) x
    rwa [neg_neg] at h
  right_inv x := HandleTwist.map_map i 1 x
  continuous_toFun := HandleTwist.continuous_map i 1
  continuous_invFun := HandleTwist.continuous_map i (-1)

/-- The twist fixes the points at height zero, so the rim. -/
theorem handleTwist_of_eq_zero {g : ℕ} (i : Fin g) {x : standardSurface g}
    (hz : (x : Space) 2 = 0) : handleTwist i x = x :=
  HandleTwist.map_of_eq_zero i 1 hz

end FiniteTypeFoundations
