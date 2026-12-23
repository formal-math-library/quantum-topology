/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.GraphBasis.Proofs.Existence.SolidSweep
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Spanning.LoopRadii
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The fibres about the first hole

In polar coordinates about the centre of the first hole the part inside the innermost loop is
swept from the rim of the hole by the radii, bent where they reach the inner end of the segment
across the loops.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.polarPoint`: the point with given polar coordinates.
* `FieldTheoryResults.SurgeryHQFT.innerFlow`: the fibres.

## Main results

* `FieldTheoryResults.SurgeryHQFT.continuous_arg_mul`: continuity of a turning at a straight angle.
* `FieldTheoryResults.SurgeryHQFT.innerFlow_spec`, `FieldTheoryResults.SurgeryHQFT.exists_innerFlow_eq`: their
  positions, and they cover their part.
-/

open Set Filter SkeinStructure.GraphBasis
open scoped Topology unitInterval

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-! ### Polar coordinates -/

/-- The point with the polar coordinates `r` and `θ` about the centre of the first hole. -/
def polarPoint (r θ : ℝ) : ℝ × ℝ := planePoint ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

/-- The coordinate of a point in polar coordinates. -/
theorem planeCoord_polarPoint (r θ : ℝ) :
    planeCoord (polarPoint r θ) = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
  planeCoord_planePoint _

/-- The distance of a point in polar coordinates to the centre. -/
theorem norm_planeCoord_polarPoint {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖planeCoord (polarPoint r θ)‖ = r := by
  rw [planeCoord_polarPoint, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr]

/-- The real part of a point in polar coordinates. -/
theorem re_polar (r θ : ℝ) : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = r * Real.cos θ := by
  simp [Complex.exp_re]

/-- The imaginary part of a point in polar coordinates. -/
theorem im_polar (r θ : ℝ) : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im = r * Real.sin θ := by
  simp [Complex.exp_im]

/-- The angle of a point in polar coordinates. -/
theorem arg_polar {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    Complex.arg ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
  rw [Complex.exp_mul_I, Complex.arg_mul_cos_add_sin_mul_I hr hθ]

/-- Polar coordinates are unique. -/
theorem polarPoint_inj {r r' θ θ' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hθ : θ ∈ Ioc (-Real.pi) Real.pi) (hθ' : θ' ∈ Ioc (-Real.pi) Real.pi)
    (h : polarPoint r θ = polarPoint r' θ') : r = r' ∧ θ = θ' := by
  have h₁ := congrArg (fun q => ‖planeCoord q‖) h
  simp only [norm_planeCoord_polarPoint hr.le, norm_planeCoord_polarPoint hr'.le] at h₁
  have h₂ := congrArg (fun q => Complex.arg (planeCoord q)) h
  simp only [planeCoord_polarPoint, arg_polar hr hθ, arg_polar hr' hθ'] at h₂
  exact ⟨h₁, h₂⟩

/-- Every point has polar coordinates. -/
theorem polarPoint_arg (q : ℝ × ℝ) :
    polarPoint ‖planeCoord q‖ (Complex.arg (planeCoord q)) = q := by
  rw [polarPoint, Complex.norm_mul_exp_arg_mul_I, planePoint_planeCoord]

/-- The segment is at the angle of a straight angle. -/
theorem arg_neg_polar_eq_zero_iff {r θ : ℝ} (hr : 0 < r) (hθ : |θ| ≤ Real.pi) :
    Complex.arg (-((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) = 0 ↔ |θ| = Real.pi := by
  rw [Complex.arg_eq_zero_iff, Complex.neg_re, Complex.neg_im, re_polar, im_polar, neg_eq_zero]
  have hpi := Real.pi_pos
  constructor
  · rintro ⟨hre, him⟩
    have hsin : Real.sin θ = 0 := (mul_eq_zero.1 him).resolve_left hr.ne'
    rcases eq_or_lt_of_le hθ with h | h
    · exact h
    · obtain ⟨h₁, h₂⟩ := abs_lt.1 h
      have h0 : θ = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt h₁ h₂).1 hsin
      rw [h0, Real.cos_zero] at hre
      linarith
  · intro h
    rcases abs_choice θ with e | e <;> rw [e] at h
    · rw [h, Real.cos_pi, Real.sin_pi]
      exact ⟨by linarith, mul_zero r⟩
    · rw [show θ = -Real.pi by linarith, Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]
      exact ⟨by linarith, by simp⟩

/-- The squared distance to the middle of the disc. -/
theorem sq_add_sq_polarPoint (r θ : ℝ) :
    (polarPoint r θ).1 ^ 2 + (polarPoint r θ).2 ^ 2 = r ^ 2 + 6 * r * Real.cos θ + 9 := by
  simp only [polarPoint, planePoint, re_polar, im_polar]
  have := Real.sin_sq_add_cos_sq θ
  linear_combination r ^ 2 * this

/-- The squared distance to a hole. -/
theorem sq_sub_centre_polarPoint (r θ : ℝ) (j : ℕ) :
    ((polarPoint r θ).1 - centre j) ^ 2 + (polarPoint r θ).2 ^ 2 =
      (r - 3 * j) ^ 2 + 2 * (3 * j) * r * (1 - Real.cos θ) := by
  simp only [polarPoint, planePoint, re_polar, im_polar, centre]
  have := Real.sin_sq_add_cos_sq θ
  linear_combination r ^ 2 * this

/-- The radius of a hole. -/
def holeRadius (g : ℕ) : ℝ := √(holeSq g)

/-- The holes are small. -/
theorem holeRadius_mem (g : ℕ) : holeRadius g ∈ Ioo 1 (5 / 4) := by
  obtain ⟨h₁, h₂⟩ := holeSq_mem g
  exact ⟨(Real.lt_sqrt zero_le_one).2 (by linarith),
    (Real.sqrt_lt' (by norm_num)).2 (by linarith)⟩

/-- The square of the radius of a hole. -/
theorem sq_holeRadius (g : ℕ) : holeRadius g ^ 2 = holeSq g :=
  Real.sq_sqrt (by linarith [(holeSq_mem g).1])

/-- Near the radii of the coupon and inside them a point is inside the disc. -/
theorem sq_lt_discSq_of_le {g : ℕ} {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ outerRadius g) (θ : ℝ) :
    r ^ 2 + 6 * r * Real.cos θ + 9 < discSq g := by
  have := lt_discSq g
  simp only [outerRadius] at h₁
  nlinarith [Real.cos_le_one θ]

/-- Away from the circle of the centre of a hole a point is off the hole. -/
theorem holeSq_lt_of_far {g : ℕ} {r : ℝ} (h₀ : 0 ≤ r) (θ : ℝ) {j : ℕ}
    (h : 3 / 2 ≤ |r - 3 * j|) :
    holeSq g < ((polarPoint r θ).1 - centre j) ^ 2 + (polarPoint r θ).2 ^ 2 := by
  rw [sq_sub_centre_polarPoint]
  have h1 := (holeSq_mem g).2
  have h2 : (3 / 2) ^ 2 ≤ |r - 3 * j| ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
  rw [sq_abs] at h2
  have h3 : 0 ≤ 2 * (3 * (j : ℝ)) * r * (1 - Real.cos θ) :=
    mul_nonneg (by positivity) (by linarith [Real.cos_le_one θ])
  linarith

/-- An angle times a factor is continuous where the factor vanishes fast enough at a straight
angle. -/
theorem continuous_arg_mul {X : Type*} [TopologicalSpace X] {z : X → Circle} {k : X → ℝ}
    (hz : Continuous z) (hk : Continuous k) (h₀ : ∀ x, 0 ≤ k x)
    (h : ∀ x, k x * |Complex.arg (z x)| ≤ Real.pi - |Complex.arg (z x)|) :
    Continuous fun x => Complex.arg (z x) * k x := by
  have hzc : Continuous fun x => (z x : ℂ) := continuous_subtype_val.comp hz
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : (z x : ℂ) ∈ Complex.slitPlane
  · exact (ContinuousAt.comp (g := Complex.arg) (f := fun x => (z x : ℂ))
      (Complex.continuousAt_arg hx) hzc.continuousAt).mul hk.continuousAt
  have hneg : (z x : ℂ) = -1 := by
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hx
    have hn : (z x : ℂ).re ^ 2 + (z x : ℂ).im ^ 2 = 1 := by
      have := Circle.normSq_coe (z x)
      rw [Complex.normSq_apply] at this
      linarith
    rw [hx.2] at hn
    apply Complex.ext
    · simp only [Complex.neg_re, Complex.one_re]
      nlinarith [hx.1]
    · simpa using hx.2
  have habs : ∀ y, |Complex.arg (z y)| = Real.arccos (z y : ℂ).re := fun y => by
    have hc := Complex.cos_arg (Circle.coe_ne_zero (z y))
    rw [Circle.norm_coe, div_one] at hc
    rw [← hc, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi _)]
  have hzero : Complex.arg (z x) * k x = 0 := by
    have := h x
    rw [hneg, Complex.arg_neg_one, abs_of_pos Real.pi_pos] at this
    rw [show k x = 0 by nlinarith [h₀ x, Real.pi_pos], mul_zero]
  rw [ContinuousAt, hzero]
  have hlim : Tendsto (fun y => Real.pi - Real.arccos (z y : ℂ).re) (𝓝 x) (𝓝 0) := by
    have := (continuous_const.sub (Real.continuous_arccos.comp
      (Complex.continuous_re.comp hzc))).tendsto x (f := fun y => Real.pi - Real.arccos (z y : ℂ).re)
    simpa [hneg, Real.arccos_neg_one] using this
  refine squeeze_zero_norm (fun y => ?_) hlim
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h₀ y), mul_comm, ← habs]
  exact h y

/-- A turned point of the circle. -/
theorem coe_circle_mul_exp (z : Circle) (k : ℝ) :
    (z : ℂ) * Complex.exp (((Complex.arg z * (k - 1) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((Complex.arg z * k : ℝ) : ℂ) * Complex.I) := by
  have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  rw [show Complex.arg z * k = Complex.arg z + Complex.arg z * (k - 1) by ring, Complex.ofReal_add,
    add_mul, Complex.exp_add, h]

/-! ### The innermost part -/

/-- The end of the radius of the innermost part in a direction. -/
def innerEnd (θ : ℝ) : ℝ :=
  innerRadius * Real.pi / max |θ| (innerRadius * Real.pi / loopRadius 0)

/-- The ends in the innermost part. -/
theorem innerEnd_mem {θ : ℝ} (h : |θ| ≤ Real.pi) :
    innerEnd θ ∈ Icc innerRadius (loopRadius 0) ∧ innerEnd θ * |θ| ≤ innerRadius * Real.pi := by
  have hc : 0 < innerRadius * Real.pi / loopRadius 0 := by
    simp only [innerRadius, loopRadius]; positivity
  have hm : 0 < max |θ| (innerRadius * Real.pi / loopRadius 0) := lt_max_of_lt_right hc
  have hcπ : innerRadius * Real.pi / loopRadius 0 ≤ Real.pi := by
    rw [div_le_iff₀ (by simp [loopRadius])]
    simp only [innerRadius, loopRadius]
    nlinarith [Real.pi_pos]
  refine ⟨⟨(le_div_iff₀ hm).2 ?_, (div_le_iff₀ hm).2 ?_⟩, ?_⟩
  · exact mul_le_mul_of_nonneg_left (max_le h hcπ) (by norm_num [innerRadius])
  · have := le_max_right |θ| (innerRadius * Real.pi / loopRadius 0)
    rw [div_le_iff₀ (by simp [loopRadius])] at this
    linarith
  · rw [innerEnd, div_mul_eq_mul_div, div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _)
      (mul_nonneg (by norm_num [innerRadius]) Real.pi_pos.le)

/-- The radius of a fibre of the innermost part. -/
def innerRad (g : ℕ) (z : Circle) (s : I) : ℝ :=
  (1 - (s : ℝ)) * holeRadius g + (s : ℝ) * innerEnd (Complex.arg z)

/-- The factor of the angle in the innermost part. -/
def innerFactor (g : ℕ) (z : Circle) (s : I) : ℝ := max (innerRad g z s) innerRadius / innerRadius

/-- A fibre of the innermost part. -/
def innerFlow (g : ℕ) (z : Circle) (s : I) : ℝ × ℝ :=
  polarPoint (innerRad g z s) (Complex.arg z * innerFactor g z s)

/-- The radii of the fibres of the innermost part. -/
theorem innerRad_mem (g : ℕ) (z : Circle) (s : I) :
    holeRadius g ≤ innerRad g z s ∧ innerRad g z s ≤ innerEnd (Complex.arg z) ∧
      (innerRad g z s = innerEnd (Complex.arg z) ↔ (s : ℝ) = 1) ∧
      ((s : ℝ) ≠ 0 → holeRadius g < innerRad g z s) := by
  obtain ⟨⟨h₁, -⟩, -⟩ := innerEnd_mem (Complex.abs_arg_le_pi (z : ℂ))
  have hlt : holeRadius g < innerEnd (Complex.arg z) := by
    have := (holeRadius_mem g).2
    simp only [innerRadius] at h₁
    linarith
  obtain ⟨hs₀, hs₁⟩ := s.2
  unfold innerRad
  refine ⟨by nlinarith, by nlinarith, ⟨fun h => ?_, fun h => by rw [h]; ring⟩, fun h => ?_⟩
  · by_contra hne
    have : (s : ℝ) < 1 := lt_of_le_of_ne hs₁ hne
    nlinarith
  · have : 0 < (s : ℝ) := lt_of_le_of_ne hs₀ (Ne.symm h)
    nlinarith

/-- The bent angles of the innermost part. -/
theorem abs_innerAngle_le (g : ℕ) (z : Circle) (s : I) :
    |Complex.arg z * innerFactor g z s| ≤ Real.pi ∧
      ((s : ℝ) ≠ 1 → Complex.arg z * innerFactor g z s ∈ Ioc (-Real.pi) Real.pi ∧
        (innerRadius ≤ innerRad g z s → |Complex.arg z * innerFactor g z s| < Real.pi)) := by
  obtain ⟨⟨h₁, -⟩, h₂⟩ := innerEnd_mem (Complex.abs_arg_le_pi (z : ℂ))
  obtain ⟨-, hle, hiff, -⟩ := innerRad_mem g z s
  have hL : 0 < innerRadius := by norm_num [innerRadius]
  set θ := Complex.arg z
  set r := innerRad g z s
  have habs : |θ * innerFactor g z s| = max r innerRadius * |θ| / innerRadius := by
    rw [abs_mul, innerFactor, abs_of_pos (div_pos (lt_max_of_lt_right hL) hL)]
    ring
  refine ⟨?_, fun hs => ?_⟩
  · rw [habs, div_le_iff₀ hL, mul_comm Real.pi]
    exact (mul_le_mul_of_nonneg_right (max_le hle h₁) (abs_nonneg θ)).trans h₂
  have hlt : r < innerEnd θ := lt_of_le_of_ne hle fun e => hs (hiff.1 e)
  have hstrict : innerRadius ≤ r → |θ * innerFactor g z s| < Real.pi := fun hr => by
    rw [habs, div_lt_iff₀ hL, mul_comm Real.pi, max_eq_left hr]
    rcases eq_or_lt_of_le (abs_nonneg θ) with e | e
    · rw [← e, mul_zero]; positivity
    · exact (mul_lt_mul_of_pos_right hlt e).trans_le h₂
  refine ⟨?_, hstrict⟩
  rcases le_or_gt innerRadius r with hr | hr
  · exact ⟨(abs_lt.1 (hstrict hr)).1, (abs_lt.1 (hstrict hr)).2.le⟩
  · rw [innerFactor, max_eq_right hr.le, div_self hL.ne', mul_one]
    exact Complex.arg_mem_Ioc _

/-- The fibres of the innermost part are continuous. -/
theorem continuous_innerFlow (g : ℕ) : Continuous fun x : Circle × I => innerFlow g x.1 x.2 := by
  have habs : Continuous fun x : Circle × I => |Complex.arg (x.1 : ℂ)| := by
    have e : (fun x : Circle × I => |Complex.arg (x.1 : ℂ)|) =
        fun x => Real.arccos (x.1 : ℂ).re := funext fun x => by
      have hc := Complex.cos_arg (Circle.coe_ne_zero x.1)
      rw [Circle.norm_coe, div_one] at hc
      rw [← hc, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi _)]
    rw [e]
    exact Real.continuous_arccos.comp
      (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst))
  have hend : Continuous fun x : Circle × I => innerEnd (Complex.arg (x.1 : ℂ)) := by
    unfold innerEnd
    refine continuous_const.div (habs.max continuous_const) fun x => ne_of_gt (lt_max_of_lt_right ?_)
    simp only [innerRadius, loopRadius]; positivity
  have hr : Continuous fun x : Circle × I => innerRad g x.1 x.2 := by
    unfold innerRad
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
      continuous_const).add ((continuous_subtype_val.comp continuous_snd).mul hend)
  have hk : Continuous fun x : Circle × I => innerFactor g x.1 x.2 - 1 := by
    unfold innerFactor
    exact ((hr.max continuous_const).div_const _).sub continuous_const
  have hk0 : ∀ x : Circle × I, 0 ≤ innerFactor g x.1 x.2 - 1 := fun x => by
    rw [sub_nonneg, innerFactor, one_le_div (by norm_num [innerRadius])]
    exact le_max_right _ _
  have ha := continuous_arg_mul continuous_fst hk hk0 fun x => by
    have h := (abs_innerAngle_le g x.1 x.2).1
    have h0 : 0 ≤ innerFactor g x.1 x.2 := by linarith [hk0 x]
    rw [abs_mul, abs_of_nonneg h0] at h
    linarith
  have hd : Continuous fun x : Circle × I => (innerRad g x.1 x.2 : ℂ) *
      ((x.1 : ℂ) * Complex.exp ((((Complex.arg (x.1 : ℂ) * (innerFactor g x.1 x.2 - 1)) : ℝ) : ℂ) *
        Complex.I)) :=
    (Complex.continuous_ofReal.comp hr).mul ((continuous_subtype_val.comp continuous_fst).mul
      ((Complex.continuous_ofReal.comp ha).mul continuous_const).cexp)
  simp only [coe_circle_mul_exp] at hd
  exact continuous_planePoint.comp hd

/-- Two fibres of the innermost part meet only at their ends. -/
theorem innerFlow_inj (g : ℕ) {z z' : Circle} {s s' : I} (hs : (s : ℝ) ≠ 1) (hs' : (s' : ℝ) ≠ 1)
    (h : innerFlow g z s = innerFlow g z' s') : z = z' ∧ s = s' := by
  have hρ := (holeRadius_mem g).1
  obtain ⟨hr, hθ⟩ := polarPoint_inj (by linarith [(innerRad_mem g z s).1])
    (by linarith [(innerRad_mem g z' s').1]) ((abs_innerAngle_le g z s).2 hs).1
    ((abs_innerAngle_le g z' s').2 hs').1 h
  have hz : z = z' := by
    have hf : 0 < innerFactor g z s := by
      rw [innerFactor]
      exact div_pos (lt_max_of_lt_right (by norm_num [innerRadius])) (by norm_num [innerRadius])
    have e : innerFactor g z' s' = innerFactor g z s := by rw [innerFactor, innerFactor, hr]
    rw [e] at hθ
    exact Circle.injective_arg (mul_right_cancel₀ hf.ne' hθ)
  subst hz
  refine ⟨rfl, Subtype.ext ?_⟩
  have hlt : holeRadius g < innerEnd (Complex.arg z) := by
    have := (innerEnd_mem (Complex.abs_arg_le_pi (z : ℂ))).1.1
    have := (holeRadius_mem g).2
    simp only [innerRadius] at *
    linarith
  simp only [innerRad] at hr
  nlinarith

/-- **The fibres of the innermost part**: their radii, the rim at their starts, the positivity of
the profile after it, and the core at their ends only. -/
theorem innerFlow_spec {g : ℕ} (hg : 0 < g) (z : Circle) (s : I) :
    ‖planeCoord (innerFlow g z s)‖ ≤ loopRadius 0 ∧
      ((s : ℝ) ≠ 1 → ‖planeCoord (innerFlow g z s)‖ < loopRadius 0) ∧
      ((s : ℝ) = 0 → sheetProfile g (innerFlow g z s) = 0) ∧
      ((s : ℝ) ≠ 0 → 0 < sheetProfile g (innerFlow g z s)) ∧
      0 ≤ sheetProfile g (innerFlow g z s) ∧
      (((∃ i < g, ‖planeCoord (innerFlow g z s)‖ = loopRadius i) ∨
        (‖planeCoord (innerFlow g z s)‖ ∈ Icc innerRadius (outerRadius g) ∧
          Complex.arg (-planeCoord (innerFlow g z s)) = 0)) ↔ (s : ℝ) = 1) := by
  obtain ⟨hρr, hle, hiff, hpos⟩ := innerRad_mem g z s
  obtain ⟨⟨hL, hR⟩, hθ⟩ := innerEnd_mem (Complex.abs_arg_le_pi (z : ℂ))
  obtain ⟨hφ, hφ'⟩ := abs_innerAngle_le g z s
  obtain ⟨hρ₁, hρ₂⟩ := holeRadius_mem g
  have hr0 : 0 < innerRad g z s := by linarith
  have hout : innerRad g z s ≤ outerRadius g := by
    have := (loopRadius_mem (i := 0) hg).2
    linarith
  have hn : ‖planeCoord (innerFlow g z s)‖ = innerRad g z s :=
    norm_planeCoord_polarPoint hr0.le _
  have hsq : ((innerFlow g z s).1 - centre 0) ^ 2 + (innerFlow g z s).2 ^ 2 =
      innerRad g z s ^ 2 := by
    rw [innerFlow, sq_sub_centre_polarPoint]
    simp
  have hfar : ∀ j : ℕ, j ≠ 0 → 3 / 2 ≤ |innerRad g z s - 3 * j| := fun j hj => by
    have h1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.pos_of_ne_zero hj
    simp only [loopRadius] at hR
    push_cast at hR
    exact le_trans (by linarith) (neg_le_abs _)
  have hdisc := sq_lt_discSq_of_le (g := g) hr0.le hout (Complex.arg z * innerFactor g z s)
  rw [← sq_add_sq_polarPoint] at hdisc
  refine ⟨hn.trans_le (hle.trans hR), fun hs => hn.trans_lt ((lt_of_le_of_ne hle fun e =>
    hs (hiff.1 e)).trans_le hR), fun hs => ?_, fun hs => ?_, ?_, ?_⟩
  · refine le_antisymm (not_lt.1 fun hp => ?_) ((sheetProfile_nonneg_iff g).2
      ⟨hdisc.le, fun j _ => ?_⟩)
    · have h := ((sheetProfile_pos_iff g).1 hp).2 0 hg
      rw [hsq, innerRad, hs] at h
      simp [sq_holeRadius] at h
    · rcases eq_or_ne j 0 with rfl | hj
      · rw [hsq, innerRad, hs]; simp [sq_holeRadius]
      · exact (holeSq_lt_of_far hr0.le _ (hfar j hj)).le
  · refine (sheetProfile_pos_iff g).2 ⟨hdisc, fun j _ => ?_⟩
    rcases eq_or_ne j 0 with rfl | hj
    · rw [hsq, ← sq_holeRadius]
      exact pow_lt_pow_left₀ (hpos hs) (by linarith) two_ne_zero
    · exact holeSq_lt_of_far hr0.le _ (hfar j hj)
  · refine (sheetProfile_nonneg_iff g).2 ⟨hdisc.le, fun j _ => ?_⟩
    rcases eq_or_ne j 0 with rfl | hj
    · rw [hsq, ← sq_holeRadius]
      exact pow_le_pow_left₀ (by linarith) hρr 2
    · exact (holeSq_lt_of_far hr0.le _ (hfar j hj)).le
  · rw [hn, innerFlow, planeCoord_polarPoint, arg_neg_polar_eq_zero_iff hr0 hφ]
    constructor
    · rintro (⟨i, hi, he⟩ | ⟨⟨h1, -⟩, h2⟩)
      · refine hiff.1 (le_antisymm hle ?_)
        have : loopRadius 0 ≤ loopRadius i := by simp [loopRadius]
        linarith
      · by_contra hs
        exact ((hφ' hs).2 h1).ne h2
    · intro hs
      have he := hiff.2 hs
      rcases eq_or_lt_of_le hR with e | e
      · exact Or.inl ⟨0, hg, he.trans e⟩
      · refine Or.inr ⟨⟨he ▸ hL, hout⟩, ?_⟩
        have hLpos : 0 < innerRadius := by norm_num [innerRadius]
        rw [abs_mul, innerFactor, he, max_eq_left hL,
          abs_of_pos (div_pos (by linarith) hLpos)]
        set θ := Complex.arg (z : ℂ)
        have hm : max |θ| (innerRadius * Real.pi / loopRadius 0) = |θ| := by
          refine max_eq_left (le_of_not_gt fun hlt => e.ne ?_)
          rw [innerEnd, max_eq_right hlt.le]
          field_simp
        have h0 : 0 < |θ| := by
          rw [← hm]
          exact lt_max_of_lt_right (by simp only [innerRadius, loopRadius]; positivity)
        rw [innerEnd, hm]
        field_simp

/-- **The fibres cover the innermost part.** -/
theorem exists_innerFlow_eq {g : ℕ} {q : ℝ × ℝ} (h₁ : holeRadius g ≤ ‖planeCoord q‖)
    (h₂ : ‖planeCoord q‖ ≤ loopRadius 0) : ∃ z s, innerFlow g z s = q := by
  set r := ‖planeCoord q‖ with hr
  set φ := Complex.arg (planeCoord q) with hφ
  have hLpos : 0 < innerRadius := by norm_num [innerRadius]
  set m := max r innerRadius with hm
  have hmpos : 0 < m := lt_max_of_lt_right hLpos
  set θ := φ * (innerRadius / m) with hθ
  have hfac : innerRadius / m ≤ 1 := (div_le_one hmpos).2 (le_max_right _ _)
  have hθmem : θ ∈ Ioc (-Real.pi) Real.pi := by
    obtain ⟨a, b⟩ := Complex.arg_mem_Ioc (planeCoord q)
    have := div_pos hLpos hmpos
    rcases le_or_gt 0 φ with h | h
    · exact ⟨by nlinarith [Real.pi_pos], by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith [Real.pi_pos]⟩
  set z := Circle.exp θ
  have hzarg : Complex.arg (z : ℂ) = θ := Circle.arg_exp hθmem.1 hθmem.2
  obtain ⟨⟨hL, hR⟩, -⟩ := innerEnd_mem (Complex.abs_arg_le_pi (z : ℂ))
  have hle : r ≤ innerEnd (Complex.arg z) := by
    rw [hzarg, innerEnd, le_div_iff₀ (lt_max_of_lt_right
      (by simp only [innerRadius, loopRadius]; positivity)), mul_max_of_nonneg _ _ (norm_nonneg _)]
    refine max_le ?_ ?_
    · rw [hθ, abs_mul, abs_of_pos (div_pos hLpos hmpos)]
      calc r * (|φ| * (innerRadius / m)) ≤ m * (Real.pi * (innerRadius / m)) :=
            mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi _)
              (div_pos hLpos hmpos).le) (by positivity) hmpos.le
        _ = innerRadius * Real.pi := by field_simp
    · calc r * (innerRadius * Real.pi / loopRadius 0)
            ≤ loopRadius 0 * (innerRadius * Real.pi / loopRadius 0) :=
            mul_le_mul_of_nonneg_right h₂ (by simp only [innerRadius, loopRadius]; positivity)
        _ = innerRadius * Real.pi := by
            have : loopRadius 0 ≠ 0 := by norm_num [loopRadius]
            field_simp
  have hd : 0 < innerEnd (Complex.arg z) - holeRadius g := by
    have := (holeRadius_mem g).2
    simp only [innerRadius] at hL
    linarith
  refine ⟨z, ⟨(r - holeRadius g) / (innerEnd (Complex.arg z) - holeRadius g),
    div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩, ?_⟩
  have hrad : innerRad g z ⟨(r - holeRadius g) / (innerEnd (Complex.arg z) - holeRadius g),
      div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩ = r := by
    simp only [innerRad]
    field_simp
    ring
  rw [innerFlow, innerFactor, hrad, hzarg, ← hm, hθ,
    show φ * (innerRadius / m) * (m / innerRadius) = φ by field_simp, hr, hφ, polarPoint_arg]

end FieldTheoryResults.SurgeryHQFT

end
