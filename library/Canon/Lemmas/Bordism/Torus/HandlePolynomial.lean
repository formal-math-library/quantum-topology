import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The functions whose slabs contain the handles

On `ℝ × U × W`, for inner product spaces `U` and `W`, the function
`(|v|² - μ)² + |w|² + z ψ(|v|²) / 16`, where `v = (z, u)`, has at `μ = 1` and for the weight
`ψ = 1/|v|` a single critical point with value in `[-η, 3/8]`, at the north pole of the unit
sphere of `ℝ × U`, while along a path of weights and radii to `μ = 0`, `ψ = 1` the levels near `0`
and near `2` stay regular, and at the end the whole slab above `0` is regular.

## Main results

* `HigherBord.TorusHandle.invSqrt`, `HigherBord.TorusHandle.sqrtExt`: smooth functions on the
  line which are `1/√x` and `√x` away from zero.
* `HigherBord.TorusHandle.ringFun`: the functions.
* `HigherBord.TorusHandle.fderiv_ringFun_ne_zero_of_abs_le`,
  `HigherBord.TorusHandle.fderiv_ringFun_ne_zero_of_top`,
  `HigherBord.TorusHandle.fderiv_ringFun_ne_zero_of_straight`: the regularity along the path.
* `HigherBord.TorusHandle.eq_pole_of_fderiv_ringFun_eq_zero`: the only critical point of the slab.
-/

open Set
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace HigherBord.TorusHandle

/-! ### Square roots away from zero -/

/-- A smooth function which is `1/√x` for `δ ≤ x` and zero for `x ≤ δ/2`. -/
def invSqrt (δ x : ℝ) : ℝ := Real.smoothTransition (2 * x / δ - 1) * (√x)⁻¹

/-- A smooth function which is `√x` for `δ ≤ x`. -/
def sqrtExt (δ x : ℝ) : ℝ := x * invSqrt δ x

variable {δ x : ℝ}

theorem invSqrt_of_le (hδ : 0 < δ) (h : δ ≤ x) : invSqrt δ x = (√x)⁻¹ := by
  have : 1 ≤ 2 * x / δ - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hδ]; linarith
  simp [invSqrt, Real.smoothTransition.one_of_one_le this]

theorem invSqrt_of_le_half (hδ : 0 < δ) (h : x ≤ δ / 2) : invSqrt δ x = 0 := by
  have : 2 * x / δ - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hδ]; linarith
  simp [invSqrt, Real.smoothTransition.zero_of_nonpos this]

theorem invSqrt_nonneg : 0 ≤ invSqrt δ x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (inv_nonneg.2 (Real.sqrt_nonneg _))

theorem invSqrt_mul_sqrt_le_one : invSqrt δ x * √x ≤ 1 := by
  rcases eq_or_lt_of_le (Real.sqrt_nonneg x) with h | h
  · simp [← h]
  · rw [invSqrt, mul_assoc, inv_mul_cancel₀ h.ne', mul_one]
    exact Real.smoothTransition.le_one _

theorem contDiff_invSqrt (hδ : 0 < δ) : ContDiff ℝ ∞ (invSqrt δ) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases lt_or_ge x (δ / 2) with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds h] with y hy
    exact invSqrt_of_le_half hδ hy.le
  · have hx : 0 < x := lt_of_lt_of_le (half_pos hδ) h
    exact (Real.smoothTransition.contDiffAt.comp x
      (((contDiffAt_const.mul contDiffAt_id).div_const δ).sub contDiffAt_const)).mul
      ((contDiffAt_id.sqrt hx.ne').inv (Real.sqrt_pos.2 hx).ne')

theorem sqrtExt_of_le (hδ : 0 < δ) (h : δ ≤ x) : sqrtExt δ x = √x := by
  have hx : 0 < x := hδ.trans_le h
  rw [sqrtExt, invSqrt_of_le hδ h, ← div_eq_mul_inv, Real.div_sqrt]

theorem contDiff_sqrtExt (hδ : 0 < δ) : ContDiff ℝ ∞ (sqrtExt δ) :=
  contDiff_id.mul (contDiff_invSqrt hδ)

theorem hasDerivAt_invSqrt (hδ : 0 < δ) (h : δ < x) :
    HasDerivAt (invSqrt δ) (-(2 * x * √x)⁻¹) x := by
  have hx : 0 < x := hδ.trans h
  have hs : 0 < √x := Real.sqrt_pos.2 hx
  have h1 : HasDerivAt (fun y => (√y)⁻¹) (-(1 / (2 * √x)) / √x ^ 2) x :=
    (Real.hasDerivAt_sqrt hx.ne').fun_inv hs.ne'
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_gt_nhds h] with y hy
    exact invSqrt_of_le hδ hy.le
  · rw [Real.sq_sqrt hx.le]
    field_simp

/-! ### The weights -/

/-- The weights from `1/√x`, near the unit sphere, to the constant one. -/
def ringWeight (s x : ℝ) : ℝ := (1 - s) * invSqrt (1 / 4) x + s

theorem contDiff_ringWeight : ContDiff ℝ ∞ fun p : ℝ × ℝ => ringWeight p.1 p.2 :=
  ((contDiff_const.sub contDiff_fst).mul
    ((contDiff_invSqrt (by norm_num)).comp contDiff_snd)).add contDiff_fst

theorem differentiable_ringWeight (s : ℝ) : Differentiable ℝ (ringWeight s) :=
  ((contDiff_ringWeight.comp
    ((contDiff_const (c := s)).prodMk contDiff_id)).differentiable (by simp))

theorem ringWeight_nonneg {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ ringWeight s x :=
  add_nonneg (mul_nonneg (by linarith [hs.2]) invSqrt_nonneg) hs.1

theorem ringWeight_mul_sqrt_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ringWeight s x * √x ≤ (1 - s) + s * √x := by
  rw [ringWeight, add_mul, mul_assoc]
  exact add_le_add_left (mul_le_of_le_one_right (by linarith [hs.2]) invSqrt_mul_sqrt_le_one) _

theorem ringWeight_of_gt {s : ℝ} (h : 1 / 4 < x) : ringWeight s x = (1 - s) / √x + s := by
  rw [ringWeight, invSqrt_of_le (by norm_num) h.le, div_eq_mul_inv]

theorem two_mul_deriv_ringWeight {s : ℝ} (h : 1 / 4 < x) :
    2 * x * deriv (ringWeight s) x + ringWeight s x = s := by
  have hx : 0 < x := lt_trans (by norm_num) h
  have hd : HasDerivAt (ringWeight s) ((1 - s) * -(2 * x * √x)⁻¹) x :=
    ((hasDerivAt_invSqrt (by norm_num) h).const_mul (1 - s)).add_const s
  rw [hd.deriv, ringWeight_of_gt h]
  have : 0 < √x := Real.sqrt_pos.2 hx
  field_simp
  ring

theorem ringWeight_one : ringWeight 1 x = 1 := by simp [ringWeight]

theorem deriv_ringWeight_one : deriv (ringWeight 1) x = 0 := by
  have : ringWeight 1 = fun _ => (1 : ℝ) := funext fun _ => ringWeight_one
  rw [this, deriv_const]

/-! ### The functions -/

variable {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W]

/-- The squared length of the first two coordinates. -/
def sqRadius (v : ℝ × U × W) : ℝ := v.1 ^ 2 + ‖v.2.1‖ ^ 2

/-- The function `(|v|² - μ)² + |w|² + z ψ(|v|²) / 16` with the weight `ψ = ringWeight s`. -/
def ringFun (μ s : ℝ) (v : ℝ × U × W) : ℝ :=
  (sqRadius v - μ) ^ 2 + ‖v.2.2‖ ^ 2 + v.1 * ringWeight s (sqRadius v) / 16

omit [InnerProductSpace ℝ U] [NormedAddCommGroup W] [InnerProductSpace ℝ W] in
theorem sqRadius_nonneg (v : ℝ × U × W) : 0 ≤ sqRadius v := by
  unfold sqRadius; positivity

omit [InnerProductSpace ℝ U] [NormedAddCommGroup W] [InnerProductSpace ℝ W] in
theorem abs_fst_le_sqrt_sqRadius (v : ℝ × U × W) : |v.1| ≤ √(sqRadius v) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem contDiff_sqRadius : ContDiff ℝ ∞ (sqRadius (U := U) (W := W)) :=
  (contDiff_fst.pow 2).add ((contDiff_fst.comp contDiff_snd).norm_sq ℝ)

theorem contDiff_ringFun :
    ContDiff ℝ ∞ fun p : (ℝ × ℝ) × (ℝ × U × W) => ringFun p.1.1 p.1.2 p.2 := by
  have hR : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × (ℝ × U × W) => sqRadius p.2 :=
    contDiff_sqRadius.comp contDiff_snd
  have hμ : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × (ℝ × U × W) => p.1.1 :=
    contDiff_fst.comp contDiff_fst
  have hs : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × (ℝ × U × W) => p.1.2 :=
    contDiff_snd.comp contDiff_fst
  have hz : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × (ℝ × U × W) => p.2.1 :=
    contDiff_fst.comp contDiff_snd
  have hw : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × (ℝ × U × W) => p.2.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hψ : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × (ℝ × U × W) => ringWeight p.1.2 (sqRadius p.2) :=
    contDiff_ringWeight.comp (hs.prodMk hR)
  unfold ringFun
  exact (((hR.sub hμ).pow 2).add (hw.norm_sq ℝ)).add ((hz.mul hψ).div_const 16)

theorem contDiff_ringFun_apply (μ s : ℝ) : ContDiff ℝ ∞ (ringFun (U := U) (W := W) μ s) :=
  (contDiff_ringFun (U := U) (W := W)).comp (f := fun v : ℝ × U × W => ((μ, s), v))
    (contDiff_const.prodMk contDiff_id)

/-- The coefficient of the radial part in the differential of `ringFun`. -/
def radialCoeff (μ s : ℝ) (v : ℝ × U × W) : ℝ :=
  4 * (sqRadius v - μ) + v.1 * deriv (ringWeight s) (sqRadius v) / 8

theorem fderiv_ringFun_apply (μ s : ℝ) (v e : ℝ × U × W) :
    fderiv ℝ (ringFun μ s) v e =
      (radialCoeff μ s v * v.1 + ringWeight s (sqRadius v) / 16) * e.1 +
        radialCoeff μ s v * ⟪v.2.1, e.2.1⟫ + 2 * ⟪v.2.2, e.2.2⟫ := by
  have hz : HasFDerivAt (fun y : ℝ × U × W => y.1)
      (ContinuousLinearMap.fst ℝ ℝ (U × W)) v := hasFDerivAt_fst
  have hu : HasFDerivAt (fun y : ℝ × U × W => y.2.1)
      ((ContinuousLinearMap.fst ℝ U W).comp (ContinuousLinearMap.snd ℝ ℝ (U × W))) v :=
    hasFDerivAt_fst.comp v hasFDerivAt_snd
  have hw : HasFDerivAt (fun y : ℝ × U × W => y.2.2)
      ((ContinuousLinearMap.snd ℝ U W).comp (ContinuousLinearMap.snd ℝ ℝ (U × W))) v :=
    hasFDerivAt_snd.comp v hasFDerivAt_snd
  have hR : HasFDerivAt (sqRadius (U := U) (W := W)) _ v := (hz.pow 2).add hu.norm_sq
  have hψ := ((differentiable_ringWeight s) (sqRadius v)).hasDerivAt.comp_hasFDerivAt v hR
  have h : HasFDerivAt (ringFun μ s) _ v := ((((hR.sub_const μ).pow 2).add hw.norm_sq
    ).add ((hz.mul hψ).mul_const (1 / 16))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by
        simp only [ringFun, Function.comp_apply, Pi.add_apply, Pi.mul_apply]; ring)
  rw [h.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul,
    radialCoeff, sqRadius, nsmul_eq_mul, Nat.cast_ofNat, pow_one, Nat.add_one_sub_one]
  ring

variable {μ s : ℝ} {v : ℝ × U × W}

/-- At a critical point the last coordinate vanishes and the radial equations hold. -/
theorem equations_of_fderiv_ringFun_eq_zero (h : fderiv ℝ (ringFun μ s) v = 0) :
    v.2.2 = 0 ∧ radialCoeff μ s v * v.1 + ringWeight s (sqRadius v) / 16 = 0 ∧
      radialCoeff μ s v * ‖v.2.1‖ ^ 2 = 0 := by
  have h1 := fderiv_ringFun_apply μ s v (1, 0, 0)
  have h2 := fderiv_ringFun_apply μ s v (0, v.2.1, 0)
  have h3 := fderiv_ringFun_apply μ s v (0, 0, v.2.2)
  rw [h] at h1 h2 h3
  simp only [zero_apply, mul_zero, inner_zero_right, mul_one, add_zero, zero_add,
    real_inner_self_eq_norm_sq] at h1 h2 h3
  exact ⟨norm_eq_zero.1 (by nlinarith [norm_nonneg v.2.2]), h1.symm, h2.symm⟩

/-- At a critical point with positive weight the middle coordinate vanishes and the equation
`4 z² (z² - μ) + z (2xψ' + ψ) / 16 = 0` holds. -/
theorem axis_of_fderiv_ringFun_eq_zero (h : fderiv ℝ (ringFun μ s) v = 0)
    (hψ : 0 < ringWeight s (sqRadius v)) :
    v.2.2 = 0 ∧ v.2.1 = 0 ∧ sqRadius v = v.1 ^ 2 ∧
      4 * sqRadius v * (sqRadius v - μ) + v.1 *
        (2 * sqRadius v * deriv (ringWeight s) (sqRadius v) + ringWeight s (sqRadius v)) / 16
          = 0 := by
  obtain ⟨hw, hA, hu⟩ := equations_of_fderiv_ringFun_eq_zero h
  have hA0 : radialCoeff μ s v ≠ 0 := fun h0 => by rw [h0] at hA; linarith
  have hu0 : v.2.1 = 0 :=
    norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 hu).resolve_left hA0))
  have hR : sqRadius v = v.1 ^ 2 := by simp [sqRadius, hu0]
  refine ⟨hw, hu0, hR, ?_⟩
  simp only [radialCoeff] at hA
  linear_combination v.1 * hA + (4 * (sqRadius v - μ) + v.1 * deriv (ringWeight s) (sqRadius v) / 8)
    * hR

omit [InnerProductSpace ℝ U] [InnerProductSpace ℝ W] in
/-- Inside the sphere of radius `1/2` the function with `μ = 1` is at least `1/2`. -/
theorem half_le_ringFun (hs : s ∈ Icc (0 : ℝ) 1) (hR : sqRadius v ≤ 1 / 4) :
    1 / 2 ≤ ringFun 1 s v := by
  have h1 := ringWeight_mul_sqrt_le (x := sqRadius v) hs
  have h2 := abs_fst_le_sqrt_sqRadius v
  have h3 := ringWeight_nonneg (x := sqRadius v) hs
  have h4 : √(sqRadius v) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have h5 : -(ringWeight s (sqRadius v) * √(sqRadius v)) ≤ v.1 * ringWeight s (sqRadius v) := by
    nlinarith [abs_le.1 h2]
  unfold ringFun
  nlinarith [sq_nonneg ‖v.2.2‖, sqRadius_nonneg v, hs.1, hs.2]

/-- The facts at a critical point with `μ = 1` outside the sphere of radius `1/2`. -/
theorem critical_of_one (hs : s ∈ Icc (0 : ℝ) 1) (hR : 1 / 4 < sqRadius v)
    (h : fderiv ℝ (ringFun 1 s) v = 0) :
    v.2.2 = 0 ∧ v.2.1 = 0 ∧
      (|sqRadius v - 1| ≤ 1 / 32 ∧ 31 / 32 ≤ |v.1| ∧ |v.1| ≤ 2) ∧
      4 * sqRadius v * (sqRadius v - 1) +
      v.1 * s / 16 = 0 ∧ |v.1 * ringWeight s (sqRadius v)| = (1 - s) + s * |v.1| := by
  have hx : 0 < sqRadius v := lt_trans (by norm_num) hR
  have hψ : 0 < ringWeight s (sqRadius v) := by
    rw [ringWeight_of_gt hR]
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · rw [← h0]; positivity
    · exact add_pos_of_nonneg_of_pos (div_nonneg (by linarith [hs.2]) (Real.sqrt_nonneg _)) h0
  obtain ⟨hw, hu, hR', he⟩ := axis_of_fderiv_ringFun_eq_zero h hψ
  rw [two_mul_deriv_ringWeight hR] at he
  have hr : √(sqRadius v) = |v.1| := by rw [hR', Real.sqrt_sq_eq_abs]
  have hr0 : 1 / 2 < |v.1| := by nlinarith [sq_abs v.1, abs_nonneg v.1]
  refine ⟨hw, hu, ?_, he, ?_⟩
  · suffices hb : |sqRadius v - 1| ≤ 1 / 32 by
      obtain ⟨hb1, hb2⟩ := abs_le.1 hb
      exact ⟨hb, by nlinarith [sq_abs v.1], by nlinarith [sq_abs v.1]⟩
    have h4 : 4 * sqRadius v * |sqRadius v - 1| ≤ |v.1| / 16 := by
      have : |4 * sqRadius v * (sqRadius v - 1)| = |v.1| * s / 16 := by
        rw [eq_neg_of_add_eq_zero_left he, abs_neg, abs_div, abs_mul, abs_of_nonneg hs.1]
        norm_num
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * sqRadius v)] at this
      nlinarith [abs_nonneg v.1, hs.2]
    nlinarith [sq_abs v.1, abs_nonneg (sqRadius v - 1)]
  · rw [abs_mul, abs_of_pos hψ, ringWeight_of_gt hR, hr]
    field_simp

/-- Along the path the levels near zero are regular. -/
theorem fderiv_ringFun_ne_zero_of_abs_le (hμ : μ ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (h1 : μ = 1 ∨ s = 1) (hv : |ringFun μ s v| ≤ 1 / 8192) :
    fderiv ℝ (ringFun μ s) v ≠ 0 := by
  intro h
  obtain ⟨hv1, hv2⟩ := abs_le.1 hv
  rcases h1 with rfl | rfl
  · rcases le_or_gt (sqRadius v) (1 / 4) with hR | hR
    · linarith [half_le_ringFun hs hR]
    obtain ⟨hw, -, ⟨hb, hr, -⟩, -, hz⟩ := critical_of_one hs hR h
    have hlow : 31 / 32 ≤ |v.1 * ringWeight s (sqRadius v)| := by rw [hz]; nlinarith [hs.1, hs.2]
    have hsq : (sqRadius v - 1) ^ 2 ≤ 1 / 1024 := by
      nlinarith [sq_abs (sqRadius v - 1), abs_nonneg (sqRadius v - 1)]
    simp only [ringFun, hw, norm_zero] at hv1 hv2
    rcases le_abs.1 hlow with h' | h' <;> nlinarith [sq_nonneg (sqRadius v - 1)]
  · obtain ⟨hw, hu, hR, he⟩ := axis_of_fderiv_ringFun_eq_zero h (by rw [ringWeight_one]; norm_num)
    rw [deriv_ringWeight_one, ringWeight_one, mul_zero, zero_add, mul_one] at he
    simp only [ringFun, hw, norm_zero, ringWeight_one, mul_one] at hv1 hv2
    rw [hR] at he hv1 hv2
    have hz : v.1 ≠ 0 := fun h0 => by
      have := equations_of_fderiv_ringFun_eq_zero h
      rw [h0, mul_zero, zero_add, ringWeight_one] at this
      norm_num at this
    have he' : v.1 * (v.1 ^ 2 - μ) = -1 / 64 := by
      apply mul_left_cancel₀ hz
      linear_combination he / 4
    have hf : v.1 * ((v.1 ^ 2 - μ) ^ 2 + v.1 / 16) = (3 * v.1 ^ 2 + μ) / 64 := by
      linear_combination (v.1 ^ 2 - μ) * he'
    have hb : 3 * v.1 ^ 2 + μ ≤ |v.1| / 128 := by
      have h' : |v.1 * ((v.1 ^ 2 - μ) ^ 2 + v.1 / 16)| ≤ |v.1| * (1 / 8192) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
      rw [hf, abs_of_nonneg (div_nonneg (by nlinarith [hμ.1]) (by norm_num))] at h'
      linarith
    have hr : |v.1| ≤ 1 / 384 := by nlinarith [sq_abs v.1, hμ.1, abs_pos.2 hz]
    have habs : |v.1| * |v.1 ^ 2 - μ| = 1 / 64 := by rw [← abs_mul, he']; norm_num
    have hle : |v.1 ^ 2 - μ| ≤ 1 / 128 :=
      abs_le.2 ⟨by nlinarith [sq_nonneg v.1, hμ.1], by nlinarith [sq_nonneg v.1, hμ.1]⟩
    nlinarith [abs_nonneg v.1, abs_nonneg (v.1 ^ 2 - μ)]

/-- Along the path the levels from `7/4` upwards are regular. -/
theorem fderiv_ringFun_ne_zero_of_top (hμ : μ ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (h1 : μ = 1 ∨ s = 1) (hv : 7 / 4 ≤ ringFun μ s v) :
    fderiv ℝ (ringFun μ s) v ≠ 0 := by
  intro h
  obtain ⟨hw, -, -⟩ := equations_of_fderiv_ringFun_eq_zero h
  simp only [ringFun, hw, norm_zero] at hv
  rcases h1 with rfl | rfl
  · rcases le_or_gt (sqRadius v) (1 / 4) with hR | hR
    · have h1 := ringWeight_mul_sqrt_le (x := sqRadius v) hs
      have h2 := abs_fst_le_sqrt_sqRadius v
      have h3 := ringWeight_nonneg (x := sqRadius v) hs
      have h4 : √(sqRadius v) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
      nlinarith [abs_le.1 h2, sqRadius_nonneg v, hs.1, hs.2]
    obtain ⟨-, -, ⟨hb, -, hr⟩, -, hz⟩ := critical_of_one hs hR h
    have hz' : v.1 * ringWeight s (sqRadius v) ≤ 2 :=
      (le_abs_self _).trans (by rw [hz]; nlinarith [hs.1, hs.2])
    nlinarith [abs_le.1 hb]
  · obtain ⟨-, -, hR, he⟩ := axis_of_fderiv_ringFun_eq_zero h (by rw [ringWeight_one]; norm_num)
    rw [deriv_ringWeight_one, ringWeight_one, mul_zero, zero_add, mul_one] at he
    simp only [ringWeight_one, mul_one] at hv
    nlinarith [sq_nonneg (sqRadius v - μ / 3), hμ.1, hμ.2]

/-- At the end of the path everything above `-η` is regular. -/
theorem fderiv_ringFun_ne_zero_of_straight (hv : -(1 / 8192) ≤ ringFun 0 1 v) :
    fderiv ℝ (ringFun 0 1) v ≠ 0 := by
  intro h
  obtain ⟨hw, -, hR, he⟩ := axis_of_fderiv_ringFun_eq_zero h (by rw [ringWeight_one]; norm_num)
  rw [deriv_ringWeight_one, ringWeight_one, mul_zero, zero_add, mul_one] at he
  obtain ⟨-, hA, -⟩ := equations_of_fderiv_ringFun_eq_zero h
  simp only [radialCoeff, deriv_ringWeight_one, ringWeight_one] at hA
  simp only [ringFun, hw, norm_zero, ringWeight_one, mul_one] at hv
  rw [hR] at hA hv he
  have h3 : v.1 ^ 3 = -1 / 64 := by linarith
  have hz : v.1 = -1 / 4 := by
    nlinarith [sq_nonneg (v.1 + 1 / 4), sq_nonneg (v.1 - 1 / 8), sq_nonneg v.1]
  rw [hz] at hv
  norm_num at hv

/-- The only critical point of the slab from `-η` to `3/8` is the north pole. -/
theorem eq_pole_of_fderiv_ringFun_eq_zero (h1 : -(1 / 8192) ≤ ringFun 1 0 v)
    (h2 : ringFun 1 0 v ≤ 3 / 8) (h : fderiv ℝ (ringFun 1 0) v = 0) : v = (1, 0, 0) := by
  have hs : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rcases le_or_gt (sqRadius v) (1 / 4) with hR | hR
  · linarith [half_le_ringFun hs hR]
  obtain ⟨hw, hu, -, he, -⟩ := critical_of_one hs hR h
  have hx : sqRadius v = 1 := by
    have : sqRadius v * (sqRadius v - 1) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left (by linarith)]
  have hz : v.1 ^ 2 = 1 := by simpa [sqRadius, hu] using hx
  rcases sq_eq_one_iff.1 hz with hz | hz
  · exact Prod.ext hz (Prod.ext hu hw)
  · simp [ringFun, hx, hw, hz, ringWeight_of_gt (s := 0) (by norm_num : (1 : ℝ) / 4 < 1)] at h1
    norm_num at h1

omit [InnerProductSpace ℝ U] [InnerProductSpace ℝ W] in
/-- The sublevel sets, over the square of parameters, lie in bounded sets. -/
theorem sqRadius_add_sq_le {C : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (hv : ringFun μ s v ≤ C) : sqRadius v + ‖v.2.2‖ ^ 2 ≤ 2 * C + 4 := by
  have h1 := ringWeight_mul_sqrt_le (x := sqRadius v) hs
  have h2 := abs_fst_le_sqrt_sqRadius v
  have h3 := ringWeight_nonneg (x := sqRadius v) hs
  have h4 : √(sqRadius v) ≤ (1 + sqRadius v) / 2 := by
    nlinarith [Real.sq_sqrt (sqRadius_nonneg v), sq_nonneg (√(sqRadius v) - 1)]
  have h5 : -(1 + √(sqRadius v)) ≤ v.1 * ringWeight s (sqRadius v) := by
    have : -(ringWeight s (sqRadius v) * √(sqRadius v)) ≤ v.1 * ringWeight s (sqRadius v) := by
      nlinarith [abs_le.1 h2]
    nlinarith [hs.1, hs.2, Real.sqrt_nonneg (sqRadius v)]
  unfold ringFun at hv
  nlinarith [sq_nonneg (sqRadius v - μ - 1 / 2), sqRadius_nonneg v, sq_nonneg ‖v.2.2‖, hμ.1, hμ.2]

/-- The sublevel sets over the square of parameters are compact. -/
theorem isCompact_sublevel [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] (C : ℝ) :
    IsCompact {p : (ℝ × ℝ) × (ℝ × U × W) | p.1 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      ringFun p.1.1 p.1.2 p.2 ≤ C} := by
  set B : ℝ := √(max (2 * C + 4) 0) with hB
  refine (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).prod ((isCompact_Icc (a := -B) (b := B)).prod
    ((isCompact_closedBall (0 : U) B).prod (isCompact_closedBall (0 : W) B)))).of_isClosed_subset
    (((isClosed_Icc.prod isClosed_Icc).preimage continuous_fst).inter
      (isClosed_le contDiff_ringFun.continuous continuous_const)) ?_
  rintro ⟨⟨μ', s'⟩, z, u, w⟩ ⟨⟨hμ', hs'⟩, hv⟩
  have h := sqRadius_add_sq_le hμ' hs' hv
  simp only [sqRadius] at h
  have hm := le_max_left (2 * C + 4) 0
  refine ⟨⟨hμ', hs'⟩, ?_, ?_, ?_⟩
  · exact abs_le.1 (Real.abs_le_sqrt (by nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖w‖]))
  · exact mem_closedBall_zero_iff.2
      (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg z, sq_nonneg ‖w‖]))
  · exact mem_closedBall_zero_iff.2
      (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖u‖, sq_nonneg z]))

end HigherBord.TorusHandle
