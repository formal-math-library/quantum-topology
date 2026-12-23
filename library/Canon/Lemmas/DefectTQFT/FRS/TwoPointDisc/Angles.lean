/-
The directions of the legs of the two-point drawing on the disc.
-/
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Loop
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The directions of the legs

The two legs of the drawing leave the coupons radially and turn, as their depth `1 - δ` falls,
the upper one up to the direction `π / 2`, the lower one first rising past its coupon and then
down to `-π / 2`; from `δ = 1 / 25` on both are vertical.

## Main definitions

* `DefectTQFT.TwoPointDisc.northAngle`, `DefectTQFT.TwoPointDisc.southAngle`: the directions.

## Main results

* `DefectTQFT.TwoPointDisc.southAngle_lt_northAngle`: they are apart.
* `DefectTQFT.TwoPointDisc.hasDerivAt_southAngle_of_nonneg`: the lower one before it is horizontal.
-/

open Set Real
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.TwoPointDisc

/-- The direction of the attaching place of the upper leg. -/
def alpha : ℝ := arctan (26 / 21)

/-- The direction of the attaching place of the lower leg. -/
def beta : ℝ := arctan (2 / 21)

/-- A convex smooth rise from `0`, of slope at most `1`. -/
def rise (t : ℝ) : ℝ := t * expNegInvGlue (1000 * t)

/-- The slope of the rise. -/
def riseSlope (t : ℝ) : ℝ := deriv rise t

/-- A monotone smooth change from the identity to the constant `beta + π / 2`. -/
def clamp (v : ℝ) : ℝ := v + (beta + π / 2 - v) * smoothTransition ((v - beta) / (π / 2))

/-- The direction of the upper leg. -/
def northAngle (δ : ℝ) : ℝ :=
  alpha + (π / 2 - alpha) * smoothTransition ((δ - 1 / 500) / (19 / 500))

/-- The direction of the lower leg. -/
def southAngle (δ : ℝ) : ℝ := beta - clamp (50 * rise (δ - 1 / 500))

theorem beta_pos : 0 < beta := arctan_pos.2 (by norm_num)

theorem beta_le : beta ≤ 2 / 21 := by
  have h : beta ≤ Real.tan beta := Real.le_tan beta_pos.le (arctan_lt_pi_div_two _)
  rwa [beta, tan_arctan] at h

theorem beta_lt_alpha : beta < alpha := arctan_strictMono (by norm_num)

theorem alpha_lt : alpha < π / 2 := arctan_lt_pi_div_two _

theorem alpha_pos : 0 < alpha := arctan_pos.2 (by norm_num)

theorem contDiff_rise : ContDiff ℝ ∞ rise :=
  contDiff_id.mul (expNegInvGlue.contDiff.comp (by fun_prop))

theorem contDiff_riseSlope : ContDiff ℝ ∞ riseSlope :=
  (contDiff_infty_iff_deriv.1 contDiff_rise).2

theorem rise_of_nonpos {t : ℝ} (h : t ≤ 0) : rise t = 0 := by
  simp [rise, expNegInvGlue.zero_of_nonpos (by linarith : 1000 * t ≤ 0)]

theorem rise_of_pos {t : ℝ} (h : 0 < t) : rise t = t * Real.exp (-(1000 * t)⁻¹) := by
  rw [rise, expNegInvGlue, if_neg (by linarith)]

theorem rise_pos {t : ℝ} (h : 0 < t) : 0 < rise t := by
  rw [rise_of_pos h]
  positivity

theorem sub_le_rise (t : ℝ) : t - 1 / 1000 ≤ rise t := by
  rcases le_or_gt t 0 with h | h
  · rw [rise_of_nonpos h]
    linarith
  · rw [rise_of_pos h]
    have h1 := Real.add_one_le_exp (-(1000 * t)⁻¹)
    have h2 : t * (1000 * t)⁻¹ = 1 / 1000 := by field_simp
    nlinarith

theorem riseSlope_of_pos {t : ℝ} (h : 0 < t) :
    riseSlope t = Real.exp (-(1000 * t)⁻¹) * (1 + (1000 * t)⁻¹) := by
  have h1 : HasDerivAt (fun v => v * Real.exp (-(1000 * v)⁻¹))
      (1 * Real.exp (-(1000 * t)⁻¹) +
        t * (Real.exp (-(1000 * t)⁻¹) * -(-(1000 * 1) / (1000 * t) ^ 2))) t :=
    (hasDerivAt_id t).mul (((hasDerivAt_id t).const_mul 1000).fun_inv (by simp; linarith)
      |>.fun_neg.exp)
  have he : rise =ᶠ[𝓝 t] fun v => v * Real.exp (-(1000 * v)⁻¹) := by
    filter_upwards [eventually_gt_nhds h] with v hv using rise_of_pos hv
  rw [riseSlope, he.deriv_eq, h1.deriv]
  field_simp

theorem riseSlope_of_nonpos {t : ℝ} (h : t ≤ 0) : riseSlope t = 0 := by
  rcases h.lt_or_eq with h | rfl
  · have he : rise =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds h] with v hv using rise_of_nonpos hv.le
    rw [riseSlope, he.deriv_eq, deriv_const]
  · refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun v => ?_)
    rw [rise_of_nonpos le_rfl]
    rcases le_or_gt v 0 with h | h
    · rw [rise_of_nonpos h]
    · exact (rise_pos h).le

theorem riseSlope_nonneg (t : ℝ) : 0 ≤ riseSlope t := by
  rcases le_or_gt t 0 with h | h
  · rw [riseSlope_of_nonpos h]
  · rw [riseSlope_of_pos h]
    positivity

theorem riseSlope_pos {t : ℝ} (h : 0 < t) : 0 < riseSlope t := by
  rw [riseSlope_of_pos h]
  positivity

theorem riseSlope_le_one (t : ℝ) : riseSlope t ≤ 1 := by
  rcases le_or_gt t 0 with h | h
  · rw [riseSlope_of_nonpos h]
    exact zero_le_one
  · rw [riseSlope_of_pos h, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    linarith [Real.add_one_le_exp (1000 * t)⁻¹]

theorem deriv_riseSlope_nonneg (t : ℝ) : 0 ≤ deriv riseSlope t := by
  refine Monotone.deriv_nonneg ?_
  intro s t hst
  rcases le_or_gt s 0 with hs | hs
  · rw [riseSlope_of_nonpos hs]
    exact riseSlope_nonneg t
  · rw [riseSlope_of_pos hs, riseSlope_of_pos (hs.trans_le hst)]
    have hx : (1000 * t)⁻¹ ≤ (1000 * s)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    have hy : 0 < (1000 * t)⁻¹ := inv_pos.2 (by linarith)
    generalize (1000 * t)⁻¹ = y at hx hy ⊢
    generalize (1000 * s)⁻¹ = x at hx ⊢
    have h := Real.add_one_le_exp (x - y)
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at h
    rw [Real.exp_neg, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), ← mul_assoc,
      mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    nlinarith [mul_nonneg (mul_nonneg hy.le (sub_nonneg.2 hx)) (Real.exp_pos y).le,
      mul_le_mul_of_nonneg_right h (by linarith : (0 : ℝ) ≤ 1 + y)]

theorem contDiff_clamp : ContDiff ℝ ∞ clamp :=
  contDiff_id.add ((contDiff_const.sub contDiff_id).mul
    (smoothTransition.contDiff.comp (by fun_prop)))

theorem clamp_of_le {v : ℝ} (h : v ≤ beta) : clamp v = v := by
  simp [clamp, smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (by positivity : (0 : ℝ) ≤ π / 2))]

theorem clamp_of_ge {v : ℝ} (h : beta + π / 2 ≤ v) : clamp v = beta + π / 2 := by
  rw [clamp, smoothTransition.one_of_one_le]
  · ring
  · rw [le_div_iff₀ (by positivity)]
    linarith

theorem deriv_clamp_nonneg (v : ℝ) : 0 ≤ deriv clamp v := by
  rcases le_or_gt (beta + π / 2) v with h | h
  · rcases h.lt_or_eq with h | h
    · have he : clamp =ᶠ[𝓝 v] fun _ => beta + π / 2 := by
        filter_upwards [eventually_gt_nhds h] with w hw using clamp_of_ge hw.le
      rw [he.deriv_eq, deriv_const]
    · refine le_of_eq (IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun w => ?_)).symm
      rw [clamp_of_ge h.le]
      rcases le_or_gt (beta + π / 2) w with hw | hw
      · rw [clamp_of_ge hw]
      · have h1 := smoothTransition.le_one ((w - beta) / (π / 2))
        simp only [clamp]
        nlinarith
  · set f := fun w : ℝ => smoothTransition ((w - beta) / (π / 2)) with hf
    have hfd : DifferentiableAt ℝ f v :=
      ((smoothTransition.contDiff.comp (by fun_prop) : ContDiff ℝ ∞ f).differentiable
        (by simp)) v
    have hd : HasDerivAt clamp (1 + (-1 * f v + (beta + π / 2 - v) * deriv f v)) v :=
      (hasDerivAt_id v).add (((hasDerivAt_id v).const_sub (beta + π / 2)).mul hfd.hasDerivAt)
    rw [hd.deriv]
    have hm : Monotone f := smoothTransition.monotone.comp fun a b hab => by gcongr
    have h1 := smoothTransition.le_one ((v - beta) / (π / 2))
    have h2 : 0 ≤ deriv f v := hm.deriv_nonneg
    nlinarith [show f v = smoothTransition ((v - beta) / (π / 2)) from rfl]

theorem monotone_clamp : Monotone clamp :=
  monotone_of_deriv_nonneg (contDiff_clamp.differentiable (by simp)) deriv_clamp_nonneg

theorem clamp_le (v : ℝ) : clamp v ≤ beta + π / 2 := by
  refine (monotone_clamp (le_max_left v (beta + π / 2))).trans_eq (clamp_of_ge (le_max_right _ _))

theorem contDiff_northAngle : ContDiff ℝ ∞ northAngle :=
  contDiff_const.add (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop)))

theorem contDiff_southAngle : ContDiff ℝ ∞ southAngle :=
  contDiff_const.sub (contDiff_clamp.comp
    (contDiff_const.mul (contDiff_rise.comp (by fun_prop))))

theorem northAngle_mem (δ : ℝ) : northAngle δ ∈ Icc alpha (π / 2) := by
  have h1 := smoothTransition.le_one ((δ - 1 / 500) / (19 / 500))
  have h0 := smoothTransition.nonneg ((δ - 1 / 500) / (19 / 500))
  have := alpha_lt
  constructor <;> simp only [northAngle] <;> nlinarith

theorem monotone_northAngle : Monotone northAngle := fun a b h => by
  have := alpha_lt
  have := smoothTransition.monotone
    (show (a - 1 / 500) / (19 / 500) ≤ (b - 1 / 500) / (19 / 500) by gcongr)
  simp only [northAngle]
  nlinarith

theorem deriv_northAngle_nonneg (δ : ℝ) : 0 ≤ deriv northAngle δ :=
  monotone_northAngle.deriv_nonneg

theorem monotone_rise : Monotone rise :=
  monotone_of_deriv_nonneg (contDiff_rise.differentiable (by simp)) riseSlope_nonneg

theorem antitone_southAngle : Antitone southAngle := fun _ _ h =>
  sub_le_sub_left (monotone_clamp (mul_le_mul_of_nonneg_left
    (monotone_rise (sub_le_sub_right h _)) (by norm_num))) _

theorem deriv_southAngle_nonpos (δ : ℝ) : deriv southAngle δ ≤ 0 :=
  antitone_southAngle.deriv_nonpos

theorem southAngle_of_le {δ : ℝ} (h : δ ≤ 1 / 500) : southAngle δ = beta := by
  rw [southAngle, rise_of_nonpos (by linarith), mul_zero, clamp_of_le beta_pos.le, sub_zero]

theorem northAngle_of_le {δ : ℝ} (h : δ ≤ 1 / 500) : northAngle δ = alpha := by
  rw [northAngle, smoothTransition.zero_of_nonpos (by
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
  ring

theorem southAngle_mem (δ : ℝ) : southAngle δ ∈ Icc (-(π / 2)) beta := by
  have h := clamp_le (50 * rise (δ - 1 / 500))
  have h0 : 0 ≤ clamp (50 * rise (δ - 1 / 500)) := by
    have h2 : (0 : ℝ) ≤ 50 * rise (δ - 1 / 500) := by
      rcases le_or_gt (δ - 1 / 500) 0 with h | h
      · rw [rise_of_nonpos h]
        norm_num
      · linarith [rise_pos h]
    simpa [clamp_of_le beta_pos.le] using monotone_clamp h2
  constructor <;> simp only [southAngle] <;> linarith

theorem southAngle_lt_northAngle (δ δ' : ℝ) : southAngle δ < northAngle δ' :=
  ((southAngle_mem δ).2.trans_lt beta_lt_alpha).trans_le (northAngle_mem δ').1

theorem northAngle_of_ge {δ : ℝ} (h : 1 / 25 ≤ δ) : northAngle δ = π / 2 := by
  rw [northAngle, smoothTransition.one_of_one_le]
  · ring
  · rw [le_div_iff₀ (by norm_num)]
    linarith

theorem southAngle_of_ge {δ : ℝ} (h : 1 / 25 ≤ δ) : southAngle δ = -(π / 2) := by
  have h1 := sub_le_rise (δ - 1 / 500)
  rw [southAngle, clamp_of_ge]
  · ring
  · have := beta_le
    have := Real.pi_lt_d2
    linarith

/-- Where the lower leg is not yet horizontal it turns with the slope of the rise. -/
theorem rise_le_of_southAngle {δ : ℝ} (h : 0 ≤ southAngle δ) :
    50 * rise (δ - 1 / 500) ≤ beta := by
  by_contra hc
  push Not at hc
  have h2 : beta ≤ clamp (50 * rise (δ - 1 / 500)) := by
    simpa [clamp_of_le le_rfl] using monotone_clamp hc.le
  have h3 : clamp (50 * rise (δ - 1 / 500)) = beta :=
    le_antisymm (by simp only [southAngle] at h; linarith) h2
  set v := 50 * rise (δ - 1 / 500)
  have hv := smoothTransition.le_one ((v - beta) / (π / 2))
  have hv0 := smoothTransition.nonneg ((v - beta) / (π / 2))
  simp only [clamp] at h3
  rcases le_or_gt v (beta + π / 2) with hle | hgt
  · nlinarith [mul_nonneg (sub_nonneg.2 hle) hv0]
  · have := clamp_of_ge hgt.le
    simp only [clamp] at this
    linarith [Real.pi_pos]

/-- The derivative of the lower direction before it is horizontal. -/
theorem hasDerivAt_southAngle_of_nonneg {δ : ℝ} (h : 0 ≤ southAngle δ) :
    HasDerivAt southAngle (-(50 * riseSlope (δ - 1 / 500))) δ := by
  have hv : 50 * rise (δ - 1 / 500) ≤ beta := rise_le_of_southAngle h
  have hc : HasDerivAt clamp 1 (50 * rise (δ - 1 / 500)) := by
    rcases hv.lt_or_eq with hv | hv
    · refine (hasDerivAt_id _).congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds hv] with w hw using clamp_of_le hw.le
    · have hd := (contDiff_clamp.differentiable (by simp) (50 * rise (δ - 1 / 500))).hasDerivAt
      have hu := hd.hasDerivWithinAt (s := Iic (50 * rise (δ - 1 / 500)))
      have hu' : HasDerivWithinAt clamp 1 (Iic (50 * rise (δ - 1 / 500)))
          (50 * rise (δ - 1 / 500)) :=
        (hasDerivAt_id _).hasDerivWithinAt.congr (fun w hw => clamp_of_le (hw.trans hv.le))
          (clamp_of_le hv.le)
      rwa [(uniqueDiffWithinAt_Iic _).eq_deriv _ hu hu'] at hd
  have hr : HasDerivAt (fun x => 50 * rise (x - 1 / 500)) (50 * riseSlope (δ - 1 / 500)) δ := by
    simpa [riseSlope] using
        (((contDiff_rise.differentiable (by simp)) (δ - 1 / 500)).hasDerivAt.comp
      δ ((hasDerivAt_id δ).sub_const _)).const_mul 50
  exact (hc.comp δ hr).const_sub beta |>.congr_deriv (by rw [_root_.one_mul])

end DefectTQFT.TwoPointDisc

end
