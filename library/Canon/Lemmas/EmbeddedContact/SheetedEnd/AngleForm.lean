/-
The differential of the argument of the difference of two values of a holomorphic curve.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.PairForm

/-!
# The differential of the argument

Near a closed orbit a holomorphic curve is a function with several values. The differential of the
argument of the difference of two values, cut off where the values are close to each other, has an
exterior derivative that is nearly positive.

## Main definition

* `EmbeddedContact.Ends.angleForm R T z z' L L'`: the form, for values `z`, `z'` with derivatives
  `L`, `L'`.

## Main result

* `EmbeddedContact.Ends.IsFibredTube.exists_angleForm`: its exterior derivative.
-/

open Complex Filter Topology Function
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {R T : ℝ}

/-- The differential of the argument of the difference of two values, with a factor that vanishes
for distances below `exp (-R - T)`. -/
def angleForm (R T : ℝ) (z z' : ℂ) (L L' : ℝ × ℝ →L[ℝ] ℂ) : ℝ × ℝ →L[ℝ] ℝ :=
  Real.smoothTransition (1 + (Real.log ‖z - z'‖ + R) / T) • imCLM.comp ((z - z')⁻¹ • (L - L'))

theorem norm_angleForm_le (hT : 0 < T) (z z' : ℂ) (L L' : ℝ × ℝ →L[ℝ] ℂ) :
    ‖angleForm R T z z' L L'‖ ≤ Real.exp (R + T) * ‖L - L'‖ := by
  refine le_trans ?_ (smoothTransition_mul_div_le hT (z - z') (norm_nonneg (L - L')))
  rw [angleForm, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.smoothTransition.nonneg _)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [imCLM_norm, one_mul, norm_smul, norm_inv, inv_mul_eq_div]

/-- The form vanishes where the values are very close to each other. -/
theorem angleForm_of_norm_le (hT : 0 < T) {z z' : ℂ} (h : ‖z - z'‖ ≤ Real.exp (-(R + T)))
    (L L' : ℝ × ℝ →L[ℝ] ℂ) : angleForm R T z z' L L' = 0 := by
  rcases eq_or_ne (z - z') 0 with h0 | h0
  · have h1 : (z - z')⁻¹ • (L - L') = 0 := by ext <;> simp [h0]
    rw [angleForm, h1, ContinuousLinearMap.comp_zero, smul_zero]
  · have h1 : Real.log ‖z - z'‖ ≤ -(R + T) := by
      rwa [Real.log_le_iff_le_exp (norm_pos_iff.2 h0)]
    rw [angleForm, Real.smoothTransition.zero_of_nonpos, zero_smul]
    have : (Real.log ‖z - z'‖ + R) / T ≤ -1 := by
      rw [div_le_iff₀ hT]
      linarith
    linarith

/-- The form where the values are not close to each other. -/
theorem angleForm_of_le (hT : 0 < T) {z z' : ℂ} (h : -R ≤ Real.log ‖z - z'‖)
    (L L' : ℝ × ℝ →L[ℝ] ℂ) : angleForm R T z z' L L' = imCLM.comp ((z - z')⁻¹ • (L - L')) := by
  rw [angleForm, Real.smoothTransition.one_of_one_le
    (le_add_of_nonneg_right (div_nonneg (by linarith) hT.le)), one_smul]

/-- The exterior derivative of the form. -/
theorem IsFibredTube.exists_angleForm (hK : IsFibredTube K) (r : ℝ) : ∃ C c, 0 ≤ C ∧ 0 < c ∧
    ∀ {f g : ℝ × ℝ → ℂ} {x : ℝ × ℝ}, ContDiffAt ℝ ∞ f x → ContDiffAt ℝ ∞ g x → ‖f x‖ ≤ r →
      ‖g x‖ ≤ r → IsComplexSlope K (x.2, f x) (fderiv ℝ f x) →
      IsComplexSlope K (x.2, g x) (fderiv ℝ g x) → ∀ {R T : ℝ}, 0 < T →
      let β := fun x => angleForm R T (f x) (g x) (fderiv ℝ f x) (fderiv ℝ g x)
      ContDiffAt ℝ 1 β x ∧
        T⁻¹ * deriv Real.smoothTransition (1 + (Real.log ‖f x - g x‖ + R) / T) *
            (c * (‖fderiv ℝ f x - fderiv ℝ g x‖ / ‖f x - g x‖) ^ 2 -
              C * (1 + ‖fderiv ℝ g x‖) ^ 2) ≤
        fderiv ℝ β x (1, 0) (0, 1) - fderiv ℝ β x (0, 1) (1, 0) := by
  obtain ⟨C, c, hC, hc, h⟩ := hK.exists_pairForm r
  refine ⟨C, c, hC, hc, fun {f g x} hf hg hfx hgx hL hL' {R T} hT => ?_⟩
  obtain hfg | hfg := eq_or_ne (f x) (g x)
  · have h1 : (fun x => angleForm R T (f x) (g x) (fderiv ℝ f x) (fderiv ℝ g x)) =ᶠ[𝓝 x]
        fun _ => 0 := by
      have h2 : ContinuousAt (fun x => ‖f x - g x‖) x :=
        (hf.continuousAt.sub hg.continuousAt).norm
      filter_upwards [h2.eventually_lt_const (u := Real.exp (-(R + T)))
        (by simp [hfg, Real.exp_pos])] with x' hx'
      exact angleForm_of_norm_le hT hx'.le _ _
    refine ⟨contDiffAt_const.congr_of_eventuallyEq h1, ?_⟩
    have h2 := mul_nonneg (inv_nonneg.2 hT.le)
      (deriv_smoothTransition_nonneg (1 + (Real.log ‖f x - g x‖ + R) / T))
    simp only [h1.fderiv_eq, fderiv_fun_const, Pi.zero_apply, zero_apply, sub_self]
    refine mul_nonpos_of_nonneg_of_nonpos h2 ?_
    rw [hfg, sub_self, norm_zero, div_zero, zero_pow two_ne_zero, mul_zero, zero_sub]
    exact neg_nonpos.2 (by positivity)
  have hκ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hr (r : ℝ) : HasDerivAt (fun r => 1 + (r + R) / T) (1 / T) r :=
    (((hasDerivAt_id r).add_const R).div_const T).const_add 1
  have hG₁ (r : ℝ) : HasDerivAt (fun r => Real.smoothTransition (1 + (r + R) / T))
      (T⁻¹ * deriv Real.smoothTransition (1 + (r + R) / T)) r :=
    ((hκ.differentiable (by simp) _).hasDerivAt.comp r (hr r)).congr_deriv (by ring)
  have hG₂ (r : ℝ) : HasDerivAt
      (fun r => ∫ v in (0 : ℝ)..r, Real.smoothTransition (1 + (v + R) / T))
      (Real.smoothTransition (1 + (r + R) / T)) r := by
    have hc : Continuous fun v => Real.smoothTransition (1 + (v + R) / T) :=
      Real.smoothTransition.continuous.comp (by fun_prop)
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have h1 := h (a := fun _ => 1) (a' := fun _ => 0) (a'' := fun _ => 0)
    (fun s => hasDerivAt_const s 1) (fun s => hasDerivAt_const s 0) hG₁ hG₂ continuous_const
    (by
      have := continuous_deriv_smoothTransition
      fun_prop) hf hg hfx hgx hfg hL hL' zero_le_one
    (mul_nonneg (by positivity) (deriv_smoothTransition_nonneg _))
  simpa only [angleForm, pairForm, one_mul, zero_mul, zero_smul, add_zero, abs_zero, sub_zero]
    using h1

end EmbeddedContact.Ends
