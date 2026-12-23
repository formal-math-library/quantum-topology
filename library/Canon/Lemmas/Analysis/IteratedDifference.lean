/-
Repeated differences of a smooth function are bounded by its derivatives in `L²`.
-/
import Canon.Lemmas.Analysis.ShortArc
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Differences of smooth functions

The repeated difference of order `m` of a smooth function for the step `h • v` is at most `h ^ m`
times its derivative of order `m` along `v`, in `L²`.

## Main results

* `Analysis.lintegral_fwdDiff_iter_le`: this bound.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

namespace Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F}

/-- The difference of a smooth function and its translate. -/
theorem lintegral_fwdDiff_le (hf : ContDiff ℝ ∞ f) (v : E) {S T : Set E} (hS : MeasurableSet S)
    (hT : MeasurableSet T) {h : ℝ} (hh : 0 ≤ h) (hST : ∀ p ∈ S, ∀ s ∈ Icc 0 h, p + s • v ∈ T) :
    ∫⁻ p in S, ‖fwdDiff (h • v) f p‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal h ^ 2 * ∫⁻ p in T, ‖fderiv ℝ f p v‖ₑ ^ 2 ∂μ := by
  set G : E → ℝ≥0∞ := fun p => ‖fderiv ℝ f p v‖ₑ ^ 2
  have hG : Continuous G := (ENNReal.continuous_pow 2).comp
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).enorm
  have hc : Continuous fun z : E × ℝ => z.1 + z.2 • v := by fun_prop
  have h1 (p : E) : ‖fwdDiff (h • v) f p‖ₑ ^ 2 ≤
      ENNReal.ofReal h * ∫⁻ s in Icc 0 h, G (p + s • v) := by
    have h2 : ContDiff ℝ ∞ fun s : ℝ => f (p + s • v) := hf.comp (by fun_prop)
    have h3 (s : ℝ) : deriv (fun s : ℝ => f (p + s • v)) s = fderiv ℝ f (p + s • v) v := by
      have h4 : HasDerivAt (fun s : ℝ => p + s • v) v s := by
        simpa using ((hasDerivAt_id s).smul_const v).const_add p
      exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h4).deriv
    have h4 := enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc
      (h2.contDiffOn.of_le (by exact_mod_cast le_top)) hh
    simp only [h3, zero_smul, add_zero] at h4
    refine (pow_le_pow_left' h4 2).trans ((Analysis.ShortArc.sq_lintegral_le _ ?_).trans_eq ?_)
    · exact (((hf.continuous_fderiv (by simp)).comp
        (by fun_prop : Continuous fun s : ℝ => p + s • v)).clm_apply
          continuous_const).enorm.aemeasurable
    · rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
  calc ∫⁻ p in S, ‖fwdDiff (h • v) f p‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ p in S, ENNReal.ofReal h * (∫⁻ s in Icc 0 h, G (p + s • v)) ∂μ := lintegral_mono h1
    _ = ENNReal.ofReal h * ∫⁻ s in Icc (0 : ℝ) h, (∫⁻ p in S, G (p + s • v) ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap]
        exact (hG.comp hc).aemeasurable
    _ ≤ ENNReal.ofReal h * ∫⁻ _ in Icc (0 : ℝ) h, (∫⁻ p in T, G p ∂μ) := by
        refine mul_le_mul_right (setLIntegral_mono' measurableSet_Icc fun s hs => ?_) _
        rw [← lintegral_indicator hS, ← lintegral_indicator hT,
          ← lintegral_add_right_eq_self (T.indicator G) (s • v)]
        refine lintegral_mono fun p => ?_
        by_cases hp : p ∈ S
        · rw [indicator_of_mem hp, indicator_of_mem (hST p hp s hs)]
        · rw [indicator_of_notMem hp]
          exact zero_le
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero]
        ring

/-- Repeated differences of a smooth function. -/
theorem lintegral_fwdDiff_iter_le (hf : ContDiff ℝ ∞ f) (v : E) (m : ℕ) {S T : Set E}
    (hT : IsClosed T) {h : ℝ} (hh : 0 ≤ h)
    (hST : ∀ p ∈ S, ∀ s ∈ Icc 0 (m * h), p + s • v ∈ T) :
    ∫⁻ p in S, ‖(fwdDiff (h • v))^[m] f p‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal h ^ (2 * m) * ∫⁻ p in T, ‖iteratedFDeriv ℝ m f p fun _ => v‖ₑ ^ 2 ∂μ := by
  induction m generalizing f T with
  | zero =>
    simp only [Function.iterate_zero, id, mul_zero, pow_zero, one_mul, iteratedFDeriv_zero_apply]
    exact lintegral_mono_set fun p hp => by simpa using hST p hp 0 (by simp)
  | succ m ih =>
    set T' := {p : E | ∀ s ∈ Icc 0 h, p + s • v ∈ T}
    have hT' : IsClosed T' := by
      have h1 : T' = ⋂ s ∈ Icc 0 h, (fun p => p + s • v) ⁻¹' T := by ext; simp [T']
      rw [h1]
      exact isClosed_biInter fun s _ => hT.preimage (by fun_prop)
    have hg : ContDiff ℝ ∞ (fwdDiff (h • v) f) := (hf.comp (by fun_prop)).sub hf
    have h1 := ih hg hT' fun p hp s hs r hr => by
      rw [add_assoc, ← add_smul]
      refine hST p hp _ ⟨add_nonneg hs.1 hr.1, (add_le_add hs.2 hr.2).trans_eq ?_⟩
      push_cast
      ring
    set φ : E → F := fun p => iteratedFDeriv ℝ m f p fun _ => v
    have hφ : ContDiff ℝ ∞ φ :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E) F fun _ => v).contDiff.comp
        (hf.iteratedFDeriv_right (m := ∞) (i := m) (by exact_mod_cast le_top))
    have h2 (p : E) : iteratedFDeriv ℝ m (fwdDiff (h • v) f) p (fun _ => v) =
        fwdDiff (h • v) φ p := by
      have h3 : fwdDiff (h • v) f = (fun q => f (q + h • v)) - f := rfl
      have h4 : ContDiff ℝ ∞ fun q => f (q + h • v) := hf.comp (by fun_prop)
      rw [h3, iteratedFDeriv_sub_apply (h4.contDiffAt.of_le (by exact_mod_cast le_top))
        (hf.contDiffAt.of_le (by exact_mod_cast le_top)), iteratedFDeriv_comp_add_right]
      rfl
    have h3 (p : E) : fderiv ℝ φ p v = iteratedFDeriv ℝ (m + 1) f p fun _ => v :=
      (DifferentiableAt.iteratedFDeriv_succ_apply_left' (m := fun _ => v)
        (hf.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _) p)).symm
    rw [Function.iterate_succ_apply]
    refine h1.trans ?_
    simp only [h2]
    refine (mul_le_mul_right (lintegral_fwdDiff_le hφ v hT'.measurableSet hT.measurableSet hh
      fun p hp => hp) _).trans_eq ?_
    simp only [h3]
    ring

end Analysis
