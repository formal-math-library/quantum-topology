/-
Integration by parts against test functions on the plane.
-/
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Canon.Lemmas.Analysis.Complex.SliceParts

/-!
# Integration by parts against test functions on the plane

## Main results

* `PlaneSlice.integral_fderiv_smul_of_contDiff`: for a continuously differentiable function the
  classical derivative is the derivative in the sense of distributions.
* `PlaneSlice.ae_re_ne_zero`: the imaginary axis is a null set.
-/

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace PlaneSlice

/-- Integration by parts of a continuously differentiable function against a test function. -/
theorem integral_fderiv_smul_of_contDiff {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (v : ℂ) {w : ℂ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hs : HasCompactSupport w) :
    ∫ z, fderiv ℝ w z v • f z = -∫ z, w z • fderiv ℝ f z v := by
  have hf' : Continuous fun z => fderiv ℝ f z v :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := (volume : Measure ℂ))
    (f := w) (g := f) (v := v)
    (hf.continuous.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      (continuous_fderiv_apply hw v) (hs.fderiv_apply ℝ v))
    (hf'.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hw.continuous hs)
    (hf.continuous.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hw.continuous hs)
    (fun x _ => (hw.differentiable (by simp)).differentiableAt)
    (fun x _ => (hf.differentiable (by simp)).differentiableAt)
  rw [h, neg_neg]

/-- The imaginary axis is a null set of the plane. -/
theorem ae_re_ne_zero : ∀ᵐ z : ℂ, z.re ≠ 0 := by
  have hp : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume 0)
  exact Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae hp

/-- Off the imaginary axis the indicator of a half plane has line derivative zero. -/
theorem hasLineDerivAt_halfPlane {z : ℂ} (hz : z.re ≠ 0) (v : ℂ) :
    HasLineDerivAt ℝ (fun u : ℂ => (Set.Iio (0 : ℝ)).indicator (fun _ => (1 : ℂ)) u.re) 0 z v := by
  refine (hasFDerivAt_const ((Set.Iio (0 : ℝ)).indicator (fun _ => (1 : ℂ)) z.re) z
    |>.congr_of_eventuallyEq ?_).hasLineDerivAt v
  rcases lt_or_gt_of_ne hz with h | h
  · filter_upwards [Complex.continuous_re.continuousAt (Iio_mem_nhds h)] with u hu
    rw [Set.indicator_of_mem (show z.re ∈ Set.Iio (0 : ℝ) from h),
      Set.indicator_of_mem (show u.re ∈ Set.Iio (0 : ℝ) from hu)]
  · filter_upwards [Complex.continuous_re.continuousAt (Ioi_mem_nhds h)] with u hu
    rw [Set.indicator_of_notMem (show z.re ∉ Set.Iio (0 : ℝ) from not_lt.2 h.le),
      Set.indicator_of_notMem (show u.re ∉ Set.Iio (0 : ℝ) from fun hc => lt_asymm (Set.mem_Iio.1 hc) hu)]

end PlaneSlice
