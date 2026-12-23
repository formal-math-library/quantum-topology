import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Plane integrals through circle averages

The integral of an integrable function over the plane is the integral over the radii `r` of `2 π r`
times its average over the circle of radius `r` about a given point.
-/

open MeasureTheory Set Real

noncomputable section

namespace ComplementaryLemmas.PlaneIntegral

/-- The polar coordinates of a point, as a point of a circle. -/
theorem polarCoord_symm_eq_circleMap (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
  rw [Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I, Complex.ofReal_cos,
    Complex.ofReal_sin]

/-- An integrable function on the plane is integrable in polar coordinates. -/
theorem integrableOn_polar {f : ℂ → ℂ} (hf : Integrable f) :
    IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * f (circleMap 0 p.1 p.2)) (Ioi 0 ×ˢ Ioo (-π) π) := by
  have h1 : Integrable fun p : ℝ × ℝ => f (Complex.measurableEquivRealProd.symm p) :=
    (Complex.volume_preserving_equiv_real_prod.symm).integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding |>.2 hf
  have h2 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (measurableSet_Ioi.prod measurableSet_Ioo)
    (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) polarCoord.symm.injOn
    (fun p : ℝ × ℝ => f (Complex.measurableEquivRealProd.symm p))).1 h1.integrableOn
  refine h2.congr_fun (fun p hp => ?_) (measurableSet_Ioi.prod measurableSet_Ioo)
  have hp1 : 0 < p.1 := hp.1
  dsimp only
  rw [det_fderivPolarCoordSymm, abs_of_pos hp1,
    Complex.measurableEquivRealProd_symm_polarCoord_symm_apply, polarCoord_symm_eq_circleMap]
  rfl

/-- The integral over a full turn, from the circle average. -/
theorem integral_circleMap (f : ℂ → ℂ) (r : ℝ) :
    ∫ t in Ioo (-π) π, f (circleMap 0 r t) = ((2 * π : ℝ) : ℂ) * circleAverage f 0 r := by
  have hper : Function.Periodic (fun t => f (circleMap 0 r t)) (2 * π) := fun t => by
    simp only [periodic_circleMap 0 r t]
  have h := hper.intervalIntegral_add_eq (-π) 0
  rw [zero_add, show -π + 2 * π = π by ring, intervalIntegral.integral_of_le (by linarith [pi_pos]),
    integral_Ioc_eq_integral_Ioo] at h
  rw [h, circleAverage_def, ← Complex.real_smul, smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul]

/-- Integration over the plane by circle averages about the origin. -/
theorem integral_eq_integral_circleAverage_zero {f : ℂ → ℂ} (hf : Integrable f) :
    ∫ z, f z = ∫ r in Ioi (0 : ℝ), ((2 * π * r : ℝ) : ℂ) * circleAverage f 0 r := by
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  simp only [polarCoord_symm_eq_circleMap, Complex.real_smul]
  rw [Measure.volume_eq_prod, setIntegral_prod _ (integrableOn_polar hf)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  dsimp only
  rw [integral_const_mul, integral_circleMap]
  push_cast
  ring

/-- **Integration over the plane by circle averages.** -/
theorem integral_eq_integral_circleAverage {f : ℂ → ℂ} (hf : Integrable f) (c : ℂ) :
    ∫ z, f z = ∫ r in Ioi (0 : ℝ), ((2 * π * r : ℝ) : ℂ) * circleAverage f c r := by
  rw [← integral_add_right_eq_self f c,
    integral_eq_integral_circleAverage_zero (hf.comp_add_right c)]
  simp only [circleAverage_map_add_const]

/-- The open annulus of radii between `ρ` and `R` about `c`. -/
def annulus (c : ℂ) (ρ R : ℝ) : Set ℂ := {z | ‖z - c‖ ∈ Ioo ρ R}

theorem measurableSet_annulus (c : ℂ) (ρ R : ℝ) : MeasurableSet (annulus c ρ R) :=
  (isOpen_Ioo.preimage (by fun_prop : Continuous fun z : ℂ => ‖z - c‖)).measurableSet

/-- Integration over an annulus by circle averages. -/
theorem setIntegral_annulus {f : ℂ → ℂ} {c : ℂ} {ρ R : ℝ} (hρ : 0 ≤ ρ)
    (hf : IntegrableOn f (annulus c ρ R)) :
    ∫ z in annulus c ρ R, f z = ∫ r in Ioo ρ R, ((2 * π * r : ℝ) : ℂ) * circleAverage f c r := by
  rw [← integral_indicator (measurableSet_annulus c ρ R), integral_eq_integral_circleAverage
    ((integrable_indicator_iff (measurableSet_annulus c ρ R)).2 hf) c,
    ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  by_cases hr : r ∈ Ioo ρ R
  · have hr0 : 0 < r := hρ.trans_lt hr.1
    rw [indicator_of_mem hr, indicator_of_mem (show r ∈ Ioi 0 from hr0),
      circleAverage_congr_sphere (f₂ := f) fun z hz => indicator_of_mem ?_ f]
    rw [mem_sphere_iff_norm, abs_of_pos hr0] at hz
    exact show ‖z - c‖ ∈ Ioo ρ R from hz ▸ hr
  · rw [indicator_of_notMem hr]
    by_cases hr0 : 0 < r
    · rw [indicator_of_mem (show r ∈ Ioi 0 from hr0),
        circleAverage_congr_sphere (f₂ := fun _ => 0) fun z hz => indicator_of_notMem ?_ f,
        circleAverage_const, mul_zero]
      rw [mem_sphere_iff_norm, abs_of_pos hr0] at hz
      exact fun h => hr (hz ▸ h)
    · exact indicator_of_notMem (show r ∉ Ioi 0 from hr0) _

end ComplementaryLemmas.PlaneIntegral
