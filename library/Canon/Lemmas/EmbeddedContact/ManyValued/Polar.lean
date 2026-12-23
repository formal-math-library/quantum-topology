/-
Integrals over discs in terms of integrals over circles.
-/
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Discs and circles

Polar coordinates about any point, for functions on a disc that are only integrable.

## Main results

* `EmbeddedContact.ae_ae_circleMap`: null sets meet almost all circles in null sets.
* `EmbeddedContact.ae_intervalIntegrable_circleMap`: integrability on almost all circles.
* `EmbeddedContact.setIntegral_ball_eq`: integrals over discs.
-/

open Complex MeasureTheory Metric Real Set

namespace EmbeddedContact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E} {c : ℂ} {r : ℝ}

/-- Polar coordinates about `c`. -/
theorem circleMap_eq_add_polarCoord_symm (c : ℂ) (p : ℝ × ℝ) :
    circleMap c p.1 p.2 = c + Complex.polarCoord.symm p := by
  rw [circleMap, Complex.polarCoord_symm_apply, Complex.exp_mul_I]
  push_cast
  rfl

/-- Points depend measurably on their polar coordinates. -/
theorem measurable_circleMap_prod (c : ℂ) : Measurable fun p : ℝ × ℝ => circleMap c p.1 p.2 := by
  unfold circleMap
  fun_prop

/-- Null sets are null sets in polar coordinates about `c`. -/
theorem quasiMeasurePreserving_circleMap (c : ℂ) :
    Measure.QuasiMeasurePreserving (fun p : ℝ × ℝ => circleMap c p.1 p.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo (-π) π))) volume := by
  refine ⟨measurable_circleMap_prod c, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply (measurable_circleMap_prod c) hs, Measure.prod_restrict]
  have h1 := Complex.lintegral_comp_polarCoord_symm (((fun z => c + z) ⁻¹' s).indicator 1)
  have h2 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 •
      ((fun z => c + z) ⁻¹' s).indicator (1 : ℂ → ENNReal) (Complex.polarCoord.symm p) := by
    have h3 : Measurable fun p : ℝ × ℝ => Complex.polarCoord.symm p := by
      simp only [Complex.polarCoord_symm_apply]
      fun_prop
    exact (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1).smul
      ((measurable_one.indicator (hs.preimage (by fun_prop))).comp h3)
  rw [lintegral_indicator_one (hs.preimage (by fun_prop)), measure_preimage_add, h0,
    lintegral_eq_zero_iff h2] at h1
  have h4 : ∀ᵐ p ∂((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioo (-π) π)),
      p ∉ (fun p : ℝ × ℝ => circleMap c p.1 p.2) ⁻¹' s := by
    filter_upwards [h1, ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)]
      with p hp hp2 hps
    rw [mem_preimage, circleMap_eq_add_polarCoord_symm] at hps
    rw [indicator_of_mem (show _ ∈ (fun z => c + z) ⁻¹' s from hps), Pi.one_apply, smul_eq_mul,
      mul_one, Pi.zero_apply, ENNReal.ofReal_eq_zero] at hp
    exact not_le.2 hp2.1 hp
  exact measure_eq_zero_iff_ae_notMem.2 h4

/-- Integrable functions in polar coordinates about `c`. -/
theorem _root_.MeasureTheory.Integrable.comp_circleMap (hf : Integrable f) (c : ℂ) :
    Integrable (fun p : ℝ × ℝ => p.1 • f (circleMap c p.1 p.2))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo (-π) π))) := by
  refine ⟨measurable_fst.aestronglyMeasurable.smul
    (hf.1.comp_quasiMeasurePreserving (quasiMeasurePreserving_circleMap c)), ?_⟩
  have h1 := Complex.lintegral_comp_polarCoord_symm fun z => ‖f (c + z)‖ₑ
  rw [lintegral_add_left_eq_self fun z => ‖f z‖ₑ] at h1
  rw [HasFiniteIntegral, Measure.prod_restrict]
  refine (lintegral_mono_ae ?_).trans_lt (h1.trans_lt hf.2)
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
  rw [enorm_smul, circleMap_eq_add_polarCoord_symm, Real.enorm_of_nonneg (le_of_lt hp.1),
    smul_eq_mul]

/-- A property that holds almost everywhere in a disc holds almost everywhere on almost every
circle. -/
theorem ae_ae_circleMap {p : ℂ → Prop} (h : ∀ᵐ x, x ∈ ball c r → p x) :
    ∀ᵐ s, s ∈ Ioo 0 r → ∀ᵐ t ∂(volume.restrict (Ioc (-π) π)), p (circleMap c s t) := by
  have h1 := Measure.ae_ae_of_ae_prod ((quasiMeasurePreserving_circleMap c).ae h)
  rw [ae_restrict_iff' measurableSet_Ioi] at h1
  filter_upwards [h1] with s hs hsr
  rw [restrict_Ioo_eq_restrict_Ioc] at hs
  filter_upwards [hs hsr.1] with t ht
  exact ht (by simpa [circleMap, abs_of_pos hsr.1] using hsr.2)

omit [NormedSpace ℝ E] in
/-- The indicator function of a disc on a circle about the centre. -/
theorem indicator_ball_circleMap {s : ℝ} (hs : 0 < s) (t : ℝ) :
    (ball c r).indicator f (circleMap c s t) = if s < r then f (circleMap c s t) else 0 := by
  have h1 : circleMap c s t ∈ ball c r ↔ s < r := by
    rw [mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hs]
  split_ifs with h2
  · exact indicator_of_mem (h1.2 h2) f
  · exact indicator_of_notMem (fun h => h2 (h1.1 h)) f

/-- An integrable function on a disc is integrable on almost every circle. -/
theorem ae_intervalIntegrable_circleMap (hf : IntegrableOn f (ball c r)) :
    ∀ᵐ s, s ∈ Ioo 0 r → IntervalIntegrable (fun t => f (circleMap c s t)) volume (-π) π := by
  have h1 := ((hf.integrable_indicator measurableSet_ball).comp_circleMap c).prod_right_ae
  rw [ae_restrict_iff' measurableSet_Ioi] at h1
  filter_upwards [h1] with s hs hsr
  have h2 := hs hsr.1
  simp only [indicator_ball_circleMap hsr.1, if_pos hsr.2] at h2
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])]
  exact (integrable_smul_iff hsr.1.ne' _).1 h2

/-- The integrals over circles are integrable. -/
theorem integrableOn_integral_circleMap (hf : IntegrableOn f (ball c r)) :
    IntegrableOn (fun s => s • ∫ t in (-π)..π, f (circleMap c s t)) (Ioo 0 r) := by
  have h1 : IntegrableOn (fun s => ∫ t in Ioo (-π) π, s • (ball c r).indicator f (circleMap c s t))
      (Ioi 0) :=
    ((hf.integrable_indicator measurableSet_ball).comp_circleMap c).integral_prod_left
  refine (h1.mono_set Ioo_subset_Ioi_self).congr_fun (fun s hs => ?_) measurableSet_Ioo
  simp only [indicator_ball_circleMap hs.1, if_pos hs.2, integral_smul]
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]

/-- Integrals over discs in polar coordinates. -/
theorem setIntegral_ball_eq (hf : IntegrableOn f (ball c r)) :
    ∫ x in ball c r, f x = ∫ s in Ioo 0 r, s • ∫ t in (-π)..π, f (circleMap c s t) := by
  have h1 := integral_prod _ ((hf.integrable_indicator measurableSet_ball).comp_circleMap c)
  rw [Measure.prod_restrict] at h1
  have h2 := Complex.integral_comp_polarCoord_symm fun z => (ball c r).indicator f (c + z)
  rw [integral_add_left_eq_self, integral_indicator measurableSet_ball] at h2
  simp only [← circleMap_eq_add_polarCoord_symm] at h2
  rw [← h2]
  refine h1.trans ?_
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
  congr with s
  by_cases hs : 0 < s
  · rw [indicator_of_mem (mem_Ioi.2 hs)]
    simp only [indicator_ball_circleMap hs, integral_smul]
    by_cases hr : s < r
    · rw [indicator_of_mem (mem_Ioo.2 ⟨hs, hr⟩), intervalIntegral.integral_of_le
        (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
      simp [hr]
    · rw [indicator_of_notMem (fun h => hr h.2)]
      simp [hr]
  · rw [indicator_of_notMem (s := Ioi 0) hs, indicator_of_notMem (fun h => hs h.1)]

end EmbeddedContact
