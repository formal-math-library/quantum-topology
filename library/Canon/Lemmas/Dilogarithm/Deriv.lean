import Canon.Analysis.SpecialFunctions.Dilogarithm.Core
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The derivative of the dilogarithm off the cut

`Complex.dilog` is holomorphic on `ℂ` minus `[1, ∞)`, and there its derivative is
`-log (1 - z) / z` for `z ≠ 0`.

## Main results

* `Complex.differentiableAt_dilog`
* `Complex.hasDerivAt_dilog_of_one_sub_mem_slitPlane`
-/

noncomputable section

open MeasureTheory Filter Topology Set

namespace Complex

/-- The segment from `1` to a point off the cut avoids the cut. -/
theorem one_sub_mul_mem_slitPlane {z : ℂ} (hz : 1 - z ∈ slitPlane) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 - (t : ℂ) * z ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hz ⊢
  simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_im, one_im,
    mul_im, add_zero, zero_sub, neg_ne_zero, mul_ne_zero_iff] at hz ⊢
  rcases ht.1.eq_or_lt with h | h
  · left; rw [← h]; simp
  · rcases hz with h' | h'
    · left; nlinarith [ht.2]
    · exact Or.inr ⟨h.ne', h'⟩

/-- The integrand of the dilogarithm is integrable at a point off the cut. -/
theorem intervalIntegrable_dilog_integrand {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    IntervalIntegrable (fun t : ℝ => log (1 - t * z) / t) volume 0 1 := by
  set G : ℂ → ℂ := fun u => log (1 - u * z)
  have hG : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ G t := fun t ht =>
    ((differentiableAt_id.mul_const z).const_sub 1).clog (one_sub_mul_mem_slitPlane hz ht)
  have hc : ContinuousOn (fun t : ℝ => dslope G 0 t) (Icc (0 : ℝ) 1) := by
    intro t ht
    have h : ContinuousAt (dslope G 0) t := by
      rcases eq_or_ne ((t : ℝ) : ℂ) 0 with h0 | h0
      · rw [h0]; exact continuousAt_dslope_same.2 (by simpa [h0] using hG t ht)
      · exact (continuousAt_dslope_of_ne h0).2 (hG t ht).continuousAt
    exact (h.comp continuous_ofReal.continuousAt).continuousWithinAt
  refine (hc.intervalIntegrable_of_Icc zero_le_one).congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [uIoc_of_le zero_le_one] at ht
  simp [G, dslope_of_ne _ (ofReal_ne_zero.2 ht.1.ne'), slope_def_field]

/-- The dilogarithm has derivative `∫₀¹ (1 - tz)⁻¹ dt` off the cut. -/
theorem hasDerivAt_dilog_integral {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    HasDerivAt dilog (∫ t in (0 : ℝ)..1, (1 - (t : ℂ) * z)⁻¹) z := by
  have hopen : IsOpen {w : ℂ | 1 - w ∈ slitPlane} := isOpen_slitPlane.preimage (by fun_prop)
  obtain ⟨r, hr, hball⟩ := (Metric.nhds_basis_closedBall.mem_iff).1 (hopen.mem_nhds hz)
  have hcompact : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z r) :=
    isCompact_Icc.prod (isCompact_closedBall z r)
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn
    (f := fun p : ℝ × ℂ => (1 - (p.1 : ℂ) * p.2)⁻¹)
    ((by fun_prop : ContinuousOn (fun p : ℝ × ℂ => 1 - (p.1 : ℂ) * p.2) _).inv₀ fun p hp =>
      slitPlane_ne_zero (one_sub_mul_mem_slitPlane (hball hp.2) hp.1))
  have key := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1) (F := fun (w : ℂ) (t : ℝ) => -(log (1 - t * w) / t))
    (F' := fun (w : ℂ) (t : ℝ) => (1 - (t : ℂ) * w)⁻¹) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds z hr) ?_ (intervalIntegrable_dilog_integrand hz).neg ?_ ?_
    intervalIntegrable_const ?_).2
  · refine key.congr_of_eventuallyEq (.of_forall fun w => ?_)
    simp only [dilog, intervalIntegral.integral_neg]
  · exact .of_forall fun w => ((measurable_log.comp (by fun_prop)).div
      (by fun_prop)).neg.aestronglyMeasurable
  · exact ((by fun_prop : Measurable fun t : ℝ => (1 - (t : ℂ) * z)⁻¹)).aestronglyMeasurable
  · refine .of_forall fun t ht w hw => hC (t, w) ⟨?_, hw⟩
    rw [uIoc_of_le zero_le_one] at ht
    exact Ioc_subset_Icc_self ht
  · refine .of_forall fun t ht w hw => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.1.ne'
    have hs := one_sub_mul_mem_slitPlane (hball hw) (Ioc_subset_Icc_self ht)
    refine ((((hasDerivAt_id w).const_mul (t : ℂ)).const_sub 1).clog hs).div_const (t : ℂ)
      |>.neg.congr_deriv ?_
    have := slitPlane_ne_zero hs
    simp only [id]
    field_simp

/-- The dilogarithm is holomorphic off the cut. -/
theorem differentiableAt_dilog {z : ℂ} (hz : 1 - z ∈ slitPlane) : DifferentiableAt ℂ dilog z :=
  (hasDerivAt_dilog_integral hz).differentiableAt

/-- The dilogarithm has derivative `-log (1 - z) / z` at a nonzero point off the cut. -/
theorem hasDerivAt_dilog_of_one_sub_mem_slitPlane {z : ℂ} (hz0 : z ≠ 0) (hz : 1 - z ∈ slitPlane) :
    HasDerivAt dilog (-log (1 - z) / z) z := by
  refine (hasDerivAt_dilog_integral hz).congr_deriv ?_
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => -log (1 - t * z) / z) (1 - (t : ℂ) * z)⁻¹ t := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    have hs := one_sub_mul_mem_slitPlane hz ht
    refine ((((hasDerivAt_id (t : ℂ)).mul_const z).const_sub 1).clog hs).neg.div_const z
      |>.comp_ofReal.congr_deriv ?_
    have := slitPlane_ne_zero hs
    simp only [id]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp
  · refine ContinuousOn.intervalIntegrable ((by fun_prop : ContinuousOn
      (fun t : ℝ => 1 - (t : ℂ) * z) _).inv₀ fun t ht => ?_)
    rw [uIcc_of_le zero_le_one] at ht
    exact slitPlane_ne_zero (one_sub_mul_mem_slitPlane hz ht)

end Complex

end
