/-
Integrals over a compact set of functions that depend smoothly on a parameter.
-/
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Parametric integrals over a compact set

Let `f (q, y)` be smooth on `U ×ˢ S`, with `U` open in a finite-dimensional space, let `K ⊆ S`
be compact and let the weight `w` be continuous on `S`.

* `ParametricSetIntegral.hasFDerivAt_setIntegral`: `∫ y in K, w y • f (q, y)` is differentiated
  under the integral sign.
* `ParametricSetIntegral.contDiffOn_setIntegral`: it is smooth in `q ∈ U`.
-/

open Set MeasureTheory Filter
open scoped Topology ContDiff

noncomputable section

namespace ParametricSetIntegral

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U : Set P} {S K : Set E} {f : P × E → F} {w : E → ℝ}

set_option maxSynthPendingDepth 3 in
/-- Differentiation under the integral sign over a compact set. -/
theorem hasFDerivAt_setIntegral (hU : IsOpen U) (hS : UniqueDiffOn ℝ S) (hK : IsCompact K)
    (hKS : K ⊆ S) (hw : ContinuousOn w S) (hf : ContDiffOn ℝ 1 f (U ×ˢ S)) {x₀ : P} (hx₀ : x₀ ∈ U) :
    HasFDerivAt (fun q => ∫ y in K, w y • f (q, y) ∂μ)
      (∫ y in K, w y • (fderivWithin ℝ f (U ×ˢ S) (x₀, y)).comp (ContinuousLinearMap.inl ℝ P E) ∂μ)
      x₀ := by
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx₀)
  have hd : ContinuousOn
      (fun z => w z.2 • (fderivWithin ℝ f (U ×ˢ S) z).comp (ContinuousLinearMap.inl ℝ P E))
      (U ×ˢ S) :=
    (hw.comp continuous_snd.continuousOn fun z hz => hz.2).smul
      ((hf.continuousOn_fderivWithin (hU.uniqueDiffOn.prod hS) le_rfl).clm_comp continuousOn_const)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x₀ ε).prod hK).exists_bound_of_continuousOn
    (hd.mono (prod_mono hball hKS))
  have hsec : ∀ q ∈ Metric.closedBall x₀ ε, ContinuousOn (fun y => w y • f (q, y)) K := fun q hq =>
    (hw.mono hKS).smul (hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy => mk_mem_prod (hball hq) (hKS hy))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun q y => w y • (fderivWithin ℝ f (U ×ˢ S) (q, y)).comp (ContinuousLinearMap.inl ℝ P E))
    (bound := fun _ => C) (Metric.closedBall_mem_nhds x₀ hε) ?_ ?_ ?_ ?_
    (integrable_const C) ?_
  · filter_upwards [Metric.closedBall_mem_nhds x₀ hε] with q hq
    exact (hsec q hq).aestronglyMeasurable_of_isCompact hK hK.measurableSet
  · exact (hsec x₀ (Metric.mem_closedBall_self hε.le)).integrableOn_compact hK
  · exact (hd.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy => mk_mem_prod hx₀ (hKS hy)).aestronglyMeasurable_of_isCompact hK hK.measurableSet
  · exact (ae_restrict_mem hK.measurableSet).mono fun y hy q hq => hC (q, y) ⟨hq, hy⟩
  · refine (ae_restrict_mem hK.measurableSet).mono fun y hy q hq => ?_
    exact (((hf.differentiableOn one_ne_zero) (q, y)
      (mk_mem_prod (hball hq) (hKS hy))).hasFDerivWithinAt.comp q
        (hasFDerivAt_prodMk_left q y).hasFDerivWithinAt
        (s := U) (fun r hr => mk_mem_prod hr (hKS hy))
        |>.hasFDerivAt (hU.mem_nhds (hball hq))).fun_const_smul (w y)

set_option maxSynthPendingDepth 3 in
/-- The derivative in a direction is the integral of the derivative in that direction. -/
theorem fderiv_setIntegral_apply [CompleteSpace F] (hU : IsOpen U) (hS : UniqueDiffOn ℝ S)
    (hK : IsCompact K) (hKS : K ⊆ S) (hw : ContinuousOn w S) (hf : ContDiffOn ℝ 1 f (U ×ˢ S))
    {x₀ : P} (hx₀ : x₀ ∈ U)
    (v : P) :
    fderiv ℝ (fun q => ∫ y in K, w y • f (q, y) ∂μ) x₀ v =
      ∫ y in K, w y • fderivWithin ℝ f (U ×ˢ S) (x₀, y) (v, 0) ∂μ := by
  rw [(hasFDerivAt_setIntegral hU hS hK hKS hw hf hx₀).fderiv, ContinuousLinearMap.integral_apply]
  · rfl
  · exact ((hw.mono hKS).smul
      ((hf.continuousOn_fderivWithin (hU.uniqueDiffOn.prod hS) le_rfl).clm_comp
        continuousOn_const |>.comp (continuous_const.prodMk continuous_id).continuousOn
          fun y hy => mk_mem_prod hx₀ (hKS hy))).integrableOn_compact hK

/-- **Smoothness of a parametric integral over a compact set.** -/
theorem contDiffOn_setIntegral [CompleteSpace F] (hU : IsOpen U) (hS : UniqueDiffOn ℝ S)
    (hK : IsCompact K) (hKS : K ⊆ S) (hw : ContinuousOn w S) (hf : ContDiffOn ℝ ∞ f (U ×ˢ S)) :
    ContDiffOn ℝ ∞ (fun q => ∫ y in K, w y • f (q, y) ∂μ) U := by
  rw [contDiffOn_infty]
  intro m
  induction m generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun q hq => (hasFDerivAt_setIntegral hU hS hK hKS hw
      (hf.of_le (by simp)) hq).continuousAt.continuousWithinAt
  | succ m ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun q hq => (hasFDerivAt_setIntegral hU hS hK hKS hw
      (hf.of_le (by simp)) hq).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), contDiffOn_clm_apply.2 fun v => ?_⟩
    exact (ih ((hf.fderivWithin (hU.uniqueDiffOn.prod hS) (by simp)).clm_apply
      contDiffOn_const)).congr fun q hq =>
        fderiv_setIntegral_apply hU hS hK hKS hw (hf.of_le (by simp)) hq v

end ParametricSetIntegral
