/-
Means of smooth functions with bounded derivatives are smooth.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Means of functions with bounded derivatives

Let `g z a` be smooth in `z ∈ U` and measurable in `a`, with all derivatives bounded for all `a` at
once, and let `f` be integrable.

## Main results

* `BareCurves.hasFDerivAt_integral_smul`: `∫ a, g z a • f a` is differentiated under the integral
  sign.
* `BareCurves.contDiffOn_integral_smul`: it is smooth in `z ∈ U`.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {α E F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {g : E → α → ℝ}

/-- The derivative in a direction of a measurable family is measurable. -/
theorem measurable_fderiv_apply_of_isOpen (hU : IsOpen U)
    (hg : ∀ a, ContDiffOn ℝ ∞ (fun z => g z a) U) (hm : ∀ z ∈ U, Measurable (g z)) {z : E}
    (hz : z ∈ U) (v : E) : Measurable fun a => fderiv ℝ (fun z => g z a) z v := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun n : ℕ => z + (n : ℝ)⁻¹ • v) atTop (𝓝 z) := by
    simpa using tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp ht).smul_const v)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h0.eventually (hU.mem_nhds hz))
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) a =>
    ((n + N : ℕ) : ℝ) • (g (z + ((n + N : ℕ) : ℝ)⁻¹ • v) a - g z a)) (fun n => ?_)
    (tendsto_pi_nhds.2 fun a => ?_)
  · exact ((hm _ (hN _ (Nat.le_add_left N n))).sub (hm z hz)).const_smul ((n + N : ℕ) : ℝ)
  · exact (((hg a).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)).hasFDerivAt.lim v
      (tendsto_norm_atTop_atTop.comp (ht.comp (tendsto_add_atTop_nat N)))

variable [FiniteDimensional ℝ E]

/-- The derivative of a measurable family is measurable. -/
theorem stronglyMeasurable_fderiv_of_isOpen (hU : IsOpen U)
    (hg : ∀ a, ContDiffOn ℝ ∞ (fun z => g z a) U) (hm : ∀ z ∈ U, Measurable (g z)) {z : E}
    (hz : z ∈ U) : StronglyMeasurable fun a => fderiv ℝ (fun z => g z a) z := by
  let b := Module.finBasis ℝ E
  have h : (fun a => fderiv ℝ (fun z => g z a) z) = fun a =>
      ∑ i, fderiv ℝ (fun z => g z a) z (b i) • LinearMap.toContinuousLinearMap (b.coord i) := by
    ext a v
    nth_rw 1 [← b.sum_repr v]
    simp [mul_comm, -Module.Basis.sum_repr]
  rw [h]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    (measurable_fderiv_apply_of_isOpen hU hg hm hz (b i)).stronglyMeasurable.smul_const _

/-- The derivative of the integrand of a mean is integrable. -/
theorem integrable_fderiv_smulRight (hU : IsOpen U)
    (hg : ∀ a, ContDiffOn ℝ ∞ (fun z => g z a) U) (hm : ∀ z ∈ U, Measurable (g z))
    (hb : ∀ n : ℕ, ∃ C, ∀ a, ∀ z ∈ U, ‖iteratedFDeriv ℝ n (fun z => g z a) z‖ ≤ C) {f : α → F}
    (hf : Integrable f μ) {z : E} (hz : z ∈ U) :
    Integrable (fun a => (fderiv ℝ (fun z => g z a) z).smulRight (f a)) μ := by
  obtain ⟨C, hC⟩ := hb 1
  refine (hf.norm.const_mul C).mono'
    ((ContinuousLinearMap.smulRightL ℝ E F).aestronglyMeasurable_comp₂
      (stronglyMeasurable_fderiv_of_isOpen hU hg hm hz).aestronglyMeasurable
      hf.aestronglyMeasurable) (Eventually.of_forall fun a => ?_)
  rw [ContinuousLinearMap.norm_smulRight_apply, ← norm_iteratedFDeriv_one]
  exact mul_le_mul_of_nonneg_right (hC a z hz) (norm_nonneg _)

/-- Differentiation under the integral sign for families with bounded derivatives. -/
theorem hasFDerivAt_integral_smul (hU : IsOpen U) (hg : ∀ a, ContDiffOn ℝ ∞ (fun z => g z a) U)
    (hm : ∀ z ∈ U, Measurable (g z))
    (hb : ∀ n : ℕ, ∃ C, ∀ a, ∀ z ∈ U, ‖iteratedFDeriv ℝ n (fun z => g z a) z‖ ≤ C) {f : α → F}
    (hf : Integrable f μ) {z : E} (hz : z ∈ U) :
    HasFDerivAt (fun z => ∫ a, g z a • f a ∂μ)
      (∫ a, (fderiv ℝ (fun z => g z a) z).smulRight (f a) ∂μ) z := by
  obtain ⟨B, hB⟩ := hb 0
  obtain ⟨C, hC⟩ := hb 1
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun z a => (fderiv ℝ (fun z => g z a) z).smulRight (f a))
    (bound := fun a => C * ‖f a‖) (hU.mem_nhds hz) ?_ ?_
    (integrable_fderiv_smulRight hU hg hm hb hf hz).aestronglyMeasurable ?_ (hf.norm.const_mul C) ?_
  · filter_upwards [hU.mem_nhds hz] with y hy
    exact (hm y hy).aestronglyMeasurable.smul hf.aestronglyMeasurable
  · exact hf.bdd_smul B (hm z hz).aestronglyMeasurable
      (Eventually.of_forall fun a => by simpa using hB a z hz)
  · refine Eventually.of_forall fun a y hy => ?_
    rw [ContinuousLinearMap.norm_smulRight_apply, ← norm_iteratedFDeriv_one]
    exact mul_le_mul_of_nonneg_right (hC a y hy) (norm_nonneg _)
  · exact Eventually.of_forall fun a y hy => (((hg a).differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds hy)).hasFDerivAt.smul_const (f a)

/-- **Smoothness of means.** Means of functions with bounded derivatives are smooth. -/
theorem contDiffOn_integral_smul (hU : IsOpen U) (hg : ∀ a, ContDiffOn ℝ ∞ (fun z => g z a) U)
    (hm : ∀ z ∈ U, Measurable (g z))
    (hb : ∀ n : ℕ, ∃ C, ∀ a, ∀ z ∈ U, ‖iteratedFDeriv ℝ n (fun z => g z a) z‖ ≤ C) {f : α → F}
    (hf : Integrable f μ) : ContDiffOn ℝ ∞ (fun z => ∫ a, g z a • f a ∂μ) U := by
  rw [contDiffOn_infty]
  intro m
  induction m generalizing g with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun z hz =>
      (hasFDerivAt_integral_smul hU hg hm hb hf hz).continuousAt.continuousWithinAt
  | succ m ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun z hz =>
      (hasFDerivAt_integral_smul hU hg hm hb hf hz).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), contDiffOn_clm_apply.2 fun v => ?_⟩
    have hg' := fun a => (hg a).fderiv_of_isOpen hU (m := ∞) (by simp)
    refine (ih (fun a => (hg' a).clm_apply contDiffOn_const)
      (fun z hz => measurable_fderiv_apply_of_isOpen hU hg hm hz v) fun n => ?_).congr
      fun z hz => ?_
    · obtain ⟨C, hC⟩ := hb (n + 1)
      refine ⟨‖v‖ * C, fun a z hz => (norm_iteratedFDeriv_clm_apply_const
        ((hg' a).contDiffAt (hU.mem_nhds hz)) (by exact_mod_cast le_top)).trans ?_⟩
      rw [norm_iteratedFDeriv_fderiv]
      exact mul_le_mul_of_nonneg_left (hC a z hz) (norm_nonneg v)
    · rw [(hasFDerivAt_integral_smul hU hg hm hb hf hz).fderiv,
        ContinuousLinearMap.integral_apply (integrable_fderiv_smulRight hU hg hm hb hf hz)]
      rfl

end BareCurves
