/-
Integrals over a compact manifold of functions that depend smoothly on a parameter.
-/
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Parametric integrals over a compact manifold

Let `f (z, y)` be smooth on `U ×ˢ univ`, with `U` open in a finite-dimensional space and `y` in a
compact manifold `N`, and let the weight `w` be continuous on `N`.

## Main results

* `ParametricManifoldIntegral.hasFDerivAt_integral`: `∫ y, w y • f (z, y)` is differentiated
  under the integral sign.
* `ParametricManifoldIntegral.contDiffOn_integral`: it is smooth in `z ∈ U`.
-/

open Set MeasureTheory Filter
open scoped Topology ContDiff Manifold

noncomputable section

namespace ParametricManifoldIntegral

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  [IsManifold J ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U : Set P} {f : P × N → F}

omit [IsManifold J ∞ N] in
/-- A smooth family is smooth in the parameter. -/
theorem contDiffOn_section (hf : ContMDiffOn (𝓘(ℝ, P).prod J) 𝓘(ℝ, F) ∞ f (U ×ˢ univ)) (y : N) :
    ContDiffOn ℝ ∞ (fun z => f (z, y)) U :=
  (hf.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
    fun _ hz => ⟨hz, mem_univ y⟩).contDiffOn

/-- The derivative in the parameter of a smooth family is a smooth family. -/
theorem contMDiffOn_fderiv (hU : IsOpen U)
    (hf : ContMDiffOn (𝓘(ℝ, P).prod J) 𝓘(ℝ, F) ∞ f (U ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, P).prod J) 𝓘(ℝ, P →L[ℝ] F) ∞
      (fun q : P × N => fderiv ℝ (fun z => f (z, q.2)) q.1) (U ×ˢ univ) := by
  intro q hq
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hfq : ContMDiffAt (𝓘(ℝ, P).prod J) 𝓘(ℝ, F) ∞ f (q.1, q.2) :=
    hf.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hq)
  have h := ContMDiffAt.mfderiv (I := 𝓘(ℝ, P)) (I' := 𝓘(ℝ, F))
    (fun (r : P × N) (z : P) => f (z, r.2)) Prod.fst (x₀ := q) (m := ∞)
    (ContMDiffAt.comp (g := f) (f := fun r : (P × N) × P => (r.2, r.1.2)) (q, q.1) hfq
      (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst)).contMDiffAt)
    contMDiffAt_fst (by simp)
  erw [inTangentCoordinates_model_space] at h
  simp only [mfderiv_eq_fderiv] at h
  exact h

variable [FiniteDimensional ℝ P] [CompactSpace N] [MeasurableSpace N] [OpensMeasurableSpace N]
  {μ : Measure N} [IsFiniteMeasure μ] {w : N → ℝ}

set_option maxSynthPendingDepth 3 in
/-- Differentiation under the integral sign over a compact manifold. -/
theorem hasFDerivAt_integral (hU : IsOpen U) (hw : Continuous w)
    (hf : ContMDiffOn (𝓘(ℝ, P).prod J) 𝓘(ℝ, F) ∞ f (U ×ˢ univ)) {x₀ : P} (hx₀ : x₀ ∈ U) :
    HasFDerivAt (fun z => ∫ y, w y • f (z, y) ∂μ)
      (∫ y, w y • fderiv ℝ (fun z => f (z, y)) x₀ ∂μ) x₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx₀)
  have hd : ContinuousOn (fun q : P × N => w q.2 • fderiv ℝ (fun z => f (z, q.2)) q.1)
      (U ×ˢ univ) :=
    (hw.comp continuous_snd).continuousOn.smul (contMDiffOn_fderiv hU hf).continuousOn
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x₀ ε).prod isCompact_univ).exists_bound_of_continuousOn
    (hd.mono (prod_mono hball (subset_univ _)))
  have hsec : ∀ z ∈ U, Continuous fun y => w y • f (z, y) := fun z hz =>
    hw.smul (hf.continuousOn.comp_continuous (Continuous.prodMk_right z) fun y => ⟨hz, mem_univ y⟩)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun z y => w y • fderiv ℝ (fun z => f (z, y)) z)
    (bound := fun _ => C) (Metric.closedBall_mem_nhds x₀ hε) ?_ ?_ ?_ ?_ (integrable_const C) ?_
  · filter_upwards [hU.mem_nhds hx₀] with z hz
    exact ((hsec z hz).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).aestronglyMeasurable
  · exact (hsec x₀ hx₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact ((hd.comp_continuous (Continuous.prodMk_right x₀)
      fun y => ⟨hx₀, mem_univ y⟩).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).aestronglyMeasurable
  · exact Eventually.of_forall fun y z hz => hC (z, y) ⟨hz, mem_univ y⟩
  · refine Eventually.of_forall fun y z hz => ?_
    exact (((contDiffOn_section hf y).differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds (hball hz))).hasFDerivAt.fun_const_smul (w y)

set_option maxSynthPendingDepth 3 in
/-- The derivative in a direction is the integral of the derivative in that direction. -/
theorem fderiv_integral_apply [CompleteSpace F] (hU : IsOpen U) (hw : Continuous w)
    (hf : ContMDiffOn (𝓘(ℝ, P).prod J) 𝓘(ℝ, F) ∞ f (U ×ˢ univ)) {x₀ : P} (hx₀ : x₀ ∈ U) (v : P) :
    fderiv ℝ (fun z => ∫ y, w y • f (z, y) ∂μ) x₀ v =
      ∫ y, w y • fderiv ℝ (fun z => f (z, y)) x₀ v ∂μ := by
  rw [(hasFDerivAt_integral hU hw hf hx₀).fderiv, ContinuousLinearMap.integral_apply]
  · rfl
  · exact (hw.smul ((contMDiffOn_fderiv hU hf).continuousOn.comp_continuous
      (Continuous.prodMk_right x₀) fun y => ⟨hx₀, mem_univ y⟩)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

set_option maxSynthPendingDepth 3 in
/-- **Smoothness of a parametric integral over a compact manifold.** -/
theorem contDiffOn_integral [CompleteSpace F] (hU : IsOpen U) (hw : Continuous w)
    (hf : ContMDiffOn (𝓘(ℝ, P).prod J) 𝓘(ℝ, F) ∞ f (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z => ∫ y, w y • f (z, y) ∂μ) U := by
  rw [contDiffOn_infty]
  intro m
  induction m generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun z hz => (hasFDerivAt_integral hU hw hf hz).continuousAt.continuousWithinAt
  | succ m ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun z hz => (hasFDerivAt_integral hU hw hf hz).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), contDiffOn_clm_apply.2 fun v => ?_⟩
    exact (ih ((contMDiffOn_fderiv hU hf).clm_apply contMDiffOn_const)).congr fun z hz =>
      fderiv_integral_apply hU hw hf hz v

end ParametricManifoldIntegral
