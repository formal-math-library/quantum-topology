/-
Integrals over an interval of functions that depend smoothly on a parameter.
-/
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Parametric integrals over an interval

For a function `f` that is smooth on `U ×ˢ univ`, with `U` open in a finite-dimensional space,
the integral `∫ t in a..b, f (x, t)` is smooth in `x ∈ U` and is differentiated under the
integral sign.

## Main results

* `ParametricInterval.hasFDerivAt_integral`: differentiation under the integral sign.
* `ParametricInterval.contDiffOn_integral`: the integral is smooth in the parameter.
-/

open Set MeasureTheory Filter
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

namespace ParametricInterval

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set E} {a b : ℝ}

/-- Differentiation under the integral sign on an interval, for an integrand that is continuously
differentiable on the product of an open set of parameters and the real line. -/
theorem hasFDerivAt_integral {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hU : IsOpen U) {f : E × ℝ → V} (hf : ContDiffOn ℝ 1 f (U ×ˢ univ)) {x₀ : E} (hx₀ : x₀ ∈ U) :
    HasFDerivAt (fun x => ∫ t in a..b, f (x, t))
      (∫ t in a..b, (fderiv ℝ f (x₀, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx₀)
  set K : Set (E × ℝ) := Metric.closedBall x₀ ε ×ˢ uIcc a b with hK
  have hKU : K ⊆ U ×ˢ univ := fun y hy => ⟨hball hy.1, mem_univ _⟩
  have hKc : IsCompact K := (isCompact_closedBall x₀ ε).prod isCompact_uIcc
  have hopen : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  have hd : ContinuousOn (fun y => (fderiv ℝ f y).comp (ContinuousLinearMap.inl ℝ E ℝ))
      (U ×ˢ univ) :=
    (hf.continuousOn_fderiv_of_isOpen hopen le_rfl).clm_comp continuousOn_const
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hd.mono hKU)
  have hsec : ∀ x ∈ Metric.closedBall x₀ ε,
      MapsTo (fun t : ℝ => (x, t)) univ (U ×ˢ univ) := fun x hx t _ => ⟨hball hx, mem_univ _⟩
  have hct : ∀ x : E, Continuous fun t : ℝ => (x, t) := fun x => by fun_prop
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun x t => (fderiv ℝ f (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ))
    (bound := fun _ => C) (Metric.closedBall_mem_nhds x₀ hε) ?_ ?_ ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [Metric.closedBall_mem_nhds x₀ hε] with x hx
    exact ((hf.continuousOn.comp (hct x).continuousOn (hsec x hx)).mono
      (subset_univ _)).aestronglyMeasurable measurableSet_uIoc
  · exact ((hf.continuousOn.comp (hct x₀).continuousOn
      (hsec x₀ (Metric.mem_closedBall_self hε.le))).mono (subset_univ _)).intervalIntegrable
  · exact ((hd.comp (hct x₀).continuousOn
      (hsec x₀ (Metric.mem_closedBall_self hε.le))).mono
        (subset_univ _)).aestronglyMeasurable measurableSet_uIoc
  · exact ae_of_all _ fun t ht x hx => hC (x, t) ⟨hx, uIoc_subset_uIcc ht⟩
  · refine ae_of_all _ fun t _ x hx => ?_
    have h1 : HasFDerivAt f (fderiv ℝ f (x, t)) (x, t) :=
      ((hf.differentiableOn one_ne_zero).differentiableAt
        (hopen.mem_nhds ⟨hball hx, mem_univ _⟩)).hasFDerivAt
    exact h1.comp x (hasFDerivAt_prodMk_left x t)

/-- **Smoothness of a parametric integral.**  If `f` is smooth on `U ×ˢ univ`, the integral of
`f (x, t)` over `t` from `a` to `b` is smooth in `x` on the open set `U`. -/
theorem contDiffOn_integral {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hU : IsOpen U) {f : E × ℝ → V} (hf : ContDiffOn ℝ ∞ f (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in a..b, f (x, t)) U := by
  rw [contDiffOn_infty]
  intro m
  induction m generalizing V with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx =>
      (hasFDerivAt_integral hU (hf.of_le (by simp)) hx).continuousAt.continuousWithinAt
  | succ m ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx =>
      (hasFDerivAt_integral hU (hf.of_le (by simp)) hx).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    have h1 : ContDiffOn ℝ ∞
        (fun y => (fderiv ℝ f y).comp (ContinuousLinearMap.inl ℝ E ℝ)) (U ×ˢ univ) :=
      (hf.fderiv_of_isOpen (hU.prod isOpen_univ) (by simp)).clm_comp contDiffOn_const
    exact (ih h1).congr fun x hx => (hasFDerivAt_integral hU (hf.of_le (by simp)) hx).fderiv

end ParametricInterval
