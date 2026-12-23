import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Parametric integrals are smooth up to the boundary

* `ConvexPrimitive.hasFDerivWithinAt_integral`: differentiation under the integral sign up to the
  boundary of a convex set of parameters.
* `ConvexPrimitive.contDiffOn_parametric_integral`: a parametric integral of a smooth function over
  `[0, 1]` is smooth up to the boundary of a convex set of parameters.
-/

open Set MeasureTheory Filter Metric
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ConvexPrimitive

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}

/-- Differentiation under the integral sign up to the boundary of a convex set of parameters. -/
theorem hasFDerivWithinAt_integral {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hS : Convex ℝ S) (hu : UniqueDiffOn ℝ S) {f : E × ℝ → V}
    (hf : ContDiffOn ℝ 1 f (S ×ˢ Icc (0 : ℝ) 1)) {x : E} (hx : x ∈ S) :
    HasFDerivWithinAt (fun y => ∫ t in (0 : ℝ)..1, f (y, t))
      (∫ t in (0 : ℝ)..1,
        (fderivWithin ℝ f (S ×ˢ Icc 0 1) (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) S x := by
  set W : Set (E × ℝ) := S ×ˢ Icc (0 : ℝ) 1
  set D : E × ℝ → E →L[ℝ] V := fun p =>
    (fderivWithin ℝ f W p).comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hD : ContinuousOn D W :=
    (hf.continuousOn_fderivWithin (hu.prod (uniqueDiffOn_Icc zero_lt_one)) le_rfl).clm_comp
      continuousOn_const
  have hsec : ∀ y ∈ S, MapsTo (fun t : ℝ => (y, t)) (Icc 0 1) W := fun y hy t ht => ⟨hy, ht⟩
  have hfi : ∀ y ∈ S, IntervalIntegrable (fun t => f (y, t)) volume 0 1 := fun y hy =>
    (hf.continuousOn.comp (by fun_prop : Continuous fun t : ℝ => (y, t)).continuousOn
      (hsec y hy)).intervalIntegrable_of_Icc zero_le_one
  have hDi : IntervalIntegrable (fun t => D (x, t)) volume 0 1 :=
    (hD.comp (by fun_prop : Continuous fun t : ℝ => (x, t)).continuousOn
      (hsec x hx)).intervalIntegrable_of_Icc zero_le_one
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ S,
      HasFDerivWithinAt (fun y => f (y, t)) (D (z, t)) S z := fun t ht z hz =>
    ((hf.differentiableOn one_ne_zero) (z, t) ⟨hz, ht⟩).hasFDerivWithinAt.comp z
      (hasFDerivAt_prodMk_left z t).hasFDerivWithinAt fun y hy => show (y, t) ∈ W from ⟨hy, ht⟩
  refine .of_isLittleO (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
  -- the derivative is uniformly close to its value on the slice at `x`
  have hclose : ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 → y ∈ S →
      ‖D (y, t) - D (x, t)‖ ≤ ε := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have h1 : ∀ᶠ p in 𝓝 (x, t), p ∈ W → ‖D p - D (x, t)‖ < ε / 2 := by
      have h := (hD (x, t) ⟨hx, ht⟩).tendsto
      rw [tendsto_iff_norm_sub_tendsto_zero] at h
      exact eventually_nhdsWithin_iff.1 (h.eventually_lt_const (half_pos hε))
    have h2 : ∀ᶠ p in 𝓝 (x, t), (x, p.2) ∈ W → ‖D (x, p.2) - D (x, t)‖ < ε / 2 :=
      ((by fun_prop : Continuous fun p : E × ℝ => (x, p.2)).tendsto (x, t)).eventually h1
    filter_upwards [h1, h2] with p hp hp' hpt hpS
    calc ‖D p - D (x, p.2)‖ = ‖(D p - D (x, t)) - (D (x, p.2) - D (x, t))‖ := by
            rw [sub_sub_sub_cancel_right]
        _ ≤ ‖D p - D (x, t)‖ + ‖D (x, p.2) - D (x, t)‖ := norm_sub_le _ _
        _ ≤ ε := by linarith [hp ⟨hpS, hpt⟩, hp' ⟨hx, hpt⟩]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hclose
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr), self_mem_nhdsWithin]
    with y hy hyS
  rw [← intervalIntegral.integral_sub (hfi y hyS) (hfi x hx),
    ContinuousLinearMap.intervalIntegral_apply hDi, ← intervalIntegral.integral_sub
      ((hfi y hyS).sub (hfi x hx)) (show IntervalIntegrable (fun t => D (x, t) (y - x)) volume 0 1
      from
        ⟨hDi.1.apply_continuousLinearMap _, hDi.2.apply_continuousLinearMap _⟩)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε * ‖y - x‖)
    fun t ht => ?_).trans (by simp)
  rw [uIoc_of_le zero_le_one] at ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
  exact (hS.inter (convex_ball x r)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (hd t ht' z hz.1).mono inter_subset_left)
    (fun z hz => hball z hz.2 t ht' ht' hz.1) ⟨hx, mem_ball_self hr⟩ ⟨hyS, hy⟩

/-- A parametric integral of a smooth function over `[0, 1]` is smooth up to the boundary of a
convex set of parameters. -/
theorem contDiffOn_parametric_integral {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hS : Convex ℝ S) (hu : UniqueDiffOn ℝ S) {f : E × ℝ → V}
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in (0 : ℝ)..1, f (x, t)) S := by
  rw [contDiffOn_infty]
  intro m
  induction m generalizing V with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (hasFDerivWithinAt_integral hS hu (hf.of_le (by simp)) hx).continuousWithinAt
  | succ m ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hu]
    refine ⟨fun x hx =>
      (hasFDerivWithinAt_integral hS hu (hf.of_le (by simp)) hx).differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    have h1 : ContDiffOn ℝ ∞ (fun y => (fderivWithin ℝ f (S ×ˢ Icc 0 1) y).comp
        (ContinuousLinearMap.inl ℝ E ℝ)) (S ×ˢ Icc (0 : ℝ) 1) :=
      (hf.fderivWithin (hu.prod (uniqueDiffOn_Icc zero_lt_one)) (by simp)).clm_comp
        contDiffOn_const
    exact (ih h1).congr fun x hx =>
      (hasFDerivWithinAt_integral hS hu (hf.of_le (by simp)) hx).fderivWithin (hu x hx)

end ConvexPrimitive
