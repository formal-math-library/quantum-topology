import Canon.Lemmas.Analysis.ParametricInterval

/-!
# Bounds on the derivatives of a parametric integral

* `PrimitiveDerivBound.norm_iteratedFDeriv_integral_le`: a derivative of an integral is bounded by
  the integral of a bound on that derivative.
-/

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff

universe u

set_option maxSynthPendingDepth 3

namespace PrimitiveDerivBound

section Integral

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- A derivative of an integral is bounded by the integral of a bound on that derivative. -/
theorem norm_iteratedFDeriv_integral_le (k : ℕ) {V : Type u} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : X × ℝ → V} (hf : ContDiff ℝ ∞ f) {x : X} {M : ℝ → ℝ}
    (hMc : Continuous M)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ k (fun y => f (y, t)) x‖ ≤ M t) :
    ‖iteratedFDeriv ℝ k (fun y => ∫ t in (0 : ℝ)..1, f (y, t)) x‖ ≤
      ∫ t in (0 : ℝ)..1, M t := by
  induction k generalizing V with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (ae_of_all _ fun t ht => ?_) (hMc.intervalIntegrable 0 1)
    have h := hM t (Ioc_subset_Icc_self ht)
    rwa [norm_iteratedFDeriv_zero] at h
  | succ k ih =>
    have hd : ∀ t y, HasFDerivAt (fun z => f (z, t))
        ((fderiv ℝ f (y, t)).comp (inl ℝ X ℝ)) y := fun t y =>
      (hf.differentiable (by simp) (y, t)).hasFDerivAt.comp y (hasFDerivAt_prodMk_left y t)
    rw [← norm_iteratedFDeriv_fderiv,
      show fderiv ℝ (fun y => ∫ t in (0 : ℝ)..1, f (y, t)) =
        fun y => ∫ t in (0 : ℝ)..1, (fderiv ℝ f (y, t)).comp (inl ℝ X ℝ) from funext fun y =>
          (ParametricInterval.hasFDerivAt_integral isOpen_univ (hf.of_le (by simp)).contDiffOn
            (mem_univ y)).fderiv]
    refine ih (f := fun p => (fderiv ℝ f p).comp (inl ℝ X ℝ))
      ((hf.fderiv_right (by simp)).clm_comp contDiff_const) fun t ht => ?_
    rw [show (fun y => (fderiv ℝ f (y, t)).comp (inl ℝ X ℝ)) = fderiv ℝ fun z => f (z, t) from
      funext fun y => (hd t y).fderiv.symm, norm_iteratedFDeriv_fderiv]
    exact hM t ht

end Integral

end PrimitiveDerivBound
