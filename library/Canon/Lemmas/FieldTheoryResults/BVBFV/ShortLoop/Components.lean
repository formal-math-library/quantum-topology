/-
Short loops on the components of a manifold.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.FieldTheoryResults.BVBFV.BulkFace

/-!
# Short loops on the components of a manifold

The coefficients of a BF-like theory are closed, so those of degree zero are locally constant.
Short loops therefore contribute zero to the master equation exactly if on every component of the
manifold one of the two ways out of the source is open: the theory is unimodular in degree zero, or
the form on a short loop may be zero, as its differential is.

## Main results

* `FieldTheoryResults.BVBFV.ResidualSpace.forall_loopCoefficient_smul_eq_zero_iff`
-/

open Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace BVBFV.BFLikeTheory

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι : Type} {k : ι → ℤ} (V : BFLikeTheory n M k)

/-- The coefficients of degree zero of the contraction of a short loop are locally constant. -/
theorem isLocallyConstant_loopCoefficient (w : List (ι ⊕ ι)) :
    IsLocallyConstant fun x => V.loopCoefficient w x
      (![] : Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have h : ∀ t, ∀ᶠ y in 𝓝 x, wedgeValue [V.coeffAt t y]
      (![] : Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) = wedgeValue [V.coeffAt t x] ![] := by
    intro t
    unfold coeffAt
    by_cases h0 : V.coeffDegree t = 0
    · have hs := V.isSmooth t
      have hc := V.closed t
      generalize V.coeff t = η at hs hc ⊢
      generalize V.coeffDegree t = q at h0 η
      subst h0
      filter_upwards [Manifold.eventually_eq_of_extDeriv_eq_zero hs hc x] with y hy
      have : (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin 0]→L[ℝ] ℝ from η y) = η x :=
        ContinuousAlternatingMap.ext fun v => by
          rw [Subsingleton.elim v ![]]
          exact hy
      exact congrArg (fun a => wedgeValue [(⟨0, a⟩ : HomForm _)] ![]) this
    · have hz : ∀ y, wedgeValue [(⟨V.coeffDegree t, V.coeff t y⟩ :
          HomForm (EuclideanSpace ℝ (Fin (n + 1))))] ![] = 0 := fun y =>
        dif_neg (by simpa [degreeSum] using h0)
      exact .of_forall fun y => (hz y).trans (hz x).symm
  filter_upwards [eventually_all.2 h] with y hy
  simp only [loopCoefficient, hy]

end BVBFV.BFLikeTheory

namespace FieldTheoryResults.BVBFV.ResidualSpace

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P) {ι : Type}
  (V : BFLikeTheory n P.M (1 : ι → ℤ))

/-- **Short loops on the components.**  The graphs with a short loop add zero to the master equation
exactly if on every component of the manifold the contraction of a short loop has no part of degree
zero or the form on a short loop has the differential zero. -/
theorem forall_loopCoefficient_smul_eq_zero_iff :
    (∀ (w : List (ι ⊕ ι)) (x : P.M), V.loopCoefficient w x ![] • W.shortLoopDifferential x = 0) ↔
      ∀ x₀ : P.M, (∀ w, ∀ x ∈ connectedComponent x₀, V.loopCoefficient w x
          (![] : Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) = 0) ∨
        ∀ x ∈ connectedComponent x₀, W.shortLoopDifferential x = 0 := by
  have hc : ∀ (w : List (ι ⊕ ι)) {x₀ x : P.M}, x ∈ connectedComponent x₀ →
      V.loopCoefficient w x (![] : Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) =
        V.loopCoefficient w x₀ ![] := fun w x₀ x hx =>
    (V.isLocallyConstant_loopCoefficient w).apply_eq_of_isPreconnected
      isPreconnected_connectedComponent hx mem_connectedComponent
  refine ⟨fun h x₀ => or_iff_not_imp_left.2 fun h0 x hx => ?_, fun h w x => ?_⟩
  · push Not at h0
    obtain ⟨w, y, hy, hw⟩ := h0
    refine (smul_eq_zero.1 (h w x)).resolve_left ?_
    rw [hc w hx, ← hc w hy]
    exact hw
  · rcases h x with h | h
    · rw [h w x mem_connectedComponent, zero_smul]
    · rw [h x mem_connectedComponent]
      exact smul_zero _

end FieldTheoryResults.BVBFV.ResidualSpace
