/-
Cauchy-Riemann operators on the strip are Fredholm, with their index.
-/
import Canon.FloerAnalysis.CauchyRiemann
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Algebra.Module.LinearMap.Index

/-!
# Fredholm property and index of Cauchy-Riemann operators on the strip
-/

open scoped ENNReal
open MeasureTheory Set Filter

namespace FloerAnalysis

/-- Let `d ≥ 1` and `2 < p < ∞`, let `F₀`, `F₁` be smooth paths of totally real subspaces of
`ℂ^d` with the angles `θp` at the end `t → +∞` and `θm` at `t → -∞`.  Let `A` be a continuous
bounded family of real linear endomorphisms on the strip tending to zero uniformly as `|t| → ∞`.
Then `ξ ↦ ∂ξ/∂s + i ∂ξ/∂t + A ξ` is a bounded operator from the `W^{1,p}` maps with these boundary
conditions to `L^p`; it is Fredholm.  The arguments along both paths have total changes, and for
any `a₀`, `a₁` that are these changes the index is `(a₁ - a₀ - ∑ θp + ∑ θm) / π`.

Catalogue: qt-thm-w-step-floer-cauchy-riemann-operators-on-the-strip
Convention: `p` is finite; for `p = ∞` the claim fails. -/
theorem cauchyRiemann_isFredholm_index {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)}
    (h₀ : IsTotallyRealPath F₀) (h₁ : IsTotallyRealPath F₁) {θp θm : Fin d → ℝ}
    (hθp : HasEndAngles F₀ F₁ atTop θp) (hθm : HasEndAngles F₀ F₁ atBot θm)
    (A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (hA : ContinuousOn A (Icc (0 : ℝ) 1 ×ˢ univ))
    (hA' : ∃ C : ℝ, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖A x‖ ≤ C)
    (hA₀ : ∀ ε : ℝ, 0 < ε →
      ∃ R : ℝ, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ |x.2| → ‖A x‖ ≤ ε) :
    ∃ D : stripBoundarySpace F₀ F₁ p →L[ℝ]
        Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ)),
      IsCauchyRiemannOperator A D ∧ D.IsFredholm ∧
        (∃ a₀, IsArgumentChange F₀ a₀) ∧ (∃ a₁, IsArgumentChange F₁ a₁) ∧
        ∀ a₀ a₁ : ℝ, IsArgumentChange F₀ a₀ → IsArgumentChange F₁ a₁ →
          (D.toLinearMap.index : ℝ) = (a₁ - a₀ - ∑ k, θp k + ∑ k, θm k) / Real.pi :=
  sorry

end FloerAnalysis
