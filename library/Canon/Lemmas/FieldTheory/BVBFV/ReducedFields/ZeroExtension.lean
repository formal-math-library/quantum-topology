/-
Extension of classes by zero from a piece to a glued manifold.
-/
import Canon.Lemmas.FurtherNotions.BVBFV.ZeroExtension

/-!
# Extension by zero as a linear map

A form on a glued manifold `M` that vanishes on one piece is given by its restriction to the other.
Its class depends only on the class of this restriction, in a linear way.

## Main results

* `BVBFV.BoundaryGluing.exists_classExtensionA`, `exists_classExtensionB`
-/

open scoped Manifold ContDiff
open Manifold FurtherNotions.BVBFV

set_option maxSynthPendingDepth 3

namespace BVBFV.BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- Classes on the second piece extend by zero to `M`, in a linear way. -/
theorem exists_classExtensionA (p : ℕ) : ∃ κ : P₂.cohomologyA p →ₗ[ℝ] P.cohomologyA p,
    ∀ (α : P.closedA p) (α₂ : P₂.closedA p),
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 = 0 →
      α₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1 →
      κ (P₂.classA p α₂) = P.classA p α := by
  by_cases hp : p ≤ n + 1
  · obtain ⟨res, r, hres, hr⟩ := G.exists_restrictionB (n + 1 - p)
    obtain ⟨κ, hκ, -⟩ := exists_extensionA G (p := p) (r := r) (fun β _ h => (hr β).trans
      (congrArg _ (Subtype.ext (Subtype.ext ((hres β).trans h.symm))))) (by omega)
    exact ⟨κ, hκ⟩
  · exact ⟨0, fun α _ _ _ => (P.cohomologyA_eq_zero (by omega) (P.classA p α)).symm⟩

/-- Classes on the first piece extend by zero to `M`, in a linear way. -/
theorem exists_classExtensionB (q : ℕ) : ∃ κ : P₁.cohomologyB q →ₗ[ℝ] P.cohomologyB q,
    ∀ (β : P.closedB q) (β₁ : P₁.closedB q),
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 = 0 →
      β₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β.1.1 →
      κ (P₁.classB q β₁) = P.classB q β := by
  by_cases hq : q ≤ n + 1
  · obtain ⟨res, r, hres, hr⟩ := G.exists_restrictionA (n + 1 - q)
    obtain ⟨κ, hκ, -⟩ := exists_extensionB G (q := q) (r := r) (fun α _ h => (hr α).trans
      (congrArg _ (Subtype.ext (Subtype.ext ((hres α).trans h.symm))))) (by omega)
    exact ⟨κ, hκ⟩
  · exact ⟨0, fun β _ _ _ => (P.cohomologyB_eq_zero (by omega) (P.classB q β)).symm⟩

end BVBFV.BoundaryGluing
