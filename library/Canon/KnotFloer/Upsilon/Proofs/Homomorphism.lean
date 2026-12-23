/-
Υ is a concordance homomorphism, from its agreement with the level classes of grid diagrams.
-/
import Canon.KnotFloer.Upsilon.Proofs.Additivity
import Canon.KnotFloer.Upsilon.Proofs.GridAgreement
import Canon.KnotFloer.Upsilon.Proofs.Mirror

/-!
# The homomorphism

On grid diagrams the weights of the classes add under connected sums and the least one changes
sign for the reversed mirror image.  So the agreement alone makes `Υ` a concordance homomorphism.

## Main results

* `KnotFloer.isUpsilon_concordance_homomorphism_of_agreement`.
-/

open scoped Manifold
open Metric

namespace KnotFloer

/-- **`Υ` is a concordance homomorphism**, given the agreement with grid diagrams. -/
theorem isUpsilon_concordance_homomorphism_of_agreement
    {P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 →
      (Set.Icc (0 : ℝ) 2 → ℝ) → Prop}
    (h : ∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) {n : ℕ}
      (G : Grid.Diagram n) (μ : Fin n), G.Presents K →
        (∃ f, P K f) ∧ ∀ f, P K f →
          f ∈ piecewiseLinearFunctions 0 2 ∧ f ⟨0, Set.left_mem_Icc.2 zero_le_two⟩ = 0 ∧
            ∀ t : Set.Icc (0 : ℝ) 2, 0 < (t : ℝ) →
              IsLeast {s | G.HasLevelClass μ t s} (-(f t) / 2)) :
    (∀ K, ∃! f, P K f) ∧
      (∀ K f, P K f →
        f ∈ piecewiseLinearFunctions 0 2 ∧ f ⟨0, Set.left_mem_Icc.2 zero_le_two⟩ = 0) ∧
      (∀ K K' f f', Knot.Concordant K K' → P K f → P K' f' → f = f') ∧
      (∀ K K' L f f' g, Knot.IsSphereConnectedSum K K' L →
        P K f → P K' f' → P L g → g = f + f') ∧
      (∀ K f g, P K f → P K.sphereMirror.reverse g → g = -f) ∧
      (∃ (G : Type) (_ : AddCommGroup G)
        (c : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
        Knot.IsConcordanceGroup G c) ∧
      ∀ (G : Type) [AddCommGroup G]
        (c : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
        Knot.IsConcordanceGroup G c →
        ∃ Φ : G →+ piecewiseLinearFunctions 0 2,
          ∀ K, P K (Φ (c K) : Set.Icc (0 : ℝ) 2 → ℝ) :=
  isUpsilon_homomorphism_of_agreement h
    (fun hL _ _ _ _ _ _ hG₁ hG₂ hG μ₁ μ₂ μ _ _ _ ht ht2 h₁ h₂ =>
      Grid.hasLevelClass_of_isSphereConnectedSum ht ht2 hL hG hG₁ hG₂ μ μ₁ μ₂ h₁ h₂)
    fun hG hG' μ μ' _ _ ht ht2 hs =>
      Grid.hasLevelClass_sphereMirror_reverse_neg hG hG' μ μ' ht ht2 hs

end KnotFloer
