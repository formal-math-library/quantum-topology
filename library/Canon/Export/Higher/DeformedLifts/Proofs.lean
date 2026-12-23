import Canon.Export.Higher.DeformedLifts.Statements
import Canon.Bridge.Proofs.Export.Higher.DeformationCriterion

/-!
# Proof of the deformed lifting criterion for weak equivalences
-/

universe u

open CategoryTheory MonoidalCategory Simplicial

namespace Export

/-- A map of Kan complexes all of whose lifting problems against boundary inclusions can be solved
after compatible deformations is a weak homotopy equivalence.

Route: the theorem `isWeakEquivalence_of_deformed_lifts`, carried over by
`Export.isWeakEquivalence_of_deformedLifts_older`, which uses that the two
notions of weak equivalence agree (`HigherCat.Bridge.isWeakEquivalence_iff`). -/
theorem isWeakEquivalence_of_deformedLifts_proved {A B : SSet.{u}} [SSet.KanComplex A]
    [SSet.KanComplex B] (f : A ⟶ B) (HA : A ⊗ Δ[1] ⟶ A) (HB : B ⊗ Δ[1] ⟶ B)
    (hA : SSet.ι₀ ≫ HA = 𝟙 A) (hB : SSet.ι₀ ≫ HB = 𝟙 B) (hf : HA ≫ f = f ▷ Δ[1] ≫ HB)
    (lifts : ∀ (l : ℕ) (σ : (SSet.boundary.{u} l : SSet.{u}) ⟶ A) (τ : Δ[l] ⟶ B),
      σ ≫ f = (SSet.boundary.{u} l).ι ≫ τ →
        ∃ (L : Δ[l] ⟶ A) (S : (SSet.boundary.{u} l : SSet.{u}) ⊗ Δ[1] ⟶ A)
          (G : Δ[l] ⊗ Δ[1] ⟶ B),
          SSet.ι₀ ≫ S = σ ≫ SSet.ι₁ ≫ HA ∧ SSet.ι₁ ≫ S = (SSet.boundary.{u} l).ι ≫ L ∧
          SSet.ι₀ ≫ G = τ ≫ SSet.ι₁ ≫ HB ∧ SSet.ι₁ ≫ G = L ≫ f ∧
          (SSet.boundary.{u} l).ι ▷ Δ[1] ≫ G = S ≫ f) :
    HigherCat.IsWeakEquivalence f :=
  isWeakEquivalence_of_deformedLifts_older f HA HB hA hB hf lifts

end Export
