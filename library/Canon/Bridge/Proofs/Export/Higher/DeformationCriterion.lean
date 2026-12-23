import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.DeformationCriterion

/-!
# The deformed lifting criterion

The criterion, read through the agreement of the two notions of weak equivalence.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial

namespace Export

/-- The older deformed lifting criterion gives weak equivalences. -/
theorem isWeakEquivalence_of_deformedLifts_older {A B : SSet.{u}} [SSet.KanComplex A]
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
  (HigherCat.Bridge.isWeakEquivalence_iff f).1 <|
    Canon.isWeakEquivalence_of_deformed_lifts f HA HB hA hB hf.symm fun l σ τ w ↦
      let ⟨L, S, G, r⟩ := lifts l σ τ w
      ⟨L, G, S, r⟩

end Export
