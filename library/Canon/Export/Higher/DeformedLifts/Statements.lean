import Canon.HigherCat.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# A criterion for weak equivalences of Kan complexes by deformed lifts
-/

universe u

open CategoryTheory MonoidalCategory Simplicial

namespace Export

/-- Let `f : A ⟶ B` be a map of Kan complexes with compatible deformations `H_A` of the identity
of `A` and `H_B` of the identity of `B`, ending at `d_A` and `d_B`.  Suppose that every lifting
problem `(σ, τ)` of `f` against a boundary inclusion of a simplex can be solved after deforming:
some `L` has `σ` followed by `d_A` homotopic by `S` to its restriction and `τ` followed by `d_B`
homotopic by `G` to its image, with `G` restricting to the image of `S`.  Then `f` is a weak
homotopy equivalence.

Catalogue: qt-thm-w-export-isweakequivalence-of-deformed-lifts -/
theorem isWeakEquivalence_of_deformedLifts {A B : SSet.{u}} [SSet.KanComplex A]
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
  sorry

end Export
