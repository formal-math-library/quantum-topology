import Canon.HigherCat.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Kan fibrations that are weak equivalences
-/

universe u

open CategoryTheory Simplicial

namespace Export

/-- A Kan fibration, that is a map lifting against the horn inclusions, over a Kan complex that is a weak homotopy equivalence is a trivial
fibration: it lifts in every square whose left side is a monomorphism, that is, it has the right
lifting property for the class of all monomorphisms of simplicial sets.

Catalogue: qt-thm-w-export-isweakequivalence-rlp-of-fibration -/
theorem trivialFibration_of_isWeakEquivalence {E B : SSet.{u}} [SSet.KanComplex B] (p : E ⟶ B)
    (hf : SSet.modelCategoryQuillen.J.rlp p) (hp : HigherCat.IsWeakEquivalence p) :
    (∀ ⦃K L : SSet.{u}⦄ (i : K ⟶ L) [Mono i] (a : K ⟶ E) (b : L ⟶ B), a ≫ p = i ≫ b →
        ∃ l : L ⟶ E, i ≫ l = a ∧ l ≫ p = b) ∧
      (MorphismProperty.monomorphisms SSet.{u}).rlp p :=
  sorry

end Export
