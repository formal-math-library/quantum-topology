import Canon.Export.Higher.JoyalEquivalence
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Trivial fibrations are categorical equivalences
-/

universe u

open CategoryTheory

namespace Export

/-- A map of simplicial sets lifting against all monomorphisms is a categorical equivalence.

Catalogue: qt-thm-w-export-iscategoricalequivalence-of-rlp -/
theorem isCategoricalEquivalence_of_rlp {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) : IsJoyalEquivalence p :=
  sorry

end Export
