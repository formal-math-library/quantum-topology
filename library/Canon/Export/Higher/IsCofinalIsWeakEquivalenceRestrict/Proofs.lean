import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.Export.Higher.IsCofinalIsWeakEquivalenceRestrict.Statements

/-!
# Cofinal maps and spaces of lifts: proof

The spaces of lifts are the older spaces of sections, and sections over any map to the base of a
right fibration are those of the base change.
-/

universe u

open CategoryTheory

namespace Export

-- the instance paths of the statements file
attribute [local instance 10000] CategoryTheory.CategoryStruct.toQuiver

/-- Restriction along a cofinal map is a weak equivalence of the Kan complexes of lifts to a right
fibration.

Route: `SSet.kanComplex_sectionSpace` and `SSet.IsCofinal.isWeakEquivalence_restrict` (base
change to the source), carried over by `Export.mapOverIso`. -/
theorem isCofinal_isWeakEquivalence_restrict_proved {S' S T X : SSet.{u}} (v : S' ⟶ S)
    (hv : InfinityCat.IsCofinal v) (p : S ⟶ T) (q : X ⟶ T)
    (hq : InfinityCat.IsRightFibration q) :
    SSet.KanComplex (liftSpace p q) ∧ SSet.KanComplex (liftSpace (v ≫ p) q) ∧
      HigherCat.IsWeakEquivalence (liftSpace.restrict v p q) :=
  ⟨kanComplex_mapOver p hq, kanComplex_mapOver (v ≫ p) hq,
    isWeakEquivalence_precomp_of_isCofinal hv p hq⟩

end Export
