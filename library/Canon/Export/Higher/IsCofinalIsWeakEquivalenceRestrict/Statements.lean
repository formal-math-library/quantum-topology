import Canon.Export.Higher.LiftSpace
import Canon.HigherCat.WeakEquivalence

/-!
# Cofinal maps and spaces of lifts
-/

universe u

open CategoryTheory

namespace Export

/-- Restriction along a cofinal map `v : S' ⟶ S` is a weak homotopy equivalence of Kan
complexes between the spaces of lifts to a right fibration over `T`, for every `p : S ⟶ T`.

Catalogue: qt-thm-w-export-iscofinal-isweakequivalence-restrict -/
theorem isCofinal_isWeakEquivalence_restrict {S' S T X : SSet.{u}} (v : S' ⟶ S)
    (hv : InfinityCat.IsCofinal v) (p : S ⟶ T) (q : X ⟶ T)
    (hq : InfinityCat.IsRightFibration q) :
    SSet.KanComplex (liftSpace p q) ∧ SSet.KanComplex (liftSpace (v ≫ p) q) ∧
      HigherCat.IsWeakEquivalence (liftSpace.restrict v p q) :=
  sorry

end Export
