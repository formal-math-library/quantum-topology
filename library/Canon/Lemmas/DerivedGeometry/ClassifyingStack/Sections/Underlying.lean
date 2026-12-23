import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge.Nerve
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Value

/-!
# Complexes of representations as objects of the sections

The underlying maps of the comparisons: complexes give objects of the sections, functorially in
the homotopy category, and sections give their values at the origin.

## Main definitions and results

* `DerivedGeometry.TrivialTorsors.sectionsValueUnderlying`: the value, on objects;
* `DerivedGeometry.ComoduleTuple.toSectionsUnderlying`, `toSectionsHo`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [Field k] [CharZero k] (H : Type u) [CommRing H] [HopfAlgebra k H]

namespace TrivialTorsors

/-- The value of an object of the sections at the origin. -/
def sectionsValueUnderlying :
    (underlying (sectionsProj k H) : SSet.{u + 1}) ⟶
      (underlying (modProj (algebraVertex (resolvedGround k))) : SSet.{u + 1}) :=
  fibreMap (sectionsValue k H) (sectionsValue_proj k H) (NFin.pt 1)

end TrivialTorsors

namespace ComoduleTuple

open TrivialTorsors SSet.Truncated

/-- Complexes of representations, as objects of the sections. -/
def toSectionsUnderlying :
    nerve (Point k H) ⟶ (underlying (sectionsProj k H) : SSet.{u + 1}) :=
  (underlyingIso k H).hom ≫ fibreMap (toSections k H) (toSections_proj k H) (NFin.pt 1)

/-- The functor from complexes of representations to the homotopy category of the sections. -/
def toSectionsHo :
    Point k H ⥤
      ((truncation 2).obj (underlying (sectionsProj k H) : SSet.{u + 1})).HomotopyCategory where
  obj X := HomotopyCategory.mk ((toSectionsUnderlying k H).app (op ⦋0⦌) (nerveEquiv.symm X))
  map f := HomotopyCategory.homMk ((nerve.edgeMk f).map (toSectionsUnderlying k H)).toTruncated
  map_id X := by
    refine (congrArg (fun e => HomotopyCategory.homMk
      (SSet.Edge.map e (toSectionsUnderlying k H)).toTruncated) (nerve.edgeMk_id X)).trans ?_
    exact (congrArg (fun e : SSet.Edge _ _ => HomotopyCategory.homMk e.toTruncated)
      (SSet.Edge.map_id _ _)).trans (HomotopyCategory.homMk_id _)
  map_comp f g := (HomotopyCategory.homMk_comp_homMk
    (((nerve.nonempty_compStruct_iff _ _ _).2 rfl).some.map
      (toSectionsUnderlying k H)).toTruncated).symm

end ComoduleTuple

end DerivedGeometry
