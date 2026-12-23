import Canon.Export.Higher.MappingPathSpace
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Start points of invertible paths
-/

universe u

open CategoryTheory

namespace Export

/-- The start point projection of the mapping path object of a map into a quasicategory lifts
against all monomorphisms, and thus against all boundary inclusions: it is a trivial Kan
fibration.

Catalogue: qt-thm-w-export-rlp-pathstart -/
theorem rlp_pathStart {X Y : SSet.{u}} [SSet.Quasicategory Y] (f : X ⟶ Y) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (mappingPathSpace.start f) ∧
      SSet.modelCategoryQuillen.I.{u}.rlp (mappingPathSpace.start f) :=
  sorry

end Export
