import Canon.DerivedGeometry.DG.ModuleObjects

/-!
# The map of an edge of the family of modules

An edge of the family of modules is a map of tuples of semifree modules, natural in the level of
forms.  Its value at level zero, where the forms are those on a point, is a map of tuples of
modules over the two algebras.

## Main definitions

* `DerivedGeometry.moduleEdgeMap e`: the map at level zero of an edge.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The map of tuples at level zero of the forms of an edge of the family of modules, between the
tuples of its two ends.

See more: standard textbooks -/
noncomputable def moduleEdgeMap (e : (moduleFamily k) _⦋1⦌) :
    (tupleOf ((moduleFamily k).δ 1 e)).level (op ⦋0⦌) ⟶
      (tupleOf ((moduleFamily k).δ 0 e)).level (op ⦋0⦌) :=
  ((CoherentNerve.underlying
    (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
      (moduleTuples k).Obj from e)).map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩
      (Fin.zero_le (1 : Fin 2)))).1.app (op ⦋0⦌)

end DerivedGeometry
