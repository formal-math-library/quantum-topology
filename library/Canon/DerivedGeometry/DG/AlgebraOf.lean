import Canon.DerivedGeometry.DG.Algebra

/-!
# The algebra of an object of the infinity-category of dg algebras

* `DerivedGeometry.algebraOf v`: the semifree algebra that an object `v` of `DGAlgebra k` is.
-/

universe u

open CategoryTheory Simplicial

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The semifree algebra that an object of `DGAlgebra k` is.

See more: standard textbooks -/
def algebraOf (v : (DGAlgebra k) _⦋0⦌) : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
  (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
    (semifreeAlgebras k).Obj from v).obj ⟨⟨0⟩⟩

end DerivedGeometry
