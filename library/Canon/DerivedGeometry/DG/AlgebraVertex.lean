import Canon.DerivedGeometry.DG.Algebra

/-!
# The object of a semifree algebra

## Main definitions

* `DerivedGeometry.algebraVertex R`: a semifree algebra, as an object of `DGAlgebra k`.
-/

universe u

open CategoryTheory Opposite Simplicial

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A semifree algebra, as an object of `DGAlgebra k`.

See more: standard textbooks -/
noncomputable def algebraVertex (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    (DGAlgebra k) _⦋0⦌ :=
  (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌) (nerveEquiv.symm R)

end DerivedGeometry
