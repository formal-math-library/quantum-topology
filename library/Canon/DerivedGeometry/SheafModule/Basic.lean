import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.QCoh
import Canon.InfinityCat.ModuleExteriorProduct

/-!
# Quasi-coherent sheaves as a module over complexes

The complexes are the sheaves on the point, and they act on the sheaves on a prestack through
pullback along its map to the point.

## Main definitions

* `DerivedGeometry.Prestack.sheafModule Z`: the sheaves on `Z` as a module over complexes.
-/

universe u

open CategoryTheory Simplicial InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The sheaves on `Z`, as a module over the complexes, which are the sheaves on the point:
they act through pullback along the map to the point. Evaluation at the ground ring is a symmetric
monoidal equivalence from the sheaves on the point to `Vect`, and through it this is the module over
`Vect` of the source: a complex acts by the tensor product with its pullback, which at every point
is its base change (`DerivedGeometry.Prestack.exists_isEquivalenceOver_sheafModule`).

See more: gaitsgory-rozenblyum-vol1 p.53
Convention: the complexes are the sheaves on the point, equivalent to `Vect` by evaluation at the ground ring; k is any commutative ring that contains `ℚ`, where the source has a field of characteristic zero. -/
noncomputable abbrev sheafModule (Z : Prestack k) : SSet.{u + 1} :=
  functorModule (qcohProj Z) (pullback (toPoint Z))

end DerivedGeometry.Prestack
