import Canon.DerivedGeometry.SheafModule.Basic

/-!
# Pairs of quasi-coherent sheaves

The sheaves on two prestacks are modules over complexes. A functor of a sheaf on the one and a
sheaf on the other that is bilinear over complexes is a functor out of their pairs.

## Main definitions

* `DerivedGeometry.Prestack.sheafPairs X Y`: the domain of bilinear functors out of the sheaves
  on `X` and those on `Y`.
-/

universe u

open CategoryTheory Simplicial InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The product `QCoh(X) × QCoh(Y)`, as the domain of functors bilinear over complexes.

See more: gaitsgory-rozenblyum-vol1 p.53
Convention: bilinear functors are indexed by the sets with two marked points; k is any commutative ring that contains `ℚ`, where the source has a field of characteristic zero. -/
noncomputable abbrev sheafPairs (X Y : Prestack k) : SSet.{u + 1} :=
  modulePairs (N := sheafModule X) (M := sheafModule Y) (functorModule.toBase _ _)
    (functorModule.toAlgebra _ _) (functorModule.toBase _ _) (functorModule.toAlgebra _ _)

end DerivedGeometry.Prestack
