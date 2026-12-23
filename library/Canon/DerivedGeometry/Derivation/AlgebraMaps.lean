import Canon.DerivedGeometry.AnimatedAlgebra

/-!
# Maps of animated algebras

The maps `A ⟶ B` of animated algebras are the objects of an infinity-category, whose maps are the
squares between them.  Derivations and cotangent complexes belong to such a map and are carried
along such a square.

## Main definitions

* `DerivedGeometry.animatedAlgebraMaps k`: the infinity-category of maps of animated `k`-algebras.
-/

universe u

open CategoryTheory MonoidalClosed Simplicial

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The infinity-category of maps of animated algebras: functors from the interval.

See more: standard textbooks -/
noncomputable abbrev animatedAlgebraMaps : SSet.{u + 1} :=
  (ihom (Δ[1] : SSet.{u + 1})).obj (animatedAlgebras k)

end DerivedGeometry
