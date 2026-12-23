import Canon.DerivedGeometry.Prestack

/-!
# The point

The prestack `pt = Spec k` takes every animated algebra to a point; it is the final prestack.

## Main definitions

* `DerivedGeometry.Prestack.point k`: the point, with `Prestack.toPoint Y` to it.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.Prestack

variable (k : Type u) [CommRing k]

/-- The point: the prestack with one point over every animated algebra, given by the identity
left fibration.

See more: gaitsgory-rozenblyum-vol1 p.136
Convention: the constant functor at a point is given by its left fibration, the identity. -/
noncomputable def point : Prestack k :=
  ⟨Over.mk (𝟙 _), MorphismProperty.rlp_of_isIso _ (𝟙 _)⟩

variable {k}

/-- The map of a prestack to the point, which sends every point to its algebra.

See more: standard textbooks -/
noncomputable def toPoint (Y : Prestack k) : Y ⟶ point k :=
  ObjectProperty.homMk (Over.homMk Y.proj (Category.comp_id _))

end DerivedGeometry.Prestack
