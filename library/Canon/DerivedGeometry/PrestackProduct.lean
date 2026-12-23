import Canon.DerivedGeometry.PrestackProductDefs

/-!
# Maps to and from products of prestacks

The product `DerivedGeometry.Prestack.prod X Y` has, over an algebra, the pairs of a point of each
factor as points.

## Main definitions

* `prod.fst`, `prod.snd`: the projections; `prod.lift`: the map given by two maps; `prod.map`: the
  product of two maps.
-/

universe u

open CategoryTheory Limits SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X Y X' Y' W : Prestack k}

/-- The first projection. -/
noncomputable def prod.fst (X Y : Prestack k) : prod X Y ⟶ X :=
  ObjectProperty.homMk (Over.homMk (pullback.fst X.proj Y.proj) pullback.condition)

/-- The second projection. -/
noncomputable def prod.snd (X Y : Prestack k) : prod X Y ⟶ Y :=
  ObjectProperty.homMk (Over.homMk (pullback.snd X.proj Y.proj) rfl)

/-- The map into a product given by two maps. -/
noncomputable def prod.lift (f : W ⟶ X) (g : W ⟶ Y) : W ⟶ prod X Y :=
  ObjectProperty.homMk (Over.homMk
    (pullback.lift (Hom.points f) (Hom.points g)
      ((Hom.points_proj f).trans (Hom.points_proj g).symm))
    ((pullback.lift_snd_assoc _ _ _ _).trans (Hom.points_proj g)))

/-- The product of two maps. -/
noncomputable def prod.map (f : X ⟶ X') (g : Y ⟶ Y') : prod X Y ⟶ prod X' Y' :=
  prod.lift (prod.fst X Y ≫ f) (prod.snd X Y ≫ g)

end DerivedGeometry.Prestack
