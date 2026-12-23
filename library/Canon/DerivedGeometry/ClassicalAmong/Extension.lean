import Canon.DerivedGeometry.ClassicalAmong.Extension.Basic

/-!
# Maps of left Kan extensions from ordinary algebras

A morphism of prestacks in groupoids on ordinary algebras gives a map of their left Kan extensions.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.toPrestackMap f`: the map of a morphism `f`.
-/

open CategoryTheory

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

/-- The map of left Kan extensions of a morphism of prestacks in groupoids. -/
def toPrestackMap {k : Type*} [CommRing k] {Y W : ClassicalPrestack k}
    (f : Y.toBasedCategory ⥤ᵇ W.toBasedCategory) : Y.toPrestack ⟶ W.toPrestack :=
  ObjectProperty.homMk (Over.homMk
    (leftFactorization.Z.map (Arrow.homMk (animatedPointsMap f).left (𝟙 _)))
    ((leftFactorization.p.naturality _).trans (Category.comp_id _)))

end DerivedGeometry.ClassicalPrestack

end
