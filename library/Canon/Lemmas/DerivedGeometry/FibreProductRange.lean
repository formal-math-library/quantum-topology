import Canon.DerivedGeometry.AffineMorphism

/-!
# Maps into strict fibre products

## Main result

* `DerivedGeometry.range_lift_le_fibreProduct`: pairs of maps with equal composites land in the
  fibre product.
-/

universe u

open CategoryTheory SSet CartesianMonoidalCategory

namespace DerivedGeometry

/-- Pairs of maps with equal composites land in the fibre product. -/
theorem range_lift_le_fibreProduct {T P N A : SSet.{u}} {p : P ⟶ N} {r : A ⟶ N} (a : T ⟶ P)
    (b : T ⟶ A) (w : a ≫ p = b ≫ r) :
    Subcomplex.range (lift a b) ≤ fibreProduct p r := by
  rintro d _ ⟨x, rfl⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app w d) x

end DerivedGeometry
