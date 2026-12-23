/-
Products and central algebras with a factor that has a zero unit object.
-/
import Canon.PrTensor.CentralProduct
import Canon.Lemmas.PrTensor.ZeroTensor

/-!
# Zero unit objects spread through products and central algebras

* `BraidedDualizability.isZero_tensorUnit_product_left`,
  `BraidedDualizability.isZero_tensorUnit_product_right`: a product of tensor categories one of
  whose factors has zero unit object has zero unit object.
* `BraidedDualizability.isZero_tensorUnit_centralAlg_left`,
  `BraidedDualizability.isZero_tensorUnit_centralAlg_right`: a central algebra over a braided
  tensor category with zero unit object has zero unit object.
* `BraidedDualizability.isZero_tensorUnit_composite_left`,
  `BraidedDualizability.isZero_tensorUnit_composite_right`: so does a composite of central
  algebras one of which has zero unit object.
-/

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

universe u

variable {k : Type u} [Field k]

/-- A bilinear monoidal functor of two variables that is additive in the first sends the pair
of units to a zero object when the first unit is zero: the target has zero unit object. -/
theorem isZero_tensorUnit_product_left {C D E : TensCat k} (T : TensCat.Product C D E)
    (h : IsZero (𝟙_ C.carrier)) : IsZero (𝟙_ E.carrier) := by
  have := (T.isDeligneKellyProduct.isCocontinuousBilinear.2 (𝟙_ D.carrier)).1
  exact (((Functor.curry.obj T.functor).flip.obj (𝟙_ D.carrier)).map_isZero h).of_iso
    (Functor.Monoidal.εIso T.functor)

/-- A product of tensor categories whose second factor has zero unit object has zero unit
object. -/
theorem isZero_tensorUnit_product_right {C D E : TensCat k} (T : TensCat.Product C D E)
    (h : IsZero (𝟙_ D.carrier)) : IsZero (𝟙_ E.carrier) := by
  have := (T.isDeligneKellyProduct.isCocontinuousBilinear.1 (𝟙_ C.carrier)).1
  exact (((Functor.curry.obj T.functor).obj (𝟙_ C.carrier)).map_isZero h).of_iso
    (Functor.Monoidal.εIso T.functor)

/-- A product of braided tensor categories whose first factor has zero unit object has zero
unit object. -/
theorem isZero_tensorUnit_brProduct_left {A B P : BrTensCat k} (T : BrTensCat.Product A B P)
    (h : IsZero (𝟙_ A.carrier)) : IsZero (𝟙_ P.carrier) := by
  have := (T.isDeligneKellyProduct.isCocontinuousBilinear.2 (𝟙_ B.carrier)).1
  exact (((Functor.curry.obj T.functor).flip.obj (𝟙_ B.carrier)).map_isZero h).of_iso
    (Functor.Monoidal.εIso T.functor)

/-- A product of braided tensor categories whose second factor has zero unit object has zero
unit object. -/
theorem isZero_tensorUnit_brProduct_right {A B P : BrTensCat k} (T : BrTensCat.Product A B P)
    (h : IsZero (𝟙_ B.carrier)) : IsZero (𝟙_ P.carrier) := by
  have := (T.isDeligneKellyProduct.isCocontinuousBilinear.1 (𝟙_ A.carrier)).1
  exact (((Functor.curry.obj T.functor).obj (𝟙_ A.carrier)).map_isZero h).of_iso
    (Functor.Monoidal.εIso T.functor)

variable {A B : BrTensCat k}

/-- A central algebra over a pair whose first braided tensor category has zero unit object
has zero unit object: the unit is the image of the pair of units. -/
theorem isZero_tensorUnit_centralAlg_left (C : CentralAlg A B) (h : IsZero (𝟙_ A.carrier)) :
    IsZero (𝟙_ C.carrier) := by
  have := (C.isCocontinuousBilinear.2 (𝟙_ B.bop.carrier)).1
  exact (((Functor.curry.obj (C.functor ⋙ Center.forget C.carrier)).flip.obj
    (𝟙_ B.bop.carrier)).map_isZero h).of_iso
      (Functor.Monoidal.εIso (C.functor ⋙ Center.forget C.carrier))

/-- A central algebra over a pair whose second braided tensor category has zero unit object
has zero unit object. -/
theorem isZero_tensorUnit_centralAlg_right (C : CentralAlg A B) (h : IsZero (𝟙_ B.carrier)) :
    IsZero (𝟙_ C.carrier) := by
  have := (C.isCocontinuousBilinear.1 (𝟙_ A.carrier)).1
  exact (((Functor.curry.obj (C.functor ⋙ Center.forget C.carrier)).obj
    (𝟙_ A.carrier)).map_isZero h).of_iso
      (Functor.Monoidal.εIso (C.functor ⋙ Center.forget C.carrier))

section Composite

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
  CentralAlg.Composite.monoidal

variable {X : BrTensCat k} {C : CentralAlg A B} {D : CentralAlg B X} {E : CentralAlg A X}

/-- A composite of central algebras whose first factor has zero unit object has zero unit
object. -/
theorem isZero_tensorUnit_composite_left (c : CentralAlg.Composite C D E)
    (h : IsZero (𝟙_ C.carrier)) : IsZero (𝟙_ E.carrier) := by
  have := (c.balanced.isRightExactBilinear.2 (𝟙_ D.carrier)).1
  exact ((c.balanced.functor.flip.obj (𝟙_ D.carrier)).map_isZero h).of_iso
    (Functor.Monoidal.εIso (Functor.uncurry.obj c.balanced.functor))

/-- A composite of central algebras whose second factor has zero unit object has zero unit
object. -/
theorem isZero_tensorUnit_composite_right (c : CentralAlg.Composite C D E)
    (h : IsZero (𝟙_ D.carrier)) : IsZero (𝟙_ E.carrier) := by
  have := (c.balanced.isRightExactBilinear.1 (𝟙_ C.carrier)).1
  exact ((c.balanced.functor.obj (𝟙_ C.carrier)).map_isZero h).of_iso
    (Functor.Monoidal.εIso (Functor.uncurry.obj c.balanced.functor))

end Composite

end BraidedDualizability
