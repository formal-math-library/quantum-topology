import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Bicategory.SingleObj

/-!
# A monoid as a one-object bicategory in which all 1-cells are isomorphic

For a monoid `M`, `CategoryTheory.ChaoticMonoid M` is the category with the elements of `M` as
objects and exactly one morphism between any two of them; the product of `M` makes it a strict
monoidal category, so that `MonoidalSingleObj (ChaoticMonoid M)` is a bicategory with one object,
the elements of `M` as 1-cells, composed by the product of `M`, and one 2-cell between any two
1-cells. Every element `x` is then the component of a strong transformation
`ChaoticMonoid.trans x` of the identity homomorphism. For a non-commutative `M` the naturality
squares of these transformations commute up to a 2-cell but not strictly, which separates the two
orders of whiskering in a horizontal composite.

Only the product and the element `1` of `M` enter the construction, and no law of a monoid does,
so it is made for any type with a product and an element `1`. Where `1 * 1 ≠ 1` the composite of
two identity 1-cells of the bicategory is not an identity 1-cell.

* `CategoryTheory.ChaoticMonoid.trans x`: the strong transformation with component `x`.
* `CategoryTheory.ChaoticMonoid.of_mul_of_ne`: two letters of the free monoid on `Bool` do not
  commute.
-/

universe u

namespace CategoryTheory

/-- The elements of `M`, as the objects of a category with exactly one morphism between any two
objects. -/
structure ChaoticMonoid (M : Type u) where
  /-- The underlying element of `M`. -/
  as : M

namespace ChaoticMonoid

variable {M : Type u}

instance : Category.{u} (ChaoticMonoid M) where
  Hom _ _ := PUnit
  id _ := ⟨⟩
  comp _ _ := ⟨⟩

instance (x y : ChaoticMonoid M) : Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton PUnit)

/-- The isomorphism between two objects of `ChaoticMonoid M`. -/
def iso (x y : ChaoticMonoid M) : x ≅ y where
  hom := ⟨⟩
  inv := ⟨⟩

variable [Mul M] [One M]

instance : MonoidalCategory (ChaoticMonoid M) where
  tensorObj x y := ⟨x.as * y.as⟩
  whiskerLeft _ _ _ _ := ⟨⟩
  whiskerRight _ _ := ⟨⟩
  tensorUnit := ⟨1⟩
  associator _ _ _ := iso _ _
  leftUnitor _ := iso _ _
  rightUnitor _ := iso _ _

/-- The tensor product of `ChaoticMonoid M` is the product of `M`. -/
theorem tensorObj_as (x y : ChaoticMonoid M) : (MonoidalCategory.tensorObj x y).as = x.as * y.as :=
  rfl

open scoped Pseudofunctor.StrongTrans in
/-- The strong transformation of the identity homomorphism of `MonoidalSingleObj (ChaoticMonoid M)`
whose component is the 1-cell `x`. -/
def trans (x : M) : Pseudofunctor.id (MonoidalSingleObj (ChaoticMonoid M)) ⟶
    Pseudofunctor.id (MonoidalSingleObj (ChaoticMonoid M)) where
  app _ := (⟨x⟩ : ChaoticMonoid M)
  naturality _ := iso _ _
  naturality_naturality _ := Subsingleton.elim (α := PUnit) _ _
  naturality_id _ := Subsingleton.elim (α := PUnit) _ _
  naturality_comp _ _ := Subsingleton.elim (α := PUnit) _ _

/-- The component of `trans x` is `x`. -/
theorem trans_app_as (x : M) (a : MonoidalSingleObj (ChaoticMonoid M)) :
    ((trans x).app a : ChaoticMonoid M).as = x :=
  rfl

/-- Composition of 1-cells of `MonoidalSingleObj (ChaoticMonoid M)` is the product of `M`. -/
theorem comp_as {a b c : MonoidalSingleObj (ChaoticMonoid M)} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g : ChaoticMonoid M).as = (f : ChaoticMonoid M).as * (g : ChaoticMonoid M).as :=
  rfl

/-- Two different letters of the free monoid on `Bool` do not commute. -/
theorem of_mul_of_ne :
    FreeMonoid.of true * FreeMonoid.of false ≠ FreeMonoid.of false * FreeMonoid.of true := by
  intro h
  have h' := congrArg FreeMonoid.toList h
  simp at h'

end ChaoticMonoid

end CategoryTheory
