/-
The bicategory with one object, one 1-morphism and a commutative monoid of 2-morphisms.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.SingleObj

/-!
# The double delooping of a commutative monoid

A commutative monoid `A` gives a bicategory with one object and one 1-morphism, whose
2-morphisms are the elements of `A`: both compositions of 2-morphisms are the multiplication of
`A`.  Its category of 1-morphisms is the one-object category of the monoid `A`, so an idempotent
element of `A` other than `1` is an idempotent 2-morphism that does not split.

## Main definitions and results

* `CategoryTheory.DoubleDeloop`: the bicategory.
* `CategoryTheory.DoubleDeloop.not_isIdempotentComplete_singleObj`: the idempotent `0` of the
  multiplicative monoid of `ZMod 2` does not split.
-/

universe u

namespace CategoryTheory

/-- The objects of the double delooping of a commutative monoid `A`: a single one. -/
structure DoubleDeloop (A : Type u) : Type where
  /-- The object. -/
  pt ::

namespace DoubleDeloop

open Bicategory

variable (A : Type u) [CommMonoid A]

/-- The double delooping of a commutative monoid `A`: one object, one 1-morphism, and the
elements of `A` as 2-morphisms, composed in both directions by the multiplication of `A`. -/
instance bicategory : Bicategory (DoubleDeloop A) where
  Hom _ _ := SingleObj A
  id _ := SingleObj.star A
  comp _ _ := SingleObj.star A
  homCategory _ _ := SingleObj.category A
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whisker_exchange η θ := mul_comm _ _
  id_whiskerLeft η := ((mul_one (1 * (η : A))).trans (one_mul (η : A))).symm
  whiskerRight_id η := ((mul_one (1 * (η : A))).trans (one_mul (η : A))).symm

variable {A}

/-- A 2-morphism of the double delooping, as an element of the monoid. -/
def toMonoid {a b : DoubleDeloop A} {f g : a ⟶ b} (η : f ⟶ g) : A := η

/-- An element of the monoid, as a 2-morphism of the double delooping. -/
def ofMonoid {a b : DoubleDeloop A} (f g : a ⟶ b) (x : A) : f ⟶ g := x

/-- The element of the monoid that the 2-morphism `ofMonoid f g x` is, is `x`. -/
theorem toMonoid_ofMonoid {a b : DoubleDeloop A} (f g : a ⟶ b) (x : A) :
    toMonoid (ofMonoid f g x) = x := rfl

/-- Two 2-morphisms of the double delooping that are the same element of the monoid are equal. -/
theorem toMonoid_injective {a b : DoubleDeloop A} {f g : a ⟶ b} {η θ : f ⟶ g}
    (h : toMonoid η = toMonoid θ) : η = θ := h

/-- The identity 2-morphism of the double delooping is the unit of the monoid. -/
theorem toMonoid_id {a b : DoubleDeloop A} (f : a ⟶ b) : toMonoid (𝟙 f) = 1 := rfl

/-- The vertical composite `η ≫ θ` of the double delooping is `toMonoid θ * toMonoid η`. -/
theorem toMonoid_comp {a b : DoubleDeloop A} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    toMonoid (η ≫ θ) = toMonoid θ * toMonoid η := rfl

/-- Whiskering on the left does not change the element of the monoid that a 2-morphism is. -/
theorem toMonoid_whiskerLeft {a b c : DoubleDeloop A} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    toMonoid (f ◁ η) = toMonoid η := rfl

/-- Whiskering on the right does not change the element of the monoid that a 2-morphism is. -/
theorem toMonoid_whiskerRight {a b c : DoubleDeloop A} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    toMonoid (η ▷ h) = toMonoid η := rfl

/-- The associator of the double delooping is the unit of the monoid. -/
theorem toMonoid_associator_hom {a b c d : DoubleDeloop A} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    toMonoid (α_ f g h).hom = 1 := rfl

/-- The inverse of the associator of the double delooping is the unit of the monoid. -/
theorem toMonoid_associator_inv {a b c d : DoubleDeloop A} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    toMonoid (α_ f g h).inv = 1 := rfl

/-- The left unitor of the double delooping is the unit of the monoid. -/
theorem toMonoid_leftUnitor_hom {a b : DoubleDeloop A} (f : a ⟶ b) :
    toMonoid (λ_ f).hom = 1 := rfl

/-- The inverse of the left unitor of the double delooping is the unit of the monoid. -/
theorem toMonoid_leftUnitor_inv {a b : DoubleDeloop A} (f : a ⟶ b) :
    toMonoid (λ_ f).inv = 1 := rfl

/-- In the one-object category of the multiplicative monoid of `ZMod 2`, the idempotent `0` does
not split. -/
theorem not_isIdempotentComplete_singleObj : ¬ IsIdempotentComplete (SingleObj (ZMod 2)) := by
  intro h
  obtain ⟨Y, i, e, h1, h2⟩ := h.idempotents_split (SingleObj.star (ZMod 2)) (0 : ZMod 2)
    (mul_zero (0 : ZMod 2))
  let i' : ZMod 2 := i
  let e' : ZMod 2 := e
  have h1' : e' * i' = 1 := h1
  have h2' : i' * e' = 0 := h2
  rw [mul_comm] at h2'
  exact one_ne_zero (h1'.symm.trans h2')

end DoubleDeloop

end CategoryTheory
