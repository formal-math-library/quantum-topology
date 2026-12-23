import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Fin.Basic

/-!
# The monad of an upper closure

The monotone self-maps of a chain with two elements are the objects of a bicategory with one object,
whose 2-morphisms are the inequalities. The closure to the upper end of the chain is a monad in it.
-/

open CategoryTheory Bicategory

namespace ComplementaryLemmas.UpperClosure

/-- The product of monotone self-maps of the chain with two elements, numbered `0`, `1`, `2` for
the lower constant, the identity and the upper constant. -/
def mul (a b : Fin 3) : Fin 3 := if b = 1 then a else b

/-- The ordered monoid of monotone self-maps of the chain with two elements, as a monoidal
category. -/
@[reducible]
def monoidal : MonoidalCategory (Fin 3) :=
  letI : MonoidalCategoryStruct (Fin 3) :=
    { tensorObj := mul
      whiskerLeft := fun a {b b'} f => homOfLE (by
        have := leOfHom f; revert this; clear f; revert a b b'; decide)
      whiskerRight := fun {a a'} f b => homOfLE (by
        have := leOfHom f; revert this; clear f; revert a a' b; decide)
      tensorUnit := 1
      associator := fun a b c => eqToIso (by revert a b c; decide)
      leftUnitor := fun a => eqToIso (by revert a; decide)
      rightUnitor := fun a => eqToIso (by revert a; decide) }
  MonoidalCategory.ofTensorHom

attribute [local instance] monoidal

/-- The closure to the upper end, as a monad. -/
@[reducible]
def monad : MonObj (C := EndMonoidal (MonoidalSingleObj.star (Fin 3))) (2 : Fin 3) where
  one := (homOfLE (by decide) : (1 : Fin 3) ⟶ 2)
  mul := (homOfLE (by decide) : (mul 2 2) ⟶ (2 : Fin 3))
  one_mul := Subsingleton.elim _ _
  mul_one := Subsingleton.elim _ _
  mul_assoc := Subsingleton.elim _ _

end ComplementaryLemmas.UpperClosure
