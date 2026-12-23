/-
The one-object bicategory of a linear monoidal category.
-/
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The one-object bicategory of a linear monoidal category

A monoidal category `C` gives a bicategory with one object, whose 1-morphisms are the objects of
`C`, composed by the tensor product, and whose 2-morphisms are the morphisms of `C`.  When `C` is
linear over a field `k`, with a bilinear tensor product of morphisms, the categories of
1-morphisms of this bicategory are linear, and it is a linear 2-category as soon as the spaces
of morphisms of `C` are finite-dimensional.

## Main results

* `CategoryTheory.MonoidalSingleObj.preadditiveHom`, `CategoryTheory.MonoidalSingleObj.linearHom`:
  the additive and linear structures on the categories of 1-morphisms.
* `CategoryTheory.MonoidalSingleObj.locallyLinear`: the bicategory is a linear 2-category when the
  spaces of morphisms of `C` are finite-dimensional.
-/

namespace CategoryTheory.MonoidalSingleObj

open MonoidalCategory

universe w v u

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [Preadditive C]

/-- The category of 1-morphisms of the one-object bicategory of a preadditive monoidal category
`C` is `C` itself, with its addition of morphisms. -/
abbrev preadditiveHom (a b : MonoidalSingleObj C) : Preadditive (a ⟶ b) :=
  inferInstanceAs (Preadditive C)

attribute [local instance] preadditiveHom

variable [Linear k C]

/-- The category of 1-morphisms of the one-object bicategory of a linear monoidal category `C` is
`C` itself, with its linear structure. -/
abbrev linearHom (a b : MonoidalSingleObj C) : Linear k (a ⟶ b) :=
  inferInstanceAs (Linear k C)

attribute [local instance] linearHom

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The one-object bicategory of a linear monoidal category with finite-dimensional spaces of
morphisms is a linear 2-category. -/
theorem locallyLinear (h : ∀ X Y : C, FiniteDimensional k (X ⟶ Y)) :
    Bicategory.LocallyLinear k (MonoidalSingleObj C) where
  homFinite _ _ := ⟨h⟩
  whiskerLeft_add f _ _ η θ := MonoidalPreadditive.whiskerLeft_add (C := C) (X := f) η θ
  whiskerLeft_smul f _ _ r η := MonoidalLinear.whiskerLeft_smul (C := C) f r η
  add_whiskerRight η θ h := MonoidalPreadditive.add_whiskerRight (C := C) (X := h) η θ
  smul_whiskerRight r η h := MonoidalLinear.smul_whiskerRight (C := C) r η h

end CategoryTheory.MonoidalSingleObj
