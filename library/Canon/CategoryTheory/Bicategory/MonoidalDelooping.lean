import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# The delooping of a monoidal category

The delooping of a monoidal category `A` is Mathlib's one-object bicategory of the monoidal
opposite of `A`: composing `X` and then `Y` gives `Y ⊗ X`.

## Main definitions

* `CategoryTheory.Bicategory.MonoidalDelooping`: the delooping, with composition written from
  right to left.
-/

universe v u

namespace CategoryTheory.Bicategory

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]

variable (A) in
/-- The *delooping* `BA` of a monoidal category `A`: the bicategory with one object whose
category of endomorphisms is `A`, the composite of `X` and then `Y` being `Y ⊗ X`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.25
Convention: composition is functorial, `Y ∘ X = Y ⊗ X`, so that right to left in `A` is first to last in diagram order. -/
@[implicit_reducible]
def MonoidalDelooping : Type _ :=
  MonoidalSingleObj (MonoidalOpposite A)

instance : Bicategory (MonoidalDelooping A) :=
  inferInstanceAs (Bicategory (MonoidalSingleObj (MonoidalOpposite A)))

variable (A) in
/-- The object of the delooping. -/
protected def MonoidalDelooping.star : MonoidalDelooping A :=
  MonoidalSingleObj.star (MonoidalOpposite A)

end CategoryTheory.Bicategory
