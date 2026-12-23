import Mathlib.CategoryTheory.Abelian.SerreClass.Basic

/-!
# Serre subcategories of an abelian category

A full subcategory of an abelian category `C` is given by a property of the objects of `C`.
It is a Serre subcategory when it is nonempty and membership of the middle term of a short exact
sequence is equivalent to membership of both outer terms.

Mathlib's `ObjectProperty.IsSerreClass` states the same notion through closure under subobjects,
quotients and extensions; the tests prove the two equivalent.
-/

universe v u

namespace CategoryTheory

open Limits

namespace ObjectProperty

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The full subcategory of the abelian category `C` on the objects with property `P` is a
*Serre subcategory* when some object has `P` and, for every short exact sequence
`0 → X₁ → X₂ → X₃ → 0` of `C`, the middle term `X₂` has `P` exactly when `X₁` and `X₃` both do.

See more: egno-tensor-categories p.100
See more: egno-tensor-categories p.100 -/
def IsSerreSubcategory (P : ObjectProperty C) : Prop :=
  (∃ X : C, P X) ∧ ∀ S : ShortComplex C, S.ShortExact → (P S.X₂ ↔ P S.X₁ ∧ P S.X₃)

end ObjectProperty

end CategoryTheory
