/-
Simple objects of an abelian category, by their subobjects.
-/
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Subobject.Lattice

/-!
# Simple objects of an abelian category

An object of an abelian category is simple when it is not a zero object and has no subobjects
besides the zero subobject and itself.  Subobjects are Mathlib's `CategoryTheory.Subobject`, the
isomorphism classes of monomorphisms into the object; the zero subobject is the least one and the
object itself, the class of its identity, the greatest.

## Main definitions

* `CategoryTheory.Abelian.IsSimpleObject`: the object `X` is simple.
-/

universe v u

namespace CategoryTheory.Abelian

/-- An object `X` of an abelian category is simple when it is not a zero object and every
subobject of `X` is the zero subobject `⊥` or the whole object `⊤`.  A subobject of `X` is an
isomorphism class of monomorphisms into `X`.

See more: egno-tensor-categories p.22
See more: bdsv-modular-categories-bordism p.65
See more: egno-tensor-categories p.22
See more: bdsv-modular-categories-bordism p.65 -/
def IsSimpleObject {C : Type u} [Category.{v} C] [Abelian C] (X : C) : Prop :=
  ¬ Limits.IsZero X ∧ ∀ S : Subobject X, S = ⊥ ∨ S = ⊤

end CategoryTheory.Abelian
