/-
Semisimple abelian categories.
-/
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Simple

/-!
# Semisimple abelian categories

An abelian category is semisimple when each of its objects is a direct sum of simple objects.
The direct sums are finite, except in a locally presentable category, such as the category of
all vector spaces over a field or the ind-completion of a fusion category, where they are taken
over arbitrary index sets.

## Main definitions

* `CategoryTheory.Abelian.IsSemisimple`: every object is a finite direct sum of simple objects
  or, when the category is locally presentable, a direct sum of simple objects over an index
  set of any size.
-/

namespace CategoryTheory.Abelian

open Limits

universe v u

attribute [local instance] hasFiniteBiproducts

/-- An abelian category is *semisimple* when each of its objects is isomorphic to the direct sum
of a finite family of simple objects, the empty family, whose sum is the zero object, being
allowed; when the category is locally presentable, each of its objects is instead asked to be
isomorphic to the direct sum of a family of simple objects indexed by a set of any size,
possibly infinite.

In the first clause the direct sum is the biproduct `⨁ S` of a family indexed by `Fin n`; in
the second it is the apex of a colimit cofan, that is a coproduct, of a family indexed by a
type of the universe of the morphisms.  A simple object is a nonzero object whose subobjects
are zero or everything (Mathlib's `Simple`).

See more: brochier-jordan-snyder-dualizability p.26
See more: muger-subfactors-categories-ii p.16
Convention: the source's categories are linear over a field; the linear structure plays no role in the definition and is not assumed. An object of `Pr` is read as a locally presentable category: Mathlib's `IsLocallyPresentable`, at the universe of the morphisms. -/
class IsSemisimple (C : Type u) [Category.{v} C] [Abelian C] : Prop where
  /-- Every object is a finite direct sum of simple objects or, in a locally presentable
  category, a direct sum of simple objects over any index set. -/
  exists_iso_sum (X : C) :
    (∃ (n : ℕ) (S : Fin n → C), (∀ i, Simple (S i)) ∧ Nonempty (X ≅ ⨁ S)) ∨
      (IsLocallyPresentable.{v} C ∧
        ∃ (ι : Type v) (S : ι → C) (c : Cofan S),
          (∀ i, Simple (S i)) ∧ Nonempty (IsColimit c) ∧ Nonempty (X ≅ c.pt))

end CategoryTheory.Abelian
