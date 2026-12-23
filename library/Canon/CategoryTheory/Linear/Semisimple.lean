import Mathlib.Algebra.Field.Defs
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Simple
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Semisimplicity for preadditive categories

Let `A` be a preadditive category. We call an object of `A` semisimple if it decomposes as a finite
direct sum of simple objects. Asking this of every object is not enough for a good theory: regard
`ℤ/4` as a category with a single object, and that object is simple although its endomorphism ring
has zero divisors. Presemisimplicity adds a condition ruling out such examples. Semisimplicity asks
in addition for finite biproducts and for idempotents to split.

No ground ring appears in the definitions. For a category linear over some ring, both notions can
be read off from the underlying preadditive category, since they refer only to addition of
morphisms.

## Main definitions

* `CategoryTheory.IsSemisimpleObject`: the object is a direct sum of finitely many simples.
* `CategoryTheory.IsPresemisimple`: every object is semisimple, and nonzero morphisms between
  simples compose to nonzero morphisms.
* `CategoryTheory.IsSemisimpleCategory`: a presemisimple category that is also additive and
  idempotent complete.
-/

open CategoryTheory.Limits

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The property that `M` is isomorphic to a biproduct of a finite family of simple objects. Since
the family may be empty, zero objects are semisimple.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.13
See more: douglas-reutter-fusion-2-categories-4-manifolds p.13
Convention: only finite families of simple summands are allowed, and the empty family is one of them. -/
def IsSemisimpleObject (M : C) : Prop :=
  ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
    (∀ j, Simple (S j)) ∧ Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ M)

variable (C)

/-- Presemisimple categories: all objects are semisimple, and the composite of two nonzero
morphisms between simple objects is again nonzero. Neither the existence of finite biproducts nor
the splitting of idempotents is part of the definition.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.13
See more: douglas-reutter-fusion-2-categories-4-manifolds p.13
Convention: linearity over a ground ring is left out, because both clauses depend only on the preadditive structure. -/
class IsPresemisimple : Prop where
  /-- Every object decomposes into finitely many simple summands. -/
  isSemisimpleObject : ∀ M : C, IsSemisimpleObject M
  /-- Composing two nonzero morphisms between simple objects never gives zero. -/
  comp_ne_zero {K L M : C} [Simple K] [Simple L] [Simple M] {f : K ⟶ L} {g : L ⟶ M} :
    f ≠ 0 → g ≠ 0 → f ≫ g ≠ 0

/-- Semisimple categories: presemisimple categories that admit all finite biproducts, including the
empty one, which is a zero object, and in which all idempotents split.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.13
See more: douglas-reutter-fusion-2-categories-4-manifolds p.13
Convention: linearity over a ground field is left out, because all the clauses depend only on the preadditive structure. -/
class IsSemisimpleCategory : Prop extends
    IsPresemisimple C,
    HasFiniteBiproducts C,
    IsIdempotentComplete C

end CategoryTheory
