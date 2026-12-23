/-
Finite semisimple linear categories.
-/
import Canon.CategoryTheory.Linear.Semisimple
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Finite semisimple categories

A linear category over a field whose spaces of morphisms are finite-dimensional is finite
semisimple when it is semisimple, in the sense of `CategoryTheory.IsSemisimpleCategory`, and has
only finitely many simple objects up to isomorphism.  The finite-dimensional vector spaces over
a field are the basic example, with one simple object up to isomorphism.

## Main definitions

* `CategoryTheory.Linear.IsFiniteSemisimple`: a linear category over a field with
  finite-dimensional spaces of morphisms that is semisimple with finitely many isomorphism
  classes of simple objects.
-/

namespace CategoryTheory

universe w v u

/-- A linear category `C` over a field `k` is *finite semisimple* when it is a semisimple
category (it is additive, every object is a direct sum of finitely many simple objects,
composites of nonzero morphisms between simple objects are nonzero, and idempotents split), its
spaces of morphisms are finite-dimensional over `k`, and finitely many simple objects represent
all simple objects up to isomorphism.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.13
See more: douglas-reutter-fusion-2-categories-4-manifolds p.11
See more: douglas-reutter-fusion-2-categories-4-manifolds p.12
Convention: the finite-dimensionality of the spaces of morphisms, which the source builds into the words "linear category", is the second clause; the finitely many isomorphism classes of simple objects are given by a finite set of objects meeting every class. -/
def Linear.IsFiniteSemisimple (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] : Prop :=
  IsSemisimpleCategory C ∧ (∀ X Y : C, Module.Finite k (X ⟶ Y)) ∧
    ∃ s : Finset C, ∀ T : C, Simple T → ∃ S ∈ s, Nonempty (T ≅ S)

end CategoryTheory
