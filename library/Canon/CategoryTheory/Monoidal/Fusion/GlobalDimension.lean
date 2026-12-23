/-
Finite semisimple categories and the number of their simple objects.
-/
import Canon.CategoryTheory.Linear.Semisimple
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Util.TermReduce

/-!
# Finite semisimple categories

A category that is linear over a field `k` is finite semisimple when it is a semisimple
category, its spaces of morphisms are finite-dimensional over `k`, and its simple objects fall
into finitely many isomorphism classes. The finite-dimensional vector spaces over `k` are the
basic example: the line is their only simple object up to isomorphism.

## Main definitions

* `CategoryTheory.IsFiniteSemisimpleCategory C k`: the `k`-linear category `C` is finite
  semisimple.
* `CategoryTheory.numSimpleObjects C k`: the number of isomorphism classes of simple objects of
  a finite semisimple category.

## Implementation notes

The field is the explicit argument after the category. It may be left out where the local
context has a hypothesis `Field k`: the default value of the argument is the type `k` of the
last such hypothesis, so that `IsFiniteSemisimpleCategory C` abbreviates
`IsFiniteSemisimpleCategory C k`. With no such hypothesis the field has to be written.
-/

universe w v u

namespace CategoryTheory

/-- A category `C` that is linear over a field `k` is *finite semisimple* when it is a
semisimple category (additive, every object a direct sum of finitely many simple objects,
composites of nonzero morphisms between simple objects nonzero, idempotents split), each space
of morphisms of `C` is finite-dimensional over `k`, and the simple objects of `C` fall into
finitely many isomorphism classes. For instance `IsFiniteSemisimpleCategory (FGModuleCat ℚ) ℚ`
holds, with one class of simple objects.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.13
See more: douglas-reutter-fusion-2-categories-4-manifolds p.11
See more: douglas-reutter-fusion-2-categories-4-manifolds p.12
Convention: the finite-dimensionality of the spaces of morphisms, which the source builds into the words "linear category", is the clause `finiteDimensional_hom`; the field `k` is the explicit argument after `C`, and where it is left out it is the field of the last hypothesis `Field k` of the local context. -/
class IsFiniteSemisimpleCategory (C : Type u) [Category.{v} C] [Preadditive C]
    (k : Type w := by exact beta% (fun (k : Type _) (_ : Field k) => k) _ ‹Field _›)
    [Field k] [Linear k C] : Prop extends IsSemisimpleCategory C where
  /-- Each space of morphisms is finite-dimensional over the field. -/
  finiteDimensional_hom : ∀ X Y : C, FiniteDimensional k (X ⟶ Y)
  /-- The isomorphism classes of simple objects are finite in number. -/
  finite_simpleClasses : Finite {x : Quotient (isIsomorphicSetoid C) // Simple x.out}

/-- The number of isomorphism classes of simple objects of a finite semisimple category. It is
`0` exactly when every object is zero, and `1` for the finite-dimensional vector spaces over a
field. -/
noncomputable def numSimpleObjects (C : Type u) [Category.{v} C] [Preadditive C]
    (k : Type w := by exact beta% (fun (k : Type _) (_ : Field k) => k) _ ‹Field _›)
    [Field k] [Linear k C] [IsFiniteSemisimpleCategory C k] : ℕ :=
  Nat.card {x : Quotient (isIsomorphicSetoid C) // Simple x.out}

end CategoryTheory
