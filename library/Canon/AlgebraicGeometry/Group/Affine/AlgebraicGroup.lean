import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.RingTheory.FiniteType

/-!
# Affine algebraic groups as functors of points

An affine group scheme over a field `k` is a functor from commutative `k`-algebras to groups
whose underlying functor to sets is representable, `G(R) = Hom_k(A, R)` naturally in `R`, by a
commutative `k`-algebra `A`. It is an affine algebraic group when `A` is finitely generated.
-/

universe u

open CategoryTheory

/-- A functor `G` from commutative `k`-algebras to groups is an affine algebraic group over the
field `k` when it is an affine group scheme of finite type: its underlying functor to sets is
represented by a commutative `k`-algebra `A` that is finitely generated. The representing algebra
is unique up to isomorphism, so it does not matter which one is taken. The algebras lie in the
universe of `k`.

See more: getz-hahn p.8 -/
def IsAffineAlgebraicGroup (k : Type u) [Field k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) : Prop :=
  ∃ A : CommAlgCat.{u} k, Nonempty ((G ⋙ forget GrpCat).CorepresentableBy A) ∧
    Algebra.FiniteType k A
