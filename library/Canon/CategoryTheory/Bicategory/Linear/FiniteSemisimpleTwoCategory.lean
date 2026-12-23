import Canon.CategoryTheory.Bicategory.Linear.PresemisimpleTwoCategory
import Canon.CategoryTheory.Bicategory.Linear.Additive
import Canon.CategoryTheory.Bicategory.Monad.Bimodule
import Canon.CategoryTheory.Bicategory.Monad.SeparableMonad
import Canon.CategoryTheory.Linear.FiniteSemisimple

/-!
# Finite semisimple 2-categories

A linear 2-category over a field is finite semisimple when its categories of 1-morphisms are
finite semisimple, all of its 1-morphisms have adjoints on both sides, it has a zero object and
direct sums of objects, its separable monads split, and it has finitely many simple objects up to
equivalence.

## Main definitions

* `CategoryTheory.Bicategory.SeparableMonadsSplit`: every separable monad splits through an
  adjunction whose counit has a section.
* `CategoryTheory.Bicategory.IsFiniteSemisimpleTwoCategory`: finite semisimple 2-categories.
-/

universe w w' v u

namespace CategoryTheory.Bicategory

variable (B : Type u) [Bicategory.{w', v} B]

/-- Every separable monad of `B` splits: it is isomorphic, as a monad, to the monad `l ≫ r` of an
adjunction `l ⊣ r` whose counit `r ≫ l ⟶ 𝟙 b` has a section.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.23 -/
def SeparableMonadsSplit : Prop :=
  ∀ (a : B) (p : a ⟶ a) [MonObj p], IsSeparableMonad p →
    ∃ (b : B) (l : a ⟶ b) (r : b ⟶ a) (S : MonadSplitting p l r), IsSplitEpi S.adj.counit

variable (k : Type w) [Field k] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)]

/-- A linear 2-category over a field `k`, one in which both compositions of 2-morphisms are
bilinear, is *finite semisimple* when each category of 1-morphisms
is finite semisimple, every 1-morphism has a left and a right adjoint, there are a zero object
and direct sums of objects, every separable monad splits, and there are only finitely many
equivalence classes of simple objects.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.27
Convention: any field `k` is allowed; an object is simple when its identity 1-morphism is a simple object; splitting of idempotent 2-morphisms is part of semisimplicity of the categories of 1-morphisms. -/
structure IsFiniteSemisimpleTwoCategory [LocallyLinear k B] : Prop where
  /-- Each category of 1-morphisms is finite semisimple. -/
  isFiniteSemisimple (a b : B) : Linear.IsFiniteSemisimple k (a ⟶ b)
  /-- Every 1-morphism has a left and a right adjoint. -/
  hasAdjoints {a b : B} (f : a ⟶ b) : HasAdjoints f
  /-- There are a zero object and direct sums of objects. -/
  hasFiniteDirectSums : HasFiniteDirectSums B
  /-- Separable monads split. -/
  separableMonadsSplit : SeparableMonadsSplit B
  /-- There are finitely many simple objects up to equivalence. -/
  finite_equivalenceClasses :
    Finite (Quot fun X Y : {X : B // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1))

end CategoryTheory.Bicategory
