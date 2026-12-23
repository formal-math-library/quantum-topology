import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Semisimple linear categories

Over a field `k`, the category `Vec_D` of a division `k`-algebra `D` of finite dimension is the
category of the right `D`-modules that are finite-dimensional over `k`.  A `k`-linear category is
semisimple when it is equivalent, by a `k`-linear equivalence, to a direct sum of finitely many
categories `Vec_D`.

## Main definitions

* `CategoryTheory.FinDimRightModuleCat k D`: the category `Vec_D`.
* `CategoryTheory.Linear.IsSemisimple k C`: the `k`-linear category `C` is semisimple.
-/

namespace CategoryTheory

universe w v u

open scoped ModuleCat

/-- The category `Vec_D` of a `k`-algebra `D`: the right `D`-modules, that is, the modules over
the opposite ring of `D`, that are finite-dimensional over the field `k`, with the `D`-linear
maps.  For `D = k` this is the category of finite-dimensional `k`-vector spaces. -/
abbrev FinDimRightModuleCat (k : Type w) [Field k] (D : Type w) [Ring D] [Algebra k D] : Type _ :=
  ObjectProperty.FullSubcategory fun M : ModuleCat.{w} Dᵐᵒᵖ => Module.Finite k M

/-- A linear category `C` over a field `k` is *semisimple* when it is equivalent to a direct sum
`Vec_{D_1} ⊕ ⋯ ⊕ Vec_{D_n}` of finitely many categories of finite-dimensional right modules over
division `k`-algebras `D_1, …, D_n` of finite dimension over `k`, by a `k`-linear equivalence:
there are `k`-linear functors `F_i : C ⥤ Vec_{D_i}` such that `(F_1, …, F_n)` is an equivalence
from `C` to the product of the categories `Vec_{D_i}`.

The case `n = 0` is that of the categories equivalent to the category with one object and one
morphism.  When `k` is algebraically closed every `D_i` is `k` and the blocks are copies of the
category of finite-dimensional vector spaces.

See more: dgno-braided-fusion-i p.38
See more: dgno-braided-fusion-i p.38 -/
def Linear.IsSemisimple (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] : Prop :=
  ∃ (n : ℕ) (D : Fin n → Type w) (_ : ∀ i, DivisionRing (D i)) (_ : ∀ i, Algebra k (D i)),
    (∀ i, Module.Finite k (D i)) ∧
      ∃ (F : ∀ i, C ⥤ FinDimRightModuleCat k (D i)) (_ : ∀ i, (F i).Additive),
        (∀ i, (F i).Linear k) ∧ (Functor.pi' F).IsEquivalence

end CategoryTheory
