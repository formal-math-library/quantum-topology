import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.CategoryTheory.Monoidal.Module.SemisimpleCat.Linear

/-!
# Linear equivalences with a 2-category of module categories

For a linear monoidal category `A` over a field `k` the 2-morphisms of `Mod(A)`, the module
transformations, form a vector space with the operations taken component by component, so
`Mod(A)` is a `k`-linear 2-category. This file says when a pseudofunctor into it is an
equivalence of linear 2-categories.

## Main definitions

* `FurtherTheory.IsLinearEquivalenceToModuleTwoCategory`: linear equivalences with `Mod(A)`.
-/

universe w w' v' u' v u v₁ u₁

open CategoryTheory Bicategory

namespace FurtherTheory

/-- A pseudofunctor `F` from a bicategory `B` with `k`-linear categories of 1-morphisms to the
2-category `Mod(A)` of finite semisimple right module categories of `A` is an *equivalence of
`k`-linear 2-categories* when it is `k`-linear on 2-morphisms, reaches every module category up to
equivalence, and is an equivalence on each category of 1-morphisms. The `k`-linear structure of
`Mod(A)` is the componentwise one: the sum of two module transformations and the multiple of one
by a scalar are formed in each component.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.29
See more: douglas-reutter-fusion-2-categories-4-manifolds p.28
Convention: an equivalence of 2-categories is a pseudofunctor that is essentially surjective on objects and an equivalence on each category of 1-morphisms; `A` is any linear monoidal category. -/
structure IsLinearEquivalenceToModuleTwoCategory {k : Type w} [Field k] {B : Type u'}
    [Bicategory.{w', v'} B] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
    {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
    [MonoidalPreadditive A] [MonoidalLinear k A]
    (F : B ⥤ᵖ SemisimpleModuleCat.{v, u} k A) : Prop where
  /-- The pseudofunctor is linear for the componentwise operations on module transformations. -/
  isLinear : F.IsLinear k
  /-- Every module category is equivalent to the value at some object. -/
  exists_equivalence (M : SemisimpleModuleCat.{v, u} k A) :
    ∃ a : B, Nonempty (Bicategory.Equivalence (F.obj a) M)
  /-- Each functor between categories of 1-morphisms is an equivalence. -/
  isEquivalence_mapFunctor (a b : B) : (F.mapFunctor a b).IsEquivalence

end FurtherTheory
