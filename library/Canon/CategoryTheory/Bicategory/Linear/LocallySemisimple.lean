/-
Locally semisimple 2-categories.
-/
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.CategoryTheory.Linear.Semisimple

/-!
# Locally semisimple 2-categories

A linear 2-category over a field `k` is a bicategory whose spaces of 2-morphisms are
finite-dimensional `k`-vector spaces, with both compositions of 2-morphisms bilinear
(`CategoryTheory.Bicategory.LocallyLinear`).  It is locally semisimple when each of its
categories of 1-morphisms is a semisimple category (`CategoryTheory.IsSemisimpleCategory`).

## Main definitions

* `CategoryTheory.Bicategory.LocallySemisimple`: a linear 2-category all of whose categories of
  1-morphisms are semisimple.
-/

namespace CategoryTheory.Bicategory

universe w w' v u

/-- A linear 2-category `B` over a field `k` is *locally semisimple* when, for all objects `a`
and `b`, the category `a ⟶ b` of 1-morphisms from `a` to `b` is a semisimple category.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.14 -/
def LocallySemisimple (k : Type w) [Field k] (B : Type u) [Bicategory.{w', v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] : Prop :=
  ∀ a b : B, IsSemisimpleCategory (a ⟶ b)

end CategoryTheory.Bicategory
