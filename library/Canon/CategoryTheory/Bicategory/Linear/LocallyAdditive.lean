/-
Locally additive linear 2-categories.
-/
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Locally additive 2-categories

A linear 2-category over a field `k` is a bicategory whose spaces of 2-morphisms are
finite-dimensional `k`-vector spaces, with both compositions of 2-morphisms bilinear
(`CategoryTheory.Bicategory.LocallyLinear`).  It is locally additive when each of its categories
of 1-morphisms is additive: it has a zero object, and any two of its objects have a direct sum.

## Main definitions

* `CategoryTheory.Bicategory.LocallyAdditive`: a linear 2-category all of whose categories of
  1-morphisms have a zero object and binary direct sums.
-/

namespace CategoryTheory.Bicategory

universe w w' v u

/-- A bicategory `B` whose categories of 1-morphisms are linear over a field `k` is a *locally
additive 2-category* when it is a linear 2-category (the spaces of 2-morphisms are
finite-dimensional and whiskering on either side is `k`-linear) and, for all objects `a` and `b`,
the category `a ⟶ b` of 1-morphisms has a zero object and a direct sum of any two of its objects.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.12
Convention: the source takes `k` algebraically closed of characteristic zero; any field is allowed here. The direct sum of two objects is their biproduct, and bilinearity of the horizontal composition is stated through the two whiskerings. -/
class LocallyAdditive (k : Type w) [Field k] (B : Type u) [Bicategory.{w', v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] : Prop
    extends LocallyLinear k B where
  /-- Each category of 1-morphisms has a zero object. -/
  hasZeroObject_hom (a b : B) : Limits.HasZeroObject (a ⟶ b)
  /-- Any two parallel 1-morphisms have a direct sum. -/
  hasBinaryBiproducts_hom (a b : B) : Limits.HasBinaryBiproducts (a ⟶ b)

end CategoryTheory.Bicategory
