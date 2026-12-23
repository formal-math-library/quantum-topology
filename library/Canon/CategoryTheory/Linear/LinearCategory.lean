/-
Linear categories over a field.
-/
import Mathlib.Algebra.Field.Defs
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Linear categories over a field

A `k`-linear category is a category whose sets of morphisms are `k`-vector spaces, with
composition bilinear over `k`.

## Main definitions

* `CategoryTheory.LinearCategory k`: the type of `k`-linear categories.  A `k`-linear category
  `L` has a type of objects `L.carrier` with a category structure, Mathlib's `Preadditive`
  structure (the abelian groups of morphisms, with composition additive in each variable) and
  Mathlib's `Linear k` structure (the scalar multiplications, compatible with composition on both
  sides).  These are instances on `L.carrier`, so that the morphisms of `L` can be added, multiplied
  by scalars and composed as usual.
-/

universe w v u

namespace CategoryTheory

-- the universes of the objects and of the morphisms occur together, as for `CategoryTheory.Cat`
set_option linter.checkUnivs false in
/-- A **`k`-linear category**, for a field `k`: a category together with, for each pair of
objects `x`, `y`, the structure of a `k`-vector space on the set of morphisms `x ⟶ y`, such that
composition `(x ⟶ y) × (y ⟶ z) → (x ⟶ z)` is `k`-bilinear.  The abelian groups of morphisms and
the additivity of composition in each variable are Mathlib's `Preadditive`; the scalar
multiplications and their compatibility with composition on each side are Mathlib's `Linear k`.

See more: lurie-classification-tft-cobordism-hypothesis p.8
See more: bzbj-integrating-quantum-groups p.19; lurie-classification-tft-cobordism-hypothesis p.8 -/
structure LinearCategory (k : Type w) [Field k] where
  /-- The type of objects. -/
  carrier : Type u
  /-- The category structure on the objects. -/
  [category : Category.{v} carrier]
  /-- The abelian groups of morphisms; composition is additive in each variable. -/
  [preadditive : Preadditive carrier]
  /-- The scalar multiplications on the morphisms; composition is compatible with them on each
  side. -/
  [linear : Linear k carrier]

namespace LinearCategory

variable {k : Type w} [Field k]

instance : CoeSort (LinearCategory.{w, v, u} k) (Type u) :=
  ⟨carrier⟩

instance (L : LinearCategory.{w, v, u} k) : Category.{v} L.carrier :=
  L.category

instance (L : LinearCategory.{w, v, u} k) : Preadditive L.carrier :=
  L.preadditive

instance (L : LinearCategory.{w, v, u} k) : Linear k L.carrier :=
  L.linear

end LinearCategory

end CategoryTheory
