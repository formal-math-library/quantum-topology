/-
Pointed fusion theories.
-/
import Canon.FusionTheory.Basic

/-!
# Pointed fusion theories

A fusion category is pointed when all its simple objects are invertible. For a fusion theory,
which has one label for each class of simple objects, a label `a` is invertible when some label
`b` satisfies `a ⊗ b ≅ 1` and `b ⊗ a ≅ 1`: the vacuum is the only label into which `a b`, or
`b a`, can fuse, and it does so in one way.

## Main definitions

* `LatticeConjectures.IsInvertibleLabel`: invertible labels.
* `LatticeConjectures.IsPointed`: every label is invertible.
-/

namespace LatticeConjectures

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- The label `a` of the fusion theory `T` is invertible: for some label `b` the products `a ⊗ b`
and `b ⊗ a` are the vacuum, that is, their splitting spaces have dimension one for the vacuum and
zero for every other label. -/
def IsInvertibleLabel (T : FusionTheory M) (a : M) : Prop :=
  ∃ b, ∀ c, Fintype.card (T.V a b c) = (if c = T.one then 1 else 0) ∧
    Fintype.card (T.V b a c) = if c = T.one then 1 else 0

/-- A fusion theory is pointed when each of its labels is invertible: every simple object of the
fusion category that it describes has an inverse for the tensor product.

See more: egno-tensor-categories p.125 -/
def IsPointed (T : FusionTheory M) : Prop :=
  ∀ a, IsInvertibleLabel T a

end LatticeConjectures
