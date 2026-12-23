import Mathlib.Algebra.Field.Defs
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Tensor categories over a field

`CategoryTheory.IsRigidTensorCategory k C` says that the `k`-linear abelian monoidal category `C`
is a tensor category in the sense of Douglas, Schommer-Pries and Snyder: its tensor product is
bilinear on morphisms and every object has a dual on each side. No finiteness is asked.
-/

namespace CategoryTheory

open MonoidalCategory

universe w v u

/-- A tensor category over a field `k`: an abelian category `C` with `k`-vector space structures
on its morphism sets for which composition is bilinear (Mathlib's `Abelian C` and `Linear k C`),
with a monoidal structure whose tensor product is additive and `k`-linear in each variable on
morphisms (`MonoidalPreadditive C` and `MonoidalLinear k C`), and which is rigid: for every
object `X` there are an object `Y` with an exact pairing of `X` with `Y`, that is morphisms
`η : 𝟙 ⟶ X ⊗ Y` and `ε : Y ⊗ X ⟶ 𝟙` satisfying the two zigzag identities, and an object `Y`
with an exact pairing of `Y` with `X`. The first `Y` is a dual of `X` on one side and the second
a dual on the other side.

See more: dsps-dualizable-tensor-categories p.39
See more: dsps-dualizable-tensor-categories p.38 -/
class IsRigidTensorCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] : Prop
    extends MonoidalPreadditive C, MonoidalLinear k C where
  exists_exactPairing (X : C) :
    (∃ Y : C, Nonempty (ExactPairing X Y)) ∧ ∃ Y : C, Nonempty (ExactPairing Y X)

end CategoryTheory
