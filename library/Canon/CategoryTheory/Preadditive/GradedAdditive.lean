/-
Graded additive categories: graded preadditive categories with a zero object and direct sums
whose injections and projections are homogeneous.
-/
import Canon.CategoryTheory.Preadditive.Graded

/-!
# Graded additive categories

A preadditive category whose hom groups are graded by the integers is graded additive when it has
a zero object and any two objects have a direct sum whose injections and projections are
homogeneous.

## Main definition

* `CategoryTheory.IsGradedAdditive C`: the graded preadditive category `C` is graded additive.
-/

universe v u

namespace CategoryTheory

open Limits GradedPreadditive

/-- A graded preadditive category `C` is graded additive if it has a zero object and any two
objects `X`, `Y` have a direct sum, that is, a bicone `b` over `X` and `Y` that is a biproduct,
in which each of the injections `b.inl`, `b.inr` and projections `b.fst`, `b.snd` is homogeneous,
of some degree that need not be `0`.

Zero objects and direct sums are those of the underlying preadditive category: an object is zero
exactly when its identity is the zero morphism, and a bicone is a biproduct exactly when
`b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt`.

See more: lauda-categorification-quantum-sl2 p.25 -/
class IsGradedAdditive (C : Type u) [Category.{v} C] [Preadditive C] [GradedPreadditive C] :
    Prop where
  /-- There is a zero object. -/
  hasZeroObject : HasZeroObject C
  /-- Any two objects have a direct sum with homogeneous injections and projections. -/
  exists_bicone (X Y : C) : ∃ b : BinaryBicone X Y, Nonempty b.IsBilimit ∧
    (∃ s, b.fst ∈ homDeg b.pt X s) ∧ (∃ s, b.snd ∈ homDeg b.pt Y s) ∧
      (∃ s, b.inl ∈ homDeg X b.pt s) ∧ ∃ s, b.inr ∈ homDeg Y b.pt s

end CategoryTheory
