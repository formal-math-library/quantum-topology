/-
The multiplicity of a simple object in an object of finite length of an abelian category.
-/
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Simple
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.Order.RelSeries
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Composition multiplicities

A Jordan–Hölder series of an object `X` of an abelian category is a chain of subobjects
`0 = X₀ ≤ X₁ ≤ ⋯ ≤ Xₙ = X` whose quotients `Xᵢ₊₁ / Xᵢ` are simple. The multiplicity of an
object `Y` in the series is the number of quotients isomorphic to `Y`, and `[X : Y]` is this
number for a series of `X`; by the Jordan–Hölder theorem all series give the same number.

* `CategoryTheory.Abelian.compositionMultiplicity X Y`: the number `[X : Y]`.

The chains are `RelSeries` of Mathlib for the relation "contained with simple quotient" on
the subobjects of `X`.
-/

namespace CategoryTheory.Abelian

open Limits

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- For subobjects `A` and `B` of `X`: `A` is contained in `B`, and the quotient `B / A`, the
cokernel of the inclusion of `A` into `B`, is isomorphic to `Y`. -/
def IsQuotientIso {X : C} (A B : Subobject X) (Y : C) : Prop :=
  ∃ h : A ≤ B, Nonempty (cokernel (Subobject.ofLE A B h) ≅ Y)

/-- The relation on the subobjects of `X` that holds for `A` and `B` when `A` is contained in
`B` and the quotient `B / A` is a simple object. -/
def simpleQuotient (X : C) : SetRel (Subobject X) (Subobject X) :=
  {p | ∃ h : p.1 ≤ p.2, Simple (cokernel (Subobject.ofLE p.1 p.2 h))}

/-- A chain `X₀ ≤ X₁ ≤ ⋯ ≤ Xₙ` of subobjects of `X` with simple quotients `Xᵢ₊₁ / Xᵢ` is a
Jordan–Hölder series of `X` when `X₀ = 0` and `Xₙ = X`. -/
def IsJordanHolderSeries {X : C} (s : RelSeries (simpleQuotient X)) : Prop :=
  s.head = ⊥ ∧ s.last = ⊤

/-- The multiplicity of `Y` in a chain `X₀ ≤ X₁ ≤ ⋯ ≤ Xₙ` of subobjects of `X`: the number of
indices `i < n` such that `Xᵢ₊₁ / Xᵢ` is isomorphic to `Y`. -/
noncomputable def seriesMultiplicity {X : C} (s : RelSeries (simpleQuotient X)) (Y : C) : ℕ :=
  Nat.card {i : Fin s.length // IsQuotientIso (s i.castSucc) (s i.succ) Y}

open Classical in
/-- The **multiplicity** `[X : Y]` of an object `Y` in an object `X` of an abelian category:
the multiplicity of `Y` in a chosen Jordan–Hölder series `0 = X₀ ≤ X₁ ≤ ⋯ ≤ Xₙ = X` of `X`,
that is the number of quotients `Xᵢ₊₁ / Xᵢ` of the series that are isomorphic to `Y`. By the
Jordan–Hölder theorem every Jordan–Hölder series of `X` gives the same number.

Convention: `[X : Y] = 0` when `X` has no Jordan–Hölder series, that is when `X` is not of finite length. `Y` may be any object: the quotients of a series are simple, so `[X : Y] = 0` when `Y` is not simple. The category is any abelian category, where the source's is linear over a field and all its objects have finite length.

See more: egno-tensor-categories p.22
See more: egno-tensor-categories p.89 -/
noncomputable def compositionMultiplicity (X Y : C) : ℕ :=
  if h : ∃ s : RelSeries (simpleQuotient X), IsJordanHolderSeries s then
    seriesMultiplicity h.choose Y
  else 0

end CategoryTheory.Abelian
