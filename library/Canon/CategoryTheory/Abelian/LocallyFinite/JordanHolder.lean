import Canon.CategoryTheory.Linear.FiniteAbelian
import Canon.CategoryTheory.Abelian.LocallyFinite.Socle
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Order.RelSeries
import Mathlib.SetTheory.Cardinal.Finite

universe w v u u'

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The relation on subobjects of `X`: `A ≤ B` and the quotient `B / A` (the cokernel of the
inclusion `A ↪ B`) is a simple object.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 1.5.3.
Catalogue: qt-def-jordan-h-lder-series. -/
def Subobject.simpleQuotientRel (X : C) : SetRel (Subobject X) (Subobject X) :=
  {p | ∃ h : p.1 ≤ p.2, Simple (cokernel (Subobject.ofLE p.1 p.2 h))}

/-- A Jordan–Hölder series of `X`: a filtration `0 = X₀ ⊆ X₁ ⊆ ⋯ ⊆ Xₙ = X` by subobjects with
every quotient `Xᵢ / Xᵢ₋₁` simple. `X` has finite length when such a series exists.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 1.5.3.
Catalogue: qt-def-jordan-h-lder-series. -/
structure JordanHolderSeries (X : C) extends RelSeries (Subobject.simpleQuotientRel X) where
  /-- The filtration starts at the zero subobject. -/
  head_eq_bot : toRelSeries.head = ⊥
  /-- The filtration ends at `X`. -/
  last_eq_top : toRelSeries.last = ⊤

namespace JordanHolderSeries

variable {X : C}

/-- The `i`-th composition factor `Xᵢ₊₁ / Xᵢ` of a Jordan–Hölder series, a simple object.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 1.5.3.
Catalogue: qt-def-jordan-h-lder-series. -/
noncomputable def factor (s : JordanHolderSeries X) (i : Fin s.length) : C :=
  cokernel (Subobject.ofLE _ _ (Exists.fst (s.step i)))

/-- The multiplicity of `Y` in the series `s`: the number of indices `i` with `Xᵢ₊₁ / Xᵢ ≅ Y`.
The index `i : Fin s.length` is the print's step `i + 1`, with factor `i` equal to `Xᵢ₊₁ / Xᵢ`.
`Y` need not be simple, unlike in the print; for non-simple `Y` the value is `0`, since every
factor is simple.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 1.5.3; notation [X:Y]
introduced p. 5, prose before Definition 1.5.8.
Catalogue: qt-def-composition-series-multiplicity. -/
noncomputable def multiplicity (s : JordanHolderSeries X) (Y : C) : ℕ :=
  Nat.card {i : Fin s.length // Nonempty (s.factor i ≅ Y)}

end JordanHolderSeries

/-- `[X:Y]`: the multiplicity of `Y` in a Jordan–Hölder series of `X`, taken as the infimum over
all series (all equal by the Jordan–Hölder theorem); `⊤` if `X` has no series, `0` when `Y` is
not a composition factor (in particular when `Y` is not simple).
The value is `⊤` exactly when `X` has no Jordan–Hölder series, so the `0` for
non-simple `Y` holds only when `X` has finite length; the print defines `[X:Y]` only for such
`X` and simple `Y`.
`C` need only be abelian: no field `k` is fixed, unlike the print's abelian `k`-linear `C`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 1.5.3; notation [X:Y]
introduced p. 5, prose before Definition 1.5.8.
Catalogue: qt-def-composition-series-multiplicity. -/
noncomputable def compositionMultiplicity (X Y : C) : ℕ∞ :=
  ⨅ s : JordanHolderSeries X, (s.multiplicity Y : ℕ∞)

/-- The length of `X`: the number of steps of a Jordan–Hölder series of `X` (the infimum over all
series, all equal by the Jordan–Hölder theorem); `⊤` if `X` has no Jordan–Hölder series.
A zero object has length `0`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 1.5.5.
Catalogue: qt-def-length-of-an-object. -/
noncomputable def objectLength (X : C) : ℕ∞ :=
  ⨅ s : JordanHolderSeries X, (s.length : ℕ∞)

variable (C) in
/-- The Grothendieck group `Gr(C)`, here the free abelian group on the isomorphism classes of
simple objects of `C`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 1.5.8, equation (1.6).
Catalogue: qt-def-grothendieck-group. -/
abbrev SimpleGrothendieckGroup : Type u :=
  simpleIsoClasses C →₀ ℤ

/-- The class `∑ᵢ [Xᵢ₊₁ / Xᵢ]` in `Gr(C)` of the composition factors of a Jordan–Hölder series;
it is `∑ [X:Xⱼ] Xⱼ` over the simple classes `Xⱼ`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 1.5.8, equation (1.6).
Catalogue: qt-def-grothendieck-group. -/
noncomputable def JordanHolderSeries.grothendieckClass {X : C} (s : JordanHolderSeries X) :
    SimpleGrothendieckGroup C :=
  ∑ i : Fin s.length,
    Finsupp.single ⟨Quotient.mk _ (s.factor i), s.factor i, Exists.snd (s.step i), rfl⟩ 1

open Classical in
/-- The class `[X] = ∑ⱼ [X:Xⱼ] Xⱼ ∈ Gr(C)` of an object, computed from a chosen Jordan–Hölder
series (independent of the choice by the Jordan–Hölder theorem); `0` if `X` has no series.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 1.5.8, equation (1.6).
Catalogue: qt-def-grothendieck-group. -/
noncomputable def SimpleGrothendieckGroup.of (X : C) : SimpleGrothendieckGroup C :=
  if h : Nonempty (JordanHolderSeries X) then h.some.grothendieckClass else 0

/-- A `k`-linear abelian category is *locally finite* (artinian) if every Hom space is a
finite-dimensional `k`-vector space and every object has finite length.
Clause (ii), finite length, is rendered as `IsFiniteLengthObject` (artinian and noetherian),
not as Definition 1.5.3's filtration with simple quotients (a Jordan–Hölder series); the two agree
by `nonempty_jordanHolderSeries_iff_isFiniteLengthObject`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 1.8.1; Remark 1.8.2.
Catalogue: qt-def-locally-finite-abelian-category. -/
class IsLocallyFiniteAbelian (k : Type u') [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] : Prop where
  /-- Hom spaces are finite-dimensional. -/
  finiteDimensional_hom (X Y : C) : FiniteDimensional k (X ⟶ Y)
  /-- Every object has finite length. -/
  isFiniteLengthObject (X : C) : IsFiniteLengthObject X

end CategoryTheory
