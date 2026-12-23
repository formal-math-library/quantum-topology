import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.RingTheory.Ideal.Int

/-!
# Finite spectra and their localisations at a prime

A finite spectrum is built from the zero spectrum by attaching finitely many cells. A finite
`p`-local spectrum is the localisation of a finite spectrum at `p`.

## Main definitions

* `ComplementaryLemmas.HasCells l X`: `X` is a finite complex with cells of the dimensions in `l`.
* `ComplementaryLemmas.IsLocalizationAt p f`: the map `f` is a localisation at the prime `p`.
* `ComplementaryLemmas.IsConnectiveFiniteType p X`: the `p`-local spectrum `X` is connective and of finite
  type.
-/

universe u v

open CategoryTheory Limits MonoidalCategory Pretriangulated

namespace ComplementaryLemmas

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [MonoidalCategory C]

/-- The map `f : X → Y` of spectra is a localisation at the prime `p`: on each homotopy group
`π_k = [Sᵏ, −]` it is the localisation `π_k X → π_k X ⊗ ℤ_(p)`. The sphere spectrum is `𝟙_ C`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4, prose. -/
def IsLocalizationAt (p : ℕ) [Fact p.Prime] {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ k : ℤ, IsLocalizedModule (Ideal.span {(p : ℤ)}).primeCompl
    (Preadditive.rightComp ((𝟙_ C)⟦k⟧) f).toIntLinearMap

/-- The `p`-local spectrum `X` is connective and of finite type: `π_k X` is zero for `k < 0` and
finitely generated over `ℤ_(p)` for all `k`. So some finite set generates a subgroup of `π_k X` that
contains, for each class `f`, a multiple `q • f` with `q` prime to `p`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 5, prose. -/
structure IsConnectiveFiniteType (p : ℕ) (X : C) : Prop where
  eq_zero (k : ℤ) (hk : k < 0) (f : (𝟙_ C)⟦k⟧ ⟶ X) : f = 0
  exists_finset (k : ℤ) : ∃ s : Finset ((𝟙_ C)⟦k⟧ ⟶ X), ∀ f, ∃ q : ℕ, q.Coprime p ∧
    q • f ∈ AddSubgroup.closure (s : Set ((𝟙_ C)⟦k⟧ ⟶ X))

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- `X` is a finite complex whose cells have the dimensions in the list `l`, the last attached cell
coming first. A cell of dimension `n` is attached to `Y` along a map `Sⁿ → ΣY`, that is
`Sⁿ⁻¹ → Y`: the new complex `X` sits in a distinguished triangle `Y → X → Sⁿ → ΣY`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4, prose. -/
def HasCells : List ℤ → C → Prop
  | [], X => IsZero X
  | n :: l, X => ∃ (Y : C) (i : Y ⟶ X) (q : X ⟶ (𝟙_ C)⟦n⟧) (a : (𝟙_ C)⟦n⟧ ⟶ Y⟦(1 : ℤ)⟧),
      HasCells l Y ∧ Triangle.mk i q a ∈ distTriang C

end ComplementaryLemmas
