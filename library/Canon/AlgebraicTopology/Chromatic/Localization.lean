import Canon.AlgebraicTopology.Spectrum.BousfieldLocalization
import Canon.AlgebraicTopology.Chromatic.KnLocal
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts

universe u

open CategoryTheory Limits

namespace SSet.SymmetricSpectrum.DerivedSmashData

variable {D : Type*} [Category* D] [HasZeroMorphisms D] {L : SSet.SymmetricSpectrum.{u} ⥤ D}
  [L.IsLocalization stableEquivalences] (T : DerivedSmashData L)

/-- The *`n`-th chromatic localization* `X → L_n X`: a Bousfield localization
`a : X ⟶ L_n X` in `SHC` at the wedge `K(0) ∨ K(1) ∨ ⋯ ∨ K(n)` (the coproduct in `Sp_sS` of the
first `n + 1` Morava K-theories `K i`), i.e. `L_n X` is `K(0) ∨ ⋯ ∨ K(n)`-local and `a` is initial
among maps from `X` to such local objects. `K` is an arbitrary family: for `K 0` with
`γ(K 0) ≅ γ(HQ)`, `L_0` is rationalization (Bousfield localization at `HQ`).
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §2.3, unnumbered display.
See more: Ando–Hopkins–Rezk, Multiplicative orientations of KO-theory and of the spectrum of
topological modular forms, §4.4, unnumbered (opening sentence).
Catalogue: ht-con-chromatic-localization. -/
def IsChromaticLocalization [HasFiniteCoproducts SSet.SymmetricSpectrum.{u}]
    (K : ℕ → SSet.SymmetricSpectrum.{u}) (n : ℕ) {X Y : D} (a : X ⟶ Y) : Prop :=
  T.IsBousfieldLocalization (∐ fun i : Fin (n + 1) => K i) a

/-- The category `Sp_n = Sp_{E(n)}` of *`E(n)`-local spectra*: the full subcategory of `SHC` on the
objects local for the `n`-th Johnson–Wilson spectrum `E n`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §2.3, unnumbered, prose.
Catalogue: ht-def-category-of-e-n-local-spectra-sp-n. -/
abbrev ChromaticLocalSpectra (E : ℕ → SSet.SymmetricSpectrum.{u}) (n : ℕ) : Type _ :=
  T.LocalSpectra (E n)

/-- The *type* of a spectrum `X` (for a finite complex, of its suspension spectrum): the least
`m ∈ ℕ` with `K(m)_* X ≠ 0`, i.e. `X` not `K m`-acyclic, and `∞ = ⊤` if `X` is `K(m)`-acyclic for
every `m` (so the trivial spectrum has type `∞`). `K` is an arbitrary family: when
`γ(K 0) ≅ γ(HQ)`, a rationally nontrivial `X` has type `0`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §3.5, unnumbered.
Catalogue: ht-def-type-of-a-spectrum-complex. -/
noncomputable def chromaticType (K : ℕ → SSet.SymmetricSpectrum.{u})
    (X : SSet.SymmetricSpectrum.{u}) : ℕ∞ :=
  ⨅ (m : ℕ) (_ : ¬ T.isAcyclic (K m) X), (m : ℕ∞)

end SSet.SymmetricSpectrum.DerivedSmashData
