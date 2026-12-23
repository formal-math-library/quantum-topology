import Canon.AlgebraicTopology.Spectrum.SmashProduct
import Mathlib.CategoryTheory.Monad.Products

universe u w

open CategoryTheory Limits

namespace CoordinateFree.Spectrum

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

/-- The monad `𝕊(V) = S ∨ V` on spectra, for `S = Σ^∞S⁰` the sphere spectrum: the unit is the
inclusion `V → S ∨ V` and the multiplication `S ∨ S ∨ V → S ∨ V` is the fold map `S ∨ S → S`
wedged with `V`. Its algebras are the spectra under `S`:
`(algebraEquivUnder S.spectrum).symm : S_{S/} ≌ 𝕊[S]`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, p. 26, prose
(citing Elmendorf–Kriz–Mandell–May, II, Remark 4.9).
Catalogue: ht-con-the-monad-s-v-s-v-and-the-equivalence-s-s-s-s. -/
noncomputable abbrev sphereMonad [HasBinaryCoproducts (Spectrum.{u, w} A)]
    (S : SuspensionSpectrum.{u, 0, w} A (false : Bool)) : Monad (Spectrum.{u, w} A) :=
  coprodMonad S.spectrum

end CoordinateFree.Spectrum
