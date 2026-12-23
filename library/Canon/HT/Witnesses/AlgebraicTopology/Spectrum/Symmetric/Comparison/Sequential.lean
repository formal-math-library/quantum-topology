import Canon.AlgebraicTopology.Spectrum.Symmetric.Comparison.Sequential
import Mathlib.CategoryTheory.Localization.Construction

open CategoryTheory

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Comparison.Sequential

/-- Mathlib's localization `Sp[W⁻¹]` of symmetric spectra at the stable equivalences. -/
abbrev StableLocalization : Type 1 := SSet.SymmetricSpectrum.stableEquivalences.{0}.Localization

/-- `W.Q : Sp ⥤ Sp[W⁻¹]` is a localization functor at the stable equivalences. -/
theorem q_isLocalization : SSet.SymmetricSpectrum.stableEquivalences.{0}.Q.IsLocalization
    SSet.SymmetricSpectrum.stableEquivalences :=
  inferInstance

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Comparison.Sequential
