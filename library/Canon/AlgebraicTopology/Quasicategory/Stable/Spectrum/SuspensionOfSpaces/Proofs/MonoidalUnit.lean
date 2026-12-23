import Canon.InfinityCat.SpectrumModules.Proofs
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SphereUnique

/-!
# A sphere spectrum is the monoidal unit of spectra

A sphere spectrum is the target of a universal arrow from the point to `Ω^∞`. Each value at the
point of a left adjoint of `Ω^∞` is one, and sphere spectra are isomorphic, so every sphere
spectrum is, up to isomorphism, the unit object of a presentably symmetric monoidal
infinity-category of spectra.

See more: Lurie, *Higher algebra*, Corollary 4.8.2.19.

## Main results

* `FoundationalLemmas.vertexIso_app_point_of_isLeftAdjoint`: a sphere spectrum is isomorphic to the
  value at the point of every left adjoint of `Ω^∞`.
* `FoundationalLemmas.exists_symmetricMonoidal_unit_of_isUniversalArrow`: spectra underlie a
  presentably symmetric monoidal infinity-category in which a given sphere spectrum is the unit.
-/

universe w

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace FoundationalLemmas

open InfinityCat (IsUniversalArrow IsLeftAdjoint IsEquivalence underlying)
open InfinityFoundations (spectra omegaInfinity)

variable {S : spectra.{w} _⦋0⦌}
  {e : Edge kanComplexNerve.point.{w} (omegaInfinity.{w}.app _ S)}

/-- A sphere spectrum is isomorphic to the value at the point of every left adjoint of `Ω^∞`. -/
theorem vertexIso_app_point_of_isLeftAdjoint (he : IsUniversalArrow omegaInfinity.{w} e)
    {L : infinityCategoryOfSpaces.{w} ⟶ spectra.{w}} (hL : IsLeftAdjoint L omegaInfinity.{w}) :
    VertexIso spectra.{w} (L.app _ kanComplexNerve.point.{w}) S := by
  obtain ⟨u, hu⟩ := hL
  obtain ⟨η, -, hη⟩ := hu.2.2 kanComplexNerve.point.{w}
  exact SigmaInfinity.vertexIso_spectra_of_isUniversalArrow hη he

/-- Spectra underlie a presentably symmetric monoidal infinity-category whose unit object is sent
to a given sphere spectrum, up to isomorphism. -/
theorem exists_symmetricMonoidal_unit_of_isUniversalArrow
    (he : IsUniversalArrow omegaInfinity.{w} e) :
    ∃ (D : InfinityCat.SymmetricMonoidalInfinityCategory.{w + 1})
      (f : (underlying D.proj : SSet.{w + 1}) ⟶ spectra.{w})
      (x : (underlying D.proj : SSet.{w + 1}) _⦋0⦌),
      IsEquivalence f ∧ D.IsPresentablySymmetricMonoidal.{w} ∧ D.IsUnitObject x ∧
        VertexIso spectra.{w} (f.app _ x) S := by
  obtain ⟨_, _, ⟨L, hL⟩, h⟩ := InfinityCat.stablePresentableCategories_spectrumModules_proved.{w}
  obtain ⟨D, f, x, hf, hD, hx, ⟨i⟩⟩ := (h L hL).2.2.1
  obtain ⟨j⟩ := vertexIso_app_point_of_isLeftAdjoint he hL
  exact ⟨D, f, x, hf, hD, hx, ⟨i ≪≫ j⟩⟩

end FoundationalLemmas
