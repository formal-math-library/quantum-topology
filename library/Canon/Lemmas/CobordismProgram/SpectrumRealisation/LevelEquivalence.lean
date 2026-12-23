import Canon.CobordismProgram.SpectrumRealisation
import Canon.Lemmas.CobordismProgram.Realization.Homotopy
import Canon.Lemmas.HomotopyFinite.Weight
import Canon.Lemmas.StableHomotopy.Basic

/-!
# Realisation of level equivalences of spectra

A weak equivalence of simplicial sets realises to a homotopy equivalence, which is bijective on
the homotopy groups at every base point; so a level equivalence of spectra of simplicial sets
realises to a weak equivalence of spectra.

## Main results

* `CobordismProgram.weakEquivalences_spectrumRealisation_map`
-/

universe u

open CategoryTheory HigherCat

namespace CobordismProgram

/-- **A level equivalence realises to a weak equivalence of spectra.** -/
theorem weakEquivalences_spectrumRealisation_map {E E' : SSet.Spectrum.{u}} (f : E ⟶ E')
    (hf : ∀ n, IsWeakEquivalence (f.app n)) :
    SequentialSpectrum.weakEquivalences (spectrumRealisation.map f) := by
  refine SequentialSpectrum.weakEquivalences_of_bijective _ fun k m _ => ?_
  obtain ⟨g, h₁, h₂⟩ := Realization.isHomotopyEquiv_toTop_map (hf k)
  let e : ContinuousMap.HomotopyEquiv (SSet.toTop.obj (E.X k)) (SSet.toTop.obj (E'.X k)) :=
    ⟨(SSet.toTop.map (f.app k)).hom, g, h₁, h₂⟩
  suffices h : ∀ (q : SSet.toTop.obj (E'.X k)) (hq : e.toFun (realisedBase E k) = q),
      Function.Bijective (DeltaGeneratedQuillen.piMap e.toFun hq m) from
    h _ ((spectrumRealisation.map f).app_base k)
  rintro q rfl
  exact (HomotopyFinite.isPiBijective_of_homotopyEquiv e).2 m _

end CobordismProgram
