import Canon.CobordismProgram.InvertibleTheories.Proofs.Reduction
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.Assembly.Map
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.Spine
import Canon.CobordismProgram.MadsenTillmann
import Canon.CobordismProgram.TangentialStructure

/-!
# Invertible theories and the Madsen–Tillmann spectrum

Invertible theories are maps of spectra out of the shifted Madsen–Tillmann spectrum as soon as
that spectrum gives the realisation of bordisms, the spectra of the spaces of invertible objects
are Ω-spectra with special Γ-spaces of maps, and the assembly of the shifted spectrum is a level
equivalence.

## Main results

* `CobordismProgram.invertibleTheories_spectrumMaps_madsenTillmann`
-/

open CategoryTheory Limits HigherCat HigherBord

namespace CobordismProgram

/-- **Invertible theories are maps out of the shifted Madsen–Tillmann spectrum**, given the
realisation of bordisms, the properties of the spectra of the spaces of invertible objects and
the assembly. -/
theorem invertibleTheories_spectrumMaps_madsenTillmann {d : ℕ} {X : Type} [TopologicalSpace X]
    (θ : C(X, TopCat.infiniteGrassmannian d))
    (hB : AreWeaklyEquivalent
      (PBordStrGamma (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d d ⋙ realisation d)
      (infiniteLoopGamma (spectrumShift (madsenTillmann θ) d)))
    (hK : ∀ (C : Target.{0} d) (m : ℕ), IsWeakEquivalence (Pi.lift fun β : Fin m =>
      (mappingGamma.obj (singularSpectrum.obj
        (deloopingSpectrum.obj ((picardGammaSpace d).obj C)))).map
          (SegalGamma.segalMorphism m β)))
    (hΩ : ∀ (C : Target.{0} d) (m : ℕ), IsWeakEquivalence ((singularSpectrum.obj
      (deloopingSpectrum.obj ((picardGammaSpace d).obj C))).adjointStructureMap m))
    (ha : ∀ m, IsWeakEquivalence ((assembly (spectrumShift (madsenTillmann θ) d)).app m)) :
    let T := spectrumShift (madsenTillmann θ) d
    let Bord := PBordStrGamma (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d d
    let maps := picardGammaSpace d ⋙ deloopingSpectrum ⋙ spectrumMapsFunctor.obj (Opposite.op T)
    AreWeaklyEquivalent (invertibleTheoriesFunctor Bord) maps ∧
      (∀ C : Target.{0} d,
        Nonempty (SSet.π₀ (invertibleTheories Bord C.obj : SSet.{0}) ≃
          SSet.π₀ (spectrumMaps T (deloopingSpectrum.obj ((picardGammaSpace d).obj C))))) ∧
      ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) (k : Bord ⟶ B),
        CobordismLurie.IsCompletionOfGamma k →
        AreWeaklyEquivalent (invertibleTheoriesFunctor B) maps ∧
          ∀ C : Target.{0} d,
            Nonempty (SSet.π₀ (invertibleTheories B C.obj : SSet.{0}) ≃
              SSet.π₀ (spectrumMaps T (deloopingSpectrum.obj ((picardGammaSpace d).obj C)))) :=
  invertibleTheories_spectrumMaps_of_realisation hB
    (areWeaklyEquivalent_picardGammaSpace_spectrumMapsFunctor _ hK hΩ (assembly _) ha)

end CobordismProgram
