import Canon.CobordismProgram.InvertibleTheories.Proofs.Segal.Levels
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.MappingSpecial
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.PicardUnit
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.WedgeProduct

/-!
# The spectrum of a grouplike special Γ-space

By Segal's theorem the singular complex of the realised spectrum of a grouplike special Γ-space is
an Ω-spectrum, and, restriction along the wedges of representable spectra being invertible on
Ω-spectra, the Γ-space of maps into it is special. The space of invertible objects of a target is
grouplike special, so both hold for it.

## Main results

* `CobordismProgram.isWeakEquivalence_adjointStructureMap_realised`
* `CobordismProgram.isWeakEquivalence_segal_mappingGamma_realised`
* `CobordismProgram.isWeakEquivalence_adjointStructureMap_picard`
* `CobordismProgram.isWeakEquivalence_segal_mappingGamma_picard`
-/

open CategoryTheory Limits HigherCat

noncomputable section

namespace CobordismProgram

variable {n : ℕ} {A : SegalGamma ⥤ SSet.{0}}

/-- **The singular complex of the spectrum of a grouplike special Γ-space is an Ω-spectrum.** -/
theorem isWeakEquivalence_adjointStructureMap_realised (hA : Segal.IsGrouplikeSpecial A) (m : ℕ) :
    IsWeakEquivalence
      ((singularSpectrum.obj (deloopingSpectrum.obj A)).adjointStructureMap m) :=
  Segal.isWeakEquivalence_adjointStructureMap hA (kanComplex_singularSpectrum _)
    (realisationUnit.app (deloopingSpectrumSSet A)) (isWeakEquivalence_realisationUnit _) m

/-- **The Γ-space of maps into that spectrum is special.** -/
theorem isWeakEquivalence_segal_mappingGamma_realised (hA : Segal.IsGrouplikeSpecial A) (m : ℕ) :
    IsWeakEquivalence (Pi.lift fun β : Fin m =>
      (mappingGamma.obj (singularSpectrum.obj (deloopingSpectrum.obj A))).map
        (SegalGamma.segalMorphism m β)) :=
  isWeakEquivalence_segal_mappingGamma_of_restriction _ m
    (isWeakEquivalence_restriction_segalWedgeMap (kanComplex_singularSpectrum _)
      (isWeakEquivalence_adjointStructureMap_realised hA) m)

/-- **The singular complex of the spectrum of the space of invertible objects is an Ω-spectrum.**
-/
theorem isWeakEquivalence_adjointStructureMap_picard (C : Target.{0} n) (m : ℕ) :
    IsWeakEquivalence ((singularSpectrum.obj
      (deloopingSpectrum.obj ((picardGammaSpace n).obj C))).adjointStructureMap m) :=
  isWeakEquivalence_adjointStructureMap_realised (isGrouplikeSpecial_picardGammaSpace C) m

/-- **The Γ-space of maps into that spectrum is special.** -/
theorem isWeakEquivalence_segal_mappingGamma_picard (C : Target.{0} n) (m : ℕ) :
    IsWeakEquivalence (Pi.lift fun β : Fin m =>
      (mappingGamma.obj (singularSpectrum.obj
        (deloopingSpectrum.obj ((picardGammaSpace n).obj C)))).map
          (SegalGamma.segalMorphism m β)) :=
  isWeakEquivalence_segal_mappingGamma_realised (isGrouplikeSpecial_picardGammaSpace C) m

end CobordismProgram
