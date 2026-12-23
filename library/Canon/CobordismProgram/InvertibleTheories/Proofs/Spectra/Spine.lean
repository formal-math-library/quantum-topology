import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.CoherentAdjunction
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.MappingSpecial
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.PicardUnit
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.SourceComparison
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.Invariance
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.WedgeProduct
import Canon.CobordismProgram.SpectrumMaps

/-!
# Coherent maps into the spaces of invertible objects as maps of spectra

For a spectrum `T` the Γ-space of whose infinite loop space has a spectrum level equivalent to
the smash products of `T` with spheres, the coherent maps from that Γ-space to the spaces of
invertible objects of targets are, naturally in the target, the maps of spectra out of `T`: the
spectra of those spaces are Ω-spectra, so their stabilisations receive the same coherent maps.

## Main statements

* `CobordismProgram.areWeaklyEquivalent_picardGammaSpace_spectrumMapsFunctor`
-/

open CategoryTheory Limits HigherCat

namespace CobordismProgram

/-- The Γ-spaces of maps into spectra with Kan levels keep the equivalences at the level `0` as
soon as they are special. -/
theorem isWeakEquivalence_mappingGamma_map {K K' : SSet.Spectrum.{0}} (g : K ⟶ K')
    (hK : ∀ n, SSet.KanComplex (K.X n)) (hK' : ∀ n, SSet.KanComplex (K'.X n))
    (hS : ∀ m : ℕ, IsWeakEquivalence (Pi.lift fun β : Fin m =>
      (mappingGamma.obj K).map (SegalGamma.segalMorphism m β)))
    (hS' : ∀ m : ℕ, IsWeakEquivalence (Pi.lift fun β : Fin m =>
      (mappingGamma.obj K').map (SegalGamma.segalMorphism m β)))
    (h₀ : IsWeakEquivalence (g.app 0)) (r : SegalGamma) :
    IsWeakEquivalence ((mappingGamma.map g).app r) := by
  have one : IsWeakEquivalence ((mappingGamma.map g).app (1 : ℕ)) := by
    refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_evalGeneric hK') ?_
    have e : (mappingGamma.map g).app (1 : ℕ) ≫ evalGeneric K' =
        evalGeneric K ≫ g.app 0 :=
      SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun c => rfl
    exact e.symm ▸ (isWeakEquivalence_evalGeneric hK).comp h₀
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, (show SegalGamma from m) = r := ⟨r, rfl⟩
  refine IsWeakEquivalence.of_comp_right (hS' m) ?_
  have key : ∀ {B B' : SegalGamma ⥤ SSet.{0}} (g : B ⟶ B'),
      g.app (m : ℕ) ≫ (Pi.lift fun β : Fin m => B'.map (SegalGamma.segalMorphism m β)) =
      (Pi.lift fun β : Fin m => B.map (SegalGamma.segalMorphism m β)) ≫
        Limits.Pi.map fun _ : Fin m => g.app (1 : ℕ) :=
    fun g => Limits.Pi.hom_ext _ _ fun β => by simp
  exact (key (mappingGamma.map g)).symm ▸ (hS m).comp
    ((HigherCat.Bridge.isWeakEquivalence_iff _).1 (Canon.isWeakEquivalence_piMap _ fun _ =>
      (HigherCat.Bridge.isWeakEquivalence_iff _).2 one))

/-- **The Γ-space of maps into the stabilisation of a spectrum with Kan levels is special.** -/
theorem isWeakEquivalence_segal_mappingGamma_stabilisation {K : SSet.Spectrum.{0}}
    (hK : ∀ n, SSet.KanComplex (K.X n)) (m : ℕ) :
    IsWeakEquivalence (Pi.lift fun β : Fin m =>
      (mappingGamma.obj (SimplicialStabilisation.functor.obj K)).map
        (SegalGamma.segalMorphism m β)) :=
  isWeakEquivalence_segal_mappingGamma_of_restriction _ m
    (isWeakEquivalence_restriction_segalWedgeMap
      (SimplicialStabilisation.kanComplex K hK)
      (fun j => @isWeakEquivalence_of_isIso _ _ _
        (SimplicialStabilisation.isIso_adjointStructureMap K j)) m)

/-- Coherent maps into the spaces of invertible objects are, naturally in the target, maps out of
the spectrum of the source into the stabilised spectra of those spaces, when these spectra are
Ω-spectra with special Γ-spaces of maps. -/
theorem areWeaklyEquivalent_picardGammaSpace_spectrumMappingSpace {n : ℕ}
    (G : SegalGamma ⥤ SSet.{0})
    (hK : ∀ (C : Target.{0} n) (m : ℕ), IsWeakEquivalence (Pi.lift fun β : Fin m =>
      (mappingGamma.obj (singularSpectrum.obj
        (deloopingSpectrum.obj ((picardGammaSpace n).obj C)))).map
          (SegalGamma.segalMorphism m β)))
    (hΩ : ∀ (C : Target.{0} n) (m : ℕ), IsWeakEquivalence ((singularSpectrum.obj
      (deloopingSpectrum.obj ((picardGammaSpace n).obj C))).adjointStructureMap m)) :
    AreWeaklyEquivalent (picardGammaSpace n ⋙ coherentFunctor G)
      (picardGammaSpace n ⋙ deloopingSpectrum ⋙ singularSpectrum ⋙ SimplicialStabilisation.functor ⋙
        coherentMapsFunctor (deloopingSpectrumSSet G)) :=
  ((areWeaklyEquivalent_picardGammaSpace_mappingGamma G hK).trans _ _ _
    (.rel _ _ ⟨Functor.whiskerRight (Functor.whiskerLeft
        (picardGammaSpace n ⋙ deloopingSpectrum ⋙ singularSpectrum) SimplicialStabilisation.unitNat)
          (mappingGamma ⋙ coherentFunctor G), fun C =>
      HigherCat.Bridge.isWeakEquivalence_postcomp G
        (isWeakEquivalence_mappingGamma_map _ (kanComplex_singularSpectrum _)
          (SimplicialStabilisation.kanComplex _ (kanComplex_singularSpectrum _)) (hK C)
          (isWeakEquivalence_segal_mappingGamma_stabilisation (kanComplex_singularSpectrum _))
          (SimplicialStabilisation.isWeakEquivalence_unit _ (kanComplex_singularSpectrum _)
            (hΩ C) 0))
        (fun _ => coherentMapsSpace.kanComplex (kanComplex_singularSpectrum _) _)
        fun _ => coherentMapsSpace.kanComplex
          (SimplicialStabilisation.kanComplex _ (kanComplex_singularSpectrum _)) _⟩)).trans _ _ _
    (.symm _ _ (.rel _ _
      ⟨Functor.whiskerLeft
          (picardGammaSpace n ⋙ deloopingSpectrum ⋙ singularSpectrum ⋙
            SimplicialStabilisation.functor)
          (coherentComparison G),
        fun _ => isWeakEquivalence_coherentComparison G
          (SimplicialStabilisation.kanComplex _ (kanComplex_singularSpectrum _))⟩))

/-- **Coherent maps into the spaces of invertible objects are maps of spectra**: the spectra of
those spaces being Ω-spectra with special Γ-spaces of maps, a level equivalence from the spectrum
of the infinite loop Γ-space of `T` to its smash products with spheres identifies the two,
naturally in the target. -/
theorem areWeaklyEquivalent_picardGammaSpace_spectrumMapsFunctor {n : ℕ}
    (T : SequentialSpectrum.{0})
    (hK : ∀ (C : Target.{0} n) (m : ℕ), IsWeakEquivalence (Pi.lift fun β : Fin m =>
      (mappingGamma.obj (singularSpectrum.obj
        (deloopingSpectrum.obj ((picardGammaSpace n).obj C)))).map
          (SegalGamma.segalMorphism m β)))
    (hΩ : ∀ (C : Target.{0} n) (m : ℕ), IsWeakEquivalence ((singularSpectrum.obj
      (deloopingSpectrum.obj ((picardGammaSpace n).obj C))).adjointStructureMap m))
    (a : deloopingSpectrumSSet (infiniteLoopGamma T) ⟶ sphereLevels.obj T)
    (ha : ∀ m, IsWeakEquivalence (a.app m)) :
    AreWeaklyEquivalent (picardGammaSpace n ⋙ coherentFunctor (infiniteLoopGamma T))
      (picardGammaSpace n ⋙ deloopingSpectrum ⋙ spectrumMapsFunctor.obj (Opposite.op T)) :=
  (areWeaklyEquivalent_picardGammaSpace_spectrumMappingSpace (infiniteLoopGamma T) hK hΩ).trans
    _ _ _ (areWeaklyEquivalent_maps_singularSpectrum
      (picardGammaSpace n ⋙ deloopingSpectrum ⋙ singularSpectrum ⋙ SimplicialStabilisation.functor)
      (fun _ => SimplicialStabilisation.kanComplex _ (kanComplex_singularSpectrum _))
      (fun _ m => @isWeakEquivalence_of_isIso _ _ _
        (SimplicialStabilisation.isIso_adjointStructureMap _ m)) T a ha)

end CobordismProgram
