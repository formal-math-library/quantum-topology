import Canon.Lemmas.CobordismProgram.SpectrumMaps.SmashParameters

/-!
# Invariance of spaces of maps of spectra in the target

A level equivalence of spectra with Kan levels is bijective on components of maps out of every
`E ∧ L₊`, hence on homotopy classes of maps from every `L` into the spaces of maps, so it gives a
weak equivalence of these spaces.  So a stable equivalence of the second spectrum does not change
the homotopy type of the space of maps.

## Main statements

* `CobordismProgram.coherentMapsSpace.isWeakEquivalence_map`
* `CobordismProgram.isWeakEquivalence_spectrumMapsFunctor_map`
-/

universe u

open CategoryTheory Opposite HigherCat

namespace CobordismProgram

/-- **Composition with a level equivalence of spectra with Kan levels is a weak equivalence of
the spaces of maps.** -/
theorem coherentMapsSpace.isWeakEquivalence_map (E : SSet.Spectrum.{u})
    {F F' : SSet.Spectrum.{u}} (g : F ⟶ F') (hF : ∀ n, SSet.KanComplex (F.X n))
    (hF' : ∀ n, SSet.KanComplex (F'.X n))
    (hg : ∀ n, IsWeakEquivalence (g.app n)) :
    IsWeakEquivalence (coherentMapsSpace.map E g) := by
  have hbij : ∀ L : SSet.{u},
      Function.Bijective (HomotopyClass.postcomp L (coherentMapsSpace.map E g)) := fun L => by
    have h := bijective_mapπ₀_map (SpectrumSmash.obj E L) g hF hF' hg
    refine (Function.Bijective.of_comp_iff _ SpectrumSmash.classEquiv.bijective).1 ?_
    rw [show HomotopyClass.postcomp L (coherentMapsSpace.map E g) ∘ SpectrumSmash.classEquiv =
      SpectrumSmash.classEquiv ∘ SSet.mapπ₀ (coherentMapsSpace.map (SpectrumSmash.obj E L) g)
      from funext fun c => (SpectrumSmash.classEquiv_map g c).symm]
    exact SpectrumSmash.classEquiv.bijective.comp h
  obtain ⟨c, hc⟩ := (hbij _).2 (HomotopyClass.mk (𝟙 _))
  obtain ⟨f, rfl⟩ := HomotopyClass.mk_surjective c
  refine isWeakEquivalence_of_homotopyInverse _ f ((hbij _).1 ?_) hc
  rw [HomotopyClass.postcomp_mk, HomotopyClass.postcomp_mk, Category.assoc, Category.id_comp]
  simpa using HomotopyClass.mk_comp_congr_right (coherentMapsSpace.map E g) hc

/-- **A stable equivalence of the target gives a weak equivalence of the spaces of maps.** -/
theorem isWeakEquivalence_spectrumMapsFunctor_map (X : SequentialSpectrum.{0})
    {Y Y' : SequentialSpectrum.{0}} (g : Y ⟶ Y') (hg : SequentialSpectrum.weakEquivalences g) :
    IsWeakEquivalence ((spectrumMapsFunctor.obj (op X)).map g) :=
  coherentMapsSpace.isWeakEquivalence_map (singularSpectrum.obj X)
    (simplicialStabilisation.map g)
    (coherentMapsSpace.kanComplex_simplicialStabilisation Y)
    (coherentMapsSpace.kanComplex_simplicialStabilisation Y')
    (isWeakEquivalence_simplicialStabilisation_map g hg)

end CobordismProgram
