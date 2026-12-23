import Canon.CobordismProgram.SpectrumMappingSpace
import Canon.Lemmas.CobordismProgram.SpectrumMaps.OmegaTarget
import Canon.Lemmas.SSet.ClassesTransport

/-!
# The universal property of the space of maps between two spectra

The homotopy classes of maps from a simplicial set `L` to the space of maps from `E` to an
Ω-spectrum `F` of Kan complexes are the maps `|E ∧ L₊| → |F|` of the stable homotopy category.  This
determines the homotopy type of the space of maps.

## Main results

* `CobordismProgram.exists_isWeakEquivalence_spectrumMappingSpace_iff`: a Kan complex has this
  property if and only if it is weakly equivalent to the space of maps.
-/

open CategoryTheory Simplicial HigherCat
open SequentialSpectrum (HomotopyClasses toHomotopyCategory)

namespace HigherCat

universe u

variable {M N : SSet.{u}}

/-- Simplicial sets with naturally the same homotopy classes of maps into them are weakly
equivalent. -/
theorem HomotopyClass.exists_isWeakEquivalence
    (e : ∀ L : SSet.{u}, HomotopyClass L M ≃ HomotopyClass L N)
    (he : ∀ {L L' : SSet.{u}} (ψ : L ⟶ L') (c : HomotopyClass L' M),
      e L (HomotopyClass.precomp ψ M c) = HomotopyClass.precomp ψ N (e L' c)) :
    ∃ f : M ⟶ N, IsWeakEquivalence f := by
  obtain ⟨f, hf⟩ := HomotopyClass.mk_surjective (e M (HomotopyClass.mk (𝟙 M)))
  obtain ⟨g, hg⟩ := HomotopyClass.mk_surjective ((e N).symm (HomotopyClass.mk (𝟙 N)))
  have key {L : SSet.{u}} (k : L ⟶ M) : e L (HomotopyClass.mk k) = HomotopyClass.mk (k ≫ f) := by
    simpa [← hf] using he k (HomotopyClass.mk (𝟙 M))
  have h : HomotopyClass.mk (g ≫ f) = HomotopyClass.mk (𝟙 N) := by
    rw [← key, hg, Equiv.apply_symm_apply]
  refine ⟨f, isWeakEquivalence_of_homotopyInverse f g ((e M).injective ?_) h⟩
  rw [key, key, Category.assoc, Category.id_comp]
  simpa using HomotopyClass.mk_comp_congr_right f h

end HigherCat

namespace CobordismProgram

/-- **The universal property of the space of maps.**  A Kan complex `M` is weakly equivalent to the
space of maps from `E` to the Ω-spectrum `F` if and only if the homotopy classes of maps `L → M` are
the maps `|E ∧ L₊| → |F|` of the stable homotopy category, naturally in `L`. -/
theorem exists_isWeakEquivalence_spectrumMappingSpace_iff (E : SSet.Spectrum.{0})
    (F : SSet.Spectrum.OmegaSpectrum.{0}) (M : SSet.{0}) [SSet.KanComplex M] :
    (∃ f : M ⟶ spectrumMappingSpace E F, IsWeakEquivalence f) ↔
      ∃ e : ∀ L : SSet.{0}, HomotopyClass L M ≃
          HomotopyClasses (spectrumRealisation.obj (SpectrumSmash.obj E L))
            (spectrumRealisation.obj F.obj),
        ∀ {L L' : SSet.{0}} (ψ : L ⟶ L') (c : HomotopyClass L' M),
          e L (HomotopyClass.precomp ψ M c) =
            toHomotopyCategory.map (spectrumRealisation.map (SpectrumSmash.map (𝟙 E) ψ)) ≫
              e L' c := by
  have key {L L' : SSet.{0}} (ψ : L ⟶ L') (c : HomotopyClass L' (spectrumMappingSpace E F)) :
      SpectrumSmash.omegaMapsEquiv E F.property L (HomotopyClass.precomp ψ _ c) =
        toHomotopyCategory.map (spectrumRealisation.map (SpectrumSmash.map (𝟙 E) ψ)) ≫
          SpectrumSmash.omegaMapsEquiv E F.property L' c := by
    refine Eq.trans ?_ (SpectrumSmash.omegaMapsEquiv_restriction F.property (𝟙 E) ψ c)
    obtain ⟨k, rfl⟩ := HomotopyClass.mk_surjective c
    rw [coherentMapsSpace.restriction_id, HomotopyClass.precomp_mk, HomotopyClass.postcomp_mk,
      Category.comp_id]
  constructor
  · rintro ⟨f, hf⟩
    have := coherentMapsSpace.kanComplex (fun n => (F.property n).1) E
    refine ⟨fun L => (Equiv.ofBijective _ (SSet.bijective_postcomp_of_isWeakEquivalence hf)).trans
      (SpectrumSmash.omegaMapsEquiv E F.property L), fun ψ c => ?_⟩
    refine Eq.trans ?_ (key ψ (HomotopyClass.postcomp _ f c))
    obtain ⟨k, rfl⟩ := HomotopyClass.mk_surjective c
    exact congrArg (fun w => SpectrumSmash.omegaMapsEquiv E F.property _ (HomotopyClass.mk w))
      (Category.assoc _ _ _)
  · rintro ⟨e, he⟩
    refine HomotopyClass.exists_isWeakEquivalence
      (fun L => (e L).trans (SpectrumSmash.omegaMapsEquiv E F.property L).symm) fun ψ c => ?_
    refine (Equiv.symm_apply_eq (SpectrumSmash.omegaMapsEquiv E F.property _)).2
      ((he ψ c).trans ?_)
    rw [key]
    exact congrArg (_ ≫ ·) (Equiv.apply_symm_apply _ _).symm

end CobordismProgram
