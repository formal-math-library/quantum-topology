import Canon.CobordismProgram.SpectrumMappingSpace
import Canon.CobordismProgram.SpectrumStabilisation
import Canon.Lemmas.CobordismProgram.SpectrumMaps.Restriction
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.Omega

/-!
# The space of maps between two spectra

The space of maps from a sequential spectrum `X` to a sequential spectrum `Y` is the space of
homotopy coherent maps from the singular complex of `X` to the Ω-spectrum `LY`.  It is
contravariant in `X` by restriction and covariant in `Y` by composition.

## Main definitions

* `CobordismProgram.omegaStabilisation`: `Y ↦ LY`, into Ω-spectra.
* `CobordismProgram.spectrumMaps X Y`: the space of maps of sequential spectra.
* `CobordismProgram.spectrumMapsFunctor`: the same, as a functor of both spectra.
-/

universe u

open CategoryTheory Opposite

namespace CobordismProgram

/-- The functor `Y ↦ LY`, with its values in the Ω-spectra of Kan complexes. -/
noncomputable def omegaStabilisation :
    SequentialSpectrum.{u} ⥤ SSet.Spectrum.OmegaSpectrum.{u} :=
  SSet.Spectrum.IsOmegaSpectrum.lift simplicialStabilisation
    isOmegaSpectrum_simplicialStabilisation

/-- The **space of maps of spectra** `Map(X, Y)` between sequential spectra of pointed spaces:
formula (6.9) applied to the Ω-spectrum replacement `LY` of the target, that is, the space of
homotopy coherent maps from the singular complex of `X` to `LY`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.41
Convention: derived mapping spaces, which the source introduces by a universal property, are modelled for every pair by (6.9) at the target LY, as every Y is naturally equivalent to LY; singular complexes stand for CW replacements of `X` and for spaces, so no condition is put on `X` or `Y`. -/
noncomputable def spectrumMaps (X Y : SequentialSpectrum.{u}) : SSet.{u} :=
  spectrumMappingSpace (singularSpectrum.obj X) (omegaStabilisation.obj Y)

/-- The **functoriality of the spaces `Map(X, Y)`** of (6.8) in both spectra: contravariant in the
first, where a map of spectra acts by restriction along the map of singular complexes, and
covariant in the second, where it acts by composition with the map of Ω-spectra.  It is no
enrichment: the pairings composing two spaces of maps are not part of it.

See more: freed-hopkins-reflection-positivity-invertible-phases p.41
Convention: this is only the functoriality in X and Y of Map(X, Y) of (6.8), as (6.7) has it; the composition pairing of the enrichment is another structure, not part of this bifunctor; the values are the models `spectrumMaps`; maps of spectra are the strict ones, so functoriality is strict. -/
noncomputable def spectrumMapsFunctor :
    SequentialSpectrum.{u}ᵒᵖ ⥤ SequentialSpectrum.{u} ⥤ SSet.{u} where
  obj X := omegaStabilisation ⋙ spectrumMappingSpaceFunctor (singularSpectrum.obj X.unop)
  map g := Functor.whiskerLeft _ (Functor.whiskerLeft _
    (coherentMapsSpace.restrictionNat (singularSpectrum.map g.unop)))
  map_id X := by
    ext Y : 2
    change coherentMapsSpace.restriction (singularSpectrum.map (𝟙 X.unop)) _ = 𝟙 _
    rw [singularSpectrum.map_id]
    exact coherentMapsSpace.restriction_id _ _
  map_comp g h := by
    ext Y : 2
    change coherentMapsSpace.restriction (singularSpectrum.map (h.unop ≫ g.unop)) _ =
      coherentMapsSpace.restriction (singularSpectrum.map g.unop) _ ≫
        coherentMapsSpace.restriction (singularSpectrum.map h.unop) _
    rw [singularSpectrum.map_comp]
    exact coherentMapsSpace.restriction_comp _ _ _

end CobordismProgram
