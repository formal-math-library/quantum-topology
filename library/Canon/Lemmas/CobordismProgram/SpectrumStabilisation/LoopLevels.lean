/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.Bridge
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.UnitEquivalence

/-!
# The Ω-spectrum of a spectrum

The levels of the Ω-spectrum `LY` of a spectrum `Y` of pointed spaces are the colimits of the spaces
of `k`-fold loops in `Y_(n+k)`, and the map from `Y` to `LY` is a weak equivalence.

## Main results

* `CobordismProgram.simplicialStabilisation_spec`.
-/

open CategoryTheory

namespace CobordismProgram

/-- **The Ω-spectrum of a spectrum.**  The level `n` of `LY` is the colimit over `k` of the spaces
of `k`-fold loops in the level `n + k` of `Y`, the maps from its levels to the loops of the next
ones are weak equivalences, and the map from `Y` to `LY` is a weak equivalence of spectra. -/
theorem simplicialStabilisation_spec (Y : SequentialSpectrum.{0}) :
    (∀ n, Nonempty ((simplicialStabilisation.obj Y).X n ≅ infiniteLoop.obj (spectrumShift Y n))) ∧
      SSet.Spectrum.IsOmegaSpectrum (simplicialStabilisation.obj Y) ∧
      SequentialSpectrum.weakEquivalences
        (spectrumRealisation.map (simplicialStabilisationUnit.app Y)) :=
  ⟨fun n => have := isIso_stabilisationBridge_app Y n
    ⟨(asIso ((stabilisationBridge.app Y).app n)).symm⟩, isOmegaSpectrum_simplicialStabilisation Y,
    weakEquivalences_spectrumRealisation_map_unit _ fun n =>
      TopCat.kanComplex_toSSet_obj (TopCat.of (Y.space n))⟩

end CobordismProgram
