import Canon.Lemmas.CobordismProgram.Realization.UnitEquivalence
import Canon.Lemmas.CobordismProgram.SpectrumRealisation.Adjunction
import Canon.Lemmas.InfinityCat.SingularKan

/-!
# A spectrum in the singular complex of its realisation

The unit `E ⟶ Sing |E|` of realisation and singular complex of spectra is a weak equivalence at
every level, and the levels of a singular complex are Kan complexes.

## Main results

* `CobordismProgram.isWeakEquivalence_realisationUnit`
* `CobordismProgram.kanComplex_singularSpectrum`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open scoped unitInterval

noncomputable section

namespace CobordismProgram

/-- The levels of the singular complex of a spectrum are Kan complexes. -/
theorem kanComplex_singularSpectrum (X : SequentialSpectrum.{0}) (n : ℕ) :
    SSet.KanComplex ((singularSpectrum.obj X).X n) :=
  TopCat.kanComplex_toSSet_obj _

/-- It is a weak equivalence at every level. -/
theorem isWeakEquivalence_realisationUnit (E : SSet.Spectrum.{0}) (n : ℕ) :
    HigherCat.IsWeakEquivalence ((realisationUnit.app E).app n) :=
  Realization.isWeakEquivalence_sSetTopAdj_unit (E.X n)

end CobordismProgram
