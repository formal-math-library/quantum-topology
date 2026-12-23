import Canon.Lemmas.CobordismProgram.Realization.UnitEquivalence
import Canon.Lemmas.CobordismProgram.SpectrumRealisation.Adjunction
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.Invariance
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.StableInvariance

/-!
# The unit of stabilisation realises to a stable weak equivalence

For a spectrum of Kan complexes the realisation of the map to its stabilisation is bijective on
stable homotopy groups: after stabilisation it becomes, up to the unit of realisation, the unit of
an Ω-spectrum.

## Main results

* `CobordismProgram.weakEquivalences_spectrumRealisation_map_unit`
-/

open CategoryTheory Simplicial HigherCat

namespace CobordismProgram

/-- **The unit of stabilisation realises to a weak equivalence of spectra**, for a spectrum of Kan
complexes. -/
theorem weakEquivalences_spectrumRealisation_map_unit (X : SSet.Spectrum.{0})
    (hX : ∀ n, SSet.KanComplex (X.X n)) :
    SequentialSpectrum.weakEquivalences
      (spectrumRealisation.map (SimplicialStabilisation.unit X)) := by
  refine weakEquivalences_of_isWeakEquivalence_simplicialStabilisation_map _ fun n => ?_
  let Z := SimplicialStabilisation.spectrum X
  let ι : X ⟶ Z := SimplicialStabilisation.unit X
  let S := SimplicialStabilisation.functor.{0}
  have hZ : ∀ k, SSet.KanComplex (Z.X k) := SimplicialStabilisation.kanComplex X hX
  -- the stabilised units of realisation are level equivalences
  have hη : ∀ (T : SSet.Spectrum.{0}), (∀ k, SSet.KanComplex (T.X k)) →
      IsWeakEquivalence ((S.map (realisationUnit.app T)).app n) := fun T hT =>
    SimplicialStabilisation.isWeakEquivalence_map (realisationUnit.app T) hT
      (fun k => TopCat.kanComplex_toSSet_obj _)
      (fun k => Realization.isWeakEquivalence_sSetTopAdj_unit (T.X k)) n
  -- the stabilised unit is the unit of an Ω-spectrum of Kan complexes
  have hι : IsWeakEquivalence ((S.map ι).app n) :=
    (congrArg (fun φ => IsWeakEquivalence (SSet.Spectrum.Hom.app φ n))
      (SimplicialStabilisation.map_unit (X := X))).mpr
      (SimplicialStabilisation.isWeakEquivalence_unit Z hZ (fun k =>
        have := SimplicialStabilisation.isIso_adjointStructureMap X k
        isWeakEquivalence_of_isIso _) n)
  have e : (S.map ι).app n ≫ (S.map (realisationUnit.app Z)).app n =
      (S.map (realisationUnit.app X)).app n ≫
        (simplicialStabilisation.map (spectrumRealisation.map ι)).app n :=
    congrArg (fun φ => SSet.Spectrum.Hom.app φ n)
      ((S.map_comp ι (realisationUnit.app Z)).symm.trans
        ((congrArg S.map (realisationUnit.naturality ι)).trans (S.map_comp _ _)))
  refine IsWeakEquivalence.of_comp_left (hη X hX) ?_
  exact (congrArg IsWeakEquivalence e).mp (hι.comp (hη Z hZ))

end CobordismProgram
