import Canon.Lemmas.CobordismProgram.SpectrumMaps.CotensorOmega
import Canon.Lemmas.CobordismProgram.SpectrumMaps.RealisationUnit
import Canon.Lemmas.CobordismProgram.SpectrumMaps.StableRestriction
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.Bridge

/-!
# Maps that are inverted by stabilisation

Stabilisation of the singular complex of the realisation preserves level equivalences and, with
its unit, fixes the Kan Ω-spectra up to level equivalence.  So restriction along a map of spectra
which it inverts is a weak equivalence of the spaces of maps into a Kan Ω-spectrum.  The map of
the singular complex of a spectrum to its stabilisation is inverted.

## Main definitions

* `CobordismProgram.stableUnit`: the unit of the stabilisation of the realisation.

## Main results

* `CobordismProgram.coherentMapsSpace.isWeakEquivalence_restriction_of_stabilisation`: maps
  that are inverted act invertibly.
* `CobordismProgram.coherentMapsSpace.isWeakEquivalence_restriction_stabilisationUnit`: the
  stabilisation of a spectrum has the maps of its singular complex.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

namespace CobordismProgram

/-- The **unit of the stabilisation of the realisation**. -/
noncomputable def stableUnit : 𝟭 SSet.Spectrum.{0} ⟶
    spectrumRealisation ⋙ singularSpectrum ⋙ SimplicialStabilisation.functor where
  app X := realisationUnit.app X ≫
    SimplicialStabilisation.unitNat.app (singularSpectrum.obj (spectrumRealisation.obj X))
  naturality X Y f := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (realisationUnit.naturality f)).trans ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (_ ≫ ·) (SimplicialStabilisation.unitNat.naturality
      (singularSpectrum.map (spectrumRealisation.map f)))).trans (Category.assoc _ _ _).symm

/-- Stabilisation of the realisation preserves level equivalences. -/
theorem isWeakEquivalence_stableMap {X Y : SSet.Spectrum.{0}} (f : X ⟶ Y)
    (hf : ∀ n, IsWeakEquivalence (f.app n)) (n : ℕ) : IsWeakEquivalence
      (((spectrumRealisation ⋙ singularSpectrum ⋙ SimplicialStabilisation.functor).map f).app n) :=
  SimplicialStabilisation.isWeakEquivalence_map
    (singularSpectrum.map (spectrumRealisation.map f)) (kanComplex_singularSpectrum _)
    (kanComplex_singularSpectrum _)
    (fun m => Realization.isWeakEquivalence_toSSet_map_of_isHomotopyEquiv _
      (Realization.isHomotopyEquiv_toTop_map (hf m))) n

/-- The unit is a level equivalence at every Kan Ω-spectrum. -/
theorem isWeakEquivalence_stableUnit (X : SSet.Spectrum.{0}) (hX : ∀ n, SSet.KanComplex (X.X n))
    (hΩ : ∀ n, IsWeakEquivalence (X.adjointStructureMap n)) (n : ℕ) :
    IsWeakEquivalence ((stableUnit.app X).app n) := by
  let Y := singularSpectrum.obj (spectrumRealisation.obj X)
  let u : X ⟶ Y := realisationUnit.app X
  have hu : ∀ m, IsWeakEquivalence (u.app m) := isWeakEquivalence_realisationUnit X
  have hY : ∀ m, SSet.KanComplex (Y.X m) := kanComplex_singularSpectrum _
  have hYΩ : ∀ m, IsWeakEquivalence (Y.adjointStructureMap m) := fun m => by
    have := hX (m + 1)
    have := hY (m + 1)
    refine IsWeakEquivalence.of_comp_left (hu m) ?_
    rw [SimplicialStabilisation.adjointStructureMap_naturality u m]
    exact (hΩ m).comp (LoopLevel.isWeakEquivalence_map _ _ (hu (m + 1)))
  exact (hu n).comp (SimplicialStabilisation.isWeakEquivalence_unit Y hY hYΩ n)

/-- A map of spectra with Kan levels that the simplicial stabilisation inverts is inverted. -/
theorem isWeakEquivalence_stableMap_of_kanComplex {X Y : SSet.Spectrum.{0}} (f : X ⟶ Y)
    (hX : ∀ n, SSet.KanComplex (X.X n)) (hY : ∀ n, SSet.KanComplex (Y.X n))
    (hf : ∀ n, IsWeakEquivalence ((SimplicialStabilisation.functor.map f).app n)) (n : ℕ) :
    IsWeakEquivalence
      (((spectrumRealisation ⋙ singularSpectrum ⋙
        SimplicialStabilisation.functor).map f).app n) := by
  have hu : ∀ (Z : SSet.Spectrum.{0}), (∀ m, SSet.KanComplex (Z.X m)) →
      IsWeakEquivalence ((SimplicialStabilisation.functor.map (realisationUnit.app Z)).app n) :=
    fun Z hZ => SimplicialStabilisation.isWeakEquivalence_map (realisationUnit.app Z) hZ
      (kanComplex_singularSpectrum _) (isWeakEquivalence_realisationUnit Z) n
  have h : (SimplicialStabilisation.functor.map f).app n ≫
      (SimplicialStabilisation.functor.map (realisationUnit.app Y)).app n =
        (SimplicialStabilisation.functor.map (realisationUnit.app X)).app n ≫
          ((spectrumRealisation ⋙ singularSpectrum ⋙
            SimplicialStabilisation.functor).map f).app n :=
    congrArg (fun φ => SSet.Spectrum.Hom.app φ n)
      ((SimplicialStabilisation.functor.map_comp f (realisationUnit.app Y)).symm.trans
        ((congrArg SimplicialStabilisation.functor.map (realisationUnit.naturality f)).trans
          (SimplicialStabilisation.functor.map_comp _ _)))
  refine IsWeakEquivalence.of_comp_left (hu X hX) ?_
  rw [← h]
  exact (hf n).comp (hu Y hY)

/-- The map of a singular complex to the stabilisation is inverted. -/
theorem isWeakEquivalence_stableMap_stabilisationUnit (E : SequentialSpectrum.{0}) (n : ℕ) :
    IsWeakEquivalence (((spectrumRealisation ⋙ singularSpectrum ⋙
      SimplicialStabilisation.functor).map
      (stabilisationUnit.app E)).app n) := by
  refine isWeakEquivalence_stableMap_of_kanComplex _ (kanComplex_singularSpectrum E)
    (stabilisation.kanComplex E) (fun m => ?_) n
  let X := singularSpectrum.obj E
  let b : stabilisation.obj E ⟶ SimplicialStabilisation.functor.obj X := stabilisationBridge.app E
  have hX : ∀ k, SSet.KanComplex (X.X k) := kanComplex_singularSpectrum E
  have hQ : ∀ k, SSet.KanComplex ((SimplicialStabilisation.spectrum X).X k) :=
    SimplicialStabilisation.kanComplex X hX
  have h : (SimplicialStabilisation.functor.map (stabilisationUnit.app E)).app m ≫
      (SimplicialStabilisation.functor.map b).app m =
        (SimplicialStabilisation.unit (SimplicialStabilisation.spectrum X)).app m :=
    congrArg (fun φ => SSet.Spectrum.Hom.app φ m)
      ((SimplicialStabilisation.functor.map_comp _ _).symm.trans
        ((congrArg SimplicialStabilisation.functor.map (stabilisationUnit_bridge E)).trans
          (SimplicialStabilisation.map_unit (X := X))))
  have hb : ∀ k, IsWeakEquivalence (b.app k) := fun k =>
    have := isIso_stabilisationBridge_app E k
    isWeakEquivalence_of_isIso ((stabilisationBridge.app E).app k)
  refine IsWeakEquivalence.of_comp_right
    (SimplicialStabilisation.isWeakEquivalence_map b (stabilisation.kanComplex E) hQ hb m) ?_
  refine h.symm ▸ SimplicialStabilisation.isWeakEquivalence_unit _ hQ (fun k => ?_) m
  have := SimplicialStabilisation.isIso_adjointStructureMap X k
  exact isWeakEquivalence_of_isIso _

namespace coherentMapsSpace

variable {K : SSet.Spectrum.{0}} (hK : ∀ n, SSet.KanComplex (K.X n))
  (hΩ : ∀ n, IsWeakEquivalence (K.adjointStructureMap n))

include hK hΩ

/-- **Maps inverted by stabilisation act invertibly on the maps into a Kan Ω-spectrum.** -/
theorem isWeakEquivalence_restriction_of_stabilisation {E E' : SSet.Spectrum.{0}} (g : E ⟶ E')
    (hg : ∀ n, IsWeakEquivalence
      (((spectrumRealisation ⋙ singularSpectrum ⋙ SimplicialStabilisation.functor).map g).app n)) :
    IsWeakEquivalence (restriction g K) :=
  isWeakEquivalence_restriction_of_map _ stableUnit isWeakEquivalence_stableMap hK
    (fun L n => isWeakEquivalence_stableUnit (Cotensor.obj L K)
      (fun m => have := hK m; Cotensor.kanComplex_funSpace L (K.X m))
      (Cotensor.isWeakEquivalence_adjointStructureMap hK hΩ) n) g hg

/-- **A spectrum has the maps of its stabilisation**, into every Kan Ω-spectrum. -/
theorem isWeakEquivalence_restriction_stabilisationUnit (E : SequentialSpectrum.{0}) :
    IsWeakEquivalence (restriction (stabilisationUnit.app E) K) :=
  isWeakEquivalence_restriction_of_stabilisation hK hΩ _
    (isWeakEquivalence_stableMap_stabilisationUnit E)

end coherentMapsSpace

end CobordismProgram
