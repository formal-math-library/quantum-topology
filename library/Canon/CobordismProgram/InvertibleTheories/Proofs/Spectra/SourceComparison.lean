import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.Interchange
import Canon.Lemmas.CobordismProgram.SpectrumMaps.StableUnit
import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.CobordismProgram.SphereGamma.Proofs.Special

/-!
# Maps out of the smash products with spheres are maps out of the spectrum

The spectrum of the infinite loop spaces of the smash products of a spectrum with spheres is
level equivalent to the stabilisation, by the coherent map of interchange made strict, and the
stabilisation has the maps of the singular complex into every Kan Ω-spectrum.  So a level
equivalence to the former spectrum identifies maps out of its source with maps out of the singular
complex, naturally in the target.

## Main results

* `CobordismProgram.areWeaklyEquivalent_maps_singularSpectrum`: the identification.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismProgram

open CoherentSpectrumMap coherentMapsSpace

/-- The strict map of a coherent map is a level equivalence when the coherent map is one. -/
theorem isWeakEquivalence_strictify {X F : SSet.Spectrum.{0}}
    (hF : ∀ n, SSet.KanComplex (F.X n))
    (c : CoherentSpectrumMap X F (SSet.stdSimplex.obj ⦋0⦌))
    (hc : ∀ n, IsWeakEquivalence
      (lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ c.app n)) (n : ℕ) :
    IsWeakEquivalence ((strictify c).app n) := by
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_evalLevel hF n) ?_
  have h : (strictify c).app n ≫ evalLevel F n =
      lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ c.app n := by
    ext k x
    have h := congrArg (fun f : CoherentSpectrumMap X F (SSet.stdSimplex.obj ⦋0⦌) =>
      (f.app n).app k (x, (SSet.stdSimplex.isTerminalObj₀.from
        (SSet.stdSimplex.obj k.unop)).app k (genericSimplex k))) (source_strictify c)
    exact h.trans (congrArg (fun t => (c.app n).app k (x, t)) (point_obj_ext _ _))
  exact h ▸ hc n

/-- The strict interchange is a level equivalence. -/
theorem isWeakEquivalence_strictify_interchange (E : SequentialSpectrum.{0}) (n : ℕ) :
    IsWeakEquivalence ((strictify (interchange E)).app n) :=
  isWeakEquivalence_strictify
    (fun _ => SphereGamma.kanComplex_infiniteLoop_obj _) (interchange E) (fun m =>
    (show lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ (interchange E).app m =
      interchange.level E m from (lift_fst_assoc _ _ _).trans (Category.id_comp _)) ▸
        interchange.isWeakEquivalence_level E m) n

/-- **Maps out of a spectrum level equivalent to the smash products with spheres are maps out of
the singular complex**, naturally in Kan Ω-spectra. -/
theorem areWeaklyEquivalent_maps_singularSpectrum {J : Type*} [Category J]
    (K : J ⥤ SSet.Spectrum.{0}) (hK : ∀ j n, SSet.KanComplex ((K.obj j).X n))
    (hΩ : ∀ j n, IsWeakEquivalence ((K.obj j).adjointStructureMap n))
    (E : SequentialSpectrum.{0}) {A : SSet.Spectrum.{0}} (a : A ⟶ sphereLevels.obj E)
    (ha : ∀ n, IsWeakEquivalence (a.app n)) :
    AreWeaklyEquivalent (K ⋙ coherentMapsFunctor A)
      (K ⋙ coherentMapsFunctor (singularSpectrum.obj E)) := by
  have rel : ∀ {X Y : SSet.Spectrum.{0}} (g : X ⟶ Y),
      (∀ j, IsWeakEquivalence (restriction g (K.obj j))) →
        AreWeaklyEquivalent (K ⋙ coherentMapsFunctor Y)
          (K ⋙ coherentMapsFunctor X) := fun g hg =>
    .rel _ _ ⟨Functor.whiskerLeft K (restrictionNat g), hg⟩
  let Z := sphereLevels.obj E
  refine (Relation.EqvGen.symm _ _ (rel a fun j =>
    isWeakEquivalence_restriction a ha (hK j))).trans _ _ _ ?_
  refine (Relation.EqvGen.symm _ _ (rel (strictUnit Z) fun j =>
    isWeakEquivalence_restriction (strictUnit Z)
      (fun n => isWeakEquivalence_strictUnit
        (fun _ => SphereGamma.kanComplex_infiniteLoop_obj _) n) (hK j))).trans
        _ _ _ ?_
  refine (rel (strictify (interchange E)) fun j =>
    isWeakEquivalence_restriction _ (isWeakEquivalence_strictify_interchange E) (hK j)).trans
      _ _ _ ?_
  exact rel (stabilisationUnit.app E) fun j =>
    isWeakEquivalence_restriction_stabilisationUnit (hK j) (hΩ j) E

end CobordismProgram
