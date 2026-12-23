import Canon.CobordismProgram.InfiniteLoop.Proofs.Functoriality
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.Assembly.Map
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.CoherentAdjunction
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.PicardUnit
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.SourceComparison
import Canon.CobordismProgram.NaturalWeakEquivalence

/-!
# Coherent maps out of infinite loop spaces are maps out of spectra, naturally in the spectrum

For a special Γ-space `P` with Kan values, the coherent maps from the Γ-space of an infinite loop
space `Ω^∞ E` to `P` are the maps from the singular complex of `E` to the singular complex of the
spectrum of `P`, by a zigzag which is natural in the spectrum `E` on any class of spectra whose
assembly maps are level equivalences.

## Main definitions

* `CobordismProgram.gammaFunctor`: the Γ-space of the infinite loop space, as a functor.
* `CobordismProgram.coherentMapsSpace.restrictionFunctor K`: maps into `K`, as a functor.

## Main results

* `CobordismProgram.strictUnit_naturality`, `strictify_interchange_naturality`
* `CobordismProgram.areWeaklyEquivalent_coherentNat_maps`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismProgram

open CoherentSpectrumMap

/-- Restriction commutes with composition in the target. -/
theorem source_postcomp {E E' F F' : SSet.Spectrum.{0}} {L : SSet.{0}} (g : E ⟶ E')
    (c : CoherentSpectrumMap E' F L) (h : F ⟶ F') :
    source g (c.postcomp h) = (source g c).postcomp h :=
  ext_apply (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl

/-- The map to the strict spectrum is natural. -/
theorem strictUnit_naturality {F F' : SSet.Spectrum.{0}} (g : F ⟶ F') :
    g ≫ strictUnit F' = strictUnit F ≫ strictMap F g :=
  strictifyEquiv.injective (by
    show source (g ≫ strictUnit F') (evalFamily F') =
      source (strictUnit F ≫ strictMap F g) (evalFamily F')
    rw [source_comp, source_strictUnit, source_comp, source_strictMap, source_postcomp,
      source_strictUnit, source_ofHom_id])

/-- The strict interchange is natural. -/
theorem strictify_interchange_naturality {E E' : SequentialSpectrum.{0}} (f : E ⟶ E') :
    stabilisation.map f ≫ strictify (interchange E') =
      strictify (interchange E) ≫ strictMap _ (sphereLevels.map f) :=
  strictifyEquiv.injective (by
    show source (stabilisation.map f ≫ strictify (interchange E'))
        (evalFamily (sphereLevels.obj E')) =
      source (strictify (interchange E) ≫ strictMap _ (sphereLevels.map f))
        (evalFamily (sphereLevels.obj E'))
    refine (source_comp _ _ _).trans (Eq.trans ?_ (source_comp _ _ _).symm)
    refine (congrArg (source _) (source_strictify _)).trans ((interchange_natural f).trans ?_)
    refine Eq.trans ?_ (congrArg (source _) (source_strictMap _ _)).symm
    exact ((source_postcomp _ _ _).trans (congrArg (postcomp _) (source_strictify _))).symm)

/-- The Γ-space of the infinite loop space, as a functor of the spectrum. -/
def gammaFunctor : SequentialSpectrum.{0} ⥤ SegalGamma ⥤ SSet.{0} where
  obj := infiniteLoopGamma
  map f := infiniteLoopGammaMap f
  map_id := infiniteLoopGammaMap_id
  map_comp f g := infiniteLoopGammaMap_comp f g

/-- Maps into a spectrum, as a functor of the source. -/
def coherentMapsSpace.restrictionFunctor (K : SSet.Spectrum.{0}) :
    SSet.Spectrum.{0}ᵒᵖ ⥤ SSet.{0} where
  obj A := coherentMapsSpace A.unop K
  map g := coherentMapsSpace.restriction g.unop K
  map_id A := coherentMapsSpace.restriction_id A.unop K
  map_comp g g' := coherentMapsSpace.restriction_comp g'.unop g.unop K

/-- The strict spectrum, as a functor. -/
def strictFunctor : SSet.Spectrum.{0} ⥤ SSet.Spectrum.{0} where
  obj := strictSpectrum
  map g := strictMap _ g
  map_id F := SSet.Spectrum.Hom.ext (funext fun _ =>
    (coherentMapsFunctor _).map_id F)
  map_comp g g' := SSet.Spectrum.Hom.ext (funext fun _ =>
    (coherentMapsFunctor _).map_comp g g')

/-- A natural map, read on opposite categories and followed by maps into `K`. -/
abbrev restrictionWhisker {J : Type*} [Category J] {Φ Ψ : J ⥤ SSet.Spectrum.{0}} (t : Φ ⟶ Ψ)
    (K : SSet.Spectrum.{0}) :
    Ψ.op ⋙ coherentMapsSpace.restrictionFunctor K ⟶
      Φ.op ⋙ coherentMapsSpace.restrictionFunctor K :=
  Functor.whiskerRight (NatTrans.op t) _

variable {J : Type*} [Category J] (E : J ⥤ SequentialSpectrum.{0}) (P : SegalGamma ⥤ SSet.{0})

/-- The spectrum of maps into which stands for maps of Γ-spaces into `P`. -/
abbrev targetSpectrum : SSet.Spectrum.{0} :=
  singularSpectrum.obj (deloopingSpectrum.obj P)

/-- **Coherent maps out of infinite loop spaces are maps out of spectra**, naturally in the
spectrum, for a special Γ-space with Kan values whose spectrum is an Ω-spectrum. -/
theorem areWeaklyEquivalent_coherentNat_maps
    (hP : ∀ m : ℕ, IsWeakEquivalence (Limits.Pi.lift fun β : Fin m =>
      P.map (SegalGamma.segalMorphism m β)))
    (hkan : ∀ m, SSet.KanComplex (P.obj m))
    (hK : ∀ m : ℕ, IsWeakEquivalence (Limits.Pi.lift fun β : Fin m =>
      (mappingGamma.obj (targetSpectrum P)).map (SegalGamma.segalMorphism m β)))
    (hΩ : ∀ n, IsWeakEquivalence ((targetSpectrum P).adjointStructureMap n))
    (hasm : ∀ (i : J) (n : ℕ), IsWeakEquivalence ((assembly (E.obj i)).app n)) :
    AreWeaklyEquivalent (E.op ⋙ gammaFunctor.op ⋙ HigherCat.Bridge.coherentNatFunctor P)
      (E.op ⋙ singularSpectrum.op ⋙
        coherentMapsSpace.restrictionFunctor (targetSpectrum P)) := by
  let K := targetSpectrum P
  have hKan : ∀ n, SSet.KanComplex (K.X n) := fun n => kanComplex_singularSpectrum _ n
  have hM : ∀ m, SSet.KanComplex ((mappingGamma.obj K).obj m) := fun _ =>
    coherentMapsSpace.kanComplex hKan _
  let t₀ : E.op ⋙ gammaFunctor.op ⋙ HigherCat.Bridge.coherentNatFunctor P ⟶
      E.op ⋙ gammaFunctor.op ⋙ HigherCat.Bridge.coherentNatFunctor (mappingGamma.obj K) :=
    { app := fun i => coherentNat.postcomp _ (mappingUnit.app P)
      naturality := fun _ _ g => (coherentNat.precomp_postcomp _ _).symm }
  let D : J ⥤ SSet.Spectrum.{0} := E ⋙ gammaFunctor ⋙ deloopingSpectrumSSetFunctor
  let t₁ : D.op ⋙ coherentMapsSpace.restrictionFunctor K ⟶
      E.op ⋙ gammaFunctor.op ⋙ HigherCat.Bridge.coherentNatFunctor (mappingGamma.obj K) :=
    { app := fun i => (coherentComparison (infiniteLoopGamma (E.obj i.unop))).app K
      naturality := fun _ _ g =>
        NatTrans.congr_app (coherentComparison_natural (infiniteLoopGammaMap (E.map g.unop))) K }
  let a : D ⟶ E ⋙ sphereLevels :=
    { app := fun i => assembly (E.obj i)
      naturality := fun _ _ g => assembly_naturality (E.map g) }
  let u : E ⋙ sphereLevels ⟶ E ⋙ sphereLevels ⋙ strictFunctor :=
    { app := fun i => strictUnit _
      naturality := fun _ _ g => strictUnit_naturality _ }
  let s : E ⋙ stabilisation ⟶ E ⋙ sphereLevels ⋙ strictFunctor :=
    { app := fun i => strictify (interchange (E.obj i))
      naturality := fun _ _ g => strictify_interchange_naturality _ }
  refine Relation.EqvGen.trans _ _ _ (.rel _ _ ⟨t₀, fun i =>
    HigherCat.Bridge.isWeakEquivalence_postcomp _
      (isWeakEquivalence_mappingUnit P hP hK) hkan hM⟩) ?_
  refine Relation.EqvGen.trans _ _ _ (.symm _ _ (.rel _ _ ⟨t₁, fun i =>
    isWeakEquivalence_coherentComparison _ hKan⟩)) ?_
  refine Relation.EqvGen.trans _ _ _ (.symm _ _ (.rel _ _ ⟨restrictionWhisker a K, fun i =>
    coherentMapsSpace.isWeakEquivalence_restriction (a.app i.unop) (hasm i.unop) hKan⟩)) ?_
  refine Relation.EqvGen.trans _ _ _ (.symm _ _ (.rel _ _ ⟨restrictionWhisker u K, fun i =>
    coherentMapsSpace.isWeakEquivalence_restriction (u.app i.unop)
      (fun n => isWeakEquivalence_strictUnit
        (fun _ => SphereGamma.kanComplex_infiniteLoop_obj _) n) hKan⟩)) ?_
  refine Relation.EqvGen.trans _ _ _ (.rel _ _ ⟨restrictionWhisker s K, fun i =>
    coherentMapsSpace.isWeakEquivalence_restriction (s.app i.unop)
      (isWeakEquivalence_strictify_interchange _) hKan⟩) ?_
  exact .rel _ _ ⟨restrictionWhisker (Functor.whiskerLeft E stabilisationUnit) K, fun i =>
    coherentMapsSpace.isWeakEquivalence_restriction_stabilisationUnit hKan hΩ _⟩

end CobordismProgram
