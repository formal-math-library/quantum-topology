import Canon.CobordismProgram.SpectrumStabilisation
import Canon.Lemmas.CobordismProgram.SpectrumMaps.Components
import Canon.Lemmas.CobordismProgram.SpectrumRealisation.Adjunction
import Canon.Lemmas.CobordismProgram.SpectrumRealisation.LevelEquivalence
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.Invariance
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.Omega
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.StableInvariance
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.UnitEquivalence
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Lemmas.StableHomotopy.LocalizationTools

/-!
# Components of spaces of maps are maps in the stable homotopy category

For a spectrum `E` of simplicial sets and a spectrum `Y` of spaces, the realisation of the strict
map of a coherent map `E → LY`, followed by the inverse of the canonical map `Y → LY` in `ho S`,
is a map `|E| → Y` in `ho S`.  It depends only on the component of the coherent map, is natural
in both spectra and, as composition with every weak equivalence of spectra is bijective on
components, `|E|` corepresents the components: the map is a bijection.

## Main definitions

* `CobordismProgram.coherentMapsSpace.homotopyMap`: the map in `ho S` of a component.

## Main statements

* `CobordismProgram.coherentMapsSpace.bijective_homotopyMap`: it is bijective.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open SequentialSpectrum (toHomotopyCategory HomotopyClasses weakEquivalences)

noncomputable section

namespace CobordismProgram

namespace coherentMapsSpace

open CoherentSpectrumMap

/-- The vertex of a map followed by a map. -/
theorem postcomp_ofHom {E F F' : SSet.Spectrum.{0}} (m : E ⟶ F) (g : F ⟶ F') :
    (ofHom m).postcomp g = ofHom (m ≫ g) :=
  ext_apply (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl

/-- The vertex of a map restricted along a map. -/
theorem source_ofHom {E E' F : SSet.Spectrum.{0}} (h : E ⟶ E') (m : E' ⟶ F) :
    source h (ofHom m) = ofHom (h ≫ m) :=
  ext_apply (fun _ _ _ _ => rfl) fun n k x _ e _ =>
    congrArg ((m.app (n + 1)).app k) (hom_σ_apply h n k x e).symm

variable {E E' : SSet.Spectrum.{0}} {Y Y' : SequentialSpectrum.{0}}

/-- The levels of the stabilised singular complex are Kan complexes. -/
theorem kanComplex_simplicialStabilisation (Y : SequentialSpectrum.{0}) (n : ℕ) :
    SSet.KanComplex ((simplicialStabilisation.obj Y).X n) :=
  SimplicialStabilisation.kanComplex _
    (fun m => TopCat.kanComplex_toSSet_obj (TopCat.of (Y.space m))) n

/-- Realisation followed by the passage to the homotopy category. -/
abbrev realisationHo : SSet.Spectrum.{0} ⥤ SequentialSpectrum.HomotopyCategory.{0} :=
  spectrumRealisation ⋙ toHomotopyCategory

/-- The realised unit of the strict spectrum is invertible in `ho S`. -/
theorem isIso_realisationHo_strictUnit (Y : SequentialSpectrum.{0}) :
    IsIso (realisationHo.map (strictUnit (simplicialStabilisation.obj Y))) :=
  Localization.inverts toHomotopyCategory weakEquivalences _
    (weakEquivalences_spectrumRealisation_map _
      (isWeakEquivalence_strictUnit (kanComplex_simplicialStabilisation Y)))

/-- The realised canonical map `|Sing Y| → |LY|` is invertible in `ho S`. -/
theorem isIso_realisationHo_unit (Y : SequentialSpectrum.{0}) :
    IsIso (realisationHo.map (simplicialStabilisationUnit.app Y)) :=
  Localization.inverts toHomotopyCategory weakEquivalences _
    (weakEquivalences_spectrumRealisation_map_unit _ fun m =>
      TopCat.kanComplex_toSSet_obj (TopCat.of (Y.space m)))

attribute [local instance] isIso_realisationHo_strictUnit isIso_realisationHo_unit

/-- The map `|LY| ⟶ Y` of `ho S`. -/
def fromStabilised (Y : SequentialSpectrum.{0}) :
    realisationHo.obj (simplicialStabilisation.obj Y) ⟶ toHomotopyCategory.obj Y :=
  inv (realisationHo.map (simplicialStabilisationUnit.app Y)) ≫
    toHomotopyCategory.map (realisationCounit.app Y)

/-- The map `|LY| ⟶ Y` is natural. -/
theorem fromStabilised_naturality (f : Y ⟶ Y') :
    realisationHo.map (simplicialStabilisation.map f) ≫ fromStabilised Y' =
      fromStabilised Y ≫ toHomotopyCategory.map f := by
  rw [fromStabilised, fromStabilised, Category.assoc, IsIso.eq_inv_comp,
    ← Functor.map_comp_assoc, ← simplicialStabilisationUnit.naturality f,
    Functor.map_comp_assoc, IsIso.hom_inv_id_assoc, ← toHomotopyCategory.map_comp]
  exact (toHomotopyCategory.map_comp _ _).symm.trans
    (congrArg toHomotopyCategory.map (realisationCounit.naturality f))

/-- The realised constant paths of the strict spectrum are invertible in `ho S`. -/
theorem isIso_realisationHo_strictMap_const (Y : SequentialSpectrum.{0}) :
    IsIso (realisationHo.map (strictMap (simplicialStabilisation.obj Y)
      (Cotensor.const Δ[1] (simplicialStabilisation.obj Y)))) :=
  have hK := kanComplex_simplicialStabilisation Y
  Localization.inverts toHomotopyCategory weakEquivalences _
    (weakEquivalences_spectrumRealisation_map _ (isWeakEquivalence_strictMap _ hK
      (fun n => have := hK n; Cotensor.kanComplex_funSpace Δ[1] _)
      (isWeakEquivalence_cotensorConst hK)))

/-- The map in `ho S` of a coherent map into `LY`. -/
def vertexHomotopyMap (v : (coherentMapsSpace E (simplicialStabilisation.obj Y)) _⦋0⦌) :
    HomotopyClasses (spectrumRealisation.obj E) Y :=
  realisationHo.map (strictify v) ≫
    inv (realisationHo.map (strictUnit (simplicialStabilisation.obj Y))) ≫ fromStabilised Y

/-- **The map in `ho S` of a component of the space of maps.** -/
def homotopyMap :
    SSet.π₀ (coherentMapsSpace E (simplicialStabilisation.obj Y)) →
      HomotopyClasses (spectrumRealisation.obj E) Y :=
  SSet.π₀.lift vertexHomotopyMap fun _ _ e =>
    congrArg (· ≫ _)
      (map_strictify_eq_of_edge realisationHo (isIso_realisationHo_strictMap_const Y) e)

/-- The map of a map of spectra. -/
theorem homotopyMap_ofHom (m : E ⟶ simplicialStabilisation.obj Y) :
    homotopyMap (SSet.π₀.mk (ofHom m)) = realisationHo.map m ≫ fromStabilised Y := by
  refine (SSet.π₀.lift_mk _ _ _).trans ?_
  rw [vertexHomotopyMap, strictify_ofHom, Functor.map_comp_assoc, IsIso.hom_inv_id_assoc]

/-- It is natural in the source. -/
theorem homotopyMap_restriction (h : E ⟶ E')
    (c : SSet.π₀ (coherentMapsSpace E' (simplicialStabilisation.obj Y))) :
    homotopyMap (SSet.mapπ₀ (restriction h _) c) = realisationHo.map h ≫ homotopyMap c := by
  induction c with | mk v =>
  change vertexHomotopyMap (source h v) = realisationHo.map h ≫ vertexHomotopyMap v
  simp only [vertexHomotopyMap]
  refine (congrArg (fun t => realisationHo.map t ≫ _) (strictify_source_comp h v)).trans ?_
  rw [Functor.map_comp_assoc]

/-- It is natural in the target. -/
theorem homotopyMap_map (f : Y ⟶ Y')
    (c : SSet.π₀ (coherentMapsSpace E (simplicialStabilisation.obj Y))) :
    homotopyMap (SSet.mapπ₀ (map E (simplicialStabilisation.map f)) c) =
      homotopyMap c ≫ toHomotopyCategory.map f := by
  induction c with | mk v =>
  change vertexHomotopyMap (CoherentSpectrumMap.postcomp (simplicialStabilisation.map f) v) =
    vertexHomotopyMap v ≫ toHomotopyCategory.map f
  simp only [vertexHomotopyMap]
  refine (congrArg (fun t => realisationHo.map t ≫ _)
    (strictify_postcomp (simplicialStabilisation.map f) v)).trans ?_
  rw [Functor.map_comp_assoc,
    Category.assoc, Category.assoc, ← fromStabilised_naturality f]
  refine congrArg _ ?_
  rw [IsIso.eq_inv_comp, ← Functor.map_comp_assoc, strictUnit_strictMap, Functor.map_comp_assoc,
    IsIso.hom_inv_id_assoc]

variable (E) in
/-- The components of the spaces of maps out of `E`, on spectra. -/
abbrev componentsFrom : SequentialSpectrum.{0} ⥤ Type :=
  simplicialStabilisation ⋙ coherentMapsFunctor E ⋙ SSet.π₀Functor

/-- **Composition with a weak equivalence of spectra is bijective on components.** -/
theorem isInvertedBy_componentsFrom (E : SSet.Spectrum.{0}) :
    weakEquivalences.IsInvertedBy (componentsFrom E) := fun Y Y' f hf =>
  (isIso_iff_bijective _).2 (bijective_mapπ₀_map E (simplicialStabilisation.map f)
    (kanComplex_simplicialStabilisation Y) (kanComplex_simplicialStabilisation Y')
    (isWeakEquivalence_simplicialStabilisation_map f hf))

variable (E) in
/-- The components of the spaces of maps out of `E`, on `ho S`. -/
def componentsHo : SequentialSpectrum.HomotopyCategory.{0} ⥤ Type :=
  Localization.Construction.lift (componentsFrom E) (isInvertedBy_componentsFrom E)

/-- The functor on `ho S` on a map of spectra. -/
theorem componentsHo_map (f : Y ⟶ Y') :
    (componentsHo E).map (toHomotopyCategory.map f) = (componentsFrom E).map f :=
  (Functor.congr_hom
    (Localization.Construction.fac (componentsFrom E) (isInvertedBy_componentsFrom E)) f).trans
      ((Category.id_comp _).trans (Category.comp_id _))

/-- The components of the maps out of `E` into the stabilisation of a spectrum. -/
abbrev Components (E : SSet.Spectrum.{0}) (Y : SequentialSpectrum.{0}) : Type :=
  SSet.π₀ (coherentMapsSpace E (simplicialStabilisation.obj Y))

/-- The action of a morphism of `ho S` on components. -/
def act (φ : HomotopyClasses Y Y') (c : Components E Y) : Components E Y' :=
  (componentsHo E).map φ c

/-- A composite acts by the composite. -/
theorem act_comp {Z : SequentialSpectrum.{0}} (φ : HomotopyClasses Y Y')
    (ψ : HomotopyClasses Y' Z) (c : Components E Y) : act (φ ≫ ψ) c = act ψ (act φ c) :=
  Functor.map_comp_apply (componentsHo E) φ ψ c

/-- The identity acts by the identity. -/
theorem act_id (c : Components E Y) : act (𝟙 _) c = c :=
  ConcreteCategory.congr_hom ((componentsHo E).map_id (toHomotopyCategory.obj Y)) c

/-- A map of spectra acts by composition. -/
theorem act_map (f : Y ⟶ Y') (c : Components E Y) :
    act (toHomotopyCategory.map f) c = SSet.mapπ₀ (map E (simplicialStabilisation.map f)) c :=
  ConcreteCategory.congr_hom (componentsHo_map f) c

/-- Restriction of components, natural on `ho S`. -/
def componentsRestrict (h : E ⟶ E') : componentsHo E' ⟶ componentsHo E :=
  Localization.Construction.natTransExtension
    { app := fun Y => ↾(SSet.mapπ₀ (restriction h (simplicialStabilisation.obj Y)) :
        Components E' Y → Components E Y)
      naturality := fun Y Y' f => ConcreteCategory.hom_ext _ _ fun (c : Components E' Y) => by
        change SSet.mapπ₀ (restriction h _) (act (toHomotopyCategory.map f) c) =
          act (toHomotopyCategory.map f) (SSet.mapπ₀ (restriction h _) c)
        rw [act_map, act_map, ← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, restriction_map] }

/-- Restriction commutes with the action of a morphism of `ho S`. -/
theorem act_mapπ₀_restriction (h : E ⟶ E') (φ : HomotopyClasses Y Y') (c : Components E' Y) :
    act φ (SSet.mapπ₀ (restriction h _) c) = SSet.mapπ₀ (restriction h _) (act φ c) :=
  (ConcreteCategory.congr_hom ((componentsRestrict h).naturality φ) c).symm

/-- The universal component: the unit into the stabilised realisation. -/
def universalComponent (E : SSet.Spectrum.{0}) :
    Components E (spectrumRealisation.obj E) :=
  SSet.π₀.mk (ofHom (realisationUnit.app E ≫
    simplicialStabilisationUnit.app (spectrumRealisation.obj E)))

/-- The realisation of a map moves the universal component to the restricted one. -/
theorem act_universalComponent (g : E ⟶ E') :
    act (realisationHo.map g) (universalComponent E) =
      SSet.mapπ₀ (restriction g _) (universalComponent E') := by
  refine (act_map (spectrumRealisation.map g) _).trans ?_
  refine congrArg SSet.π₀.mk ?_
  refine (postcomp_ofHom _ _).trans (Eq.trans (congrArg ofHom ?_) (source_ofHom _ _).symm)
  rw [Category.assoc, ← simplicialStabilisationUnit.naturality (spectrumRealisation.map g)]
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (realisationUnit.naturality g).symm

/-- The map of the universal component is the identity. -/
theorem homotopyMap_universalComponent (E : SSet.Spectrum.{0}) :
    homotopyMap (universalComponent E) = 𝟙 _ := by
  rw [universalComponent, homotopyMap_ofHom, Functor.map_comp_assoc, fromStabilised,
    IsIso.hom_inv_id_assoc]
  exact ((toHomotopyCategory.map_comp _ _).symm.trans (congrArg toHomotopyCategory.map
    (realisationAdjunction.left_triangle_components E))).trans (toHomotopyCategory.map_id _)

/-- The map `|LY| ⟶ Y` takes the universal component of `LY` to the component of its identity. -/
theorem act_fromStabilised (Y : SequentialSpectrum.{0}) :
    act (fromStabilised Y)
        (universalComponent (simplicialStabilisation.obj Y)) =
      SSet.π₀.mk (ofHom (𝟙 (simplicialStabilisation.obj Y))) := by
  let η := realisationUnit.app (singularSpectrum.obj Y)
  let z : Components (simplicialStabilisation.obj Y)
      (spectrumRealisation.obj (singularSpectrum.obj Y)) :=
    SSet.π₀.mk (ofHom (SimplicialStabilisation.functor.map η))
  have h₁ : act (realisationHo.map (simplicialStabilisationUnit.app Y)) z =
      universalComponent (simplicialStabilisation.obj Y) := by
    refine (act_map _ _).trans (congrArg SSet.π₀.mk ?_)
    refine (postcomp_ofHom _ _).trans (congrArg ofHom ?_)
    refine (SimplicialStabilisation.functor.map_comp _ _).symm.trans ?_
    refine (congrArg SimplicialStabilisation.functor.map
      (realisationUnit.naturality (simplicialStabilisationUnit.app Y)).symm).trans ?_
    refine (SimplicialStabilisation.functor.map_comp _ _).trans ?_
    refine (congrArg (· ≫ _)
      (SimplicialStabilisation.map_unit (X := singularSpectrum.obj Y))).trans ?_
    exact (SimplicialStabilisation.unitNat.naturality
      (realisationUnit.app (simplicialStabilisation.obj Y))).symm
  rw [fromStabilised, act_comp, ← h₁, ← act_comp _ (inv _), IsIso.hom_inv_id, act_id]
  refine (act_map _ _).trans (congrArg SSet.π₀.mk ?_)
  refine (postcomp_ofHom _ _).trans (congrArg ofHom ?_)
  refine (SimplicialStabilisation.functor.map_comp _ _).symm.trans ?_
  exact (congrArg SimplicialStabilisation.functor.map
    (realisationAdjunction.right_triangle_components Y)).trans
      (SimplicialStabilisation.functor.map_id _)

/-- The map of a component takes the universal component to it. -/
theorem act_homotopyMap
    (c : SSet.π₀ (coherentMapsSpace E (simplicialStabilisation.obj Y))) :
    act (homotopyMap c) (universalComponent E) = c := by
  induction c with | mk v =>
  let W := strictSpectrum (simplicialStabilisation.obj Y)
  let u := strictUnit (simplicialStabilisation.obj Y)
  have key : act (inv (realisationHo.map u) ≫ fromStabilised Y)
      (universalComponent W) = SSet.π₀.mk (evalFamily (simplicialStabilisation.obj Y)) := by
    refine (bijective_mapπ₀_restriction u
      (isWeakEquivalence_strictUnit (kanComplex_simplicialStabilisation Y))
      (kanComplex_simplicialStabilisation Y)).1 ?_
    rw [← act_mapπ₀_restriction, ← act_universalComponent,
      ← act_comp, IsIso.hom_inv_id_assoc, act_fromStabilised]
    exact congrArg SSet.π₀.mk (source_strictUnit _).symm
  refine (congrArg (act · (universalComponent E)) (SSet.π₀.lift_mk _ _ _)).trans ?_
  rw [vertexHomotopyMap, act_comp, act_universalComponent, act_mapπ₀_restriction, key]
  exact congrArg SSet.π₀.mk (source_strictify v)

/-- **Components of the space of maps `E → LY` are the maps `|E| → Y` of `ho S`.** -/
theorem bijective_homotopyMap (E : SSet.Spectrum.{0}) (Y : SequentialSpectrum.{0}) :
    Function.Bijective (homotopyMap (E := E) (Y := Y)) :=
  Localization.Construction.bijective_of_corepresents weakEquivalences (componentsHo E)
    (spectrumRealisation.obj E) (universalComponent E) (fun _ c => homotopyMap c)
    (fun _ _ f c => ((congrArg homotopyMap (act_map f c)).trans (homotopyMap_map f c)).symm)
    (homotopyMap_universalComponent E) (fun _ c => act_homotopyMap c) Y

end coherentMapsSpace

end CobordismProgram
