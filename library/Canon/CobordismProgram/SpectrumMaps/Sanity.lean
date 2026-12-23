import Canon.CobordismProgram.SpectrumMaps
import Canon.CobordismProgram.SpectrumRealisation.Sanity
import Canon.CobordismProgram.SpectrumStabilisation.Sanity
import Canon.Lemmas.CobordismProgram.SpectrumMaps.HomotopyCategory
import Canon.Lemmas.CobordismProgram.SpectrumMaps.TargetInvariance
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.UnitEquivalence
import Canon.Lemmas.FurtherTheory.SphereShiftNatural
import Canon.Lemmas.StableHomotopy.NegativeStems
import Canon.Lemmas.StableHomotopy.SphereShiftClasses
import Canon.Lemmas.StableHomotopy.StableHopf

/-!
# Tests of the spaces of maps of spectra

* Maps of spectra give vertices, on which maps of targets and of sources act by composition.
* The target is an Ω-spectrum of Kan complexes, so the space of maps is a Kan complex, and a level
  equivalence of the sources does not change it.
* Weak equivalences of either spectrum are bijective on components, those of targets are weak
  equivalences of the spaces, and for an Ω-spectrum target the space has the homotopy type of the
  space of maps into the target itself.
* Only the stable part of the target is seen: the space is a point into a spectrum concentrated
  in the level `0`, and has edges with different ends into two indiscrete points.
* There is more than strict maps: a vertex out of two points in the level `0` is given by no map
  of spectra into `LY`, its homotopy being what carries it.
* The components are the morphisms `[X, Y]` of the stable homotopy category, naturally in both
  spectra; so out of the suspended and looped sphere spectra they are the groups `π_k Y`, and
  those of the maps of the sphere spectrum to itself are the integers, the identity being `1`;
  maps of targets act on them as on stable homotopy.
* Maps of sources and of targets act on the simplices of every degree by composition, levels and
  homotopies alike, and the comparison with (6.9) at the target itself respects both actions.
* The target `LY` is an Ω-spectrum replacement of `Y`.
* The values of the functor out of the looped sphere spectra into the sphere spectrum have one
  component.
* The universal property (6.7) holds: homotopy classes of maps from `P` into the space of maps
  are the maps out of `X ∧ P₊` in the stable homotopy category.
-/

namespace CobordismProgram

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open scoped unitInterval
open IndiscreteSpectrum (indiscrete bumpEdge bumpEdge_ends_ne)
open SpectrumRealisationSanity (atZero ofHom_map_injective)

universe u

namespace SpectrumMapsSanity

/-- The vertex of the space of maps that a map of spectra of spaces gives. -/
noncomputable def vertexOf {X Y : SequentialSpectrum.{u}} (f : X ⟶ Y) :
    (spectrumMaps X Y) _⦋0⦌ :=
  coherentMapsSpace.ofHom
    (singularSpectrum.map f ≫ simplicialStabilisationUnit.app Y)

/-- Postcomposition acts on the vertices of maps of spectra by composition. -/
theorem spectrumMapsFunctor_map_vertexOf {X Y Y' : SequentialSpectrum.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Y') :
    ((spectrumMapsFunctor.obj (op X)).map g).app (op ⦋0⦌) (vertexOf f) = vertexOf (f ≫ g) := by
  refine (SpectrumMappingSpaceSanity.map_ofHom _ _).trans
    (congrArg coherentMapsSpace.ofHom ?_)
  change (singularSpectrum.map f ≫ simplicialStabilisationUnit.app Y) ≫
      simplicialStabilisation.map g = _
  rw [Category.assoc, Functor.map_comp]
  erw [Category.assoc]
  exact congrArg (singularSpectrum.map f ≫ ·)
    (simplicialStabilisationUnit.naturality g).symm

/-- The levels of the stabilised singular complex are Kan complexes. -/
theorem kanComplex_stabilised (Y : SequentialSpectrum.{0}) (n : ℕ) :
    SSet.KanComplex ((simplicialStabilisation.obj Y).X n) :=
  SimplicialStabilisation.kanComplex _
    (fun m => TopCat.kanComplex_toSSet_obj (TopCat.of (Y.space m))) n

/-- The space of maps of sequential spectra is a Kan complex. -/
theorem kanComplex_spectrumMaps (X Y : SequentialSpectrum.{0}) :
    SSet.KanComplex (spectrumMaps X Y) :=
  coherentMapsSpace.kanComplex (kanComplex_stabilised Y) _

/-- A map of spectra that is a weak equivalence on singular complexes at every level gives a
weak equivalence of the spaces of maps out of its source and its target, into every spectrum. -/
theorem isWeakEquivalence_restriction_spectrumMaps {X X' : SequentialSpectrum.{0}} (f : X ⟶ X')
    (hf : ∀ n, HigherCat.IsWeakEquivalence
      (TopCat.toSSet.map (TopCat.ofHom (f.app n)))) (Y : SequentialSpectrum.{0}) :
    HigherCat.IsWeakEquivalence ((spectrumMapsFunctor.map f.op).app Y) :=
  coherentMapsSpace.isWeakEquivalence_restriction _ hf (kanComplex_stabilised Y)

/-- Two spaces concentrated in the level `0` have, up to stabilisation, no maps but the zero
one, although the singular complexes have many: the maps of spectra see only the stable part of
the target. -/
theorem subsingleton_spectrumMaps_atZero (X : SequentialSpectrum.{0}) (A : Type)
    [TopologicalSpace A] (x : A) (k : SimplexCategoryᵒᵖ) :
    Subsingleton ((spectrumMaps X (atZero A x)).obj k) := by
  have hA : ∀ n, Subsingleton ((atZero A x).space (n + 1)) := fun n => ⟨fun a b => Subtype.ext
    ((a.2.resolve_left (Nat.succ_ne_zero n)).trans (b.2.resolve_left (Nat.succ_ne_zero n)).symm)⟩
  exact ⟨fun f g => CoherentSpectrumMap.ext
    (funext fun n => SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun p =>
      (SpectrumStabilisationSanity.subsingleton_stabilisation hA n l).elim _ _)
    (funext fun n => SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun p =>
      (SpectrumStabilisationSanity.subsingleton_stabilisation hA (n + 1) l).elim _ _)⟩

/-- The adjoint structure maps of the target of the maps are isomorphisms: it is an Ω-spectrum. -/
theorem isIso_adjointStructureMap_stabilised (Y : SequentialSpectrum.{0}) (n : ℕ) :
    IsIso ((simplicialStabilisation.obj Y).adjointStructureMap n) :=
  SimplicialStabilisation.isIso_adjointStructureMap _ n

/-- The space of maps from two points to two indiscrete points has edges with different ends. -/
theorem exists_edge_spectrumMaps :
    ∃ e : (spectrumMaps (atZero Bool false) indiscrete) _⦋1⦌,
      (spectrumMaps (atZero Bool false) indiscrete).map (SimplexCategory.δ (0 : Fin 2)).op e ≠
        (spectrumMaps (atZero Bool false) indiscrete).map (SimplexCategory.δ (1 : Fin 2)).op e :=
  ⟨bumpEdge fun b v => if b = true ∧ v = 1 then true else false, bumpEdge_ends_ne⟩

/-- Out of a spectrum with one point in every level above the `0`-th there is one strict map into
the Ω-spectrum of a spectrum: the level `0` is sent where the loops of the base points are. -/
theorem subsingleton_hom_atZero_stabilised (A : Type) [TopologicalSpace A] (x : A)
    (Y : SequentialSpectrum.{0}) :
    Subsingleton (singularSpectrum.obj (atZero A x) ⟶ simplicialStabilisation.obj Y) := by
  refine ⟨fun f g => SSet.Spectrum.Hom.ext (funext fun n => ?_)⟩
  have hone : ∀ n k, Subsingleton (((singularSpectrum.obj (atZero A x)).X (n + 1)).obj k) :=
    fun n k => ⟨fun a b => (TopCat.toSSetObjEquiv _ k).injective (ContinuousMap.ext fun z =>
      Subtype.ext (((TopCat.toSSetObjEquiv _ k a z).2.resolve_left (Nat.succ_ne_zero n)).trans
        ((TopCat.toSSetObjEquiv _ k b z).2.resolve_left (Nat.succ_ne_zero n)).symm))⟩
  have habove : ∀ n, f.app (n + 1) = g.app (n + 1) := fun n => by
    ext k a
    rw [(hone n k).elim a (CoherentSpectrumMap.baseAt _ (n + 1) k)]
    exact (congrArg (fun w => w.app k PUnit.unit) (f.base (n + 1))).trans
      (congrArg (fun w => w.app k PUnit.unit) (g.base (n + 1))).symm
  cases n with
  | zero =>
    have := isIso_adjointStructureMap_stabilised Y 0
    refine (cancel_mono ((simplicialStabilisation.obj Y).adjointStructureMap 0)).1
      (SSet.loopLevel_hom_ext ?_)
    rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
      SimplicialStabilisation.adjointStructureMap_eval, ← f.σ, ← g.σ, habove 0]
  | succ n => exact habove n

/-- **The space is not that of strict maps**: one of its vertices from two points in the level
`0` into two indiscrete points comes from no map of spectra into the Ω-spectrum. -/
theorem exists_vertex_ne_ofHom :
    ∃ v : (spectrumMaps (atZero Bool false) indiscrete) _⦋0⦌,
      ∀ f, coherentMapsSpace.ofHom f ≠ v := by
  by_contra h
  push Not at h
  obtain ⟨e, he⟩ := exists_edge_spectrumMaps
  obtain ⟨f, hf⟩ := h ((spectrumMaps (atZero Bool false) indiscrete).map
    (SimplexCategory.δ (0 : Fin 2)).op e)
  obtain ⟨g, hg⟩ := h ((spectrumMaps (atZero Bool false) indiscrete).map
    (SimplexCategory.δ (1 : Fin 2)).op e)
  have : Subsingleton
      (singularSpectrum.obj (atZero Bool false) ⟶ (omegaStabilisation.obj indiscrete).obj) :=
    subsingleton_hom_atZero_stabilised Bool false indiscrete
  exact he (hf.symm.trans ((congrArg _ (Subsingleton.elim f g)).trans hg))

/-- Into two indiscrete points, with structure maps that keep a point, there are edges of maps
with different ends: the space of maps is neither a point nor a set. -/
theorem exists_edge_spectrumMapsFunctor :
    ∃ e : ((spectrumMapsFunctor.obj (op (atZero Bool false))).obj indiscrete) _⦋1⦌,
      ((spectrumMapsFunctor.obj (op (atZero Bool false))).obj indiscrete).map
          (SimplexCategory.δ (0 : Fin 2)).op e ≠
        ((spectrumMapsFunctor.obj (op (atZero Bool false))).obj indiscrete).map
          (SimplexCategory.δ (1 : Fin 2)).op e :=
  ⟨bumpEdge fun b v => if b = true ∧ v = 1 then true else false, bumpEdge_ends_ne⟩

/-- The functor too sees only the stable part of the target: into two points in the level `0`
its values have one simplex in each degree. -/
theorem subsingleton_spectrumMapsFunctor_atZero (X : SequentialSpectrum.{0}) (A : Type)
    [TopologicalSpace A] (x : A) (k : SimplexCategoryᵒᵖ) :
    Subsingleton (((spectrumMapsFunctor.obj (op X)).obj (atZero A x)).obj k) :=
  subsingleton_spectrumMaps_atZero X A x k

/-- The functor has the spaces of maps as values. -/
theorem spectrumMapsFunctor_obj (X Y : SequentialSpectrum.{u}) :
    (spectrumMapsFunctor.obj (op X)).obj Y = spectrumMaps X Y :=
  rfl

/-- Into a spectrum whose singular complex has injective adjoint structure maps, different maps
of spectra give different vertices of the space of maps; so they do into two indiscrete
points. -/
theorem vertexOf_injective {X Y : SequentialSpectrum.{0}}
    (hY : ∀ n, Mono ((singularSpectrum.obj Y).adjointStructureMap n)) :
    Function.Injective (vertexOf : (X ⟶ Y) → (spectrumMaps X Y) _⦋0⦌) := by
  intro f g h
  apply ofHom_map_injective X Y
  refine congrArg coherentMapsSpace.ofHom (SSet.Spectrum.Hom.ext (funext fun n => ?_))
  exact (SpectrumStabilisationSanity.mono_stabilisation_unit hY n).right_cancellation _ _
    (congrFun (congrArg SSet.Spectrum.Hom.app
      (SpectrumMappingSpaceSanity.ofHom_injective _ _ h)) n)

/-- The identity and the zero map of two indiscrete points are different vertices. -/
theorem vertexOf_id_ne_zero :
    ∃ f g : indiscrete ⟶ indiscrete, vertexOf f ≠ vertexOf g := by
  refine ⟨𝟙 _, { app := fun _ => ContinuousMap.const _ ⟨false⟩
                 app_base := fun _ => rfl
                 app_structMap := fun _ _ _ => (ite_self _).symm }, fun h => ?_⟩
  have h' := congrArg
    (fun φ : indiscrete ⟶ indiscrete => (SequentialSpectrum.Hom.app φ 0 ⟨true⟩).val)
    (vertexOf_injective IndiscreteSpectrum.mono_adjointStructureMap_indiscrete h)
  exact Bool.noConfusion (show true = false from h')

/-- Restriction along a map of sources acts on the vertices of maps of spectra by composition. -/
theorem spectrumMapsFunctor_op_map_vertexOf {X X' Y : SequentialSpectrum.{u}} (g : X ⟶ X')
    (f : X' ⟶ Y) :
    ((spectrumMapsFunctor.map g.op).app Y).app (op ⦋0⦌) (vertexOf f) = vertexOf (g ≫ f) := by
  change CoherentSpectrumMap.source (singularSpectrum.map g) (coherentMapsSpace.ofHom _) =
    coherentMapsSpace.ofHom _
  rw [Functor.map_comp]
  erw [Category.assoc]
  refine CoherentSpectrumMap.ext_apply (fun n k x z => rfl) fun n k x z e t => ?_
  exact congrArg (((singularSpectrum.map f ≫ simplicialStabilisationUnit.app Y).app (n + 1)).app k)
    (CoherentSpectrumMap.hom_σ_apply (singularSpectrum.map g) n k x e).symm

/-- **For a spectrum that is already an Ω-spectrum the space of maps is formula (6.9) at the
spectrum itself**: the canonical map of the target to its stabilisation gives an isomorphism. -/
theorem isIso_map_unit_of_isIso_adjointStructureMap (X : SequentialSpectrum.{0})
    {Y : SequentialSpectrum.{0}}
    (h : ∀ n, IsIso ((singularSpectrum.obj Y).adjointStructureMap n)) :
    ∃ φ : coherentMapsSpace (singularSpectrum.obj X) (singularSpectrum.obj Y) ⟶
        spectrumMaps X Y,
      φ = coherentMapsSpace.map _ (simplicialStabilisationUnit.app Y) ∧ IsIso φ := by
  refine ⟨_, rfl, ?_⟩
  let u := simplicialStabilisationUnit.app Y
  have hm := SpectrumStabilisationSanity.isIso_stabilisationUnit_app h
  have : IsIso u :=
    ⟨SSet.Spectrum.Hom.mk (fun m => inv (u.app m))
      (fun m => (IsIso.comp_inv_eq _).2 (u.base m).symm)
      (fun m => by
        rw [IsIso.comp_inv_eq, Category.assoc, u.σ, ← comp_whiskerRight_assoc,
          IsIso.inv_hom_id, id_whiskerRight, Category.id_comp]),
      SSet.Spectrum.Hom.ext (funext fun m => IsIso.hom_inv_id (u.app m)),
      SSet.Spectrum.Hom.ext (funext fun m => IsIso.inv_hom_id (u.app m))⟩
  exact inferInstanceAs (IsIso ((coherentMapsFunctor (singularSpectrum.obj X)).map u))

open SequentialSpectrum (toHomotopyCategory HomotopyClasses sphereSpectrum weakEquivalences)
open coherentMapsSpace (homotopyMap homotopyMap_ofHom homotopyMap_map homotopyMap_restriction
  bijective_homotopyMap realisationHo fromStabilised)

/-- The evaluation `|Sing X| ⟶ X` is invertible in the stable homotopy category. -/
theorem isIso_evaluation (X : SequentialSpectrum.{0}) :
    IsIso (toHomotopyCategory.map (realisationCounit.app X)) :=
  Localization.inverts toHomotopyCategory weakEquivalences _
    (weakEquivalences_realisationCounit X)

attribute [local instance] isIso_evaluation coherentMapsSpace.isIso_realisationHo_unit

/-- **`[X, Y] = π₀ Map(X, Y)`**, formula (6.7) at `Z = S⁰`. -/
noncomputable def homotopyClassesEquiv (X Y : SequentialSpectrum.{0}) :
    SSet.π₀ (spectrumMaps X Y) ≃ HomotopyClasses X Y :=
  (Equiv.ofBijective homotopyMap (bijective_homotopyMap (singularSpectrum.obj X) Y)).trans
    (asIso (toHomotopyCategory.map (realisationCounit.app X))).homFromEquiv

/-- It sends the component of a map of spectra to the class of the map. -/
theorem homotopyClassesEquiv_vertexOf {X Y : SequentialSpectrum.{0}} (f : X ⟶ Y) :
    homotopyClassesEquiv X Y (SSet.π₀.mk (vertexOf f)) = toHomotopyCategory.map f := by
  change inv (toHomotopyCategory.map (realisationCounit.app X)) ≫
    homotopyMap (SSet.π₀.mk (coherentMapsSpace.ofHom
      (singularSpectrum.map f ≫ simplicialStabilisationUnit.app Y))) = _
  rw [IsIso.inv_comp_eq, homotopyMap_ofHom, Functor.map_comp_assoc, fromStabilised,
    IsIso.hom_inv_id_assoc]
  exact ((toHomotopyCategory.map_comp _ _).symm.trans
    (congrArg toHomotopyCategory.map (realisationCounit.naturality f))).trans
      (toHomotopyCategory.map_comp _ _)

/-- It is natural in the target. -/
theorem homotopyClassesEquiv_map (X : SequentialSpectrum.{0}) {Y Y' : SequentialSpectrum.{0}}
    (g : Y ⟶ Y') (c : SSet.π₀ (spectrumMaps X Y)) :
    homotopyClassesEquiv X Y' (SSet.mapπ₀ ((spectrumMapsFunctor.obj (op X)).map g) c) =
      homotopyClassesEquiv X Y c ≫ toHomotopyCategory.map g :=
  (congrArg (inv (toHomotopyCategory.map (realisationCounit.app X)) ≫ ·)
    (homotopyMap_map (E := singularSpectrum.obj X) g c)).trans (Category.assoc _ _ _).symm

/-- It is natural in the source. -/
theorem homotopyClassesEquiv_op_map {X X' : SequentialSpectrum.{0}} (g : X ⟶ X')
    (Y : SequentialSpectrum.{0}) (c : SSet.π₀ (spectrumMaps X' Y)) :
    homotopyClassesEquiv X Y (SSet.mapπ₀ ((spectrumMapsFunctor.map g.op).app Y) c) =
      toHomotopyCategory.map g ≫ homotopyClassesEquiv X' Y c := by
  change inv (toHomotopyCategory.map (realisationCounit.app X)) ≫
      homotopyMap (SSet.mapπ₀ (coherentMapsSpace.restriction (singularSpectrum.map g) _) c) =
    toHomotopyCategory.map g ≫
      inv (toHomotopyCategory.map (realisationCounit.app X')) ≫ homotopyMap c
  refine (congrArg (inv (toHomotopyCategory.map (realisationCounit.app X)) ≫ ·)
    (homotopyMap_restriction (singularSpectrum.map g) c)).trans ?_
  rw [IsIso.inv_comp_eq, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ((IsIso.eq_comp_inv _).2 ?_)
  exact ((toHomotopyCategory.map_comp _ _).symm.trans
    (congrArg toHomotopyCategory.map (realisationCounit.naturality g))).trans
      (toHomotopyCategory.map_comp _ _)

/-- Two maps of spectra are in one component exactly when they are equal in `[X, Y]`. -/
theorem π₀_mk_vertexOf_eq_iff {X Y : SequentialSpectrum.{0}} (f g : X ⟶ Y) :
    SSet.π₀.mk (vertexOf f) = SSet.π₀.mk (vertexOf g) ↔
      toHomotopyCategory.map f = toHomotopyCategory.map g := by
  rw [← homotopyClassesEquiv_vertexOf f, ← homotopyClassesEquiv_vertexOf g]
  exact (homotopyClassesEquiv X Y).injective.eq_iff.symm

/-- **`Map(X, Y)` depends only on `X` and `Y` in the stable homotopy category**: weak equivalences
of either spectrum are bijective on its components. -/
theorem bijective_mapπ₀_spectrumMapsFunctor {X X' Y Y' : SequentialSpectrum.{0}} (f : X ⟶ X')
    (hf : weakEquivalences f) (g : Y ⟶ Y') (hg : weakEquivalences g) :
    Function.Bijective (SSet.mapπ₀ ((spectrumMapsFunctor.obj (op X)).map g)) ∧
      Function.Bijective (SSet.mapπ₀ ((spectrumMapsFunctor.map f.op).app Y)) := by
  have := Localization.inverts toHomotopyCategory weakEquivalences _ hf
  have := Localization.inverts toHomotopyCategory weakEquivalences _ hg
  refine ⟨((homotopyClassesEquiv X Y').comp_bijective _).1 ?_,
    ((homotopyClassesEquiv X Y).comp_bijective _).1 ?_⟩
  · exact (congrArg Function.Bijective (funext (homotopyClassesEquiv_map X g))).mpr
      ((asIso (toHomotopyCategory.map g)).homToEquiv.bijective.comp
        (homotopyClassesEquiv X Y).bijective)
  · exact (congrArg Function.Bijective (funext (homotopyClassesEquiv_op_map f Y))).mpr
      ((asIso (toHomotopyCategory.map f)).symm.homFromEquiv.bijective.comp
        (homotopyClassesEquiv X' Y).bijective)

/-- Nor does the space see an unstable part of the source: out of a spectrum concentrated in the
level `0` it has one component, whatever the level `0` and the target are. -/
theorem subsingleton_π₀_spectrumMaps_atZero_source (A : Type) [TopologicalSpace A] (x : A)
    (Y : SequentialSpectrum.{0}) : Subsingleton (SSet.π₀ (spectrumMaps (atZero A x) Y)) := by
  let P := SequentialSpectrum.pointSpectrum.{0}
  have hA : ∀ n, Subsingleton ((atZero A x).space (n + 1)) := fun n => ⟨fun a b => Subtype.ext
    ((a.2.resolve_left (Nat.succ_ne_zero n)).trans (b.2.resolve_left (Nat.succ_ne_zero n)).symm)⟩
  have hgroup : ∀ {Z : Type} [TopologicalSpace Z] [Subsingleton Z] (z : Z) (m : ℕ),
      Subsingleton (HomotopyGroup (Fin m) Z z) := fun z m => ⟨fun a b => by
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact congrArg _ (GenLoop.ext _ _ fun _ => Subsingleton.elim _ _)⟩
  have hf : weakEquivalences (SequentialSpectrum.toPointSpectrum (atZero A x)) := by
    refine SequentialSpectrum.weakEquivalences_of_bijective_of_le _ 1 fun k m _ hk _ => ?_
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have := hA j
    have := hgroup ((atZero A x).base (j + 1)) m
    have : Subsingleton (P.space (j + 1)) := inferInstanceAs (Subsingleton PUnit)
    have := hgroup (P.base (j + 1)) m
    exact ⟨fun a b _ => Subsingleton.elim a b,
      fun b => ⟨Quotient.mk _ GenLoop.const, Subsingleton.elim _ b⟩⟩
  have hP : ∀ n l, Subsingleton (((singularSpectrum.obj P).X n).obj l) := fun n l =>
    ⟨fun a b => (TopCat.toSSetObjEquiv _ l).injective
      (ContinuousMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _)⟩
  have : Subsingleton (SSet.π₀ (spectrumMaps P Y)) := ⟨fun a b => by
    induction a with | mk v =>
    induction b with | mk w =>
    refine congrArg SSet.π₀.mk
      (CoherentSpectrumMap.ext_apply (fun n l y κ => ?_) fun n l y κ d t => ?_)
    · rw [(hP n l).elim y (CoherentSpectrumMap.baseAt _ n l)]
      exact (CoherentSpectrumMap.app_base_apply v n l κ).trans
        (CoherentSpectrumMap.app_base_apply w n l κ).symm
    · rw [(hP n l).elim y (CoherentSpectrumMap.baseAt _ n l)]
      exact (CoherentSpectrumMap.homotopy_base_apply v n l κ d t).trans
        (CoherentSpectrumMap.homotopy_base_apply w n l κ d t).symm⟩
  exact @Function.Surjective.subsingleton _ _ _ this (bijective_mapπ₀_spectrumMapsFunctor _ hf (𝟙 Y)
    (SequentialSpectrum.weakEquivalences_of_isIso (𝟙 Y))).2.2

/-- **When `Y` is an Ω-spectrum, `Map(X, Y)` has the homotopy type of (6.9) at `Y` itself**: the
structure maps need only be weak equivalences. -/
theorem isWeakEquivalence_map_unit (X : SequentialSpectrum.{0}) {Y : SequentialSpectrum.{0}}
    (h : ∀ n, HigherCat.IsWeakEquivalence ((singularSpectrum.obj Y).adjointStructureMap n)) :
    ∃ φ : coherentMapsSpace (singularSpectrum.obj X) (singularSpectrum.obj Y) ⟶
        spectrumMaps X Y,
      φ = coherentMapsSpace.map _ (simplicialStabilisationUnit.app Y) ∧
        HigherCat.IsWeakEquivalence φ :=
  have hY : ∀ n, SSet.KanComplex ((singularSpectrum.obj Y).X n) :=
    fun n => TopCat.kanComplex_toSSet_obj (TopCat.of (Y.space n))
  ⟨_, rfl, coherentMapsSpace.isWeakEquivalence_map (singularSpectrum.obj X)
    (simplicialStabilisationUnit.app Y) hY (kanComplex_stabilised Y)
    (SimplicialStabilisation.isWeakEquivalence_unit _ hY h)⟩

/-- **A weak equivalence of the targets keeps the whole homotopy type of the space of maps.** -/
theorem isWeakEquivalence_spectrumMapsFunctor_target (X : SequentialSpectrum.{0})
    {Y Y' : SequentialSpectrum.{0}} (g : Y ⟶ Y') (hg : weakEquivalences g) :
    HigherCat.IsWeakEquivalence ((spectrumMapsFunctor.obj (op X)).map g) :=
  isWeakEquivalence_spectrumMapsFunctor_map X g hg

/-- **`[S^k, Y] = π_k Y`** for `k ≥ 0`: the components of the maps out of the `k`-fold suspension
of the sphere spectrum. -/
theorem nonempty_π₀_spectrumMaps_suspension_equiv (k : ℕ) (Y : SequentialSpectrum.{0}) :
    Nonempty (SSet.π₀ (spectrumMaps (SequentialSpectrum.suspension^[k] sphereSpectrum) Y) ≃
      Y.homotopyGroup k) := by
  obtain ⟨e, -⟩ :=
    SequentialSpectrum.exists_equiv_homotopyClasses_iterate_suspension_sphereSpectrum k Y
  exact ⟨(homotopyClassesEquiv _ Y).trans e⟩

/-- **`[S^{-k}, Y] = π_{-k} Y`**: the components of the maps out of the `k`-fold loop spectrum of
the sphere spectrum. -/
theorem nonempty_π₀_spectrumMaps_loop_equiv (k : ℕ) (Y : SequentialSpectrum.{0}) :
    Nonempty (SSet.π₀ (spectrumMaps (SequentialSpectrum.loop^[k] sphereSpectrum) Y) ≃
      Y.homotopyGroup (-(k : ℤ))) := by
  obtain ⟨e, -⟩ :=
    SequentialSpectrum.exists_equiv_homotopyClasses_iterate_loop_sphereSpectrum k Y
  exact ⟨(homotopyClassesEquiv _ Y).trans e⟩

/-- **`[S^k, Y] = π_k Y` naturally in `Y`, in both signs of `k`**: a map of targets acts on the
components as on the stable homotopy groups. -/
theorem exists_natural_π₀_spectrumMapsFunctor_sphere (k : ℕ) :
    (∃ e : ∀ Y, SSet.π₀ (spectrumMaps (SequentialSpectrum.suspension^[k] sphereSpectrum) Y) ≃
        Y.homotopyGroup k,
      ∀ (Y Y' : SequentialSpectrum.{0}) (g : Y ⟶ Y') (c : SSet.π₀ (spectrumMaps
          (SequentialSpectrum.suspension^[k] sphereSpectrum) Y)),
        e Y' (SSet.mapπ₀ ((spectrumMapsFunctor.obj
            (op (SequentialSpectrum.suspension^[k] sphereSpectrum))).map g) c) =
          g.homotopyGroupMap k (e Y c)) ∧
      ∃ e : ∀ Y, SSet.π₀ (spectrumMaps (SequentialSpectrum.loop^[k] sphereSpectrum) Y) ≃
          Y.homotopyGroup (-(k : ℤ)),
        ∀ (Y Y' : SequentialSpectrum.{0}) (g : Y ⟶ Y') (c : SSet.π₀ (spectrumMaps
            (SequentialSpectrum.loop^[k] sphereSpectrum) Y)),
          e Y' (SSet.mapπ₀ ((spectrumMapsFunctor.obj
              (op (SequentialSpectrum.loop^[k] sphereSpectrum))).map g) c) =
            g.homotopyGroupMap (-(k : ℤ)) (e Y c) := by
  obtain ⟨p, hp⟩ :=
    FurtherTheory.exists_natural_equiv_homotopyClasses_suspension_sphere.{0} k
  obtain ⟨q, hq⟩ := FurtherTheory.exists_natural_equiv_homotopyClasses_loop_sphere.{0} k
  exact ⟨⟨fun Y => (homotopyClassesEquiv _ Y).trans (p Y), fun Y Y' g c =>
      (congrArg (p Y') (homotopyClassesEquiv_map _ g c)).trans (hp g _)⟩,
    fun Y => (homotopyClassesEquiv _ Y).trans (q Y), fun Y Y' g c =>
      (congrArg (q Y') (homotopyClassesEquiv_map _ g c)).trans (hq g _)⟩

/-- The components of the maps out of the sphere spectrum are `π₀ Y`, naturally: a map goes to
the image of the fundamental class. -/
noncomputable def π₀SphereEquiv (Y : SequentialSpectrum.{0}) :
    SSet.π₀ (spectrumMaps sphereSpectrum Y) ≃ Y.homotopyGroup 0 :=
  (homotopyClassesEquiv sphereSpectrum Y).trans (SequentialSpectrum.sphereHomotopyClassesEquiv Y)

/-- The value on maps of spectra, and naturality. -/
theorem π₀SphereEquiv_natural {Y Y' : SequentialSpectrum.{0}} (g : Y ⟶ Y')
    (f : sphereSpectrum.{0} ⟶ Y) (c : SSet.π₀ (spectrumMaps sphereSpectrum Y)) :
    π₀SphereEquiv Y (SSet.π₀.mk (vertexOf f)) =
        f.homotopyGroupMap 0 SequentialSpectrum.sphereUnit ∧
      π₀SphereEquiv Y' (SSet.mapπ₀ ((spectrumMapsFunctor.obj (op sphereSpectrum)).map g) c) =
        g.homotopyGroupMap 0 (π₀SphereEquiv Y c) :=
  ⟨(congrArg (SequentialSpectrum.sphereHomotopyClassesEquiv Y)
      (homotopyClassesEquiv_vertexOf f)).trans
      (SequentialSpectrum.sphereHomotopyClassesEquiv_map f),
    (congrArg (SequentialSpectrum.sphereHomotopyClassesEquiv Y')
      (homotopyClassesEquiv_map sphereSpectrum g c)).trans
        (SequentialSpectrum.sphereHomotopyClassesEquiv_comp _ g)⟩

/-- **The maps of the sphere spectrum to itself have a component for each integer**, the identity
being the integer `1`. -/
theorem exists_π₀_spectrumMaps_sphere_equiv_int :
    ∃ e : SSet.π₀ (spectrumMaps sphereSpectrum.{0} sphereSpectrum) ≃ ℤ,
      e (SSet.π₀.mk (vertexOf (𝟙 sphereSpectrum))) = 1 := by
  refine ⟨(π₀SphereEquiv _).trans
    (Equiv.ofBijective _ SequentialSpectrum.bijective_zpow_sphereUnit).symm, ?_⟩
  rw [Equiv.trans_apply, Equiv.symm_apply_eq]
  refine (π₀SphereEquiv_natural (𝟙 _) (𝟙 _) (SSet.π₀.mk (vertexOf (𝟙 _)))).1.trans ?_
  exact (SequentialSpectrum.Hom.homotopyGroupMap_id 0 _).trans (zpow_one _).symm

/-- Maps of negative degree from the sphere spectrum to itself have one component. -/
theorem subsingleton_π₀_spectrumMaps_loop_sphere {k : ℕ} (hk : 0 < k) :
    Subsingleton (SSet.π₀ (spectrumMaps (SequentialSpectrum.loop^[k] sphereSpectrum.{0})
      sphereSpectrum)) := by
  have := SequentialSpectrum.subsingleton_homotopyGroup_sphereSpectrum_of_neg.{0} (-(k : ℤ))
    (by omega)
  exact (nonempty_π₀_spectrumMaps_loop_equiv k sphereSpectrum).some.subsingleton

/-- The values of the functor in negative degree: out of a loop spectrum of the sphere spectrum
into the sphere spectrum there is one component. -/
theorem subsingleton_π₀_spectrumMapsFunctor_loop_sphere {k : ℕ} (hk : 0 < k) :
    Subsingleton (SSet.π₀ ((spectrumMapsFunctor.obj
      (op (SequentialSpectrum.loop^[k] sphereSpectrum.{0}))).obj sphereSpectrum)) :=
  subsingleton_π₀_spectrumMaps_loop_sphere hk

/-- **The universal property (6.7)**: homotopy classes of maps from `P` to `Map(X, Y)` are the
maps `X ∧ P₊ ⟶ Y` of the stable homotopy category, naturally in `P`, `X` and `Y`, the singular
complex standing for a CW replacement of `X`. -/
theorem exists_natural_equiv_smash :
    ∃ e : ∀ (P : SSet.{0}) (X Y : SequentialSpectrum.{0}),
      HigherCat.HomotopyClass P (spectrumMaps X Y) ≃ HomotopyClasses
        (spectrumRealisation.obj (SpectrumSmash.obj (singularSpectrum.obj X) P)) Y,
      (∀ {P P' : SSet.{0}} {X X' Y : SequentialSpectrum.{0}} (ψ : P ⟶ P') (f : X ⟶ X')
        (c : HigherCat.HomotopyClass P' (spectrumMaps X' Y)),
        e P X Y (HigherCat.HomotopyClass.postcomp P ((spectrumMapsFunctor.map f.op).app Y)
            (HigherCat.HomotopyClass.precomp ψ _ c)) =
          realisationHo.map (SpectrumSmash.map (singularSpectrum.map f) ψ) ≫ e P' X' Y c) ∧
      ∀ {P : SSet.{0}} {X Y Y' : SequentialSpectrum.{0}} (g : Y ⟶ Y')
        (c : HigherCat.HomotopyClass P (spectrumMaps X Y)),
        e P X Y' (HigherCat.HomotopyClass.postcomp P ((spectrumMapsFunctor.obj (op X)).map g) c) =
          e P X Y c ≫ toHomotopyCategory.map g :=
  ⟨fun _ _ _ => SpectrumSmash.mapsEquiv,
    fun ψ f c => SpectrumSmash.mapsEquiv_restriction f ψ c,
    fun g c => SpectrumSmash.mapsEquiv_postcomp g c⟩

/-- At the point the smash product of (6.7) is the spectrum again. -/
theorem nonempty_iso_smash_point (E : SSet.Spectrum.{u}) :
    Nonempty (SpectrumSmash.obj E Δ[0] ≅ E) := by
  have hsub : ∀ k, Subsingleton ((Δ[0] : SSet.{u}).obj k) := fun k =>
    ⟨fun a b => SSet.stdSimplex.objEquiv.injective
      (Subsingleton.elim (α := k.unop ⟶ ⦋0⦌) _ _)⟩
  let out : ∀ n k, Quot (SpectrumSmash.Rel E Δ[0] n k) → (E.X n).obj k := fun n k =>
    Quot.lift (Sum.elim Prod.fst fun _ => CoherentSpectrumMap.baseAt E n k) fun _ _ h => by
      obtain ⟨_, rfl, rfl⟩ := h
      rfl
  let fwd : SpectrumSmash.obj E Δ[0] ⟶ E := SSet.Spectrum.Hom.mk
    (fun n => { app := fun k => ↾out n k
                naturality := fun k l θ => by
                  ext ⟨⟨x, _⟩ | _⟩
                  · rfl
                  · exact (SpectrumSmash.baseAt_map E n θ).symm })
    (fun _ => rfl)
    (fun n => by
      ext k ⟨⟨a⟩, e⟩
      rcases a with _ | _
      · rfl
      · exact (CoherentSpectrumMap.σ_base_apply E n k e).symm)
  let bwd : E ⟶ SpectrumSmash.obj E Δ[0] := SSet.Spectrum.Hom.mk
    (fun n => lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ SpectrumSmash.incl E Δ[0] n)
    (fun n => by
      ext k ⟨⟩
      exact Quot.sound ⟨_, rfl, rfl⟩)
    (fun n => by
      ext k ⟨x, e⟩
      exact congrArg (fun y => Quot.mk _ (Sum.inl (_, y))) ((hsub k).elim _ _))
  refine ⟨⟨fwd, bwd, SSet.Spectrum.Hom.ext (funext fun n => ?_),
    SSet.Spectrum.Hom.ext (funext fun n => rfl)⟩⟩
  ext k ⟨⟨x, y⟩ | a⟩
  · exact congrArg (fun z => Quot.mk _ (Sum.inl (x, z))) ((hsub k).elim _ _)
  · exact Quot.sound ⟨_, rfl, rfl⟩

/-- **Maps act on all simplices by composition**, on the levels and on the homotopies: a map of
sources before, a map of targets, carried to the Ω-spectra, after. -/
theorem spectrumMapsFunctor_map_simplex {X X' Y Y' : SequentialSpectrum.{0}} (g : X ⟶ X')
    (h : Y ⟶ Y') (k : SimplexCategoryᵒᵖ) (c : (spectrumMaps X' Y).obj k) (n : ℕ) :
    (CoherentSpectrumMap.app (((spectrumMapsFunctor.map g.op).app Y).app k c) n =
        (singularSpectrum.map g).app n ▷ _ ≫ CoherentSpectrumMap.app c n ∧
      CoherentSpectrumMap.homotopy (((spectrumMapsFunctor.map g.op).app Y).app k c) n =
        (singularSpectrum.map g).app n ▷ _ ▷ Δ[1] ▷ Δ[1] ≫ CoherentSpectrumMap.homotopy c n) ∧
    CoherentSpectrumMap.app (((spectrumMapsFunctor.obj (op X')).map h).app k c) n =
        CoherentSpectrumMap.app c n ≫ (simplicialStabilisation.map h).app n ∧
      CoherentSpectrumMap.homotopy (((spectrumMapsFunctor.obj (op X')).map h).app k c) n =
        CoherentSpectrumMap.homotopy c n ≫ (simplicialStabilisation.map h).app (n + 1) :=
  ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- **The comparison with (6.9) at the target itself is natural in both spectra**, it keeps the
vertices of maps of spectra, and for an Ω-spectrum target it is a weak equivalence: there the
functor is (6.9) with composition on either side. -/
theorem exists_natural_comparison :
    ∃ φ : ∀ X Y : SequentialSpectrum.{0},
        coherentMapsSpace (singularSpectrum.obj X) (singularSpectrum.obj Y) ⟶
          (spectrumMapsFunctor.obj (op X)).obj Y,
      (∀ (X Y : SequentialSpectrum.{0}) (f : X ⟶ Y), (φ X Y).app (op ⦋0⦌)
          (coherentMapsSpace.ofHom (singularSpectrum.map f)) = vertexOf f) ∧
      (∀ (X X' Y : SequentialSpectrum.{0}) (g : X ⟶ X'),
          coherentMapsSpace.restriction (singularSpectrum.map g) _ ≫ φ X Y =
            φ X' Y ≫ (spectrumMapsFunctor.map g.op).app Y) ∧
      (∀ (X Y Y' : SequentialSpectrum.{0}) (h : Y ⟶ Y'),
          coherentMapsSpace.map _ (singularSpectrum.map h) ≫ φ X Y' =
            φ X Y ≫ (spectrumMapsFunctor.obj (op X)).map h) ∧
      ∀ X Y : SequentialSpectrum.{0}, (∀ n, HigherCat.IsWeakEquivalence
          ((singularSpectrum.obj Y).adjointStructureMap n)) →
        HigherCat.IsWeakEquivalence (φ X Y) := by
  refine ⟨fun X Y => coherentMapsSpace.map _ (simplicialStabilisationUnit.app Y),
    fun X Y f => SpectrumMappingSpaceSanity.map_ofHom _ _,
    fun X X' Y g => coherentMapsSpace.restriction_map _ _, fun X Y Y' h => ?_, fun X Y hY => ?_⟩
  · change (coherentMapsFunctor (singularSpectrum.obj X)).map _ ≫
        (coherentMapsFunctor (singularSpectrum.obj X)).map _ =
      (coherentMapsFunctor (singularSpectrum.obj X)).map _ ≫
        (coherentMapsFunctor (singularSpectrum.obj X)).map (simplicialStabilisation.map h)
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (simplicialStabilisationUnit.naturality h)
  · obtain ⟨ψ, rfl, hψ⟩ := isWeakEquivalence_map_unit X hY
    exact hψ

/-- **The target is an Ω-spectrum replacement**: `LY` has Kan levels and invertible adjoint
structure maps, and the map of `Y` to it is a weak equivalence of spectra. -/
theorem stabilised_isReplacement (Y : SequentialSpectrum.{0}) :
    (∀ n, SSet.KanComplex ((simplicialStabilisation.obj Y).X n)) ∧
      (∀ n, IsIso ((simplicialStabilisation.obj Y).adjointStructureMap n)) ∧
      SequentialSpectrum.weakEquivalences
        (spectrumRealisation.map (simplicialStabilisationUnit.app Y)) :=
  ⟨kanComplex_stabilised Y, isIso_adjointStructureMap_stabilised Y,
    weakEquivalences_spectrumRealisation_map_unit _
      (fun n => TopCat.kanComplex_toSSet_obj (TopCat.of (Y.space n)))⟩

end SpectrumMapsSanity

end CobordismProgram
