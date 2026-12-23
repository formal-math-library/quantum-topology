import Canon.Bridge.Proofs.InfinityCat.KanExtensions.MappingUnit
import Canon.Lemmas.DerivedGeometry.DGModule.DiscreteColimits
import Canon.Lemmas.DerivedGeometry.DGModule.StrictModelsComparison
import Canon.Lemmas.DerivedGeometry.RanContractible.Proofs.ModuleNerveMap
import Canon.Lemmas.InfinityCat.CoherentBottomMap
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityCat.OfOrderFunctorComp
import Canon.Lemmas.InfinityCat.RelativeNerveKanFibration
import Canon.Lemmas.InfinityCat.SectionArrowsFibre

/-!
# The maps between strict base changes compute the arrows between their sections

Over an object of the family the arrows between the sections of the base changes of two modules
are the space of maps over the algebra there, and the comparison from the strict maps is the
mapping unit of its coherent nerve.  So it is a weak equivalence on every fibre and on the spaces
of sections.

## Main results

* `DerivedGeometry.StrictModels.isWeakEquivalence_fibre_comparison`
* `DerivedGeometry.StrictModels.isWeakEquivalence_postcomp_comparison`
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory Limits
  CartesianMonoidalCategory SSet.modelCategoryQuillen

noncomputable section

namespace DerivedGeometry.StrictModels

open CoherentNerve (vertexOf StrictArrows mapOfEnriched)
open InfinityCat (sectionArrows mapSpaceEval)
open InfinityCat.Monadicity (valueIncl objVertex)
open RanContractible (moduleNerveMap_proj exists_lift_moduleNerveMap mono_moduleNerveMap)

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {J : Type (u + 1)} [SmallCategory J]
  {A : J ⥤ SemifreeAlgebraMaps k}
  (φ : (Functor.const J).obj R ⟶ A ⋙ inducedFunctor _) (M N : SemifreeModule R.obj)

/-- The value of a section at an object is the base change to the algebra there. -/
theorem strictSection_app_objVertex (i : J) :
    (strictSection φ M).app _ (objVertex i) = (moduleNerveMap (A.obj i)).app _
      (vertexOf (C := (semifreeModules (A.obj i)).Obj) (moduleAt φ M i)) :=
  (CoherentNerve.nerveToCoherent_objVertex _ i).trans
    (CoherentNerve.mapOfEnriched_vertexOf (semifreeModulesIncl (A.obj i)) _).symm

/-- The diagram of maps consists of Kan complexes. -/
theorem kanComplex_valueDiagram (i : J) : SSet.KanComplex ((valueDiagram φ M N).obj i) :=
  (SSet.Ulift.kanComplex_iff _).2 DGModule.kanComplex_mapSpace

/-- **The arrows between the sections over an object are the maps over the algebra there.** -/
theorem exists_fibre_arrows_iso (i : J) :
    ∃ κ : SSet.mapSpace (SimplicialNerve (semifreeModules (A.obj i)).Obj)
        (vertexOf (moduleAt φ M i)) (vertexOf (moduleAt φ N i)) ⟶
      Limits.pullback (sectionArrows.proj (moduleFamilyProj k) (strictSection φ M)
        (strictSection φ N)) (SSet.const (X := Δ[0]) (objVertex i)),
      IsIso κ ∧ ∀ {L : SSet.{u + 1}} (χ : L ⟶ _),
        sectionArrows.arrow (χ ≫ κ ≫ Limits.pullback.fst _ _) =
          (β_ _ _).hom ≫ InfinityCat.MapSpace.family χ ≫ moduleNerveMap (A.obj i) := by
  have hp : moduleNerveMap (A.obj i) ≫ moduleFamilyProj k =
      SSet.const ((moduleFamilyProj k).app _ ((strictSection φ M).app _ (objVertex i))) := by
    rw [strictSection_app_objVertex, moduleNerveMap_proj]
    exact congrArg SSet.const ((congr($(congr($(moduleNerveMap_proj (A.obj i)).app
      (op ⦋0⦌))) (vertexOf (C := (semifreeModules (A.obj i)).Obj)
        (moduleAt φ M i)))).trans (SSet.const_app_vertex _ _)).symm
  refine sectionArrows.exists_mapSpace_iso_fibre _ _ _ _ (strictSection_app_objVertex φ M i)
    (strictSection_app_objVertex φ N i) hp fun g hg => ?_
  have hc := hg.trans (congrArg SSet.const (congr($(congr($(moduleNerveMap_proj
    (A.obj i)).app (op ⦋0⦌))) (vertexOf (C := (semifreeModules (A.obj i)).Obj)
      (moduleAt φ M i))) ▸
        congrArg ((moduleFamilyProj k).app _) (strictSection_app_objVertex φ M i)))
  refine exists_lift_moduleNerveMap _ g ?_ ?_
  · have := congrArg (· ≫ fst _ _) hc
    simp only [moduleFamilyProj, Category.assoc, lift_fst, SSet.const_comp] at this
    exact this.trans (congrArg SSet.const rfl)
  · have := congrArg (· ≫ snd _ _) hc
    simp only [moduleFamilyProj, Category.assoc, lift_snd, SSet.const_comp] at this
    exact this.trans (congrArg SSet.const rfl)

/-- The maps over one algebra, in the universe of the coherent nerve. -/
abbrev mapsToLiftedHom (i : J) :
    (valueDiagram φ M N).obj i ⟶
      CoherentNerve.liftedHom (C := (semifreeModules (A.obj i)).Obj)
        (moduleAt φ M i) (moduleAt φ N i) :=
  SSet.uliftFunctor.{u + 1, u}.map
    (mapSpaceIso (R := A.obj i) (moduleAt φ M i) (moduleAt φ N i)).inv

theorem isIso_mapsToLiftedHom (i : J) : IsIso (mapsToLiftedHom φ M N i) :=
  (SSet.uliftFunctor.{u + 1, u}.mapIso
    (mapSpaceIso (R := A.obj i) (moduleAt φ M i) (moduleAt φ N i)).symm).isIso_hom

variable {φ M N} {m : Export.relativeNerve (valueDiagram φ M N) ⟶
    sectionArrows (moduleFamilyProj k) (strictSection φ M) (strictSection φ N)}
  (hm : m ≫ sectionArrows.proj _ _ _ = Export.relativeNerve.proj _)
  (hm' : sectionArrows.arrow m = (valueArrows φ M N).cylinder)

include hm' in
/-- **On the fibre over an object the comparison is a mapping unit.** -/
theorem arrow_valueIncl_comp (i : J)
    (ν : CoherentNerve.liftedHom (C := (semifreeModules (A.obj i)).Obj)
        (moduleAt φ M i) (moduleAt φ N i) ⟶
      SSet.mapSpace (SimplicialNerve (semifreeModules (A.obj i)).Obj)
        (vertexOf (moduleAt φ M i)) (vertexOf (moduleAt φ N i)))
    (hν : InfinityCat.MapSpace.family ν = CoherentNerve.BottomAction.nerveMap (fst _ Δ[1])
      (InfinityCat.KanExtensions.isConstantAtZero_const
        (C := (semifreeModules (A.obj i)).Obj) (moduleAt φ N i) (snd _ Δ[1]))) :
    sectionArrows.arrow (valueIncl (valueDiagram φ M N) i ≫ m) =
      (β_ _ _).hom ≫ InfinityCat.MapSpace.family (mapsToLiftedHom φ M N i ≫ ν) ≫
        moduleNerveMap (A.obj i) := by
  rw [sectionArrows.arrow_comp, hm', InfinityCat.MapSpace.family_comp, hν]
  let L := (valueDiagram φ M N).obj i
  have h₁ : ((mapsToLiftedHom φ M N i ▷ Δ[1]) ≫ CoherentNerve.BottomAction.nerveMap
      (fst (CoherentNerve.liftedHom (C := (semifreeModules (A.obj i)).Obj)
        (moduleAt φ M i) (moduleAt φ N i)) Δ[1])
      (InfinityCat.KanExtensions.isConstantAtZero_const
        (C := (semifreeModules (A.obj i)).Obj) (moduleAt φ N i)
        (snd _ Δ[1]))) ≫ moduleNerveMap (A.obj i) =
      CoherentNerve.BottomAction.nerveMap (fst L Δ[1] ≫ (valueArrows φ M N).app i)
        (InfinityCat.KanExtensions.isConstantAtZero_const
          (C := (moduleTuples k).Obj) _ (snd L Δ[1])) := by
    refine (congrArg (· ≫ moduleNerveMap (A.obj i))
      (CoherentNerve.BottomAction.comp_nerveMap _ _ _)).trans ?_
    refine (CoherentNerve.BottomAction.nerveMap_comp_mapOfEnriched
      (semifreeModulesIncl (A.obj i)) _ _
      (InfinityCat.KanExtensions.isConstantAtZero_const _ _)).trans ?_
    refine CoherentNerve.BottomAction.nerveMap_congr _ _ _ ?_ rfl (whiskerRight_snd _ _)
    rfl
  rw [h₁, (valueArrows φ M N).nerveMap_eq_cylinder_value i]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ _) ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp

include hm' in
/-- **The comparison is a weak equivalence on the fibre over every object.** -/
theorem isWeakEquivalence_fibre_comparison_objVertex (i : J) :
    HigherCat.IsWeakEquivalence
      (Limits.pullback.map (Export.relativeNerve.proj (valueDiagram φ M N))
        (SSet.const (X := Δ[0]) (objVertex i))
        (sectionArrows.proj (moduleFamilyProj k) (strictSection φ M) (strictSection φ N))
        (SSet.const (objVertex i)) m (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans hm.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  have : ∀ X Y : (semifreeModules (A.obj i)).Obj, SSet.KanComplex (sHom X Y) :=
    kanComplex_sHom_semifreeModules _
  obtain ⟨ν, hν, hνw⟩ := InfinityCat.KanExtensions.exists_mappingUnit
    (C := (semifreeModules (A.obj i)).Obj) (moduleAt φ M i) (moduleAt φ N i)
  obtain ⟨κ, hκ, harrow⟩ := exists_fibre_arrows_iso φ M N i
  let e := (InfinityCat.Monadicity.isPullback_valueIncl (valueDiagram φ M N) i).isoPullback
  refine HigherCat.IsWeakEquivalence.of_comp_left
    (HigherCat.isWeakEquivalence_of_isIso e.hom) ?_
  have key : e.hom ≫ Limits.pullback.map (Export.relativeNerve.proj (valueDiagram φ M N))
      (SSet.const (X := Δ[0]) (objVertex i))
      (sectionArrows.proj (moduleFamilyProj k) (strictSection φ M) (strictSection φ N))
      (SSet.const (objVertex i)) m (𝟙 _) (𝟙 _) ((Category.comp_id _).trans hm.symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm) =
        (mapsToLiftedHom φ M N i ≫ ν) ≫ κ := by
    refine Limits.pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    have he : (e.hom ≫ Limits.pullback.map _ _ _ _ m (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans hm.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) ≫ Limits.pullback.fst _ _ =
        valueIncl (valueDiagram φ M N) i ≫ m :=
      (Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) (Limits.pullback.lift_fst _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ m)
          (IsPullback.isoPullback_hom_fst _))))
    refine he.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine sectionArrows.hom_ext ?_ ((arrow_valueIncl_comp hm' i ν hν).trans (harrow _).symm)
    rw [Category.assoc, hm, InfinityCat.Monadicity.valueIncl_proj]
    simp only [Category.assoc, Limits.pullback.condition, SSet.comp_const]
  rw [key]
  have := isIso_mapsToLiftedHom φ M N i
  exact ((HigherCat.isWeakEquivalence_of_isIso (mapsToLiftedHom φ M N i)).comp
    ((HigherCat.Bridge.isWeakEquivalence_iff ν).1 hνw)).comp
      (HigherCat.isWeakEquivalence_of_isIso κ)

include hm' in
/-- **The comparison is a weak equivalence on every fibre.** -/
theorem isWeakEquivalence_fibre_comparison (v : (nerve J) _⦋0⦌) :
    HigherCat.IsWeakEquivalence
      (Limits.pullback.map (Export.relativeNerve.proj (valueDiagram φ M N))
        (SSet.const (X := Δ[0]) v)
        (sectionArrows.proj (moduleFamilyProj k) (strictSection φ M) (strictSection φ N))
        (SSet.const v) m (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans hm.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  obtain ⟨i, rfl⟩ : ∃ i, objVertex i = v := ⟨_, (ComposableArrows.ext₀ rfl)⟩
  exact isWeakEquivalence_fibre_comparison_objVertex hm hm' i

include hm' in
/-- **The comparison is a weak equivalence on the spaces of maps over the family.** -/
theorem isWeakEquivalence_postcomp_comparison [Algebra ℚ k] {K : SSet.{u + 1}}
    (p : K ⟶ nerve J) (hq : InfinityCat.IsCoCartesianFibration (moduleFamilyProj k)) :
    HigherCat.IsWeakEquivalence (InfinityCat.mapOver.postcomp p m hm) :=
  InfinityCat.mapOver.isWeakEquivalence_postcomp_of_fibrewise p
    (InfinityCat.Monadicity.leftFibrations_proj _ (kanComplex_valueDiagram φ M N))
    (sectionArrows.leftFibrations_proj hq (strictSection_proj_eq φ M N)
      (isCoCartesianEdge_strictSection φ M) (isCoCartesianEdge_strictSection φ N))
    m hm fun _ => isWeakEquivalence_fibre_comparison hm hm' _

end DerivedGeometry.StrictModels
