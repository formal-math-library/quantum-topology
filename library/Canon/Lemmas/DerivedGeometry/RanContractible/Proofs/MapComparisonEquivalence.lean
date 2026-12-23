import Canon.Bridge.Proofs.InfinityCat.KanExtensions.MappingUnit
import Canon.Lemmas.DerivedGeometry.DGModule.DiscreteColimits
import Canon.Lemmas.DerivedGeometry.RanContractible.MapComparison
import Canon.Lemmas.DerivedGeometry.RanContractible.Proofs.ModuleNerveMap
import Canon.Lemmas.InfinityCat.CoherentBottomMap
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityCat.OfOrderFunctorComp
import Canon.Lemmas.InfinityCat.RelativeNerveKanFibration
import Canon.Lemmas.InfinityCat.SectionArrowsFibre

/-!
# The comparison of maps with arrows between sections is an equivalence

Over an object of the family the arrows between the two sections are the space of maps of the
modules over one algebra, and the comparison is the mapping unit of its coherent nerve, so it is
a weak equivalence on every fibre, and on the spaces of sections.

## Main results

* `DerivedGeometry.RanContractible.isWeakEquivalence_fibre_comparison`
* `DerivedGeometry.RanContractible.isWeakEquivalence_postcomp_comparison`
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory Limits
  CartesianMonoidalCategory SSet.modelCategoryQuillen

noncomputable section

namespace DerivedGeometry.RanContractible

open CoherentNerve (vertexOf StrictArrows mapOfEnriched)
open InfinityCat (sectionArrows mapSpaceEval)
open InfinityCat.Monadicity (valueIncl objVertex)

variable {k : Type u} [CommRing k]

variable (V W : SemifreeModule (groundAlgebra k).obj) {J : Type (u + 1)} [Category.{u} J]
  (ι : J ⥤ CommDGAlgCat.{u} k) (hι : ∀ j, IsSemifree (ι.obj j))

/-- The section along the family is the section of the base changes, restricted. -/
theorem familySection_eq :
    familySection V ι hι =
      CoherentNerve.nerveToCoherent (ULiftHom.down ⋙ semifreeFamily ι hι) ≫
        baseChangeSection V := by
  ext d x
  exact (CoherentNerve.ofOrderFunctor_comp_enriched (J := ULift.{u} (Fin (d.unop.len + 1)))
    (baseChangeFunctor V) (CoherentNerve.down.{u} _ ⋙ (x : ComposableArrows _ _) ⋙
      ULiftHom.down ⋙ semifreeFamily ι hι)).symm

/-- The two sections lie over one map to the algebras and the pointed finite sets. -/
theorem familySection_proj :
    familySection V ι hι ≫ moduleFamilyProj k = familySection W ι hι ≫ moduleFamilyProj k := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
    simp only [moduleFamilyProj, Category.assoc, lift_fst, lift_snd, familySection_eq]
  · exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (baseChangeSection_algebra V))).trans
      (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (baseChangeSection_algebra W))).symm)
  · exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (baseChangeSection_toNFin V))).trans
      (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (baseChangeSection_toNFin W))).symm)

/-- The section along the family sends every edge to a coCartesian edge. -/
theorem isCoCartesianEdge_familySection [Algebra ℚ k]
    (e : (nerve (ULiftHom.{u + 1} J)) _⦋1⦌) :
    InfinityCat.IsCoCartesianEdge (moduleFamilyProj k)
      ((familySection V ι hι).app _ e) := by
  rw [familySection_eq]
  exact isCoCartesianEdge_baseChangeSection V _

/-- The diagram of maps consists of Kan complexes. -/
theorem kanComplex_mapDiagram (i : ULiftHom.{u + 1} J) :
    SSet.KanComplex ((mapDiagram V W ι).obj i) :=
  (SSet.Ulift.kanComplex_iff _).2 DGModule.kanComplex_mapSpace

/-- The algebra at an object of the family. -/
abbrev algebraAt (i : ULiftHom.{u + 1} J) : {A : CommDGAlgCat.{u} k // IsSemifree A} :=
  ⟨ι.obj (ULiftHom.objDown i), hι _⟩

/-- The value of a section at an object is the base change to the algebra there. -/
theorem familySection_app_objVertex (i : ULiftHom.{u + 1} J) :
    (familySection V ι hι).app _ (objVertex i) = (moduleNerveMap (algebraAt ι hι i)).app _
      (vertexOf (C := (semifreeModules (algebraAt ι hι i)).Obj)
        (coefficients V (algebraAt ι hι i).1)) :=
  (CoherentNerve.nerveToCoherent_objVertex _ i).trans
    (CoherentNerve.mapOfEnriched_vertexOf (semifreeModulesIncl (algebraAt ι hι i)) _).symm

/-- **The arrows between the sections over an object are the maps over the algebra there.** -/
theorem exists_fibre_arrows_iso (i : ULiftHom.{u + 1} J) :
    ∃ κ : SSet.mapSpace (SimplicialNerve (semifreeModules (algebraAt ι hι i)).Obj)
        (vertexOf (coefficients V (algebraAt ι hι i).1))
        (vertexOf (coefficients W (algebraAt ι hι i).1)) ⟶
      Limits.pullback (sectionArrows.proj (moduleFamilyProj k) (familySection V ι hι)
        (familySection W ι hι)) (SSet.const (X := Δ[0]) (objVertex i)),
      IsIso κ ∧ ∀ {L : SSet.{u + 1}} (φ : L ⟶ _),
        sectionArrows.arrow (φ ≫ κ ≫ Limits.pullback.fst _ _) =
          (β_ _ _).hom ≫ InfinityCat.MapSpace.family φ ≫ moduleNerveMap (algebraAt ι hι i) := by
  have hp : moduleNerveMap (algebraAt ι hι i) ≫ moduleFamilyProj k =
      SSet.const ((moduleFamilyProj k).app _ ((familySection V ι hι).app _ (objVertex i))) := by
    rw [familySection_app_objVertex, moduleNerveMap_proj]
    exact congrArg SSet.const ((congr($(congr($(moduleNerveMap_proj (algebraAt ι hι i)).app
      (op ⦋0⦌))) (vertexOf (C := (semifreeModules (algebraAt ι hι i)).Obj)
        (coefficients V (algebraAt ι hι i).1)))).trans (SSet.const_app_vertex _ _)).symm
  refine sectionArrows.exists_mapSpace_iso_fibre _ _ _ _ (familySection_app_objVertex V ι hι i)
    (familySection_app_objVertex W ι hι i) hp fun g hg => ?_
  have hc := hg.trans (congrArg SSet.const (congr($(congr($(moduleNerveMap_proj
    (algebraAt ι hι i)).app (op ⦋0⦌))) (vertexOf (C := (semifreeModules (algebraAt ι hι i)).Obj)
      (coefficients V (algebraAt ι hι i).1))) ▸
        congrArg ((moduleFamilyProj k).app _) (familySection_app_objVertex V ι hι i)))
  refine exists_lift_moduleNerveMap _ g ?_ ?_
  · have := congrArg (· ≫ fst _ _) hc
    simp only [moduleFamilyProj, Category.assoc, lift_fst, SSet.const_comp] at this
    exact this.trans (congrArg SSet.const rfl)
  · have := congrArg (· ≫ snd _ _) hc
    simp only [moduleFamilyProj, Category.assoc, lift_snd, SSet.const_comp] at this
    exact this.trans (congrArg SSet.const rfl)

/-- The maps over one algebra, in the universe of the coherent nerve. -/
abbrev mapsToLiftedHom (i : ULiftHom.{u + 1} J) :
    (mapDiagram V W ι).obj i ⟶
      CoherentNerve.liftedHom (C := (semifreeModules (algebraAt ι hι i)).Obj)
        (coefficients V (algebraAt ι hι i).1) (coefficients W (algebraAt ι hι i).1) :=
  SSet.uliftFunctor.{u + 1, u}.map (mapSpaceIso (R := algebraAt ι hι i)
    (coefficients V (algebraAt ι hι i).1) (coefficients W (algebraAt ι hι i).1)).inv

theorem isIso_mapsToLiftedHom (i : ULiftHom.{u + 1} J) : IsIso (mapsToLiftedHom V W ι hι i) :=
  (SSet.uliftFunctor.{u + 1, u}.mapIso (mapSpaceIso (R := algebraAt ι hι i)
    (coefficients V (algebraAt ι hι i).1) (coefficients W (algebraAt ι hι i).1)).symm).isIso_hom

variable {m : Export.relativeNerve (mapDiagram V W ι) ⟶
    sectionArrows (moduleFamilyProj k) (familySection V ι hι) (familySection W ι hι)}
  (hm : m ≫ sectionArrows.proj _ _ _ = Export.relativeNerve.proj _)
  (hm' : sectionArrows.arrow m = (mapArrows V W ι hι).cylinder)

include hm' in
/-- **On the fibre over an object the comparison is a mapping unit.** -/
theorem arrow_valueIncl_comp (i : ULiftHom.{u + 1} J)
    (ν : CoherentNerve.liftedHom (C := (semifreeModules (algebraAt ι hι i)).Obj)
        (coefficients V (algebraAt ι hι i).1) (coefficients W (algebraAt ι hι i).1) ⟶
      SSet.mapSpace (SimplicialNerve (semifreeModules (algebraAt ι hι i)).Obj)
        (vertexOf (coefficients V (algebraAt ι hι i).1))
        (vertexOf (coefficients W (algebraAt ι hι i).1)))
    (hν : InfinityCat.MapSpace.family ν = CoherentNerve.BottomAction.nerveMap (fst _ Δ[1])
      (InfinityCat.KanExtensions.isConstantAtZero_const
        (C := (semifreeModules (algebraAt ι hι i)).Obj) (coefficients W (algebraAt ι hι i).1)
        (snd _ Δ[1]))) :
    sectionArrows.arrow (valueIncl (mapDiagram V W ι) i ≫ m) =
      (β_ _ _).hom ≫ InfinityCat.MapSpace.family (mapsToLiftedHom V W ι hι i ≫ ν) ≫
        moduleNerveMap (algebraAt ι hι i) := by
  rw [sectionArrows.arrow_comp, hm', InfinityCat.MapSpace.family_comp, hν]
  let L := (mapDiagram V W ι).obj i
  have h₁ : ((mapsToLiftedHom V W ι hι i ▷ Δ[1]) ≫ CoherentNerve.BottomAction.nerveMap
      (fst (CoherentNerve.liftedHom (C := (semifreeModules (algebraAt ι hι i)).Obj)
        (coefficients V (algebraAt ι hι i).1) (coefficients W (algebraAt ι hι i).1)) Δ[1])
      (InfinityCat.KanExtensions.isConstantAtZero_const
        (C := (semifreeModules (algebraAt ι hι i)).Obj) (coefficients W (algebraAt ι hι i).1)
        (snd _ Δ[1]))) ≫ moduleNerveMap (algebraAt ι hι i) =
      CoherentNerve.BottomAction.nerveMap (fst L Δ[1] ≫ (mapArrows V W ι hι).app i)
        (InfinityCat.KanExtensions.isConstantAtZero_const
          (C := (moduleTuples k).Obj) _ (snd L Δ[1])) := by
    refine (congrArg (· ≫ moduleNerveMap (algebraAt ι hι i))
      (CoherentNerve.BottomAction.comp_nerveMap _ _ _)).trans ?_
    refine (CoherentNerve.BottomAction.nerveMap_comp_mapOfEnriched
      (semifreeModulesIncl (algebraAt ι hι i)) _ _
      (InfinityCat.KanExtensions.isConstantAtZero_const _ _)).trans ?_
    refine CoherentNerve.BottomAction.nerveMap_congr _ _ _ ?_ rfl (whiskerRight_snd _ _)
    rfl
  rw [h₁, (mapArrows V W ι hι).nerveMap_eq_cylinder_value i]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ _) ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp

include hm' in
/-- **The comparison is a weak equivalence on the fibre over every object.** -/
theorem isWeakEquivalence_fibre_comparison_objVertex (i : ULiftHom.{u + 1} J) :
    HigherCat.IsWeakEquivalence
      (Limits.pullback.map (Export.relativeNerve.proj (mapDiagram V W ι))
        (SSet.const (X := Δ[0]) (objVertex i))
        (sectionArrows.proj (moduleFamilyProj k) (familySection V ι hι) (familySection W ι hι))
        (SSet.const (objVertex i)) m (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans hm.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  have : ∀ X Y : (semifreeModules (algebraAt ι hι i)).Obj, SSet.KanComplex (sHom X Y) :=
    kanComplex_sHom_semifreeModules _
  obtain ⟨ν, hν, hνw⟩ := InfinityCat.KanExtensions.exists_mappingUnit
    (C := (semifreeModules (algebraAt ι hι i)).Obj)
    (coefficients V (algebraAt ι hι i).1) (coefficients W (algebraAt ι hι i).1)
  obtain ⟨κ, hκ, harrow⟩ := exists_fibre_arrows_iso V W ι hι i
  let e := (InfinityCat.Monadicity.isPullback_valueIncl (mapDiagram V W ι) i).isoPullback
  refine HigherCat.IsWeakEquivalence.of_comp_left
    (HigherCat.isWeakEquivalence_of_isIso e.hom) ?_
  have key : e.hom ≫ Limits.pullback.map (Export.relativeNerve.proj (mapDiagram V W ι))
      (SSet.const (X := Δ[0]) (objVertex i))
      (sectionArrows.proj (moduleFamilyProj k) (familySection V ι hι) (familySection W ι hι))
      (SSet.const (objVertex i)) m (𝟙 _) (𝟙 _) ((Category.comp_id _).trans hm.symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm) =
        (mapsToLiftedHom V W ι hι i ≫ ν) ≫ κ := by
    refine Limits.pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    have he : (e.hom ≫ Limits.pullback.map _ _ _ _ m (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans hm.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) ≫ Limits.pullback.fst _ _ =
        valueIncl (mapDiagram V W ι) i ≫ m :=
      (Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) (Limits.pullback.lift_fst _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ m)
          (IsPullback.isoPullback_hom_fst _))))
    refine he.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine sectionArrows.hom_ext ?_ ((arrow_valueIncl_comp V W ι hι hm' i ν hν).trans
      (harrow _).symm)
    rw [Category.assoc, hm, InfinityCat.Monadicity.valueIncl_proj]
    simp only [Category.assoc, Limits.pullback.condition, SSet.comp_const]
  rw [key]
  have := isIso_mapsToLiftedHom V W ι hι i
  exact ((HigherCat.isWeakEquivalence_of_isIso (mapsToLiftedHom V W ι hι i)).comp
    ((HigherCat.Bridge.isWeakEquivalence_iff ν).1 hνw)).comp
      (HigherCat.isWeakEquivalence_of_isIso κ)

include hm' in
/-- **The comparison is a weak equivalence on every fibre.** -/
theorem isWeakEquivalence_fibre_comparison (v : (nerve (ULiftHom.{u + 1} J)) _⦋0⦌) :
    HigherCat.IsWeakEquivalence
      (Limits.pullback.map (Export.relativeNerve.proj (mapDiagram V W ι))
        (SSet.const (X := Δ[0]) v)
        (sectionArrows.proj (moduleFamilyProj k) (familySection V ι hι) (familySection W ι hι))
        (SSet.const v) m (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans hm.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  obtain ⟨i, rfl⟩ : ∃ i, objVertex i = v := ⟨_, (ComposableArrows.ext₀ rfl)⟩
  exact isWeakEquivalence_fibre_comparison_objVertex V W ι hι hm hm' i

include hm' in
/-- **The comparison is a weak equivalence on the spaces of maps over the family.** -/
theorem isWeakEquivalence_postcomp_comparison [Algebra ℚ k] {K : SSet.{u + 1}}
    (p : K ⟶ nerve (ULiftHom.{u + 1} J))
    (hq : InfinityCat.IsCoCartesianFibration (moduleFamilyProj k)) :
    HigherCat.IsWeakEquivalence (InfinityCat.mapOver.postcomp p m hm) :=
  InfinityCat.mapOver.isWeakEquivalence_postcomp_of_fibrewise p
    (InfinityCat.Monadicity.leftFibrations_proj _ (kanComplex_mapDiagram V W ι))
    (sectionArrows.leftFibrations_proj hq (familySection_proj V W ι hι)
      (isCoCartesianEdge_familySection V ι hι) (isCoCartesianEdge_familySection W ι hι))
    m hm fun _ => isWeakEquivalence_fibre_comparison V W ι hι hm hm' _

end DerivedGeometry.RanContractible
