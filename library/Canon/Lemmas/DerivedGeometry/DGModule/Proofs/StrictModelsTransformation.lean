import Canon.Lemmas.DerivedGeometry.DGModule.StrictModuleMaps
import Canon.Lemmas.DerivedGeometry.DGModule.Proofs.StrictModelsPrecomposition
import Canon.Lemmas.InfinityCat.RelativeNerveTransformation

/-!
# Natural transformations of strict families as sections of arrows

A natural transformation of functors to semifree tuples that fixes the algebras and the positions
gives a section of the vertical arrows between the two sections of the family of modules.  At an
object, between base changes, its arrow is that of the vertex of the strict maps there.

## Main results

* `DerivedGeometry.SemifreeTuples.exists_transformationSection`;
* `DerivedGeometry.StrictModels.valueIncl_comp_eq_transformationSection`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace CoherentNerve

/-- A functor that trivialises the components of a transformation trivialises its functor on the
product with the interval. -/
theorem uncurry_mk₁_comp_eq {I C D : Type*} [Category* I] [Category* C] [Category* D] {S T : I ⥤ C}
    (α : S ⟶ T) (H : C ⥤ D) (h : ∀ i, ∃ e : H.obj (S.obj i) = H.obj (T.obj i),
      H.map (α.app i) = eqToHom e) :
    Functor.uncurry.obj (ComposableArrows.mk₁ α) ⋙ H = CategoryTheory.Prod.snd _ _ ⋙ S ⋙ H := by
  choose e he using h
  refine CategoryTheory.Functor.ext (fun ⟨s, i⟩ => ?_) fun ⟨s, i⟩ ⟨s', j⟩ ⟨f, g⟩ => ?_
  · fin_cases s
    · rfl
    · exact (e i).symm
  · have hn := congrArg H.map (α.naturality g)
    simp only [Functor.map_comp, he] at hn
    fin_cases s <;> fin_cases s'
    · show H.map (𝟙 (S.obj i) ≫ S.map g) =
        𝟙 (H.obj (S.obj i)) ≫ H.map (S.map g) ≫ 𝟙 (H.obj (S.obj j))
      simp
    · show H.map (α.app i ≫ T.map g) = 𝟙 (H.obj (S.obj i)) ≫ H.map (S.map g) ≫ eqToHom (e j)
      rw [H.map_comp, he, ← hn]
      simp
    · exact absurd (leOfHom f) (show ¬((1 : Fin 2) ≤ 0) by decide)
    · show H.map (𝟙 (T.obj i) ≫ T.map g) = eqToHom (e i).symm ≫ H.map (S.map g) ≫ eqToHom (e j)
      rw [Category.id_comp, hn]
      simp

end CoherentNerve

namespace DerivedGeometry

open CoherentNerve (transformationCylinder)
open InfinityCat (sectionArrows)
open InfinityCat.Monadicity (valueIncl objVertex)

variable {k : Type u} [CommRing k]

namespace SemifreeTuples

variable {J : Type (u + 1)} [SmallCategory J] {F G : J ⥤ SemifreeTuples k} (τ : F ⟶ G)

/-- The algebra part of the extension of a map to the forms. -/
theorem underlying_map_tupleConstantForms {X Y : SemifreeTuples k} (f : X ⟶ Y) :
    (CoherentNerve.underlying (moduleTuplesToAlgebras k)).map ((tupleConstantForms k).map f) =
      (algebraConstantForms k).map ((SemifreeTuples.toAlgebra k).map f) :=
  (CoherentNerve.underlying_map _ _).trans
    (Subtype.ext (NatTrans.ext (funext fun n => tupleExtension_algHom f.hom n)))

variable (hA : ∀ j, ∃ e : (SemifreeTuples.toAlgebra k).obj (F.obj j) =
    (SemifreeTuples.toAlgebra k).obj (G.obj j),
      (SemifreeTuples.toAlgebra k).map (τ.app j) = eqToHom e)
  (hI : ∀ j, ∃ e : SemifreeTuple.index (F.obj j) = SemifreeTuple.index (G.obj j),
    (τ.app j).hom.indexHom = eqToHom e)

include hA in
/-- The cylinder is constant on algebras. -/
theorem transformationCylinder_algebra :
    transformationCylinder (Functor.whiskerRight τ (tupleConstantForms k)) ≫
        moduleFamilyToAlgebra k =
      snd _ _ ≫ CoherentNerve.nerveToCoherent (F ⋙ tupleConstantForms k) ≫
        moduleFamilyToAlgebra k := by
  ext d ⟨t, x⟩
  show EnrichedFunctor.comp SSet ((transformationCylinder
      (Functor.whiskerRight τ (tupleConstantForms k))).app d (t, x)) (moduleTuplesToAlgebras k) =
    EnrichedFunctor.comp SSet (CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} _ ⋙
      (x : ComposableArrows J _) ⋙ F ⋙ tupleConstantForms k)) (moduleTuplesToAlgebras k)
  refine (congrArg (fun S => EnrichedFunctor.comp SSet S (moduleTuplesToAlgebras k))
    (CoherentNerve.transformationCylinder_app _ t x)).trans
      ((CoherentNerve.ofOrderFunctor_comp_enriched _ _).trans
        (Eq.trans ?_ (CoherentNerve.ofOrderFunctor_comp_enriched _ _).symm))
  refine congrArg CoherentNerve.ofOrderFunctor ?_
  refine congrArg (fun H => CoherentNerve.down.{u} _ ⋙
    (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv t)).toFunctor.prod' x ⋙ H)
    (CoherentNerve.uncurry_mk₁_comp_eq (Functor.whiskerRight τ (tupleConstantForms k))
      (CoherentNerve.underlying (moduleTuplesToAlgebras k)) fun j => ?_)
  obtain ⟨e, he⟩ := hA j
  refine ⟨congrArg (algebraConstantForms k).obj e, ?_⟩
  refine (underlying_map_tupleConstantForms (τ.app j)).trans ?_
  rw [he, eqToHom_map]
  rfl

include hI in
/-- The cylinder is constant on positions. -/
theorem transformationCylinder_toNFin :
    transformationCylinder (Functor.whiskerRight τ (tupleConstantForms k)) ≫
        moduleFamilyToNFin k =
      snd _ _ ≫ CoherentNerve.nerveToCoherent (F ⋙ tupleConstantForms k) ≫
        moduleFamilyToNFin k := by
  ext d ⟨t, x⟩
  show CoherentNerve.toNerveApp (isConstantOnEdges_moduleTuplesToFinPtd k) d.unop.len
      ((transformationCylinder
        (Functor.whiskerRight τ (tupleConstantForms k))).app d (t, x)) =
    CoherentNerve.toNerveApp (isConstantOnEdges_moduleTuplesToFinPtd k) d.unop.len
      (CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} _ ⋙
        ((x : ComposableArrows J _) ⋙ F ⋙ tupleConstantForms k)))
  refine (congrArg (CoherentNerve.toNerveApp (isConstantOnEdges_moduleTuplesToFinPtd k) d.unop.len)
    (CoherentNerve.transformationCylinder_app _ t x)).trans
      ((CoherentNerve.toNerveApp_ofOrderFunctor _ _ _).trans
        (Eq.trans ?_ (CoherentNerve.toNerveApp_ofOrderFunctor _ _ _).symm))
  refine congrArg (fun H =>
    (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv t)).toFunctor.prod' x ⋙ H)
    (CoherentNerve.uncurry_mk₁_comp_eq (Functor.whiskerRight τ (tupleConstantForms k))
      (moduleTuplesToFinPtd k) fun j => ?_)
  obtain ⟨e, he⟩ := hI j
  refine ⟨congrArg (fun m : InfinityCat.FinPtd.{u} => InfinityCat.FinPtd.of.{u + 1} m.card) e, ?_⟩
  have key : ∀ {X Y : InfinityCat.FinPtd.{u}} (v : X ⟶ Y) (h : X = Y), v = eqToHom h →
      (show InfinityCat.FinPtd.of.{u + 1} X.card ⟶ InfinityCat.FinPtd.of.{u + 1} Y.card from v) =
        eqToHom (congrArg (fun m : InfinityCat.FinPtd.{u} =>
          InfinityCat.FinPtd.of.{u + 1} m.card) h) := by
    intro X Y v h hv
    subst h hv
    rfl
  exact key _ e ((tupleExtension_indexHom (τ.app j).hom (op ⦋0⦌)).trans he)

include hA hI in
/-- **A natural transformation that fixes algebras and positions gives a section of arrows.** -/
theorem exists_transformationSection :
    ∃ η : nerve J ⟶ sectionArrows (moduleFamilyProj k)
        (CoherentNerve.nerveToCoherent (F ⋙ tupleConstantForms k))
        (CoherentNerve.nerveToCoherent (G ⋙ tupleConstantForms k)),
      η ≫ sectionArrows.proj _ _ _ = 𝟙 _ ∧
        sectionArrows.arrow η =
          transformationCylinder (Functor.whiskerRight τ (tupleConstantForms k)) := by
  refine sectionArrows.exists_lift _ _ ?_ ?_ ?_
  · exact (CoherentNerve.lift_zero_transformationCylinder _).trans (Category.id_comp _).symm
  · exact (CoherentNerve.lift_one_transformationCylinder _).trans (Category.id_comp _).symm
  · rw [Category.id_comp]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [moduleFamilyProj, Category.assoc]
      exact transformationCylinder_algebra τ hA
    · simp only [moduleFamilyProj, Category.assoc]
      exact transformationCylinder_toNFin τ hI

end SemifreeTuples

namespace StrictModels

variable {R : CommDGAlgCat.{u} k} {J : Type (u + 1)} [SmallCategory J]
  {A : J ⥤ SemifreeAlgebraMaps k}
  {φ : (Functor.const J).obj R ⟶ A ⋙ inducedFunctor _} {M N : SemifreeModule R.obj}

/-- **At an object the section of a transformation of base changes is the comparison at the
vertex of its map of modules.** -/
theorem valueIncl_comp_eq_transformationSection {m : Export.relativeNerve (valueDiagram φ M N) ⟶
      sectionArrows (moduleFamilyProj k) (strictSection φ M) (strictSection φ N)}
    (hm : m ≫ sectionArrows.proj _ _ _ = Export.relativeNerve.proj _)
    (hm' : sectionArrows.arrow m = (valueArrows φ M N).cylinder)
    (τ : strictFamily φ M ⟶ strictFamily φ N)
    {η : nerve J ⟶ sectionArrows (moduleFamilyProj k) (strictSection φ M) (strictSection φ N)}
    (hη : η ≫ sectionArrows.proj _ _ _ = 𝟙 _)
    (hη' : sectionArrows.arrow η =
      transformationCylinder (Functor.whiskerRight τ (tupleConstantForms k)))
    (i : J) (g : (moduleAt φ M i).toDGModule ⟶ (moduleAt φ N i).toDGModule)
    (hg : τ.app i = SemifreeTuples.oneHom g) :
    (SSet.const (X := Δ[0]) (show ((valueDiagram φ M N).obj i) _⦋0⦌ from
        ULift.up (DGModule.levelHom g (op ⦋0⦌)))) ≫ valueIncl (valueDiagram φ M N) i ≫ m =
      SSet.const (objVertex i) ≫ η := by
  refine sectionArrows.hom_ext_cylinder ?_ ?_
  · rw [Category.assoc, Category.assoc, hm, InfinityCat.Monadicity.valueIncl_proj, SSet.comp_const,
      Category.assoc, hη, Category.comp_id]
  · let α := Functor.whiskerRight τ (tupleConstantForms k)
    have hpt : valueIncl ((Functor.const J).obj (Δ[0] : SSet.{u + 1})) i =
        SSet.const (objVertex i) ≫ CoherentNerve.pointSection J := by
      ext d z
      refine Export.RelativeNerveSimplex.ext rfl ?_
      refine heq_of_eq (funext fun l => funext fun θ => ?_)
      exact (SSet.stdSimplex.objEquiv (n := ⦋0⦌) (m := op l)).subsingleton.elim _ _
    have hR := (CoherentNerve.StrictArrows.ofNatTrans α).nerveMap_eq_cylinder_value i
      (InfinityCat.KanExtensions.isConstantAtZero_const (C := (moduleTuples k).Obj) _ _)
    have hL := (valueArrows φ M N).nerveMap_eq_cylinder_value i
      (InfinityCat.KanExtensions.isConstantAtZero_const (C := (moduleTuples k).Obj) _ _)
    rw [sectionArrows.cylinder, sectionArrows.cylinder, sectionArrows.arrow_comp,
      sectionArrows.arrow_comp, sectionArrows.arrow_comp, hm', hη', transformationCylinder]
    let x : (Δ[0] : SSet.{u + 1}) ⟶ (valueDiagram φ M N).obj i :=
      SSet.const (show ((valueDiagram φ M N).obj i) _⦋0⦌ from
        ULift.up (DGModule.levelHom g (op ⦋0⦌)))
    have hx : x ≫ (valueArrows φ M N).app i =
        (CoherentNerve.StrictArrows.ofNatTrans α).app i := by
      have hval : (homEquiv' _ _ (moduleHom (M := moduleAt φ M i) (N := moduleAt φ N i) g)) =
          (mapSpaceIso (R := A.obj i) (moduleAt φ M i) (moduleAt φ N i)).inv.app (op ⦋0⦌)
            (DGModule.levelHom g (op ⦋0⦌)) := by
        refine toMapSimplex_injective (Eq.trans ?_
          (congr($((mapSpaceIso (R := A.obj i) (moduleAt φ M i) (moduleAt φ N i)).inv_hom_id_app
            (op ⦋0⦌)) (DGModule.levelHom g (op ⦋0⦌)))).symm)
        exact (congrArg toMapSimplex (Equiv.apply_symm_apply
          (homEquiv' (C := (semifreeModules (A.obj i)).Obj) (moduleAt φ M i)
            (moduleAt φ N i)) _)).trans
            (exists_vertex (M := moduleAt φ M i) (N := moduleAt φ N i) g).choose_spec
      refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
      show ULift.up ((moduleSimplices (A.obj i) (moduleAt φ M i) (moduleAt φ N i)).app (op ⦋0⦌)
        (DGModule.levelHom g (op ⦋0⦌))) =
          ULift.up (homEquiv' (C := (moduleTuples k).Obj) _ _
            ((tupleConstantForms k).map (τ.app i)))
      refine congrArg ULift.up ?_
      refine (congrArg (((semifreeModulesIncl (A.obj i)).map _ _).app (op ⦋0⦌)) hval.symm).trans ?_
      rw [hg]
      refine Eq.trans ?_ (congrArg (homEquiv' _ _)
        (underlying_semifreeModulesIncl_moduleHom (M := moduleAt φ M i) (N := moduleAt φ N i) g))
      exact ((homEquiv' _ _).apply_symm_apply _).symm.trans
        (congrArg (homEquiv' _ _) (CoherentNerve.underlying_map _ _).symm)
    have h : (x ▷ Δ[1]) ≫ lift (snd _ _) (fst _ _ ≫ valueIncl (valueDiagram φ M N) i) ≫
          (valueArrows φ M N).cylinder =
        lift (snd _ _) (fst _ _ ≫ valueIncl ((Functor.const J).obj (Δ[0] : SSet.{u + 1})) i) ≫
          (CoherentNerve.StrictArrows.ofNatTrans α).cylinder := by
      rw [← hL, ← hR, CoherentNerve.BottomAction.comp_nerveMap]
      exact CoherentNerve.BottomAction.nerveMap_congr _ _ _
        ((whiskerRight_fst_assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) hx))
        (SSet.comp_const _ _) (whiskerRight_snd _ _)
    rw [hpt] at h
    refine Eq.trans ?_ (h.trans ?_)
    · refine ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _).symm).trans
        ((congrArg (· ≫ (valueArrows φ M N).cylinder) ?_).trans (Category.assoc _ _ _))
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [x]
    · refine Eq.trans (congrArg (· ≫ (CoherentNerve.StrictArrows.ofNatTrans α).cylinder) ?_)
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp

end StrictModels

end DerivedGeometry
