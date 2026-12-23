import Canon.Lemmas.DerivedGeometry.DGModule.Proofs.StrictModelsEquivalence
import Canon.Lemmas.InfinityCat.Proofs.CoherentPrecompositionPrism
import Canon.Lemmas.InfinityCat.VerticalPrecomposition

/-!
# Composition of strict maps and of arrows between the sections

At an object of the family the comparison sends composites of simplices of strict maps to
composites of vertical arrows.  In particular precomposition with a strict map corresponds to the
vertical composite with its arrow.

## Main results

* `DerivedGeometry.StrictModels.cylinder_valueIncl_comp`;
* `DerivedGeometry.StrictModels.isComposite_valueIncl`;
* `DerivedGeometry.StrictModels.exists_precompMap`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry.StrictModels

open CoherentNerve (vertexOf)
open CoherentNerve.BottomAction (edges)
open InfinityCat (sectionArrows)
open InfinityCat.Monadicity (valueIncl objVertex)
open DGModule (LevelHom levelHom)

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {J : Type (u + 1)} [SmallCategory J]
  {A : J ⥤ SemifreeAlgebraMaps k}
  {φ : (Functor.const J).obj R ⟶ A ⋙ inducedFunctor _} {M M' N : SemifreeModule R.obj}

variable (φ M) in
/-- The modules over the algebra at an object lie over the point of the section there. -/
theorem moduleNerveMap_proj_objVertex (i : J) :
    moduleNerveMap (A.obj i) ≫ moduleFamilyProj k =
      SSet.const ((moduleFamilyProj k).app _ ((strictSection φ M).app _ (objVertex i))) := by
  rw [strictSection_app_objVertex, RanContractible.moduleNerveMap_proj]
  exact congrArg SSet.const ((congr($(congr($(RanContractible.moduleNerveMap_proj (A.obj i)).app
    (op ⦋0⦌))) (vertexOf (C := (semifreeModules (A.obj i)).Obj)
      (moduleAt φ M i)))).trans (SSet.const_app_vertex _ _)).symm

/-- **The comparison on the maps at one object is their family of edges.** -/
theorem cylinder_valueIncl_comp {m : Export.relativeNerve (valueDiagram φ M N) ⟶
      sectionArrows (moduleFamilyProj k) (strictSection φ M) (strictSection φ N)}
    (hm' : sectionArrows.arrow m = (valueArrows φ M N).cylinder) (i : J) :
    sectionArrows.cylinder (valueIncl (valueDiagram φ M N) i ≫ m) =
      edges (mapsToLiftedHom φ M N i) ≫ moduleNerveMap (A.obj i) := by
  let L := (valueDiagram φ M N).obj i
  have h₁ : edges (mapsToLiftedHom φ M N i) ≫ moduleNerveMap (A.obj i) =
      CoherentNerve.BottomAction.nerveMap (fst L Δ[1] ≫ (valueArrows φ M N).app i)
        (InfinityCat.KanExtensions.isConstantAtZero_const
          (C := (moduleTuples k).Obj) _ (snd L Δ[1])) := by
    refine (CoherentNerve.BottomAction.nerveMap_comp_mapOfEnriched
      (semifreeModulesIncl (A.obj i)) _ _
      (InfinityCat.KanExtensions.isConstantAtZero_const _ _)).trans ?_
    exact CoherentNerve.BottomAction.nerveMap_congr _ _ _ rfl rfl rfl
  rw [h₁, (valueArrows φ M N).nerveMap_eq_cylinder_value i, sectionArrows.cylinder,
    sectionArrows.arrow_comp, hm']
  refine (Category.assoc _ _ _).symm.trans ?_
  refine congrArg (· ≫ _) ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp

variable {m₁ : Export.relativeNerve (valueDiagram φ M M') ⟶
    sectionArrows (moduleFamilyProj k) (strictSection φ M) (strictSection φ M')}
  (h₁ : m₁ ≫ sectionArrows.proj _ _ _ = Export.relativeNerve.proj _)
  (h₁' : sectionArrows.arrow m₁ = (valueArrows φ M M').cylinder)
  {m₂ : Export.relativeNerve (valueDiagram φ M' N) ⟶
    sectionArrows (moduleFamilyProj k) (strictSection φ M') (strictSection φ N)}
  (h₂ : m₂ ≫ sectionArrows.proj _ _ _ = Export.relativeNerve.proj _)
  (h₂' : sectionArrows.arrow m₂ = (valueArrows φ M' N).cylinder)
  {m₃ : Export.relativeNerve (valueDiagram φ M N) ⟶
    sectionArrows (moduleFamilyProj k) (strictSection φ M) (strictSection φ N)}
  (h₃ : m₃ ≫ sectionArrows.proj _ _ _ = Export.relativeNerve.proj _)
  (h₃' : sectionArrows.arrow m₃ = (valueArrows φ M N).cylinder)

include h₁ h₁' h₂ h₂' h₃ h₃'

/-- **Composites of strict maps give composites of arrows.** -/
theorem isComposite_valueIncl (i : J) {K : SSet.{u + 1}} (a : K ⟶ (valueDiagram φ M M').obj i)
    (b : K ⟶ (valueDiagram φ M' N).obj i) (c : K ⟶ (valueDiagram φ M N).obj i)
    (hc : ∀ (d : SimplexCategoryᵒᵖ) (y : K.obj d),
      ((c.app d y).down : LevelHom (moduleAt φ M i) (moduleAt φ N i) d) =
        (show LevelHom (moduleAt φ M i) (moduleAt φ M' i) d from (a.app d y).down) ≫
          (show LevelHom (moduleAt φ M' i) (moduleAt φ N i) d from (b.app d y).down)) :
    sectionArrows.IsComposite (a ≫ valueIncl (valueDiagram φ M M') i ≫ m₁)
      (b ≫ valueIncl (valueDiagram φ M' N) i ≫ m₂)
      (c ≫ valueIncl (valueDiagram φ M N) i ≫ m₃) := by
  have hp : ∀ {X Y : SemifreeModule R.obj} {m : Export.relativeNerve (valueDiagram φ X Y) ⟶
        sectionArrows (moduleFamilyProj k) (strictSection φ X) (strictSection φ Y)}
      (_ : m ≫ sectionArrows.proj _ _ _ = Export.relativeNerve.proj _)
      (y : K ⟶ (valueDiagram φ X Y).obj i),
      (y ≫ valueIncl (valueDiagram φ X Y) i ≫ m) ≫ sectionArrows.proj _ _ _ =
        SSet.const (objVertex i) := fun hm y => by
    rw [Category.assoc, Category.assoc, hm, InfinityCat.Monadicity.valueIncl_proj, SSet.comp_const]
  refine ⟨(hp h₂ b).trans (hp h₁ a).symm, (hp h₃ c).trans (hp h₁ a).symm, ?_⟩
  obtain ⟨P, hP₂, hP₀, hP₁⟩ := CoherentNerve.BottomAction.exists_prism
    (C := (semifreeModules (A.obj i)).Obj) (a ≫ mapsToLiftedHom φ M M' i)
    (b ≫ mapsToLiftedHom φ M' N i) (c ≫ mapsToLiftedHom φ M N i) (fun d y => by
      refine toMapSimplex_injective ((congr($((mapSpaceIso (R := A.obj i)
        (moduleAt φ M i) (moduleAt φ N i)).inv_hom_id_app d) ((c.app d y).down))).trans ?_)
      refine (hc d y).trans (Eq.trans ?_ (toMapSimplex_sComp _ _).symm)
      exact congrArg₂ (· ≫ ·)
        (congr($((mapSpaceIso (R := A.obj i) (moduleAt φ M i) (moduleAt φ M' i)).inv_hom_id_app d)
          ((a.app d y).down))).symm
        (congr($((mapSpaceIso (R := A.obj i) (moduleAt φ M' i) (moduleAt φ N i)).inv_hom_id_app d)
          ((b.app d y).down))).symm)
  have hcyl : ∀ {X Y : SemifreeModule R.obj} {m : Export.relativeNerve (valueDiagram φ X Y) ⟶
        sectionArrows (moduleFamilyProj k) (strictSection φ X) (strictSection φ Y)}
      (_ : sectionArrows.arrow m = (valueArrows φ X Y).cylinder)
      (y : K ⟶ (valueDiagram φ X Y).obj i),
      edges (y ≫ mapsToLiftedHom φ X Y i) ≫ moduleNerveMap (A.obj i) =
        sectionArrows.cylinder (y ≫ valueIncl (valueDiagram φ X Y) i ≫ m) := fun hm y => by
    rw [sectionArrows.cylinder_comp, cylinder_valueIncl_comp hm, ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    refine Eq.trans ?_ (CoherentNerve.BottomAction.comp_nerveMap _ _ _).symm
    exact CoherentNerve.BottomAction.nerveMap_congr _ _ _
      (whiskerRight_fst_assoc _ _ _).symm (SSet.comp_const _ _).symm (whiskerRight_snd _ _).symm
  refine ⟨P ≫ moduleNerveMap (A.obj i), ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, moduleNerveMap_proj_objVertex φ M i,
      ← Category.assoc _ _ (strictSection φ M ≫ _),
      hp h₁ a]
    simp only [SSet.comp_const, SSet.const_comp]
    rfl
  · rw [← Category.assoc, hP₂, hcyl h₁' a]
  · rw [← Category.assoc, hP₀, hcyl h₂' b]
  · rw [← Category.assoc, hP₁, hcyl h₃' c]

/-- **Precomposition with a strict map is the composite with its arrow.** -/
theorem exists_precompMap (g : M.toDGModule ⟶ M'.toDGModule) (i : J) :
    ∃ c : (valueDiagram φ M' N).obj i ⟶ (valueDiagram φ M N).obj i,
      (∀ (d : SimplexCategoryᵒᵖ) (y : ((valueDiagram φ M' N).obj i).obj d),
        ((c.app d y).down : LevelHom (moduleAt φ M i) (moduleAt φ N i) d) =
          levelHom (SemifreeModule.baseChangeHom (φ.app i).hom g) d ≫
            (show LevelHom (moduleAt φ M' i) (moduleAt φ N i) d from y.down)) ∧
      sectionArrows.IsComposite
        (SSet.const (X := (valueDiagram φ M' N).obj i)
            (show ((valueDiagram φ M M').obj i) _⦋0⦌ from
              ULift.up (levelHom (SemifreeModule.baseChangeHom (φ.app i).hom g) (op ⦋0⦌))) ≫
          valueIncl (valueDiagram φ M M') i ≫ m₁)
        (valueIncl (valueDiagram φ M' N) i ≫ m₂)
        (c ≫ valueIncl (valueDiagram φ M N) i ≫ m₃) := by
  let G := SemifreeModule.baseChangeHom (φ.app i).hom g
  let c : (valueDiagram φ M' N).obj i ⟶ (valueDiagram φ M N).obj i :=
    { app := fun d => ↾fun y => ULift.up (levelHom G d ≫
        (show LevelHom (moduleAt φ M' i) (moduleAt φ N i) d from y.down))
      naturality := fun d e θ => by
        ext y
        refine congrArg ULift.up ?_
        refine Eq.trans ?_ (DGModule.pullbackMap_comp θ _ _).symm
        exact congrArg (· ≫ _) (DGModule.pullbackMap_levelHom θ G).symm }
  refine ⟨c, fun d y => rfl, ?_⟩
  have h := isComposite_valueIncl h₁ h₁' h₂ h₂' h₃ h₃' i
    (SSet.const (X := (valueDiagram φ M' N).obj i)
      (show ((valueDiagram φ M M').obj i) _⦋0⦌ from ULift.up (levelHom G (op ⦋0⦌))))
    (𝟙 _) c (fun d y => congrArg (· ≫ _) (DGModule.pullbackMap_levelHom _ G).symm)
  rwa [Category.id_comp] at h

end DerivedGeometry.StrictModels
