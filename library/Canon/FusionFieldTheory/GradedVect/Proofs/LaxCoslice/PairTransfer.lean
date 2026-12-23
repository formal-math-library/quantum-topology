/-
Pairs read along homotopic maps, and in the décalage of the cells of the model.
-/
import Canon.CobordismLow.Powers.Proofs.Completeness
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.EmptyCollapse
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.DecalageMap
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.PairReading
import Canon.FusionFieldTheory.Proofs.Extension.ModelTransfer

/-!
# Transport of the pairs read at a simplex

The pairs read at a simplex with two intervals depend on shifted cells only up to homotopy, and
those of restricted cells are the pairs read at the image. So the pairs of shifted cells out of
the décalage of a target are pairs of shifted cells out of the décalage of the functor of its
model, where they are those of the shift.

## Main definitions

* `FusionFieldTheory.CircleValue.modelCells`: the functor on Segal's category of the model.
* `FusionFieldTheory.CircleValue.underModel`: the induced map of replaced undercategories.
* `FusionFieldTheory.CircleValue.modelShift`: the shifted cells of the model of the target.

## Main results

* `FusionFieldTheory.EdgePairs.π₀_mk_read_cylinder`, `π₀_mk_read_congr`: homotopy invariance.
* `FusionFieldTheory.CircleValue.exists_modelReading`: **reading in the cells of the model.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  CobordismLow
open CobordismLow.Local (Index IsTarget model)
open CobordismLow.DimensionTwo.DualPart (labelCells)
open FusionFieldTheory.Codiagonal (decalage decalageMap cellsOf joinIndex joinRestrict lineIndex
  modelMap onLevels shiftLevels)
open FusionFieldTheory.Extension (toModel)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory

namespace EdgePairs

open CircleValue (cylinderStart cylinderStop)

variable {F F' : Local.Diagram 1} {M : Local.Diagram 2} (r : ℕ)

/-- **Pairs of restricted cells are the pairs at the image.** -/
theorem read_whiskerLeft (q : F ⟶ F') (W : joinIndex ⋙ F' ⟶ onLevels shiftLevels ⋙ M) :
    read (Functor.whiskerLeft joinIndex q ≫ W) r = q.app (lineIndex r ⦋2⦌) ≫ read W r := by
  have e : joinPairs F r ≫ map r (Functor.whiskerLeft joinIndex q) =
      q.app (lineIndex r ⦋2⦌) ≫ joinPairs F' r :=
    hom_ext
      (fun k ↦ by
        rw [Category.assoc, Category.assoc, map_edge, joinPairs_edge, joinPairs_edge_assoc]
        exact q.naturality _)
      fun k ↦ by
        rw [Category.assoc, Category.assoc, map_square, joinPairs_square, joinPairs_square_assoc]
        exact q.naturality _
  rw [read, read, ← map_comp, Category.assoc, ← Category.assoc (joinPairs F r), e,
    Category.assoc]

/-- **The pairs at the ends of a homotopy lie in one component.** -/
theorem π₀_mk_read_cylinder
    (K : (joinIndex ⋙ F) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ onLevels shiftLevels ⋙ M)
    (pt : (F.obj (lineIndex r ⦋2⦌)) _⦋0⦌) :
    SSet.π₀.mk ((read (cylinderStart (joinIndex ⋙ F) ≫ K) r).app (op ⦋0⦌) pt) =
      SSet.π₀.mk ((read (cylinderStop (joinIndex ⋙ F) ≫ K) r).app (op ⦋0⦌) pt) :=
  π₀_mk_app_eq (toLax M r) ((Canon.IsHomotopic.of_homotopy (pairsCylinder ≫ map r K)
    (cylinder_map_end K (cylinderStart (joinIndex ⋙ F) ≫ K) (fun _ ↦ SSet.ι₀)
      (fun f ↦ SSet.ι₀_comp f) fun _ ↦ rfl)
    (cylinder_map_end K (cylinderStop (joinIndex ⋙ F) ≫ K) (fun _ ↦ SSet.ι₁)
      (fun f ↦ SSet.ι₁_comp f) fun _ ↦ rfl)).π₀_mk_eq ((joinPairs F r).app (op ⦋0⦌) pt))

/-- **Cells agreeing up to a path in a replacement give pairs in one component.** -/
theorem π₀_mk_read_congr (hM : Canon.IsInjectivelyFibrant M)
    {W W' : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M}
    (h : SSet.π₀.mk (Canon.mapSpace.ofHom (W ≫
        Canon.InjectiveReplacement.unit (onLevels shiftLevels ⋙ M))) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (W' ≫
        Canon.InjectiveReplacement.unit (onLevels shiftLevels ⋙ M))))
    (pt : (F.obj (lineIndex r ⦋2⦌)) _⦋0⦌) :
    SSet.π₀.mk ((read W r).app (op ⦋0⦌) pt) = SSet.π₀.mk ((read W' r).app (op ⦋0⦌) pt) :=
  π₀_mk_toLax_eq hM h ((joinPairs F r).app (op ⦋0⦌) pt)

end EdgePairs

namespace CircleValue

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- The functor on Segal's category of the model. -/
abbrev modelCells : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2 :=
  Functor.curry.obj (model C)

/-- The evaluation of the functor of the model. -/
abbrev modelCellsEval : Functor.uncurry.obj (modelCells C) ⟶ model C :=
  (Functor.currying.counitIso.app (model C)).hom

/-- On cells the map is the unit of the replacement. -/
theorem uncurry_map_toModel_eval :
    Functor.uncurry.map (toModel C) ≫ modelCellsEval C =
      Canon.InjectiveReplacement.unit (Functor.uncurry.obj C) := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  simp [modelCellsEval]

/-- The replaced undercategories along the map. -/
abbrev underModel :
    Canon.InjectiveReplacement.obj (Functor.uncurry.obj (Codiagonal.obj (decalage C))) ⟶
      Canon.InjectiveReplacement.obj
        (Functor.uncurry.obj (Codiagonal.obj (decalage (modelCells C)))) :=
  Canon.InjectiveReplacement.map
    (Functor.uncurry.map (Codiagonal.map (decalageMap (toModel C))))

/-- The shifted cells of the décalage of the functor of the model, in the model. -/
abbrev modelShift :
    Functor.uncurry.obj (decalage (modelCells C)) ⟶ onLevels shiftLevels ⋙ model C :=
  decalageShift (modelCells C) ≫ Functor.whiskerLeft (onLevels shiftLevels) (modelCellsEval C)

variable {C}

/-- On the cells of the target the shift of the model is the shift. -/
theorem uncurry_map_modelShift :
    Functor.uncurry.map (decalageMap (toModel C)) ≫ modelShift C =
      decalageShift C ≫ Functor.whiskerLeft (onLevels shiftLevels)
        (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)) := by
  rw [modelShift, ← Category.assoc, Codiagonal.decalageMap_decalageShift, Category.assoc,
    cellsOf, ← Functor.whiskerLeft_comp, uncurry_map_toModel_eval]

/-- **Reading in the cells of the model.** Shifted cells out of the décalage which are the shift
up to a path read, at the images in the décalage of the functor of the model, as shifted cells
there which are the shift of the model up to a path. -/
theorem exists_modelReading (hC : IsSymmetricMonoidalComplete C)
    (p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌)
    {e : joinIndex ⋙ Canon.InjectiveReplacement.obj
      (Functor.uncurry.obj (Codiagonal.obj (decalage C))) ⟶ model (decalage C)}
    (he : Functor.whiskerLeft joinIndex (Canon.InjectiveReplacement.unit _) ≫ e =
      Functor.whiskerLeft joinIndex (fromTotal (decalage C)) ≫ joinRestrict (decalage C))
    {g : model (decalage C) ⟶ onLevels shiftLevels ⋙ model C} (hg : IsShiftedUpToPath g) :
    ∃ (e' : joinIndex ⋙ Canon.InjectiveReplacement.obj
        (Functor.uncurry.obj (Codiagonal.obj (decalage (modelCells C)))) ⟶
          model (decalage (modelCells C)))
      (g' : model (decalage (modelCells C)) ⟶ onLevels shiftLevels ⋙ model C),
      Functor.whiskerLeft joinIndex (Canon.InjectiveReplacement.unit _) ≫ e' =
          Functor.whiskerLeft joinIndex (fromTotal (decalage (modelCells C))) ≫
            joinRestrict (decalage (modelCells C)) ∧
        SSet.π₀.mk (Canon.mapSpace.ofHom ((Canon.InjectiveReplacement.unit _ ≫ g') ≫
            Canon.InjectiveReplacement.unit (onLevels shiftLevels ⋙ model C))) =
          SSet.π₀.mk (Canon.mapSpace.ofHom (modelShift C ≫
            Canon.InjectiveReplacement.unit (onLevels shiftLevels ⋙ model C))) ∧
        ∀ {F : Local.Diagram 1} (f : F ⟶ Canon.InjectiveReplacement.obj
            (Functor.uncurry.obj (Codiagonal.obj (decalage C)))) (r : ℕ)
          (pt : (F.obj (lineIndex r ⦋2⦌)) _⦋0⦌),
          SSet.π₀.mk ((EdgePairs.read (Functor.whiskerLeft joinIndex f ≫ e ≫ g) r).app
              (op ⦋0⦌) pt) =
            SSet.π₀.mk ((EdgePairs.read (e' ≫ g') r).app (op ⦋0⦌)
              (((f ≫ underModel C).app (lineIndex r ⦋2⦌)).app (op ⦋0⦌) pt)) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hM : Canon.IsInjectivelyFibrant (model C) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun x ↦ hT.kan x
  have hT' : IsTarget (modelCells C) := Local.isTarget_of_isSymmetricMonoidalComplete
    (Local.isSymmetricMonoidalComplete_curry_model hC)

  have hD' := Codiagonal.isTarget_decalage hT'
  let Z := onLevels shiftLevels ⋙ model C
  let u := Canon.InjectiveReplacement.unit Z
  have hZ : Canon.IsInjectivelyFibrant (Canon.InjectiveReplacement.obj Z) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun d ↦ hM.kanComplex_obj _
  obtain ⟨ρ, hρ⟩ := hM (Canon.InjectiveReplacement.unit (Functor.uncurry.obj (modelCells C)))
    (Canon.InjectiveReplacement.mono_unit _)
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _) (modelCellsEval C)
  obtain ⟨g₁, -, -, hg₁, -⟩ := exists_headedCells hT'
    ((((toModel C).app (0 : ℕ)).app (op Codiagonal.pointIndex)).app (op ⦋0⦌) p)
  obtain ⟨e', he'⟩ := exists_extendRestrict hD'
  let g' := g₁ ≫ Functor.whiskerLeft (onLevels shiftLevels) ρ
  have hg' : SSet.π₀.mk (Canon.mapSpace.ofHom ((Canon.InjectiveReplacement.unit _ ≫ g') ≫ u)) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (modelShift C ≫ u)) := by
    have h := Canon.mapSpace.π₀_mk_ofHom_comp_right hg₁
      (Canon.InjectiveReplacement.map (Functor.whiskerLeft (onLevels shiftLevels) ρ))
    simp only [Category.assoc, Canon.InjectiveReplacement.unit_map] at h
    rw [← Category.assoc (Functor.whiskerLeft (onLevels shiftLevels) _)
      (Functor.whiskerLeft (onLevels shiftLevels) ρ), ← Functor.whiskerLeft_comp, hρ] at h
    simp only [g', u, Z, Category.assoc] at h ⊢
    exact h
  refine ⟨e', g', he', hg', fun {F} f r pt ↦ ?_⟩
  let α := decalageMap (toModel C)
  have hgg : SSet.π₀.mk (Canon.mapSpace.ofHom (g ≫ u)) =
      SSet.π₀.mk (Canon.mapSpace.ofHom ((modelMap α ≫ g') ≫ u)) := by
    refine π₀_mk_ofHom_eq_of_comp (Canon.InjectiveReplacement.unit _)
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _) hZ ?_
    have h := Canon.mapSpace.π₀_mk_ofHom_comp_left (Functor.uncurry.map α) hg'
    rw [← Category.assoc (Functor.uncurry.map α) (modelShift C), uncurry_map_modelShift] at h
    simp only [Category.assoc] at h ⊢
    rw [← reassoc_of% (Canon.InjectiveReplacement.unit_map (Functor.uncurry.map α))] at h
    refine Eq.trans ?_ h.symm
    simpa only [IsShiftedUpToPath, Category.assoc] using hg
  have hall : SSet.π₀.mk (Canon.mapSpace.ofHom
        ((Functor.whiskerLeft joinIndex f ≫ e ≫ g) ≫ u)) =
      SSet.π₀.mk (Canon.mapSpace.ofHom
        ((Functor.whiskerLeft joinIndex (f ≫ underModel C) ≫ e' ≫ g') ≫ u)) := by
    rw [Functor.whiskerLeft_comp]
    simp only [Category.assoc]
    refine Canon.mapSpace.π₀_mk_ofHom_comp_left _ ?_
    refine (Canon.mapSpace.π₀_mk_ofHom_comp_left e hgg).trans ?_
    simp only [Category.assoc]
    have h := Canon.mapSpace.π₀_mk_ofHom_comp_right
      (π₀_mk_ofHom_map_extend hD' α he he').symm (g' ≫ u)
    simpa only [Category.assoc] using h
  refine (EdgePairs.π₀_mk_read_congr r hM hall pt).trans (congrArg SSet.π₀.mk ?_)
  rw [EdgePairs.read_whiskerLeft r (f ≫ underModel C) (e' ≫ g')]
  rfl

end CircleValue

end FusionFieldTheory
