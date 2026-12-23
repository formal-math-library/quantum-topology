import Canon.CobordismLow.DimensionTwo.Proofs.Generation.AttachPath
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairInstance
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.Forced
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.MemberValues

/-!
# Families of pairs which force units

Let a family of configurations send the two regular boxes and the long box of every member into
the components of bordisms without critical points, and let in a map out of it the bottom of the
lower right box and the top of the upper left box be idle and the middle triangle have scalars.
For a target with duals the map then lies over families of unit configurations.

## Main results

* `CobordismLow.DimensionTwo.DualPart.exists_π₀_mk_cellValue_idle`
* `CobordismLow.Local.mk_mem_classesOver_pointClasses_of_forced`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.Generation (vertexApp noCriticalSub)
open Canon (mapSpace)
open Canon.Bordism (StructuredFamily SurjectsOntoTimesFrom verticalTangent)

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {Y Z : Local.Diagram 2} {s : LowerSet (Local.Face 1 Local.pairIndex)} {L : SSet.{0}}
  (w : (Local.part s).toDiagram ⋙ tensorRight L ⟶ Y) (t : L _⦋0⦌) (y : (mapSpace Y Z) _⦋0⦌)

/-- **An edge without turns has an idle value.** -/
theorem exists_π₀_mk_cellValue_idle (Q : Framed.CriticalData → Prop)
    (f : (Framed.criticalSub Q).toDiagram ⟶ Y) {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋0⦌ ⟶ ⦋2⦌}
    (h : Local.face (d := Local.Index.mk 1 (cellIndex 1 0)) (pairFace α β) ∈ s)
    (z : ((Framed.criticalSub Q).toDiagram.obj (Local.Index.mk 1 (cellIndex 1 0))) _⦋0⦌)
    (hw : (w.app (Local.Index.mk 1 (cellIndex 1 0))).app (op ⦋0⦌) (⟨pairFace α β, h⟩, t) =
      (f.app (Local.Index.mk 1 (cellIndex 1 0))).app (op ⦋0⦌) z)
    (hz : ∀ p ∈ (z.1 : StructuredFamily (Canon.Bordism.fieldStructure Framed.labelType) _ _
        _).family.total,
      SurjectsOntoTimesFrom (verticalTangent (z.1 : StructuredFamily
        (Canon.Bordism.fieldStructure Framed.labelType) _ _ _).family.total p) 0) :
    ∃ x : levelPoint (diagramCells Z) 0, SSet.π₀.mk
      (cellValue ((mapSpace.precomp (Local.insertParam (Local.part s).toDiagram t ≫ w) Z).app
        (op ⦋0⦌) y) α β h) = SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x) := by
  let e : cellIndex 0 0 ⟶ cellIndex 1 0 := (cellIndexFunctor 1 2).map
    ((SimplexCategory.δ (0 : Fin 2), 𝟙 ⦋0⦌) :
      ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌))
  let g : cellIndex 1 0 ⟶ cellIndex 0 0 := (cellIndexFunctor 1 2).map
    ((SimplexCategory.σ (0 : Fin 1), 𝟙 ⦋0⦌) :
      ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌))
  obtain ⟨c, hc⟩ := Generation.exists_π₀_mk_value_idle Q f y (fun i ↦ e i) (fun i ↦ g i)
    (fun i hi ↦ by
      match i, hi with
      | 0, hi => exact absurd rfl hi
      | 1, _ => exact Category.id_comp _) z hz
  exact ⟨c, (π₀_mk_cellValue_member w t y (congrArg SSet.π₀.mk hw)).trans hc.symm⟩

end CobordismLow.DimensionTwo.DualPart

namespace CobordismLow.Local

open DimensionTwo.DualPart

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {Y : Diagram 2} {L : SSet.{0}}

/-- **A family of pairs forces units.** -/
theorem mk_mem_classesOver_pointClasses_of_forced (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C) (w : (part pairRegion).toDiagram ⋙ tensorRight L ⟶ Y)
    (g : noCriticalSub.toDiagram ⟶ Y) {w₀ : (part pairOld).toDiagram ⋙ tensorRight L ⟶ Y}
    (hw₀ : Functor.whiskerRight (Sub.homOfLE (part_mono (pairOld_le.trans pairCell_le)))
      (tensorRight L) ≫ w = w₀)
    (hleft : ∀ t : L _⦋0⦌, ∃ z, SSet.π₀.mk ((w.app (Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌)
        (⟨pairFace (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
          (SimplexCategory.δ (2 : Fin 3)), pairFace_mem (by decide) (by decide)⟩, t)) =
      SSet.π₀.mk ((g.app (Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z))
    (hright : ∀ t : L _⦋0⦌, ∃ z, SSet.π₀.mk ((w.app (Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌)
        (⟨pairFace (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
          (SimplexCategory.δ (0 : Fin 3)), pairFace_mem (by decide) (by decide)⟩, t)) =
      SSet.π₀.mk ((g.app (Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z))
    (hlong : ∀ t : L _⦋0⦌, ∃ z, SSet.π₀.mk ((w.app (Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌)
        (⟨pairFace (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
          (SimplexCategory.δ (1 : Fin 3)), pairFace_mem (by decide) (by decide)⟩, t)) =
      SSet.π₀.mk ((g.app (Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z))
    (y : (mapSpace Y (model C)) _⦋0⦌)
    (hbottom : ∀ t : L _⦋0⦌, ∃ x, SSet.π₀.mk (cellValue
        ((mapSpace.precomp (insertParam (part pairRegion).toDiagram t ≫ w) (model C)).app
          (op ⦋0⦌) y)
        (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
        (pairFace_mem (by decide) (by decide))) =
      SSet.π₀.mk (HigherCat.Bridge.levelMap (SimplexCategory.σ (0 : Fin 1)) x))
    (htop : ∀ t : L _⦋0⦌, ∃ x, SSet.π₀.mk (cellValue
        ((mapSpace.precomp (insertParam (part pairRegion).toDiagram t ≫ w) (model C)).app
          (op ⦋0⦌) y)
        (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)
        (pairFace_mem (by decide) (by decide))) =
      SSet.π₀.mk (HigherCat.Bridge.levelMap (SimplexCategory.σ (0 : Fin 1)) x))
    (hscalar : ∀ t : L _⦋0⦌, HasScalars
      (isSegalSpace_cells_row (isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))
      (isSegalSpace_cells_column (isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))
      (cellValue
        ((mapSpace.precomp (insertParam (part pairRegion).toDiagram t ≫ w) (model C)).app
          (op ⦋0⦌) y)
        (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (pairFace_mem (by decide) (by decide)))) :
    SSet.π₀.mk y ∈ classesOver w₀ (pointClasses (adjunctionClasses hC) L) := by
  have hZ := isSymmetricMonoidalComplete_curry_model hC
  rw [classesOver_pointClasses, Set.mem_iInter]
  intro t
  refine mk_mem_classesOver.2 ⟨_, ?_, isUnitConfiguration_of_vertex
    ((mapSpace.precomp (insertParam (part pairRegion).toDiagram t ≫ w) (model C)).app (op ⦋0⦌) y)
    (isInjectivelyFibrant_model (isTarget_of_isSymmetricMonoidalComplete hC)) hZ ?_ ?_ ?_
    (hbottom t).choose_spec (htop t).choose_spec
    (isAdjointable_model hC hd _) (hscalar t)⟩
  · rw [← hw₀, ← Category.assoc, ← insertParam_naturality, Category.assoc]
    simp only [Canon.mapSpace.precomp_comp]
    rfl
  · exact isIso_ofEdge_cellValue_member_of_π₀_eq w t y hZ g (hleft t).choose_spec
  · exact isIso_ofEdge_cellValue_member_of_π₀_eq w t y hZ g (hright t).choose_spec
  · exact isIso_ofEdge_cellValue_member_of_π₀_eq w t y hZ g (hlong t).choose_spec

end CobordismLow.Local
