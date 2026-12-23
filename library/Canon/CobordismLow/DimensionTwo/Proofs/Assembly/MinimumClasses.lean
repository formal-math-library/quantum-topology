import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.CapClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.BirthsAttached
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.IdleFaces
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ForcedBirth

/-!
# Every map sees unit configurations on the births of indices zero and one

In the configurations of the births of indices zero and one the regular boxes have no critical
points, the long box is joined through the births to a box without any and the two outer critical
edges have no turns.  So for a target with duals every map out of the bordisms with these births
lies over families of unit configurations, as soon as the middle triangles have scalars.

## Main results

* `CobordismLow.Sites.PairData.exists_π₀_mk_long`: the long box is joined to one without critical
  points.
* `CobordismLow.Local.mk_mem_classesOver_birthZeroOneOld`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge HigherBord
open CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.Generation (noCriticalSub noCriticalSub_le minimumSub_le saddleSub
  saddleSub_le birthSub)
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

noncomputable section

namespace CobordismLow.Sites

variable {P : Type} [TopologicalSpace P] [T2Space P] {S : SSet.{0}}
  (Rd : DimensionOne.SimplexReading S P)

/-- A long box of sign one is joined among the births of indices zero and one to a box without
critical points. -/
theorem PairData.exists_π₀_mk_long (A : PairData P 1) {d : Local.Index 2}
    (g : Local.Index.mk 1 Local.unitIndex ⟶ d) (t : S _⦋0⦌)
    (hmem : birthSub.Mem (((A.pairMap Rd).app d).app (op ⦋0⦌)
      ((longRegion.app d).app (op ⦋0⦌) g, t))) :
    ∃ z : (noCriticalSub.toDiagram.obj d) _⦋0⦌,
      SSet.π₀.mk (⟨_, hmem⟩ : (birthSub.toDiagram.obj d) _⦋0⦌) =
        SSet.π₀.mk (((Local.Sub.homOfLE
          (noCriticalSub_le.trans (minimumSub_le.trans saddleSub_le))).app d).app (op ⦋0⦌) z) := by
  let G := Local.Sub.lift (A.bendCylinder Rd) birthSub fun z ↦
    birthStepSub_le_birthSub _ (A.bendCylinder_mem_birthStepSub Rd z)
  let X := Local.corep (Local.Index.mk 1 Local.unitIndex) ⋙ tensorRight S
  let q : (X.obj d) _⦋0⦌ := (g, t)
  have e : SSet.π₀.mk (((SSet.ι₀ : X.obj d ⟶ _) ≫ G.app d).app (op ⦋0⦌) q) =
      SSet.π₀.mk (((SSet.ι₁ : X.obj d ⟶ _) ≫ G.app d).app (op ⦋0⦌) q) :=
    (Canon.IsHomotopic.of_homotopy (G.app d) rfl rfl).π₀_mk_eq q
  refine ⟨⟨_, A.bendEnd_mem_noCriticalSub Rd q⟩,
    Eq.trans (congrArg SSet.π₀.mk (Subtype.ext ?_)) e⟩
  have h₂ : ((Functor.whiskerRight longRegion (tensorRight S) ≫ A.pairMap Rd).app d).app
      (op ⦋0⦌) q =
      ((A.pairMap Rd).app d).app (op ⦋0⦌) ((longRegion.app d).app (op ⦋0⦌) g, t) := by
    rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply]
    rfl
  refine h₂.symm.trans ?_
  rw [← A.start_bendCylinder Rd, NatTrans.comp_app, NatTrans.comp_app,
    ConcreteCategory.comp_apply, NatTrans.comp_app, ConcreteCategory.comp_apply]
  rfl

end CobordismLow.Sites

namespace CobordismLow.Local

open CobordismLow.Sites (birthZeroOneOld birthZeroOnePair rotatedFrames stdReading)
open CobordismLow.Slices (directionSimplices)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The long boxes of the births of indices zero and one are joined to boxes without critical
points. -/
theorem exists_π₀_mk_birthZeroOnePair_long (t : directionSimplices _⦋0⦌) :
    ∃ z, SSet.π₀.mk (((birthZeroOnePair ≫ Sub.homOfLE saddleSub_le).app
        (Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌)
        (⟨pairFace (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
          (SimplexCategory.δ (1 : Fin 3)), pairFace_mem (by decide) (by decide)⟩, t)) =
      SSet.π₀.mk (((Sub.homOfLE (noCriticalSub_le.trans (minimumSub_le.trans saddleSub_le))).app
        (Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z) := by
  obtain ⟨gc, hc⟩ := pairFace_eq_faceHom
    (α := SimplexCategory.mkOfLe (n := 3) 0 3 (by decide)) (β := SimplexCategory.δ (1 : Fin 3))
    (v := longVertices) (fun q ↦ by fin_cases q <;> rfl) (fun q ↦ by fin_cases q <;> rfl)
  obtain ⟨z, hz⟩ := rotatedFrames.exists_π₀_mk_long (stdReading _) gc t
    (saddleSub_le _ ((birthZeroOnePair.app _).app _
      ((Sites.longRegion.app _).app _ gc, t)).2)
  refine ⟨z, Eq.trans (congrArg SSet.π₀.mk (Subtype.ext ?_)) hz⟩
  exact congrArg (fun u ↦ ((rotatedFrames.pairMap (stdReading _)).app _).app (op ⦋0⦌) (u, t))
    (Subtype.ext hc)

/-- The bottom of the lower right boxes of the births of indices zero and one is idle. -/
theorem exists_π₀_mk_birthZeroOnePair_bottom {Z : Diagram 2}
    (y : (mapSpace birthSub.toDiagram Z) _⦋0⦌) (t : directionSimplices _⦋0⦌) :
    ∃ x, SSet.π₀.mk (cellValue ((mapSpace.precomp (insertParam (part pairRegion).toDiagram t ≫
        birthZeroOnePair ≫ Sub.homOfLE saddleSub_le) Z).app (op ⦋0⦌) y)
        (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
        (pairFace_mem (by decide) (by decide))) =
      SSet.π₀.mk (HigherCat.Bridge.levelMap (SimplexCategory.σ (0 : Fin 1)) x) :=
  exists_π₀_mk_cellValue_idle _ t y _ (𝟙 birthSub.toDiagram) _
    ⟨_, saddleSub_le _ ((birthZeroOnePair.app _).app _ (⟨_, pairFace_mem (by decide) (by decide)⟩,
      t)).2⟩ rfl (rotatedFrames.surjects_pairMap_bottom (stdReading _) _
        (fun j ↦ show (1 : Fin 4) ≤ (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)).toOrderHom
          j by revert j; decide) fun _ ↦ rfl)

/-- **Every map lies over families of unit configurations on the first births**, when the middle
triangles have scalars. -/
theorem mk_mem_classesOver_birthZeroOneOld (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (y : (mapSpace birthSub.toDiagram (model C)) _⦋0⦌)
    (hscalar : ∀ t : directionSimplices _⦋0⦌, HasScalars
      (isSegalSpace_cells_row (isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))
      (isSegalSpace_cells_column (isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))
      (cellValue ((mapSpace.precomp (insertParam (part pairRegion).toDiagram t ≫ birthZeroOnePair ≫
          Sub.homOfLE saddleSub_le) (model C)).app (op ⦋0⦌) y)
        (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (pairFace_mem (by decide) (by decide)))) :
    SSet.π₀.mk y ∈ classesOver (birthZeroOneOld ≫ Sub.homOfLE (minimumSub_le.trans saddleSub_le))
      (pointClasses (adjunctionClasses hC) directionSimplices) := by
  obtain ⟨gl, hl⟩ := pairFace_eq_faceHom
    (α := SimplexCategory.mkOfLe (n := 3) 0 1 (by decide)) (β := SimplexCategory.δ (2 : Fin 3))
    (v := boxVertices 0 1 (by decide) 0 1 (by decide)) (fun q ↦ by fin_cases q <;> rfl)
    (fun q ↦ by fin_cases q <;> rfl)
  obtain ⟨gr, hr⟩ := pairFace_eq_faceHom
    (α := SimplexCategory.mkOfLe (n := 3) 2 3 (by decide)) (β := SimplexCategory.δ (0 : Fin 3))
    (v := boxVertices 2 3 (by decide) 1 2 (by decide)) (fun q ↦ by fin_cases q <;> rfl)
    (fun q ↦ by fin_cases q <;> rfl)
  refine mk_mem_classesOver_pointClasses_of_forced hC hd
    (birthZeroOnePair ≫ Sub.homOfLE saddleSub_le)
    (Sub.homOfLE (noCriticalSub_le.trans (minimumSub_le.trans saddleSub_le))) ?_
    (fun t ↦ ⟨⟨_, rotatedFrames.pairMap_mem_noCriticalSub_lowerLeft (stdReading _) gl _ hl⟩, rfl⟩)
    (fun t ↦ ⟨⟨_, rotatedFrames.pairMap_mem_noCriticalSub_upperRight (stdReading _) gr _ hr⟩, rfl⟩)
    exists_π₀_mk_birthZeroOnePair_long y (exists_π₀_mk_birthZeroOnePair_bottom y) (fun t ↦ ?_)
    hscalar
  · rfl
  · exact exists_π₀_mk_cellValue_idle _ t y _ (𝟙 birthSub.toDiagram) _
      ⟨_, saddleSub_le _ ((birthZeroOnePair.app _).app _ (⟨_, pairFace_mem (by decide) (by decide)⟩,
        t)).2⟩ rfl (rotatedFrames.surjects_pairMap_top (stdReading _) _
          (fun j ↦ show (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)).toOrderHom j ≤ (2 : Fin 4)
            by revert j; decide) fun _ ↦ rfl)

end CobordismLow.Local

end
