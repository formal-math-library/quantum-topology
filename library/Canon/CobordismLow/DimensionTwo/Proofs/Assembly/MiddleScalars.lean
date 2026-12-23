import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.MiddleTriangle
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CircleBendings

/-!
# The scalars of the middle triangles of the first births

The middle triangle of the births of indices zero and one has the value of a cut circle, whose two
elbows bend the endomorphisms of the middle point by equivalences.  So it has scalars and every
map out of these births lies over families of unit configurations.

## Main results

* `CobordismLow.Local.hasScalars_cellValue_middle`
* `CobordismLow.Local.mk_mem_classesOver_birthZeroOne`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherBord
open CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

noncomputable section

namespace CobordismLow.Local


open CobordismLow.DimensionTwo.Generation (vertexApp noCriticalSub noCriticalSub_le minimumSub_le
  saddleSub saddleSub_le birthSub)
open CobordismLow.Slices

/-- **The middle triangle of the first births has the value of the cut circle.** -/
theorem π₀_mk_cellValue_middle_curve {Z : Diagram 2} (y : birthSub.toDiagram ⟶ Z)
    (t : directionSimplices _⦋0⦌) :
    SSet.π₀.mk (cellValue ((mapSpace.precomp (insertParam (part pairRegion).toDiagram t ≫
          Sites.birthZeroOnePair ≫ Sub.homOfLE saddleSub_le) Z).app (op ⦋0⦌) (mapSpace.ofHom y))
        (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (pairFace_mem (by decide) (by decide))) =
      SSet.π₀.mk (curveCell (curveMap ≫ Sub.homOfLE
        (noCriticalSub_le.trans (minimumSub_le.trans saddleSub_le)) ≫ y)
          (circleVertex capColour)) := by
  refine (π₀_mk_cellValue_middle _ t).trans (congrArg SSet.π₀.mk ?_)
  rw [← Generation.vertexApp_naturality]
  have hr : circleRead ≫ forgetLast.map middleRead = cellRead 1 2 :=
    Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun i ↦ by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦ by fin_cases q <;> rfl))))
  have n := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((curveMap ≫ Sub.homOfLE (noCriticalSub_le.trans (minimumSub_le.trans saddleSub_le))).naturality
      middleRead) (op ⦋0⦌))
    (((Opens.fieldBord (colouredFrameType Directions)).map circleRead).app (op ⦋0⦌)
          (circleVertex capColour))
  refine (congrArg ((Generation.vertexApp (mapSpace.ofHom y) _).app (op ⦋0⦌)) n.symm).trans ?_
  refine congrArg (fun z ↦ (y.app _).app (op ⦋0⦌)
    (((curveMap ≫ Sub.homOfLE (noCriticalSub_le.trans (minimumSub_le.trans saddleSub_le))).app
      _).app (op ⦋0⦌) z)) ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((Opens.fieldBord (colouredFrameType Directions)).map_comp circleRead _) (op ⦋0⦌)) _).symm.trans
    (congrArg (fun r ↦ ((Opens.fieldBord (colouredFrameType Directions)).map r).app (op ⦋0⦌)
      (circleVertex capColour)) hr)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **The middle triangles of the first births have scalars.** -/
theorem hasScalars_cellValue_middle (hC : IsSymmetricMonoidalComplete C)
    (y : (mapSpace birthSub.toDiagram (model C)) _⦋0⦌) (t : directionSimplices _⦋0⦌) :
    HasScalars (isSegalSpace_cells_row (isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))
      (isSegalSpace_cells_column (isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))
      (cellValue ((mapSpace.precomp (insertParam (part pairRegion).toDiagram t ≫
          Sites.birthZeroOnePair ≫ Sub.homOfLE saddleSub_le) (model C)).app (op ⦋0⦌) y)
        (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (pairFace_mem (by decide) (by decide))) := by
  obtain ⟨y, rfl⟩ := mapSpace.ofHom_surjective y
  obtain ⟨a, b, c, f, g, M, r, hT, h⟩ := hasScalars_curveCell_circle
    (curveMap ≫ Sub.homOfLE (noCriticalSub_le.trans (minimumSub_le.trans saddleSub_le)) ≫ y)
    (isSymmetricMonoidalComplete_curry_model hC)
    (isInjectivelyFibrant_model (isTarget_of_isSymmetricMonoidalComplete hC)) capColour
  exact ⟨a, b, c, f, g, M, r, (π₀_mk_cellValue_middle_curve y t).trans hT, h⟩

/-- **Every map lies over families of unit configurations on the first births.** -/
theorem mk_mem_classesOver_birthZeroOne (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (y : (mapSpace birthSub.toDiagram (model C)) _⦋0⦌) :
    SSet.π₀.mk y ∈ classesOver (Sites.birthZeroOneOld ≫
        Sub.homOfLE (minimumSub_le.trans saddleSub_le))
      (pointClasses (adjunctionClasses hC) directionSimplices) :=
  mk_mem_classesOver_birthZeroOneOld hC hd y (hasScalars_cellValue_middle hC y)

end CobordismLow.Local
