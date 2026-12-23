/-
Fixed points of the rotations of space over an oriented theory from the counits over its unit.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.MinimumUnit
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OuterVertices
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.RightSide
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.RightValue
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SpatialFixedPoint
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.VectUnitLoops
import Canon.FusionFieldTheory.Proofs.Core.Presentation

/-!
# The fixed point of space from the counits

In a union of components with duals of a presentation of the 3-category of finite tensor
categories the unit has no higher loops, and the square of the lower edge of the boundary of an
oriented theory of surfaces carries a unit. So such a theory gives a homotopy fixed point of the
rotations of space as soon as the upper edge ends where the lower one starts and the squares of
right adjoints of the lower edge carrying counits over the same triangle are joined to that of the
upper edge.

* `FusionFieldTheory.Extension.exists_spatialFixedPoint_of_counit`: the statement.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat.Bridge HigherBord Canon.Bordism
open HigherCat hiding cellIndex mapSpace
open CobordismLow
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Slices (appendLast)
open CobordismGeneral.Values
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {k : Type} [Field k] [PerfectField k] {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- **The fixed point of space from the counits.** If, for every triangle over which the square of
the lower edge of the boundary of an oriented theory of surfaces carries a unit, the squares of
right adjoints of the lower edge carrying counits over the triangle are joined to that of the upper
edge relative to the first and last side, and the upper edge ends where the lower one starts, then
the theory gives a homotopy fixed point of the rotations of space with its value at the point. -/
theorem exists_spatialFixedPoint_of_counit (P : TensorCat.TCPresentation k A) {ι : D ⟶ A}
    (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K))
    (hD : IsSymmetricMonoidalComplete D) (hd : HasDuals D)
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)
    (hend : endOf (upperEdge (boundarySlices W)) = startOf (lowerEdge (boundarySlices W)))
    (huniq : ∀ (z : levelPoint (diagramCells (appendLast 2 ⋙ lastThree 0 ⋙ Local.model D)) 2),
      IsUnitSquare (edgeRows (isSymmetricMonoidalComplete_plane_model hD))
        (edgeColumns (isSymmetricMonoidalComplete_plane_model hD))
        (planeEdge (lowerEdge (boundarySlices W))) z →
      ∀ (e : levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ lastThree 0 ⋙ Local.model D)) 1)
        (hey : startOf e = endOf (lowerEdge (boundarySlices W)))
        (hex : endOf e = startOf (lowerEdge (boundarySlices W))),
      IsCounitSquare (edgeRows (isSymmetricMonoidalComplete_plane_model hD))
        (edgeColumns (isSymmetricMonoidalComplete_plane_model hD)) (planeEdge e) z →
      Nonempty (valueArr (edgeRows (isSymmetricMonoidalComplete_edge_model hD))
          (edgeColumns (isSymmetricMonoidalComplete_edge_model hD))
          (lowerEdge (boundarySlices W)) rfl rfl ⊣
        valueArr (edgeRows (isSymmetricMonoidalComplete_edge_model hD))
          (edgeColumns (isSymmetricMonoidalComplete_edge_model hD)) e hey hex) →
      ∃ R : (Δ[1] : SSet.{0}) ⟶
          (diagramCells (appendLast 2 ⋙ lastThree 0 ⋙ Local.model D) _⦋1⦌) _⦋1⦌,
        intervalVertex 0 ≫ R = SSet.const (planeEdge e) ∧
        intervalVertex 1 ≫ R = SSet.const (planeEdge (upperEdge (boundarySlices W))) ∧
        R ≫ (diagramCells (appendLast 2 ⋙ lastThree 0 ⋙ Local.model D) _⦋1⦌).map
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
          SSet.const (((lastThree 0 ⋙ Local.model D).map (eqToHom planePointIndex)).app
            (op ⦋0⦌) (endOf (lowerEdge (boundarySlices W)))) ∧
        R ≫ (diagramCells (appendLast 2 ⋙ lastThree 0 ⋙ Local.model D) _⦋1⦌).map
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
          SSet.const (((lastThree 0 ⋙ Local.model D).map (eqToHom planePointIndex)).app
            (op ⦋0⦌) (startOf (lowerEdge (boundarySlices W))))) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A (Matrix.rotationGroup.inclusion 3)
    ∃ h : (homotopyFixedPoints
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
        (symmMonoidalFun (PBordFrGamma 3 3) A).core) _⦋0⦌,
      SSet.π₀.mk ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌)
          ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h)) =
        SSet.π₀.mk (((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌)
          ((boundaryValue D).app (op ⦋0⦌) W)) := by
  refine exists_spatialFixedPoint_of_rightSide hι hD hd
    (Core.isTruncatedSpace_core P) W fun b hb hl ↦ ?_
  obtain ⟨z, hU⟩ := exists_isUnitSquare_lowerEdge W hD hd
  exact exists_rightEdge_of_counit hD hd (boundarySlices W) rfl rfl
    (startOf_upperEdge (boundarySlices W)) hend (SSet.const (upperEdge (boundarySlices W)))
    (SSet.comp_const _ _) (SSet.comp_const _ _)
    ((SSet.const_comp _ _).trans (congrArg SSet.const
      ((edgeSource_zeroColumn _).1.trans (startOf_upperEdge (boundarySlices W)))))
    hU (huniq z hU)
    (loopsConnected_fibrePoint_upperEdge_end hD (loopsConnected_idHom_unit P hι) _) b hb hl

end FusionFieldTheory.Extension
