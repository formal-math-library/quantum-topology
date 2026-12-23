import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.MinimumClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapTriangle

/-!
# The middle triangle of the first births is a cut circle

The middle triangle of a configuration of a birth of indices zero and one is joined, without
critical points, to the cut circle whose colour turns once.  So a map out of the bordisms with
these births has there, at every parameter, the value of that circle.

## Main definitions

* `CobordismLow.Slices.middleRead`: the index of a cut edge read as one of triangles.

## Main results

* `CobordismLow.Local.π₀_mk_cellValue_middle`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge HigherBord
open CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.Generation (vertexApp noCriticalSub noCriticalSub_le minimumSub_le
  saddleSub saddleSub_le birthSub)
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

noncomputable section

namespace CobordismLow.Slices

/-- The index of an edge with a cut, read as the one of triangles. -/
def middleRead : Local.Index.mk 1 cutEdgeIndex ⟶ Local.Index.mk 1 (DualPart.cellIndex 2 0) :=
  Local.vertexIndex 1 fun i ↦ match i with
    | 0 => 𝟙 ⦋2⦌
    | 1 => 𝟙 ⦋0⦌

/-- The middle triangle of a configuration is the top of its corner. -/
theorem pairFace_middle :
    pairFace (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) = topTriangle ≫ middleRead := by
  refine Prod.ext (Category.id_comp _).symm (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  match i with
  | 0 => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun q ↦ by fin_cases q <;> rfl))
  | 1 => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦ by fin_cases q; rfl))

end CobordismLow.Slices

namespace CobordismLow.Local

open CobordismLow.Sites (birthZeroOneOld birthZeroOnePair)
open CobordismLow.Slices (directionSimplices middleRead topTriangle cutEdgeIndex capEdge curveMap
  circleRead circleVertex capColour colouredFrameType Directions)

/-- **The value at the middle triangle is that of the cut circle.** -/
theorem π₀_mk_cellValue_middle {Z : Diagram 2} (y : (mapSpace birthSub.toDiagram Z) _⦋0⦌)
    (t : directionSimplices _⦋0⦌) :
    SSet.π₀.mk (cellValue ((mapSpace.precomp (insertParam (part pairRegion).toDiagram t ≫
          birthZeroOnePair ≫ Sub.homOfLE saddleSub_le) Z).app (op ⦋0⦌) y)
        (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (pairFace_mem (by decide) (by decide))) =
      SSet.π₀.mk ((((curveMap ≫
          Sub.homOfLE (noCriticalSub_le.trans (minimumSub_le.trans saddleSub_le))).app
            (Index.mk 1 cutEdgeIndex)) ≫ vertexApp y (Index.mk 1 cutEdgeIndex) ≫
              Z.map middleRead).app (op ⦋0⦌)
        (((Opens.fieldBord (colouredFrameType Directions)).map circleRead).app (op ⦋0⦌)
          (circleVertex capColour))) := by
  obtain ⟨h, e⟩ := Slices.exists_π₀_mk_topTriangle
    (le_trans (cornerBoundary_le) pairCorner_le_old Slices.face_topTriangle_mem) t
  have e' := congrArg (SSet.mapπ₀ ((Sub.homOfLE
    (noCriticalSub_le.trans (minimumSub_le.trans saddleSub_le))).app (Index.mk 1 cutEdgeIndex) ≫
      birthSub.toDiagram.map middleRead)) (e.trans Slices.π₀_mk_capEdge)
  replace e' := (SSet.mapπ₀_mk _ _).symm.trans (e'.trans (SSet.mapπ₀_mk _ _))
  refine (π₀_mk_cellValue_member _ t y (Eq.trans (congrArg SSet.π₀.mk ?_) e')).trans ?_
  · refine Subtype.ext ?_
    have n := ConcreteCategory.congr_hom (NatTrans.congr_app
      ((birthZeroOnePair ≫ Sub.homOfLE saddleSub_le).naturality middleRead) (op ⦋0⦌))
      ((⟨topTriangle, pairCell_le (pairOld_le (pairCorner_le_old
        (cornerBoundary_le Slices.face_topTriangle_mem)))⟩, t) :
        (((part pairRegion).toDiagram ⋙ tensorRight directionSimplices).obj
          (Index.mk 1 cutEdgeIndex)) _⦋0⦌)
    refine Eq.trans ?_ (congrArg Subtype.val n)
    exact congrArg (fun u ↦ (((birthZeroOnePair ≫ Sub.homOfLE saddleSub_le).app _).app (op ⦋0⦌)
      (u, t)).1) (Subtype.ext Slices.pairFace_middle)
  · rw [← DimensionTwo.Generation.vertexApp_naturality]
    rfl

end CobordismLow.Local

end
