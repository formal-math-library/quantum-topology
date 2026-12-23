/-
The strings of right exact displayed functors.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Columns
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexEdges
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.StringLabels
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.TransEdge

/-!
# The strings of right exact displayed functors

Families of finitely cocomplete linear categories are the points of a diagram of strings, whose
edges are the right exact displayed functors.

## Main definitions

* `FurtherProofs.CatC.rexDiagram`: the diagram of strings of right exact functors.
* `FurtherProofs.CatC.edgeString x y`: right exact displayed functors as edges.
-/

open CategoryTheory HigherCat Simplicial Opposite

namespace FurtherProofs.CatC

open Displayed

/-- The diagram of strings of right exact functors. -/
abbrev rexDiagram : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{1, 1} :=
  rexEdge.toCondition.cellDiagram

/-- The points of the strings of right exact functors over `⟨m⟩`. -/
abbrev RexPoint (m : SegalGamma) : Type 1 :=
  (column rexDiagram m).obj (op ⦋0⦌)

variable {m : SegalGamma}

/-- The displayed category of a point. -/
abbrev RexPoint.val (x : RexPoint m) : Displayed m (Fin 1) :=
  Condition.Cell.val x

theorem RexPoint.isRexFamily (x : RexPoint m) : x.val.IsRexFamily := by
  have := (Condition.Cell.property x).2 (OrderHom.const (Fin 2) 0)
  have h := this.isRexFamily 0
  exact (vertex_obj x.val 0) ▸ h

theorem Displayed.IsRexEdge.prop {W : Displayed m (Fin 2)} (hW : W.IsRexEdge) :
    rexEdge.toCondition.prop W :=
  ⟨hW.hasPushes, fun t => hW.restrict (𝟙 m) t⟩

/-- The edge of a right exact displayed functor, as a string. -/
def edgeString (x y : RexPoint m) : RexHom x.val y.val ⥤ Strings ![x, y] where
  obj F := ⟨⟨mapEdge F.map, (isRexEdge_mapEdge x.isRexFamily y.isRexFamily F.isRexMap).prop⟩,
    Fin.forall_fin_two.2 ⟨Condition.Cell.ext_val (vertex_zero_mapEdge F.map),
      Condition.Cell.ext_val (vertex_one_mapEdge F.map)⟩⟩
  map t := ⟨transMap t, isVertical_transMap t⟩
  map_id F := ObjectProperty.hom_ext _ (Subtype.ext (transMap_id F.map))
  map_comp s t := ObjectProperty.hom_ext _ (Subtype.ext (transMap_comp s t))

end FurtherProofs.CatC
