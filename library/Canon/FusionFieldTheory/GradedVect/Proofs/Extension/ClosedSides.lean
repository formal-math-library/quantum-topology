/-
The closed square over two inverse sides.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectedInverse

/-!
# The closed square over two inverse sides

If two squares of a row are the images of inverse arrows at a degenerate end, a triangle of the
row over them has a long side in the component of the point. Applied to a sphere cut into the
lower and the upper side, this is the value one of the sphere.

## Main results

* `FusionFieldTheory.Extension.π₀_mk_closedRow_eq_pointCell`: **the long side.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open CobordismLow
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.Local (model)
open FusionFieldTheory.CircleValue (cellMap)
open FusionFieldTheory.TwoDim (pointDiagram pointCell)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- Two arrows that are composites of the same pair of arrows of a Segal space are equal. -/
private theorem eq_of_isComposite {Y : SimplicialObject SSet.{0}} (hY : IsSegalSpace Y)
    {u v c c' : HoArrow Y} (hc : HoArrow.IsComposite u v c) (hc' : HoArrow.IsComposite u v c') :
    c = c' := by
  obtain ⟨x, y, z, a, b, d, hd, rfl, rfl, rfl⟩ := hc
  obtain ⟨x', y', z', a', b', d', hd', ha, hb, rfl⟩ := hc'
  cases ha
  cases hb
  obtain rfl := (SegalComposition.existsUnique hY a b).unique hd hd'
  rfl

/-- **The long side.** A triangle of the row whose short sides are the images of two squares with
the composite the identity of a degenerate edge has its long side in the component of the
point. -/
theorem π₀_mk_closedRow_eq_pointCell
    (hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C)))
    (π : pointDiagram ⟶ model C) (t : ((diagramCells (model C) _⦋1⦌) _⦋2⦌) _⦋0⦌)
    {a : LabelBicat hM oneLabel} {F g : a ⟶ a}
    {kl kb : ((pinned (diagramCells (model C)) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hl : imageAt (pinnedι _) kl = ((diagramCells (model C) _⦋1⦌).δ 2).app (op ⦋0⦌) t)
    (hb : imageAt (pinnedι _) kb = ((diagramCells (model C) _⦋1⦌).δ 0).app (op ⦋0⦌) t)
    (hfl : edgeSource (pinned (diagramCells (model C)) _⦋1⦌) kl = F.edge)
    (hgl : edgeTarget (pinned (diagramCells (model C)) _⦋1⦌) kl = g.edge)
    (hgb : edgeSource (pinned (diagramCells (model C)) _⦋1⦌) kb = g.edge)
    (hfb : edgeTarget (pinned (diagramCells (model C)) _⦋1⦌) kb = F.edge)
    (hF : F.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) (pinPoint (pointCell π 0 0)))
    (hone : (HoPoint.edgeHom (p := F.point) (q := g.point) kl hfl hgl : F ⟶ g) ≫
      (HoPoint.edgeHom (p := g.point) (q := F.point) kb hgb hfb : g ⟶ F) = 𝟙 F) :
    SSet.π₀.mk (((diagramCells (model C) _⦋1⦌).δ 1).app (op ⦋0⦌) t) =
      SSet.π₀.mk (pointCell π 1 1) := by
  let ψ := (pinnedι (diagramCells (model C))).app (op ⦋1⦌)
  have hid : HoPoint.arrow (show F.point ⟶ F.point from 𝟙 F) = HoArrow.id F.edge := rfl
  have h := ((HoPoint.isComposite_arrow_iff (p := F.point) (q := g.point) (r := F.point)
    _ _ _).2 hone).map ψ
  erw [HoPoint.arrow_edgeHom, HoPoint.arrow_edgeHom, hid, HoArrow.id_eq_ofEdge,
    HoArrow.map_ofEdge, HoArrow.map_ofEdge, HoArrow.map_ofEdge] at h
  have h' := HoArrow.isComposite_of_triangle (X := diagramCells (model C) _⦋1⦌) t
  have hs : IsSegalSpace (diagramCells (model C) _⦋1⦌) := isSegalSpace_cells_row hM oneLabel _
  erw [show (ψ.app (op ⦋1⦌)).app (op ⦋0⦌) kl = _ from hl,
    show (ψ.app (op ⦋1⦌)).app (op ⦋0⦌) kb = _ from hb] at h
  have he := congrArg HoArrow.edgeClass (eq_of_isComposite hs h' h)
  rw [HoArrow.edgeClass_ofEdge, HoArrow.edgeClass_ofEdge] at he
  refine he.trans (congrArg SSet.π₀.mk ?_)
  have hψ : mapPoint (pinnedι (diagramCells (model C))) F.edge = pointCell π 1 0 := by
    rw [hF, ← levelMap_mapPoint, mapPoint_pinnedι_pinPoint]
    exact TwoDim.levelMap_pointCell π
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (ψ.naturality (SimplexCategory.σ (0 : Fin 1)).op) (op ⦋0⦌)) F.edge).trans
    ((congrArg _ hψ).trans (TwoDim.map_app_point π _))

end FusionFieldTheory.Extension
