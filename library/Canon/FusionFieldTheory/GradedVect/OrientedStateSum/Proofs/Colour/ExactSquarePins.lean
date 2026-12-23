/-
Squares with degenerate ends as pinned squares.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ExactArrows
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.HomLines
import Canon.FusionFieldTheory.Proofs.Extension.RowPins
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.StrictPins

/-!
# Squares with degenerate ends as pinned squares

A square with degenerate ends, as an arrow of arrows out of the unit with constant paths, has as
pinned square the square with the constant pins of the unit and of the object at its columns.

## Main results

* `FusionFieldTheory.Colour.homPins_exactSquare`: **the pinned square.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.CosliceTwo
open FusionFieldTheory.Dualizable (objMark)

noncomputable section

namespace FusionFieldTheory.Colour

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ} {e : (levelSpace Z 0).Obj} {y : (levelSpace Z m).Obj}
  (s : levelPoint (entryCells Z m ⦋1⦌) 1)
  (hs : mapPoint (endsLeg Z m) s =
    ((degenerate Z m (linePlace ⦋0⦌ ⦋1⦌ ⦋0⦌) (unitObjectAt Z m e),
      degenerate Z m (linePlace ⦋0⦌ ⦋1⦌ ⦋0⦌) y) : _ × _))

include hs in
/-- The edge of a square with degenerate ends lifts the square with constant paths. -/
theorem exists_flatEdge_exactSquare :
    ∃ (a : Δ[0] ⟶ ((levelSpace Z m).curry.obj (op ⦋1⦌)).obj ((onePlace 1).op.obj (op ⦋1⦌)))
      (w : a ≫ (Dualizable.arrowEnds (levelSpace Z m)).app (op ⦋1⦌) = 𝟙 _ ≫
        (Dualizable.objPair (levelSpace Z m) (unitObjectAt Z m e) y).app (op ⦋1⦌)),
      flatEdge (exactSquare Z m e y s hs) = SSet.yonedaEquiv (homLift (op ⦋1⦌) w) ∧
      a = SSet.const s ≫ ((levelSpace Z m).curry.obj (op ⦋1⦌)).map (placeEdge (n := 0)).op := by
  let Y := levelSpace Z m
  let a : Δ[0] ⟶ (Y.curry.obj (op ⦋1⦌)).obj ((onePlace 1).op.obj (op ⦋1⦌)) :=
    SSet.const s ≫ (Y.curry.obj (op ⦋1⦌)).map (placeEdge (n := 0)).op
  have w : a ≫ (Dualizable.arrowEnds Y).app (op ⦋1⦌) = 𝟙 _ ≫
      (Dualizable.objPair Y (unitObjectAt Z m e) y).app (op ⦋1⦌) := by
    refine (Category.assoc _ _ _).trans ((congrArg (SSet.const s ≫ ·)
      ((CartesianMonoidalCategory.lift (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).naturality (placeEdge (n := 0)).op)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_
      ((CartesianMonoidalCategory.lift (Y.objPoint (unitObjectAt Z m e))
        (Y.objPoint y)).naturality (placeEdge (n := 0)).op).symm)
    exact congrArg (· ≫ _) ((exactSquare_spec Z m e y s hs).trans (Category.id_comp _))
  refine ⟨a, w, ?_, rfl⟩
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  dsimp only [homLift, unitArrows, NUpleSimplicialSpace.homSpace, hoPullbackFunctor]
  exact (hoPullback.lift_map _ _ _ _ _ _).trans
    (hoPullback.lift_congr _ rfl (Category.id_comp _))

/-- The index of a square over the index of a square of the last two directions. -/
def squarePlace : (cellIndexFunctor 1 3).obj (⦋1⦌, ⦋1⦌) ⟶ linePlace ⦋1⦌ ⦋1⦌ ⦋0⦌ :=
  triple (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) (SimplexCategory.const _ _ 0)

/-- **The pinned square of a square with degenerate ends.** -/
theorem homPins_exactSquare {k : ((pinned (NUpleSimplicialSpace.cells 1 (levelSpace Z m)) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk : imageAt (pinnedι _) k = ((levelSpace Z m).map squarePlace.op).app (op ⦋0⦌) s)
    (hv : ∀ v : Fin 2, ∃ z, columnAt v k = Extension.degenerateColumn 1 (pinPoint z)) :
    homPins (unitObjectAt Z m e) y (exactSquare Z m e y s hs) = k := by
  obtain ⟨a, w, hS, ha⟩ := exists_flatEdge_exactSquare s hs
  have hv : ∀ v : Fin 2, columnAt v k = Extension.degenerateColumn 1
      (pinPoint (objMark (levelSpace Z m) (![unitObjectAt Z m e, y] v))) := fun v ↦ by
    obtain ⟨z, hz⟩ := hv v
    refine hz.trans (congrArg (fun t ↦ Extension.degenerateColumn 1 (pinPoint t)) ?_)
    have hcol := congrArg (columnAt v) hk
    rw [columnAt_imageAt, hz] at hcol
    have h₀ := congrArg (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) hcol
    rw [rowAt_imageAt, Extension.rowAt_degenerateColumn, Extension.degenerateColumn_zero] at h₀
    refine (mapPoint_pinnedι_pinPoint z).symm.trans (h₀.trans ?_)
    let Y := levelSpace Z m
    let i : linePlace ⦋0⦌ ⦋1⦌ ⦋0⦌ ⟶ linePlace ⦋1⦌ ⦋1⦌ ⦋0⦌ := squareEndPlace v ⦋1⦌ ⦋0⦌
    let f : (cellIndexFunctor 1 3).obj (⦋0⦌, ⦋0⦌) ⟶ linePlace ⦋0⦌ ⦋1⦌ ⦋0⦌ :=
      triple (𝟙 ⦋0⦌) (SimplexCategory.const _ _ 0) (SimplexCategory.const _ _ 0)
    have hi : (Y.map i.op).app (op ⦋0⦌) s =
        degenerate Z m (linePlace ⦋0⦌ ⦋1⦌ ⦋0⦌) (![unitObjectAt Z m e, y] v) := by
      fin_cases v
      · exact congrArg Prod.fst hs
      · exact congrArg Prod.snd hs
    refine Eq.trans ?_ ((congrArg ((Y.map f.op).app (op ⦋0⦌)) hi).trans (map_degenerate Z m f _))
    refine Eq.trans ?_ (map_app_map_app (n := 1) (Y := Y) f i s).symm
    refine (congrArg ((Y.map _).app (op ⦋0⦌)) (map_app_map_app (n := 1) (Y := Y) _ _ s)).trans
      ((map_app_map_app (n := 1) (Y := Y) _ _ s).trans ?_)
    refine congrArg (fun t ↦ (Y.map (Quiver.Hom.op t)).app (op ⦋0⦌) s) (funext fun j ↦ ?_)
    fin_cases j
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ by fin_cases j; rfl))
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ by fin_cases j; rfl))
    · exact SimplexCategory.isTerminalZero.hom_ext _ _
  have h : homPins (unitObjectAt Z m e) y (exactSquare Z m e y s hs) = SSet.yonedaEquiv
      (homLift (op ⦋1⦌) w ≫ (Dualizable.pairPins (levelSpace Z m) (unitObjectAt Z m e) y).app (op ⦋1⦌)) :=
    (congrArg _ hS).trans (SSet.yonedaEquiv_comp _ _).symm
  refine pinned_grid_ext ?_ fun v ↦ ?_
  · refine Eq.trans ?_ hk.symm
    rw [h]
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [homLift_comp_pairPins]
    refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (hoPullback.map_fst _ _ _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (hoPullback.lift_fst _)))))).trans ?_
    subst ha
    refine (congrArg SSet.yonedaEquiv ((congrArg (· ≫ _) (SSet.const_comp _ _)).trans
      (SSet.const_comp _ _))).trans ((SSet.yonedaEquiv_const _).trans ?_)
    refine (map_app_map_app (n := 1) (Y := levelSpace Z m) _ _ s).trans ?_
    refine congrArg (fun t => ((levelSpace Z m).map (Quiver.Hom.op t)).app (op ⦋0⦌) s) ?_
    refine funext fun i => ?_
    fin_cases i
    · rfl
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
    · exact SimplexCategory.isTerminalZero.hom_ext _ _
  · refine Eq.trans ?_ (hv v).symm
    rw [h]
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    refine (congrArg SSet.yonedaEquiv (homLift_pairPins_vertex (op ⦋1⦌) w v)).trans ?_
    exact SSet.yonedaEquiv_comp _ _

end FusionFieldTheory.Colour

end
