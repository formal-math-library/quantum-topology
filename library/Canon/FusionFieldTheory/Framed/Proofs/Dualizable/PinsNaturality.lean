/-
Arrows as pinned edges are natural in maps of fold Segal spaces.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.HomBridge
import Canon.HigherCat.LoopGamma

/-!
# Arrows as pinned edges are natural

A map of multiple simplicial spaces carries the pinned edge of an arrow, and the pinned cell of an
arrow between arrows, to those of the images.

## Main results

* `FusionFieldTheory.Dualizable.homSpaceMapOfEq_comp_pairPins`: the naturality.
* `FusionFieldTheory.Dualizable.mapPoint_edge_arrFunctor`: on edges.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.Dualizable

variable {n : ℕ} {X X' : NUpleSimplicialSpace.{u} (n + 2)} (φ : X ⟶ X')

/-- A map carries the marks of objects to the marks of their images. -/
theorem mapPoint_objMark (x : X.Obj) :
    mapPoint (Bridge.cellsMap 1 φ) (objMark X x) = objMark X' (objMap φ x) :=
  congrArg (fun k => k.app (op ⦋0⦌) x)
    (φ.naturality (toZero ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌))).op)

/-- The identification of the levels with those of the cells is natural. -/
theorem curryMap_placeInv (a b : SimplexCategoryᵒᵖ) :
    ((curryMap φ).app a).app ((onePlace n).op.obj b) ≫ (placeInv X' a).app b =
      (placeInv X a).app b ≫ ((Bridge.cellsMap 1 φ).app a).app b :=
  (φ.naturality _).symm

variable {x y : X.Obj} {x' y' : X'.Obj} (hx : objMap φ x = x') (hy : objMap φ y = y')

/-- **Arrows as pinned edges are natural.** -/
theorem homSpaceMapOfEq_comp_pairPins (b : SimplexCategoryᵒᵖ) :
    (homSpaceMapOfEq φ hx hy).app ((onePlace n).op.obj b) ≫ (pairPins X' x' y').app b =
      (pairPins X x y).app b ≫ ((Bridge.pinnedMap (Bridge.cellsMap 1 φ)).app (op ⦋1⦌)).app b := by
  subst hx hy
  dsimp only [homSpaceMapOfEq, pairPins, hoPullbackFunctor.map, Bridge.pinnedMap, hoPullbackRows.map,
    homSpace, hoPullbackFunctor, Bridge.pinned, hoPullbackRows]
  erw [hoPullback.map_comp, hoPullback.map_comp]
  refine hoPullback.map_congr _ _ (curryMap_placeInv φ _ b) ?_ ?_
  · refine (Category.id_comp _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
    exact congrArg SSet.const (funext fun v : Fin 2 => by
      fin_cases v
      · exact (mapPoint_objMark φ x).symm
      · exact (mapPoint_objMark φ y).symm)
  · refine vertexPower.hom_ext fun v : Fin 2 => ?_
    fin_cases v
    · exact congrArg (fst _ _ ≫ ·) (curryMap_placeInv φ _ b)
    · exact congrArg (snd _ _ ≫ ·) (curryMap_placeInv φ _ b)

variable (hX : IsCompleteNFoldSegal X) (hX' : IsCompleteNFoldSegal X')

/-- The edge of the image of an arrow is the image of its edge. -/
theorem mapPoint_edge_arrFunctor (a : (X.homSpace x y).Obj) :
    mapPoint (Bridge.pinnedMap (Bridge.cellsMap 1 φ)) ((arrFunctor hX x y).obj (hoCat.mk a)).edge =
      ((arrFunctor hX' x' y').obj (hoCat.mk (objMap (homSpaceMapOfEq φ hx hy) a))).edge := by
  refine Eq.trans ?_ (congrArg (((pairPins X' x' y').app (op ⦋0⦌)).app (op ⦋0⦌))
    (congrArg (fun k => k.app (op ⦋0⦌) a) ((homSpaceMapOfEq φ hx hy).naturality
      (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)))
  exact (congrArg (fun k => k.app (op ⦋0⦌) ((X.homSpace x y).objZero a))
    (homSpaceMapOfEq_comp_pairPins φ hx hy (op ⦋0⦌))).symm

end FusionFieldTheory.Dualizable
