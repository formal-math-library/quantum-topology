/-
The sides of surfaces in the hubs of the circle.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.HubLabels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SideClasses
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SideReadings

/-!
# The sides in the hubs

When the values at the first end of the intervals read the base as the closed rows do, the side of
a surface over a line of the first two directions is carried to a hub as the edge whose cell is, up
to paths, the image of the cell of that line between the two heights of the side.

## Main results

* `FusionFieldTheory.CosliceTwo.sideIndex`: the cell of a line between two heights.
* `FusionFieldTheory.CosliceTwo.SquareValues.π₀_mk_sideArr_hub`: **sides in the hubs.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (pairIndex)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- The index of the cell of a line between two of its heights. -/
def sideIndex {N : ℕ} (i j : Fin (N + 1)) (hij : i ≤ j) :
    loopIndex 1 ((cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌)) ⟶
      (appendZeroFunctor 2 1).obj (familyLevel ⦋1⦌ (lineLevel ⦋N⦌)) := fun l ↦ match l with
  | 0 => 𝟙 ⦋1⦌
  | 1 => SimplexCategory.mkOfLe i j hij
  | 2 => 𝟙 ⦋0⦌

namespace SquareValues

variable {Z : Canon.GammaSpace.{0} 3} (hZ' : Canon.IsInjectivelyFibrant Z)
  {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
  (V : SquareValues (endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀)))
    (closedSteps (Z := Z) 1 (unitStep y 1)))
  {hW : IsMarked (pinnedMark (stepSpace (closedSteps (Z := Z) 1 (unitStep y 1))))}
  {g : familyEdges (modelFamily (baseFamily (firstTwo.obj Z))) ⟶ stepCells Z 1 ⦋1⦌}
  (hg : SameClass ((atChain 0 _ ≫ V.value) ≫
      hoPullbackFunctor.fst (stepEnds Z 1) (pointMapOf _ (endsPoint 1 (unitStep y 1))))
    (endsBase z₀ ≫ g))
  (hκ : SameClass
    (baseClosedUnit Z ≫ familyEdgesMap (modelFamilyUnit (baseFamily (firstTwo.obj Z))) ≫ g)
    (hoPullbackFunctor.fst _ _ ≫ baseRowsValue Z 1 ⦋1⦌))
  {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ω : HigherCat.Bridge.ofGammaSpace Z ⟶ F)
  {N : ℕ} {φ : ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋N⦌)) _⦋0⦌}

include hZ' hg hκ in
/-- **A side in the hub**: its cell is the image of the cell of its line between its heights. -/
theorem π₀_mk_sideArr_hub
    (x : ((relHom ((firstTwo.obj Z).map (SegalGamma.unitHom (1 : ℕ)))).obj
      (op (lineLevel ⦋N⦌))) _⦋0⦌)
    (hx : SSet.π₀.mk ((lineOfSurface z₀ ⦋N⦌ ≫
        (relHomMap ((familyObjMap (levelsBase Z)).app ((0 : ℕ) : SegalGamma))
          ((familyObjMap (levelsBase Z)).app ((1 : ℕ) : SegalGamma))
          ((familyObjMap (levelsBase Z)).naturality (SegalGamma.unitHom (1 : ℕ)))).app
            (op (lineLevel ⦋N⦌))).app (op ⦋0⦌) φ) =
      SSet.π₀.mk (((relHomMap ((doubleUnit (firstTwo.obj Z)).app ((0 : ℕ) : SegalGamma))
        ((doubleUnit (firstTwo.obj Z)).app ((1 : ℕ) : SegalGamma))
        ((doubleUnit (firstTwo.obj Z)).naturality (SegalGamma.unitHom (1 : ℕ)))).app
          (op (lineLevel ⦋N⦌))).app (op ⦋0⦌) x))
    (f i j : Fin (N + 1)) (hij : i ≤ j) (hj : j ≤ f) :
    SSet.π₀.mk (((hoPullbackFunctor.fst _ _ :
          relHom (F.map (SegalGamma.unitHom ((1 : ℕ) : SegalGamma))) ⟶
            (F.obj ((1 : ℕ) : SegalGamma)).curry _⦋1⦌).app
          (op ((cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌)))).app (op ⦋0⦌)
        (mapPoint (hubLabel 1 y ≫ cellsMap 1 (relHomMap (ω.app (0 : ℕ)) (ω.app (1 : ℕ))
            (ω.naturality _)))
          (mapPoint (pinnedι _) (V.sideArr (hW := hW) (surfaceData φ) f i j hij hj).edge))) =
      SSet.π₀.mk (((ω.app ((1 : ℕ) : SegalGamma)).app
          (op (loopIndex 1 ((cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌))))).app (op ⦋0⦌)
        ((Z.map (X := placeIndex 1 ((appendZeroFunctor 2 1).obj
              (familyLevel ⦋1⦌ (lineLevel ⦋N⦌))))
            (placeMap 1 (sideIndex i j hij))).app (op ⦋0⦌)
          (((hoPullbackFunctor.fst _ _ : relHom ((firstTwo.obj Z).map
              (SegalGamma.unitHom (1 : ℕ))) ⟶ ((firstTwo.obj Z).obj (1 : ℕ)).curry _⦋1⦌).app
            (op (lineLevel ⦋N⦌))).app (op ⦋0⦌) x))) := by
  have h := V.π₀_mk_sideArr_of_row (hW := hW) (isInjectivelyFibrant_stepCells 1 hZ' ⦋1⦌) _ hg hκ
    x hx f i j hij hj
  let K := (cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌)
  let G := (hoPullbackFunctor.fst (stepEnds Z 1)
    (pointMapOf _ (endsPoint 1 (unitStep y 1)))).app (op (pairIndex ⦋0⦌ ⦋1⦌))
  let r := relHomMap (ω.app (0 : ℕ)) (ω.app (1 : ℕ))
    (ω.naturality (SegalGamma.unitHom ((1 : ℕ) : SegalGamma)))
  have e₁ : ((hubLabel 1 y).app (op ⦋1⦌)).app (op ⦋0⦌) ≫ r.app (op K) ≫
      (hoPullbackFunctor.fst _ _).app (op K) =
      (G ≫ Z.map (placeMap 1 (hubCellPlace ⦋1⦌ ⦋0⦌))) ≫
        (ω.app ((1 : ℕ) : SegalGamma)).app (op (loopIndex 1 K)) := by
    refine (congrArg (_ ≫ ·) (NatTrans.congr_app (hoPullbackFunctor.map_fst _ _ _ _ _)
      (op K))).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_))
    exact (congrArg (_ ≫ ·) (Category.id_comp _).symm).trans
      (hubLabel_toCell (m := 1) y (op ⦋1⦌) (op ⦋0⦌))
  have hr : rowRestrict Z (K := lineLevel ⦋N⦌) (SimplexCategory.mkOfLe i j hij) ⦋0⦌ ≫
      (hoPullbackFunctor.fst _ _).app (op (pairIndex ⦋0⦌ ⦋1⦌)) =
      (hoPullbackFunctor.fst _ _).app (op (lineLevel ⦋N⦌)) ≫
        rowPart Z 1 ⦋1⦌ (K := lineLevel ⦋N⦌) (SimplexCategory.mkOfLe i j hij) ⦋0⦌ := by
    unfold rowRestrict linesToPoints
    exact hoPullback.map_fst _ _ _ _ _
  have e₂ : rowRestrict Z (K := lineLevel ⦋N⦌) (SimplexCategory.mkOfLe i j hij) ⦋0⦌ ≫
      (hoPullbackFunctor.fst _ _ ≫ baseRowsValue Z 1 ⦋1⦌).app (op (pairIndex ⦋0⦌ ⦋1⦌)) ≫
        Z.map (placeMap 1 (hubCellPlace ⦋1⦌ ⦋0⦌)) =
      (hoPullbackFunctor.fst _ _).app (op (lineLevel ⦋N⦌)) ≫
        Z.map (X := placeIndex 1 ((appendZeroFunctor 2 1).obj
          (familyLevel ⦋1⦌ (lineLevel ⦋N⦌)))) (placeMap 1 (sideIndex i j hij)) := by
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ _) hr).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ?_))
    let v : evalPlace (pairIndex ⦋0⦌ ⦋1⦌) (Codiagonal.lineFunctor.obj ⦋1⦌) ⟶
        (appendZeroFunctor 2 1).obj (familyLevel ⦋1⦌ (lineLevel ⦋N⦌)) := fun l ↦ match l with
      | 0 => 𝟙 ⦋1⦌
      | 1 => SimplexCategory.mkOfLe i j hij
      | 2 => 𝟙 ⦋0⦌
    have hp : rowPart Z 1 ⦋1⦌ (K := lineLevel ⦋N⦌) (SimplexCategory.mkOfLe i j hij) ⦋0⦌ =
        Z.map (placeMap 1 v) := by
      refine congrArg Z.map (Prod.ext rfl (Quiver.Hom.unop_inj (funext fun l ↦ ?_)))
      fin_cases l <;> rfl
    refine (congrArg₂ (· ≫ ·) hp (Z.map_comp _ _).symm).trans
      ((Z.map_comp _ _).symm.trans (congrArg Z.map ?_))
    refine Prod.ext ((Category.id_comp _).trans (Category.id_comp _))
      (Quiver.Hom.unop_inj (funext fun l ↦ ?_))
    fin_cases l <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ by
      fin_cases t <;> rfl))
  refine (congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app e₁ (op ⦋0⦌))
    _)).trans ?_
  refine Bridge.π₀_mk_app_eq ((ω.app ((1 : ℕ) : SegalGamma)).app (op (loopIndex 1 K))) ?_
  refine (Bridge.π₀_mk_app_eq (Z.map (placeMap 1 (hubCellPlace ⦋1⦌ ⦋0⦌))) h).trans
    (congrArg SSet.π₀.mk ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e₂ (op ⦋0⦌)) x

end SquareValues

end FusionFieldTheory.CosliceTwo
