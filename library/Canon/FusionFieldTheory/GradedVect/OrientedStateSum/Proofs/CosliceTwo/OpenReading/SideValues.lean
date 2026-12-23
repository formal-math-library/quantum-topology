/-
The sides of surfaces over moved lines of a part, in the hubs.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.BaseLineValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SideArrows

/-!
# Values of sides

When the hub of `GZ` restricts on a part `D` to the map of `D` through a target `A`, the side of a
surface over a moved line of `D` is carried to the hub as the image of the restriction, between
the heights of the side, of any value of `A` in the component of the cell of that line.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.π₀_mk_sideArr_hub_of_value`: **values of sides.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SquareValues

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

variable {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {ι : D ⟶ A}
  (Φ : D ⟶ HigherCat.Bridge.ofGammaSpace Z) {α : symmMonoidalFun.resolution A ⟶ F}
  (hω : Φ ≫ ω = ι ≫ symmMonoidalFun.resolutionUnit A ≫ α)

include hZ' hg hκ hω in
/-- **Values of sides**: the side over a moved line of the part has in the hub the image of the
restriction of a value in the component of the cell of that line. -/
theorem π₀_mk_sideArr_hub_of_value
    (x : ((relHom (gammaUnit (D ⋙ truncation 2 1))).obj (op (lineLevel ⦋N⦌))) _⦋0⦌)
    (hx : SSet.π₀.mk ((lineOfSurface z₀ ⦋N⦌ ≫
        (relHomMap ((familyObjMap (levelsBase Z)).app ((0 : ℕ) : SegalGamma))
          ((familyObjMap (levelsBase Z)).app ((1 : ℕ) : SegalGamma))
          ((familyObjMap (levelsBase Z)).naturality (SegalGamma.unitHom (1 : ℕ)))).app
            (op (lineLevel ⦋N⦌))).app (op ⦋0⦌) φ) =
      SSet.π₀.mk (((relHomMap ((doubleUnit (firstTwo.obj Z)).app ((0 : ℕ) : SegalGamma))
        ((doubleUnit (firstTwo.obj Z)).app ((1 : ℕ) : SegalGamma))
        ((doubleUnit (firstTwo.obj Z)).naturality (SegalGamma.unitHom (1 : ℕ)))).app
          (op (lineLevel ⦋N⦌))).app (op ⦋0⦌)
            ((gammaLinesMap (Functor.whiskerRight Φ (truncation 2 1))
              (op (lineLevel ⦋N⦌))).app (op ⦋0⦌) x)))
    (v : (lengthCells (A ⋙ truncation 2 1) ⦋N⦌) _⦋0⦌)
    (hv : SSet.π₀.mk ((((Functor.whiskerRight ι (truncation 2 1)).app ((1 : ℕ) : SegalGamma)).app
          (op (loopIndex 1 (n := 1) (lineLevel ⦋N⦌)))).app (op ⦋0⦌)
            ((gammaLineEdge (D ⋙ truncation 2 1) ⦋N⦌).app (op ⦋0⦌) x)) = SSet.π₀.mk v)
    (f i j : Fin (N + 1)) (hij : i ≤ j) (hj : j ≤ f) :
    SSet.π₀.mk (((hoPullbackFunctor.fst _ _ :
          relHom (F.map (SegalGamma.unitHom ((1 : ℕ) : SegalGamma))) ⟶
            (F.obj ((1 : ℕ) : SegalGamma)).curry _⦋1⦌).app
          (op ((cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌)))).app (op ⦋0⦌)
        (mapPoint (hubLabel 1 y ≫ HigherCat.Bridge.cellsMap 1
            (relHomMap (ω.app (0 : ℕ)) (ω.app (1 : ℕ)) (ω.naturality _)))
          (mapPoint (pinnedι _) (V.sideArr (hW := hW) (surfaceData φ) f i j hij hj).edge))) =
      SSet.π₀.mk ((((symmMonoidalFun.resolutionUnit A ≫ α).app ((1 : ℕ) : SegalGamma)).app
          (op (loopIndex 1 ((cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌))))).app (op ⦋0⦌)
        (((A.obj ((1 : ℕ) : SegalGamma)).map (sideIndex i j hij).op).app (op ⦋0⦌) v)) := by
  refine (V.π₀_mk_sideArr_hub hZ' hg hκ ω _ hx f i j hij hj).trans ?_
  let L : Fin 3 → SimplexCategory :=
    (appendZeroFunctor 2 1).obj (familyLevel ⦋1⦌ (lineLevel ⦋N⦌))
  let K : Fin 3 → SimplexCategory := loopIndex 1 ((cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌))
  let σ : K ⟶ L := sideIndex i j hij
  let η := symmMonoidalFun.resolutionUnit A ≫ α
  let c : ((D.obj ((1 : ℕ) : SegalGamma)).obj (op L)) _⦋0⦌ :=
    (gammaLineEdge (D ⋙ truncation 2 1) ⦋N⦌).app (op ⦋0⦌) x
  have e₀ : (gammaLineEdge (firstTwo.obj Z) ⦋N⦌).app (op ⦋0⦌)
      ((gammaLinesMap (Functor.whiskerRight Φ (truncation 2 1))
        (op (lineLevel ⦋N⦌))).app (op ⦋0⦌) x) =
      ((Φ.app ((1 : ℕ) : SegalGamma)).app (op L)).app (op ⦋0⦌) c :=
    gammaLineEdge_gammaLinesMap _ _ x
  have e₁ : (Φ.app ((1 : ℕ) : SegalGamma)).app (op L) ≫
      ((ofGammaSpace Z).obj ((1 : ℕ) : SegalGamma)).map σ.op ≫
        (ω.app ((1 : ℕ) : SegalGamma)).app (op K) =
      (ι.app ((1 : ℕ) : SegalGamma)).app (op L) ≫
        (A.obj ((1 : ℕ) : SegalGamma)).map σ.op ≫
          (η.app ((1 : ℕ) : SegalGamma)).app (op K) := by
    rw [(ω.app ((1 : ℕ) : SegalGamma)).naturality, (η.app ((1 : ℕ) : SegalGamma)).naturality,
      ← Category.assoc, ← Category.assoc, ← NatTrans.comp_app, ← NatTrans.comp_app,
      ← NatTrans.comp_app, ← NatTrans.comp_app, hω]
  refine Eq.trans ?_ ((π₀_mk_app_eq
    (((A.obj ((1 : ℕ) : SegalGamma)).map σ.op) ≫ (η.app ((1 : ℕ) : SegalGamma)).app (op K)) hv))
  refine congrArg SSet.π₀.mk ?_
  refine (congrArg (fun t ↦ ((ω.app ((1 : ℕ) : SegalGamma)).app (op K)).app (op ⦋0⦌)
    ((((ofGammaSpace Z).obj ((1 : ℕ) : SegalGamma)).map σ.op).app (op ⦋0⦌) t)) e₀).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e₁ (op ⦋0⦌)) c

end FusionFieldTheory.CosliceTwo.SquareValues
