/-
The values of a map of the framed bordisms at the straight steps.
-/
import Canon.Bridge.Proofs.HigherCat.Duals.CellAdjoints
import Canon.CobordismGeneral.DualPart.Proofs.Deloop
import Canon.FusionFieldTheory.Framed.Proofs.Converse.Cells
import Canon.HigherFusion.GappedBoundary.Proofs.Duality.LevelTheory
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarAdjunction
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarPoints
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.DeloopFibrant

/-!
# The values at straight steps

The planar map of framed points, followed by a map of the framed bordisms and rectified on types,
takes a step, as an arrow of the bar construction of the objects and arrows, to the value at an
object as soon as some planar grid of the type of the step goes to that object up to a path.

## Main definitions

* `HigherFusion.Arm.baseObjIndex`: the index of the objects of the base.
* `HigherFusion.Arm.stepsMap`: the map of planar types to the bar construction.

## Main results

* `HigherFusion.Arm.π₀_mk_stepValue`: the values at the steps.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace HigherBord Canon.Bordism
open HigherFusion.LevelTheory (baseTheory)

noncomputable section

namespace HigherFusion.Arm

/-- The index of the objects of the base as that of the objects. -/
def baseObjIndex : (LevelClasses.levelIndex (zeroIndex 2)).obj (zeroIndex 1) ⟶ zeroIndex 3 :=
  toZero _

variable {P : Canon.GammaSpace.{0} 3}

/-- A map of planar types to the delooping, read in the bar construction of objects and arrows. -/
def stepsMap (g : planarTypes 0 2 ⟶ P.deloop) :
    firstTwo (N := 2) (planarTypes 0 2) ⟶
      CobordismLow.DualLink.barSpace (baseTheory (ofGammaSpace P)) :=
  (firstTwoIso (N := 2) (planarTypes 0 2)).hom ≫
    cellsMap 1 (g ≫ (deloopIso P).hom) ≫ FusionFieldTheory.barLineMap (ofGammaSpace P)

/-- **The value at a step.** -/
theorem π₀_mk_stepValue (Φ : Canon.PBordFr 3 ⟶ P) {X : FramedPoints 2} {c : ℝ} (hc : c ≠ 0)
    {g : planarTypes 0 2 ⟶ P.deloop}
    (hg : ∀ (A : (Canon.MultiSimplex 4)ᵒᵖ) (w : ((planarGrids 0 2).obj A) _⦋0⦌),
      SSet.π₀.mk ((g.app A).app _ (SSet.π₀.mk w)) =
        SSet.π₀.mk (((X.planarMap hc ≫ CobordismGeneral.DualPart.deloopHom Φ).app A).app _ w))
    {R R₀ μ₀ : ℕ → ℕ} (h : IsWalk 1 0 R (seq [0, 1])) (h₀ : IsWalk 1 0 R₀ μ₀) {d : ℕ}
    (hs : Sends (a := 1) (b := 0) (a' := 1) (b' := 0) id id R₀ μ₀ R (seq [0, 1]) d)
    {G : ((planarGrids 0 2).obj (op (lineIndex 2 1))) _⦋0⦌}
    (hG : SSet.π₀.mk G = lineWalk 2 1 R₀ μ₀ h₀)
    {x : ((Canon.PBordFr 3).obj (⟨1⟩, op (zeroIndex 3))) _⦋0⦌}
    (hx : SSet.π₀.mk (X := (Canon.PBordFr 3).obj (⟨1⟩, op (zeroIndex 3)))
      (((X.planarMap hc).app (op (lineIndex 2 1))).app (op ⦋0⦌) G) = SSet.π₀.mk x)
    {y : ((baseTheory (ofGammaSpace P)).obj (1 : ℕ)).Obj}
    (hy : (((stepsMap g).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (squareWalk 2 1 0 R (seq [0, 1]) h) =
      ((baseTheory (ofGammaSpace P)).obj (1 : ℕ)).objZero y) :
    SSet.π₀.mk y = SSet.π₀.mk ((((ofGammaSpace P).obj (1 : ℕ)).map baseObjIndex.op).app
      (op ⦋0⦌) ((Φ.app (⟨1⟩, op (zeroIndex 3))).app (op ⦋0⦌) x)) := by
  let ι₁ : squareIndex 2 1 0 ⟶ lineIndex 2 1 := fun i ↦ match i with
    | ⟨0, _⟩ => 𝟙 _
    | ⟨1, _⟩ => 𝟙 _
    | ⟨2, _⟩ => 𝟙 _
    | ⟨3, _⟩ => 𝟙 _
  have hw : ((planarTypes 0 2).map ι₁.op).app (op ⦋0⦌) (SSet.π₀.mk G) =
      squareWalk 2 1 0 R (seq [0, 1]) h := by
    rw [hG]
    exact map_walk (v := lineIndex 2 1) (v' := squareIndex 2 1 0) ι₁ h₀ h d hs
  let ι : (cellIndexFunctor 1 4).obj (⦋1⦌, ⦋0⦌) ⟶ squareIndex 2 1 0 :=
    (firstTwoIndexIso 2).inv.app (⦋1⦌, ⦋0⦌)
  let b := ((FusionFieldTheory.barLineIndexIso).app (⦋1⦌, ⦋0⦌)).inv
  let g₀ : zeroIndex 1 ⟶ (consFunctor 0).obj (⦋0⦌, zeroIndex 0) :=
    fun i ↦ Fin.cases (𝟙 _) (fun _ ↦ 𝟙 _) i
  have hr : (((baseTheory (ofGammaSpace P)).obj (1 : ℕ)).map g₀.op).app (op ⦋0⦌)
      (((baseTheory (ofGammaSpace P)).obj (1 : ℕ)).objZero y) = y := by
    refine (congrArg (fun t ↦ t.app (op ⦋0⦌) y)
      (((baseTheory (ofGammaSpace P)).obj (1 : ℕ)).map_comp _ g₀.op)).symm.trans ?_
    rw [← op_comp, hom_zeroIndex_ext (g₀ ≫ toZero _) (𝟙 _), op_id,
      CategoryTheory.Functor.map_id]
    rfl
  refine (congrArg SSet.π₀.mk (hr.symm.trans (congrArg _ hy.symm))).trans ?_
  have h₁ : ∀ z : ((planarTypes 0 2).obj (op (squareIndex 2 1 0))) _⦋0⦌,
      (((stepsMap g).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) z =
        (((ofGammaSpace P).obj (1 : ℕ)).map b.op).app (op ⦋0⦌)
          ((P.deloop.map ι.op).app (op ⦋0⦌) ((g.app (op (squareIndex 2 1 0))).app (op ⦋0⦌) z)) :=
    fun z ↦ congrArg _ (congrArg (fun t ↦ t.app (op ⦋0⦌) z) (g.naturality ι.op))
  have h₂ : SSet.π₀.mk ((g.app (op (squareIndex 2 1 0))).app (op ⦋0⦌)
        (squareWalk 2 1 0 R (seq [0, 1]) h)) =
      SSet.π₀.mk ((P.deloop.map ι₁.op).app (op ⦋0⦌)
        (((CobordismGeneral.DualPart.deloopHom Φ).app (op (lineIndex 2 1))).app (op ⦋0⦌) x)) :=
    (congrArg SSet.π₀.mk ((congrArg
        (fun z ↦ (g.app (op (squareIndex 2 1 0))).app (op ⦋0⦌) z) hw.symm).trans
        (congrArg (fun t ↦ t.app (op ⦋0⦌) (SSet.π₀.mk G)) (g.naturality ι₁.op)))).trans
      (π₀_mk_app_eq (P.deloop.map ι₁.op) ((hg (op (lineIndex 2 1)) G).trans
        (π₀_mk_app_eq ((CobordismGeneral.DualPart.deloopHom Φ).app (op (lineIndex 2 1))) hx)))
  refine (π₀_mk_app_eq (((baseTheory (ofGammaSpace P)).obj (1 : ℕ)).map g₀.op)
    ((congrArg SSet.π₀.mk (h₁ _)).trans
      (π₀_mk_app_eq (((ofGammaSpace P).obj (1 : ℕ)).map b.op)
        (π₀_mk_app_eq (P.deloop.map ι.op) h₂)))).trans ?_
  refine congrArg SSet.π₀.mk ?_
  let v : Canon.SegalGamma × (Canon.MultiSimplex 3)ᵒᵖ :=
    (Canon.SegalGamma.ofSimplex.obj (op (lineIndex 2 1 0)),
      op fun i : Fin 3 ↦ lineIndex 2 1 i.succ)
  let θ₀ : v ⟶ (⟨1⟩, op (zeroIndex 3)) := Prod.mkHom (𝟙 _) (𝟙 _)
  have h₃ : (Φ.app (⟨1⟩, op (zeroIndex 3))).app (op ⦋0⦌) x =
      (P.map θ₀).app (op ⦋0⦌) ((Φ.app v).app (op ⦋0⦌) x) := by
    exact (congrArg (fun t ↦ t.app (op ⦋0⦌) ((Φ.app v).app (op ⦋0⦌) x)) (P.map_id v)).symm
  refine Eq.trans ?_ (congrArg _ h₃).symm
  let x' := (Φ.app v).app (op ⦋0⦌) x
  have fuse : ∀ {k l : Canon.SegalGamma × (Canon.MultiSimplex 3)ᵒᵖ} (θ : v ⟶ k) (θ' : k ⟶ l),
      (P.map θ').app (op ⦋0⦌) ((P.map θ).app (op ⦋0⦌) x') =
        (P.map (θ ≫ θ')).app (op ⦋0⦌) x' :=
    fun θ θ' ↦ (congrArg (fun t ↦ t.app (op ⦋0⦌) x') (P.map_comp θ θ')).symm
  refine (congrArg _ (congrArg _ (fuse _ _))).trans ((congrArg _ (fuse _ _)).trans
    ((fuse _ _).trans (Eq.trans (congrArg (fun t ↦ (P.map t).app (op ⦋0⦌) x') ?_)
      (fuse θ₀ _).symm)))
  refine CategoryTheory.Prod.hom_ext ?_ (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  · refine Canon.SegalGamma.Hom.ext (funext fun β ↦ ?_)
    fin_cases β
    rfl
  · fin_cases i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _

end HigherFusion.Arm

end
