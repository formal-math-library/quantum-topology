import Canon.Bridge.Proofs.HigherCat.Duals.CellAdjoints
import Canon.FusionFieldTheory.Framed.Proofs.Converse.Cells
import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.PairingArrow
import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.PeakCounit
import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.PlanarPairing
import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.StepValues
import Canon.HigherFusion.GappedBoundary.Proofs.Duality.LevelTheory
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarContractible
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.DeloopFibrant
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Rectification

/-!
# The image of the mirror arc as a universal arrow

A map from the framed bordisms to a pointed injectively fibrant symmetric monoidal complete target
takes the planar adjunction of the standard point to adjunction data in the objects and arrows of
the target, whose counit is the image of the arm opening to the left and whose right adjoint is
the image of the point.

## Main results

* `HigherFusion.Arm.exists_universalArrow_mirrorArc`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace HigherBord Canon.Bordism
open CobordismLow (IsDualizable)
open CobordismLow.DimensionOne (IsUniversalArrow)
open HigherFusion.LevelTheory (baseTheory isSymmetricMonoidalComplete_baseTheory)
open FusionFieldTheory.Dualizable (arrowClass)

noncomputable section

namespace HigherFusion.Arm

/-- The index of the arrows of the base as that of the arrows. -/
def baseArrowIndex : (LevelClasses.levelIndex (zeroIndex 2)).obj
    ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) ⟶ arrowLevel := fun i ↦
  match i with
  | ⟨0, _⟩ => 𝟙 _
  | ⟨1, _⟩ => 𝟙 _
  | ⟨2, _⟩ => 𝟙 _

/-- The component of edges of a morphism is that of its arrow. -/
theorem arrowClass_eq_edgeClass {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (hC : IsSymmetricMonoidalComplete C) {x y : (C.obj (1 : ℕ)).Obj}
    (f : hoCat.mk x ⟶ hoCat.mk y) :
    arrowClass (hC.2 (1 : ℕ)) f =
      (CobordismLow.DualLink.levelArrow hC.1 (m := 1) (p := hoCat.mk x) (q := hoCat.mk y)
        f).edgeClass := by
  obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq
    (CobordismLow.DualLink.isSegalSpace_zeroSlice hC.1 (1 : ℕ)) f
  refine (FusionFieldTheory.Dualizable.arrowClass_homMk _ a).trans ?_
  refine Eq.trans ?_ (congrArg HoArrow.edgeClass
    (CobordismLow.DualLink.hoArrow_homMk _ a)).symm
  exact (SSet.mapπ₀_mk _ _).symm

variable {P : Canon.GammaSpace.{0} 3} (hPs : P.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hP : Canon.IsInjectivelyFibrant P) (h0 : ∀ k l, Nonempty (Unique (((P.level 0).obj k).obj l)))
  (Φ : Canon.PBordFr 3 ⟶ P)

include hP h0 in
/-- **The image of the mirror arc is a universal arrow on the image of the point.** -/
theorem exists_universalArrow_mirrorArc :
    let hC := isSymmetricMonoidalComplete_baseTheory (ofGammaSpace P)
      (isSymmetricMonoidalComplete_ofGammaSpace hPs)
    ∃ (T : hoCat ((baseTheory (ofGammaSpace P)).obj (2 : ℕ)))
      (O : hoCat ((baseTheory (ofGammaSpace P)).obj (0 : ℕ)))
      (f : (hoCat.map ((baseTheory (ofGammaSpace P)).map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj
          T ⟶
        (hoCat.map ((baseTheory (ofGammaSpace P)).map (SegalGamma.ofFun (m' := 1) ![]))).obj O),
      IsUniversalArrow (baseTheory (ofGammaSpace P)) f ∧
        IsDualizable hC.1 ((hoCat.map ((baseTheory (ofGammaSpace P)).map
          (SegalGamma.segalMorphism 2 0))).obj T).as ∧
        (∃ y, Nonempty ((hoCat.map ((baseTheory (ofGammaSpace P)).map
            (SegalGamma.segalMorphism 2 1))).obj T ≅ hoCat.mk y) ∧
          SSet.π₀.mk y = SSet.π₀.mk ((((ofGammaSpace P).obj (1 : ℕ)).map baseObjIndex.op).app
            (op ⦋0⦌) ((Φ.app (⟨1⟩, op (zeroIndex 3))).app (op ⦋0⦌)
              ((framedRestrict 3 1 (op (zeroIndex 3))).app (op ⦋0⦌) (PBordFrGamma.point 3))))) ∧
        arrowClass (hC.2 (1 : ℕ)) f =
          SSet.π₀.mk ((((ofGammaSpace P).obj (1 : ℕ)).map baseArrowIndex.op).app (op ⦋0⦌)
            ((Φ.app (⟨1⟩, op arrowLevel)).app (op ⦋0⦌) mirrorArcFamily)) := by
  intro hC
  let X := (endPoint 1)
  obtain ⟨g, hg⟩ := Canon.MultiSimplicialSpace.exists_map_components
    (fun A ↦ isHomotopyDiscrete_planarGrids 0 2 A)
    (Canon.GammaSpace.isInjectivelyFibrant_deloop hP h0)
    (X.planarMap one_ne_zero ≫ CobordismGeneral.DualPart.deloopHom Φ)
  let φ := stepsMap g
  obtain ⟨W, c, e₁₂, e₂₃, hc⟩ := exists_adjunctionData_planar hC.1 φ
  obtain ⟨T, O, f, hf, hd, ⟨ey⟩, hcl⟩ := exists_universalArrow_of_adjunctionData hC c
  refine ⟨T, O, f, hf, hd, ⟨_, ⟨ey⟩, ?_⟩, hcl.trans ?_⟩
  · obtain ⟨G, hG, hGm⟩ := X.exists_risingStep_grid
    exact π₀_mk_stepValue Φ one_ne_zero hg (by decide) (R₀ := zigzag) (μ₀ := seq [1, 2])
      (by decide) (d := 1) (by decide) hG (hGm.trans π₀_mk_shearObject_endPoint) e₂₃
  · obtain ⟨G, hG, hGm⟩ := exists_planarCounit_grid
    refine (arrowClass_eq_edgeClass hC _).trans
      ((congrArg HoArrow.edgeClass hc).trans ((HoArrow.edgeClass_ofEdge _).trans ?_))
    have hfin := π₀_mk_app_eq (((ofGammaSpace P).obj (1 : ℕ)).map baseArrowIndex.op)
      (π₀_mk_app_eq (Φ.app (⟨1⟩, op arrowLevel)) hGm)
    refine Eq.trans ?_ hfin
    have hz := hg (op (squareIndex 2 1 1)) G
    rw [hG] at hz
    let e : Canon.MultiSimplex 4 := (cellIndexFunctor 1 4).obj (⦋1⦌, ⦋1⦌)
    let ι : e ⟶ squareIndex 2 1 1 := (firstTwoIndexIso 2).inv.app (⦋1⦌, ⦋1⦌)
    let b := ((FusionFieldTheory.barLineIndexIso).app (⦋1⦌, ⦋1⦌)).inv
    have h₁ : ∀ z : ((planarTypes 0 2).obj (op (squareIndex 2 1 1))) _⦋0⦌,
        ((φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) z =
          (((ofGammaSpace P).obj (1 : ℕ)).map b.op).app (op ⦋0⦌)
            ((P.deloop.map ι.op).app (op ⦋0⦌) ((g.app (op (squareIndex 2 1 1))).app (op ⦋0⦌) z)) :=
      fun z ↦ congrArg _ (congrArg (fun t ↦ t.app (op ⦋0⦌) z) (g.naturality ι.op))
    refine (congrArg SSet.π₀.mk (h₁ _)).trans ?_
    refine (π₀_mk_app_eq (((ofGammaSpace P).obj (1 : ℕ)).map b.op)
      (π₀_mk_app_eq (P.deloop.map ι.op) hz)).trans ?_
    refine congrArg SSet.π₀.mk ?_
    let v : (Canon.SegalGamma × (Canon.MultiSimplex 3)ᵒᵖ) :=
      (Canon.SegalGamma.ofSimplex.obj (op (squareIndex 2 1 1 0)),
        op fun i : Fin 3 ↦ squareIndex 2 1 1 i.succ)
    let θG : v ⟶ (⟨1⟩, op arrowLevel) :=
      Prod.mkHom (Canon.SegalGamma.ofSimplex.map (𝟙 _)) (Quiver.Hom.op counitLevelHom)
    have h₂ : ((endPoint 1).planarFamily one_ne_zero (A := ⦋0⦌) G).reindex some
        (fun i ↦ (counitLevelHom i).toOrderHom) (𝟙 ⦋0⦌) =
        ((Canon.PBordFr 3).map θG).app (op ⦋0⦌)
          ((endPoint 1).planarFamily one_ne_zero (A := ⦋0⦌) G) := by
      refine congrArg (fun ψ ↦ ((endPoint 1).planarFamily one_ne_zero (A := ⦋0⦌) G).reindex ψ
        (fun i ↦ (counitLevelHom i).toOrderHom) (𝟙 ⦋0⦌)) (funext fun β ↦ ?_)
      fin_cases β
      rfl
    refine Eq.trans ?_ (congrArg (fun u ↦ (((ofGammaSpace P).obj (1 : ℕ)).map
      baseArrowIndex.op).app (op ⦋0⦌) ((Φ.app (⟨1⟩, op arrowLevel)).app (op ⦋0⦌) u)) h₂).symm
    refine Eq.trans ?_ (congrArg _
      (congrArg (fun t ↦ t.app (op ⦋0⦌) ((endPoint 1).planarFamily one_ne_zero (A := ⦋0⦌) G))
        (Φ.naturality θG)).symm)
    let x := (Φ.app v).app (op ⦋0⦌) ((endPoint 1).planarFamily one_ne_zero (A := ⦋0⦌) G)
    have fuse : ∀ {k l : Canon.SegalGamma × (Canon.MultiSimplex 3)ᵒᵖ} (θ : v ⟶ k) (θ' : k ⟶ l),
        (P.map θ').app (op ⦋0⦌) ((P.map θ).app (op ⦋0⦌) x) =
          (P.map (θ ≫ θ')).app (op ⦋0⦌) x :=
      fun θ θ' ↦ (congrArg (fun t ↦ t.app (op ⦋0⦌) x) (P.map_comp θ θ')).symm
    refine (fuse _ _).trans (Eq.trans (congrArg (fun t ↦ (P.map t).app (op ⦋0⦌) x) ?_)
      (fuse θG _).symm)
    refine CategoryTheory.Prod.hom_ext ?_ (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    · refine Canon.SegalGamma.Hom.ext (funext fun β ↦ ?_)
      fin_cases β
      rfl
    · fin_cases i <;> rfl

end HigherFusion.Arm

end
