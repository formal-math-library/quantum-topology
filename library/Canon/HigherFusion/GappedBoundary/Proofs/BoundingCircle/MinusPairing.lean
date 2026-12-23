/-
The values of a theory at the two signed points are dual to each other.
-/
import Canon.Bridge.Proofs.HigherCat.Duals.CellAdjoints
import Canon.FusionFieldTheory.Framed.Proofs.Converse.DualityData
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.MinusPoint
import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.MirrorPairing
import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.PartTheory
import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.TheoryModel
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.TensorObjects
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.FusionFieldTheory.Converse.PairingFromCell

/-!
# The dual of the value at the point is the value at the point of sign minus

The planar adjunction of the standard point makes the value at the falling step, the point of
sign minus, dual to the value at the rising step, the point. So in a symmetric monoidal complete
target a dual of the value of a framed theory at the point is equivalent to its value at the point
of sign minus.

## Main results

* `HigherFusion.Arm.exists_exactPairing_signedPoints`: the pairing in a fibrant model.
* `HigherFusion.Arm.isEquivalentObj_signedPoint_of_exactPairing`: duals of the value at the point.
* `HigherFusion.Arm.liesOver_signedPoint_of_exactPairing`: the same in the fully dualizable part.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace HigherBord Canon.Bordism CobordismLow
open HigherFusion.LevelTheory (baseTheory isSymmetricMonoidalComplete_baseTheory)
open FusionFieldTheory (objectOf lineImage lineImage_gammaPr exists_adjunctionData_map)

noncomputable section

namespace HigherFusion.Arm

/-- An object of the base in the component of an object is read back in its component. -/
theorem π₀_mk_objectOf {Z : NUpleSimplicialSpace.{0} 3} {z : Z.Obj}
    {y : ((FusionFieldTheory.lineFunctor 2).obj Z).Obj}
    (h : SSet.π₀.mk y = SSet.π₀.mk ((Z.map baseObjIndex.op).app (op ⦋0⦌) z)) :
    SSet.π₀.mk (objectOf Z y) = SSet.π₀.mk z := by
  let g : zeroIndex 3 ⟶ (LevelClasses.levelIndex (zeroIndex 2)).obj (zeroIndex 1) :=
    fun i ↦ Fin.cases (motive := fun i ↦ zeroIndex 3 i ⟶
      (LevelClasses.levelIndex (zeroIndex 2)).obj (zeroIndex 1) i) (𝟙 _) (fun _ ↦ 𝟙 _) i
  refine (π₀_mk_app_eq (Z.map g.op) h).trans (congrArg SSet.π₀.mk ?_)
  refine (congrArg (fun t ↦ t.app (op ⦋0⦌) z) (Z.map_comp baseObjIndex.op g.op)).symm.trans ?_
  rw [← op_comp, hom_zeroIndex_ext (g ≫ baseObjIndex) (𝟙 _), op_id,
    CategoryTheory.Functor.map_id]
  rfl

variable {P : Canon.GammaSpace.{0} 3} (hPs : P.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hP : Canon.IsInjectivelyFibrant P) (h0 : ∀ k l, Nonempty (Unique (((P.level 0).obj k).obj l)))
  (Φ : Canon.PBordFr 3 ⟶ P)

include hP h0 in
/-- **The images of the signed points are dual.** -/
theorem exists_exactPairing_signedPoints :
    let hA := isSymmetricMonoidalComplete_ofGammaSpace hPs
    ∃ m p : ((ofGammaSpace P).obj (1 : ℕ)).Obj,
      Nonempty (@ExactPairing _ _ (tensorCategory hA) (hoCat.mk m) (hoCat.mk p)) ∧
        SSet.π₀.mk m = SSet.π₀.mk ((Φ.app (⟨1⟩, op (zeroIndex 3))).app (op ⦋0⦌)
          ((framedRestrict 3 1 (op (zeroIndex 3))).app (op ⦋0⦌)
            (PBordFrGamma.signedPoint 3 (-1)))) ∧
        SSet.π₀.mk p = SSet.π₀.mk ((Φ.app (⟨1⟩, op (zeroIndex 3))).app (op ⦋0⦌)
          ((framedRestrict 3 1 (op (zeroIndex 3))).app (op ⦋0⦌) (PBordFrGamma.point 3))) := by
  intro hA
  obtain ⟨g, hg⟩ := Canon.MultiSimplicialSpace.exists_map_components
    (fun A ↦ isHomotopyDiscrete_planarGrids 0 2 A)
    (Canon.GammaSpace.isInjectivelyFibrant_deloop hP h0)
    ((endPoint 1).planarMap one_ne_zero ≫ CobordismGeneral.DualPart.deloopHom Φ)
  obtain ⟨W, c, e₁₂, e₂₃, -⟩ := exists_adjunctionData_planar
    (isSymmetricMonoidalComplete_baseTheory (ofGammaSpace P) hA).1 (stepsMap g)
  obtain ⟨c', -, -⟩ := exists_adjunctionData_map (lineImage (𝟙 (ofGammaSpace P)))
    (fun d ↦ lineImage_gammaPr (𝟙 (ofGammaSpace P)) d) c
  obtain ⟨q, -⟩ := FusionFieldTheory.exists_exactPairing_whiskered
    (FusionFieldTheory.segalDiagram_hoDiagram hA) c'
  have hW : ∀ d : @Quiver.Hom SegalGamma _ (4 : ℕ) (1 : ℕ),
      (gammaPr (hoDiagram (ofGammaSpace P)) d).obj ((lineImage (𝟙 (ofGammaSpace P)) 4).obj W) =
        hoCat.mk (objectOf ((ofGammaSpace P).obj (1 : ℕ))
          ((gammaPr (hoDiagram (baseTheory (ofGammaSpace P))) d).obj W).as) := fun d ↦
    (Functor.congr_obj (lineImage_gammaPr (𝟙 (ofGammaSpace P)) d) W).symm
  refine ⟨_, _, ⟨@exactPairingCongr _ _ (tensorCategory hA) _ _ _ _ q
    (eqToIso (hW (DualLink.edge 1 2)).symm) (eqToIso (hW (DualLink.edge 2 3)).symm)⟩, ?_, ?_⟩
  · obtain ⟨G, hG, hGm⟩ := minusEnd.exists_fallingStep_grid
    rw [planarMap_minusEnd] at hGm
    exact π₀_mk_objectOf (π₀_mk_stepValue Φ one_ne_zero hg (by decide) (R₀ := zigzag)
      (μ₀ := seq [0, 1]) (by decide) (d := 0) (by decide) hG
      (hGm.trans π₀_mk_shearObject_minusEnd) e₁₂)
  · obtain ⟨G, hG, hGm⟩ := (endPoint 1).exists_risingStep_grid
    exact π₀_mk_objectOf (π₀_mk_stepValue Φ one_ne_zero hg (by decide) (R₀ := zigzag)
      (μ₀ := seq [1, 2]) (by decide) (d := 1) (by decide) hG
      (hGm.trans π₀_mk_shearObject_endPoint) e₂₃)

/-- **A dual of the value at the point is the value at the point of sign minus.** -/
theorem isEquivalentObj_signedPoint_of_exactPairing {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hD : IsSymmetricMonoidalComplete D) (Z : (symmMonoidalFun (PBordFrGamma 3 3) D).Obj)
    {x y : (D.obj (1 : ℕ)).Obj}
    (hx : IsEquivalentObj (D.obj (1 : ℕ)) x ((PBordFrGamma.evalPoint 3 D).app (op ⦋0⦌) Z))
    (h : @ExactPairing _ _ (tensorCategory hD) (hoCat.mk x) (hoCat.mk y)) :
    IsEquivalentObj (D.obj (1 : ℕ)) y
      ((symmMonoidalFun.evalObj D (PBordFrGamma.signedPoint 3 (-1))).app (op ⦋0⦌) Z) := by
  obtain ⟨P, u, Φ, hPs, hP, h0, hu, huf⟩ := exists_theory_model hD Z
  let hA := isSymmetricMonoidalComplete_ofGammaSpace hPs
  obtain ⟨m, p, ⟨q⟩, hm, hp⟩ := exists_exactPairing_signedPoints hPs hP h0 Φ
  let hPD := FusionFieldTheory.segalDiagram_hoDiagram hD
  let hPA := FusionFieldTheory.segalDiagram_hoDiagram hA
  let mD : MonoidalCategory (hoCat (D.obj (1 : ℕ))) := hPD.monoidalCategory
  let sD : @SymmetricCategory (hoCat (D.obj (1 : ℕ))) _ mD := hPD.symmetricCategory
  let mA : MonoidalCategory (hoCat ((ofGammaSpace P).obj (1 : ℕ))) := hPA.monoidalCategory
  let sA : @SymmetricCategory (hoCat ((ofGammaSpace P).obj (1 : ℕ))) _ mA := hPA.symmetricCategory
  obtain ⟨br⟩ := SegalDiagram.nonempty_braided_map (hoMap u) hPD hPA
  let _ : (hoCat.map (u.app (1 : ℕ))).Monoidal := br.toMonoidal
  have : ExactPairing (hoCat.mk x) (hoCat.mk y) := h
  have h' : ExactPairing (hoCat.mk (objMap (u.app (1 : ℕ)) x))
      (hoCat.mk (objMap (u.app (1 : ℕ)) y)) :=
    Functor.Monoidal.mapExactPairing (hoCat.map (u.app (1 : ℕ))) (hoCat.mk x) (hoCat.mk y)
  have value : ∀ b : NUpleSimplicialSpace.Obj ((PBordFrGamma 3 3).obj (1 : ℕ)),
      SSet.π₀.mk (objMap (u.app (1 : ℕ)) ((symmMonoidalFun.evalObj D b).app (op ⦋0⦌) Z)) =
        SSet.π₀.mk ((Φ.app (⟨1⟩, op (zeroIndex 3))).app (op ⦋0⦌)
          ((framedRestrict 3 1 (op (zeroIndex 3))).app (op ⦋0⦌) b)) := fun b ↦
    (congrArg (fun t ↦ SSet.π₀.mk (((u.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌)
      (t.app (op ⦋0⦌) Z))) (symmMonoidalFun.evalObj_eq D b)).trans
        (huf 1 (op (zeroIndex 3)) b).symm
  obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) _ _).2
      ((π₀_mk_app_eq ((u.app (1 : ℕ)).app (op (zeroIndex 3)))
        ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hD.2 (1 : ℕ)) _ _).1 hx)).trans
        ((value (PBordFrGamma.point 3)).trans hp.symm)))
  have q' : ExactPairing (hoCat.mk (objMap (u.app (1 : ℕ)) x)) (hoCat.mk m) :=
    @exactPairingCongrLeft _ _ _ _ _ _ (@BraidedCategory.exactPairing_swap _ _ _
      sA.toBraidedCategory _ _ q) i
  refine (isEquivalentObj_iff_of_isCompleteNFoldSegal (hD.2 (1 : ℕ)) _ _).2
    ((hu (1 : ℕ) (op (zeroIndex 3))).bijective_mapπ₀.1 ?_)
  refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
  exact ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) _ _).1
    (isEquivalentObj_of_hoCat_iso (hA.2 (1 : ℕ)) (rightDualIso h' q'))).trans
      (hm.trans (value _).symm)

/-- **In the fully dualizable part, a dual of an object over the value at the point lies over the
value at the point of sign minus.** -/
theorem liesOver_signedPoint_of_exactPairing {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    {ι : D ⟶ C} (hι : IsFullyDualizablePart ι) (hD : IsSymmetricMonoidalComplete D)
    (T : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj) {x y : (D.obj (1 : ℕ)).Obj}
    (hx : LiesOver ι x ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T))
    (h : @ExactPairing _ _ (tensorCategory hD) (hoCat.mk x) (hoCat.mk y)) :
    LiesOver ι y
      ((symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 (-1))).app (op ⦋0⦌) T) := by
  obtain ⟨Z, hZ, hval⟩ := exists_partTheory hι T hx
  refine isEquivalentObj_trans_of_isCompleteNFoldSegal (hι.1.2 _)
    (IsEquivalentObj.map (ι.app (1 : ℕ)) (isEquivalentObj_signedPoint_of_exactPairing hD Z
      (isEquivalentObj_symm hZ) h))
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hι.1.2 (1 : ℕ)) _ _).2 ?_)
  rw [symmMonoidalFun.evalObj_eq, symmMonoidalFun.evalObj_eq]
  exact hval (op (zeroIndex 3)) _

end HigherFusion.Arm

end
