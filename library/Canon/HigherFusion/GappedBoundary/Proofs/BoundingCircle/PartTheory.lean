import Canon.CobordismGeneral.DualPart.Proofs.Reduction
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.FramedTheory
import Canon.HigherFusion.GappedBoundary.LoopValues
import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.CircleTheory
import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.MirrorUniversal
import Canon.Lemmas.HigherCat.EvaluationArrows
import Canon.Lemmas.HigherFusion.GappedBoundary.DualizableDuals

/-!
# The value at the bounding circle in the fully dualizable part

A framed theory whose value at the point lies in the fully dualizable part is, up to a path, the
image of a theory in the part, and so its value at the bounding circle lies over a composite of
adjoint 1-morphisms of the part from a unit to itself.

## Main results

* `HigherFusion.Arm.exists_partTheory`
* `HigherFusion.Arm.exists_arrowLiesOver_boundingCircle`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  HigherBord
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion.Arm

variable {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {ι : D ⟶ C}

/-- The fully dualizable part is symmetric monoidal complete with duals. -/
theorem complete_and_hasDuals (hι : IsFullyDualizablePart ι) :
    IsSymmetricMonoidalComplete D ∧ HasDuals D :=
  (isFullyDualizableCategory_iff_complete_and_hasDuals D (by decide)).1 hι.2.1.2

/-- **A theory with value in the part at the point is the image of a theory in the part.** -/
theorem exists_partTheory (hι : IsFullyDualizablePart ι) {x : (D.obj (1 : ℕ)).Obj}
    (T : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj)
    (hx : LiesOver ι x ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T)) :
    ∃ Z : (symmMonoidalFun (PBordFrGamma 3 3) D).Obj,
      IsEquivalentObj (D.obj (1 : ℕ)) ((PBordFrGamma.evalPoint 3 D).app (op ⦋0⦌) Z) x ∧
        ∀ K p, SSet.π₀.mk (((ι.app (1 : ℕ)).app K).app (op ⦋0⦌)
            ((symmMonoidalFun.evalAt D K p).app (op ⦋0⦌) Z)) =
          SSet.π₀.mk ((symmMonoidalFun.evalAt C K p).app (op ⦋0⦌) T) := by
  obtain ⟨hD, hd⟩ := complete_and_hasDuals hι
  obtain ⟨Z, hZ⟩ := FusionFieldTheory.exists_framedTheory_of_isFullyDualizable (by decide) hD
    (x := x) ⟨D, 𝟙 D, x, hD.1, hd, IsEquivalentObj.refl _ _⟩
  have he : (PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) (symmMonoidalFun.postcompObj ι Z) =
      objMap (ι.app (1 : ℕ)) ((PBordFrGamma.evalPoint 3 D).app (op ⦋0⦌) Z) :=
    congrArg (fun φ => φ.app (op ⦋0⦌) Z) (CobordismGeneral.DualPart.evalPoint_postcomp ι)
  have hZT := FusionFieldTheory.π₀_mk_framedTheory_eq_of_isEquivalentObj (by decide) hι.1
    (symmMonoidalFun.postcompObj ι Z) T
    (he ▸ isEquivalentObj_trans_of_isCompleteNFoldSegal (hι.1.2 _)
      (IsEquivalentObj.map (ι.app (1 : ℕ)) hZ) hx)
  refine ⟨Z, hZ, fun K p => ?_⟩
  rw [← symmMonoidalFun.evalAt_postcompObj D ι Z K p]
  exact π₀_mk_app_eq (symmMonoidalFun.evalAt C K p) hZT

/-- **The value at the bounding circle lies over an adjoint composite in the part, whose right
adjoint is a universal arrow on the value at the point.** -/
theorem exists_arrowLiesOver_boundingCircle (hι : IsFullyDualizablePart ι)
    {x : (D.obj (1 : ℕ)).Obj} (Z₀ : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj)
    (hx : LiesOver ι x ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) Z₀)) :
    ∃ (hD : IsSymmetricMonoidalComplete D) (T : (D.obj (2 : ℕ)).Obj) (O : (D.obj (0 : ℕ)).Obj)
      (a : ((D.obj (1 : ℕ)).homSpace (PairingSpan.foldObj T) (PairingSpan.unitObj O)).Obj)
      (c : ((D.obj (1 : ℕ)).homSpace (PairingSpan.unitObj O) (PairingSpan.foldObj T)).Obj)
      (w : ((D.obj (1 : ℕ)).homSpace (PairingSpan.unitObj O) (PairingSpan.unitObj O)).Obj),
      CobordismLow.DimensionOne.IsUniversalArrow (LevelTheory.baseTheory D)
          (LevelTheory.baseHom T O a) ∧
        CobordismLow.IsDualizable (LevelTheory.isSymmetricMonoidalComplete_baseTheory D hD).1
          ((hoCat.map ((LevelTheory.baseTheory D).map (SegalGamma.segalMorphism 2 0))).obj
            (hoCat.mk (LevelTheory.baseObj (D.obj (2 : ℕ)) T))).as ∧
        IsEquivalentObj (D.obj (1 : ℕ)) (PairingSpan.secondPart T) x ∧
        BraidedDualizability.Reading.IsAdjointPair (hD.2 (1 : ℕ)) (hoCat.homMk c) (hoCat.homMk a) ∧
        hoCat.homMk c ≫ hoCat.homMk a = hoCat.homMk w ∧
        TensorCat.IsUnitObj D (PairingSpan.unitObj O) ∧
        ArrowLiesOver ι w ((symmMonoidalFun.evalAt C (op _) boundingCircle).app (op ⦋0⦌) Z₀) := by
  obtain ⟨hD, -⟩ := complete_and_hasDuals hι
  obtain ⟨Z, hZ, hval⟩ := exists_partTheory hι Z₀ hx
  obtain ⟨T, O, a, hf, hd, hT, ha⟩ := exists_universalArrow_theory hD Z
  obtain ⟨c, w, hcw, hcomp, hw⟩ := exists_adjunction_boundingCircle hD Z a ha
  refine ⟨hD, T, O, a, c, w, hf, hd,
    isEquivalentObj_trans_of_isCompleteNFoldSegal (hD.2 (1 : ℕ)) hT hZ, hcw, hcomp,
    isUnitObj_of_π₀_mk_boundingCircle hD Z hw, ?_⟩
  have kC : SSet.KanComplex ((C.obj (1 : ℕ)).obj (op arrowLevel)) := (hι.1.2 (1 : ℕ)).2.1 _
  refine isEquivalentObj_of_nonempty_edge ((C.obj (1 : ℕ)).curry _⦋1⦌) ?_
  exact nonempty_edge_of_π₀_mk_eq ((C.obj (1 : ℕ)).obj (op arrowLevel))
    ((π₀_mk_app_eq ((ι.app (1 : ℕ)).app (op arrowLevel)) hw).trans (hval _ boundingCircle))

end HigherFusion.Arm

end
