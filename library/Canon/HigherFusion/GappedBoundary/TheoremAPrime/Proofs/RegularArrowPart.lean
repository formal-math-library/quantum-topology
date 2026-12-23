/-
The regular module as an arrow of the fully dualizable part out of a given unit.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.ArrowCells
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.ArrowEdges
import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.BarDiagram
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.RegularArrowModel
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.Transfer
import Canon.Lemmas.HigherCat.LoopActionUnit
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowBetweenEnds

/-!
# The regular module in the fully dualizable part

* `HigherFusion.FusEmbedding.exists_regularArrow_part`: out of any unit of the part there is an
  arrow whose image is the regular module.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace HigherBord
  TensorCat
open TensorCat.TCPresentation (homSpaceArrow)
open FusionFieldTheory FusionFieldTheory.Dualizable CobordismProgram CobordismLow.DualLink

noncomputable section

namespace HigherFusion.FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- **The regular module in the part**: out of any unit there is an arrow of the fully dualizable
part whose image is the regular module of a given fusion category. -/
theorem exists_regularArrow_part {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ)
    {a : (E.part.obj (1 : ℕ)).Obj} (ha : IsUnitObj E.part a) :
    ∃ (p : (E.part.obj (1 : ℕ)).Obj) (r : ((E.part.obj (1 : ℕ)).homSpace a p).Obj),
      E.IsArrowValue (regularFromVect Φ) (objMap (homSpaceArrow _ _ _)
        (objMap (homSpaceMap (E.partι.app (1 : ℕ)) a p) r)) := by
  have hP := E.part_complete.2 (1 : ℕ)
  have hC := E.isPart.1
  obtain ⟨e, a₀, hs, ha₀, -⟩ := exists_regularArrow_model E hΦ
  let u := ((E.incl.app (1 : ℕ)).app (op (arrowIndex 2))).app (op ⦋0⦌) a₀
  obtain ⟨f, hf⟩ := exists_homSpaceArrow_eq_of_ends (E.part.obj (1 : ℕ)) u (sourceHom 2)
    (HalfInterval.targetHom 2) rfl rfl
  have hsrc : SSet.π₀.mk a =
      SSet.π₀.mk (((E.part.obj (1 : ℕ)).map (sourceHom 2).op).app (op ⦋0⦌) u) := by
    refine (BarResolution.π₀_eq_unitHom_of_isUnitObj hP ha
      (objMap (E.incl.app (0 : ℕ)) e)).trans (Eq.symm ?_)
    refine (congrArg SSet.π₀.mk
      (hom_app_map_apply (ι := E.incl) (sourceHom 2).op a₀)).symm.trans ?_
    exact (congrArg (SSet.mapπ₀ ((E.incl.app (1 : ℕ)).app (op (zeroIndex 3)))) hs).trans
      (congrArg SSet.π₀.mk (congrArg (fun t => objMap t e)
        (E.incl.naturality (SegalGamma.unitHom (1 : ℕ)))))
  obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hP _ _).2 hsrc)
  obtain ⟨r, hr⟩ := hoCat.exists_homMk_eq hP.1.isSegalSpace_zeroSlice (i.hom ≫ hoCat.homMk f)
  refine ⟨_, r, a₀, isEquivalentObj_arrows_of_π₀_mk_eq E.pres.monoidal ha₀,
    isEquivalentObj_arrows_of_π₀_mk_eq hC ?_⟩
  have h : SSet.π₀.mk (objMap (homSpaceArrow (E.part.obj (1 : ℕ)) _ _) r) = SSet.π₀.mk u :=
    (arrowClass_homMk (n := 2) hP r).symm.trans ((congrArg (arrowClass (n := 2) hP) hr).trans
      ((arrowClass_comp_left (n := 2) hP i.hom (hoCat.homMk f)).trans
        ((arrowClass_homMk (n := 2) hP f).trans (congrArg SSet.π₀.mk hf))))
  refine Eq.trans ?_ (congrArg SSet.π₀.mk (congrArg (fun t => objMap t r)
    (BraidedDualizability.Reading.homSpaceMap_comp_homSpaceArrow (E.partι.app (1 : ℕ)) _ _))).symm
  exact ((congrArg (SSet.mapπ₀ ((E.partι.app (1 : ℕ)).app (op (arrowIndex 2)))) h).trans
    rfl).symm

end HigherFusion.FusEmbedding

end
