/-
The strict adjunction at an arrow of the part whose value is a regular module.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.DualizablePart.Existence
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.Replacement
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.Transfer
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.CoherentExtension
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowBetweenEnds

/-!
# The regular adjunction

An arrow of the fully dualizable part whose image is the regular module of a fusion category is,
up to a path in the fibrant model of the part, the left arrow of a strict adjunction whose monad
has image that fusion category as an algebra.

* `HigherFusion.FusEmbedding.exists_strictAdjunction_regular`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismProgram TensorCat
open TensorCat.TCPresentation (homSpaceArrow)
open CobordismLow.DimensionTwo.DualPart (injective_mapπ₀_of_componentInclusion)

noncomputable section

namespace HigherFusion.FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- **An arrow with regular value is the left arrow of a strict adjunction** whose monad is the
fusion category as an algebra. -/
theorem exists_strictAdjunction_regular {Ψ : FinTensorCat.{0, 0, 1} ℂ} (hΨ : IsFusionCat Ψ)
    {a p : (E.part.obj (1 : ℕ)).Obj} {r : ((E.part.obj (1 : ℕ)).homSpace a p).Obj}
    (hr : E.IsArrowValue (regularFromVect Ψ) (objMap (homSpaceArrow _ _ _)
      (objMap (homSpaceMap (E.partι.app (1 : ℕ)) a p) r))) :
    ∃ aP : adjunctionShape ⟶ fibrantModel (E.part.obj (1 : ℕ)),
      SSet.π₀.mk ((aP.app (op (arrowIndex 2))).app (op ⦋0⦌) FreeAdjunctionCell.leftAdjoint) =
        SSet.π₀.mk (((toFibrantModel (E.part.obj (1 : ℕ))).app (op (arrowIndex 2))).app (op ⦋0⦌)
          (objMap (homSpaceArrow _ a p) r)) ∧
      ∃ α, E.IsFusionAlgebra Ψ α ∧
        SSet.π₀.mk (coherentNat.ofNatTrans
          (monadToAdjunction ≫ aP ≫ Canon.InjectiveReplacement.map (E.partι.app (1 : ℕ)))) =
          SSet.π₀.mk ((coherentNat.postcomp monadShape (toFibrantModel (C.obj (1 : ℕ)))).app
            (op ⦋0⦌) α) := by
  have hP := E.part_complete.2 (1 : ℕ)
  have hC := E.isPart.1.2 (1 : ℕ)
  obtain ⟨y, hy, hyr⟩ := hr
  have hτ : SSet.π₀.mk ((((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)).app (op (arrowIndex 2))).app
      (op ⦋0⦌) y) = SSet.π₀.mk (labelPoint E.pres (regularFromVect Ψ)) :=
    (isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_firstArrows (E.pres.monoidal.2 (1 : ℕ))) _ _).1 hy
  have hι : SSet.π₀.mk (((E.incl.app (1 : ℕ)).app (op (arrowIndex 2))).app (op ⦋0⦌) y) =
      SSet.π₀.mk (objMap (homSpaceArrow (E.part.obj (1 : ℕ)) a p) r) := by
    have : SSet.KanComplex ((C.obj (1 : ℕ)).obj (op (arrowIndex 2))) := hC.2.1 _
    refine injective_mapπ₀_of_componentInclusion
      (isComponentInclusion_of_isFullyDualizablePart E.isPart (1 : ℕ) (op (arrowIndex 2))) ?_
    refine ((isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_firstArrows hC) _ _).1 hyr).trans ?_
    exact congrArg SSet.π₀.mk (congrArg (fun t => objMap t r)
      (BraidedDualizability.Reading.homSpaceMap_comp_homSpaceArrow (E.partι.app (1 : ℕ)) a p))
  obtain ⟨b, hb, hα⟩ := exists_isFusionAlgebra_leftAdjoint adjunctionExtension E hΨ hτ
  obtain ⟨aP, haP⟩ := exists_π₀_mk_ofNatTrans_eq hP
    ((coherentNat.postcomp adjunctionShape (E.incl.app (1 : ℕ))).app (op ⦋0⦌) b)
  refine ⟨aP, ?_, _, hα, ?_⟩
  · let la : (adjunctionShape.obj (op (arrowIndex 2))) _⦋0⦌ := FreeAdjunctionCell.leftAdjoint
    have h := congrArg (SSet.mapπ₀ (coherentNat.evalAt (G := fibrantModel (E.part.obj (1 : ℕ)))
      (op (arrowIndex 2)) la)) haP
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
    refine (congrArg SSet.π₀.mk (coherentNat.evalAt_ofNatTrans aP _ la).symm).trans (h.trans ?_)
    have hev : ∀ {Y Y' : NUpleSimplicialSpace.{0} 3} (g : Y ⟶ Y')
        (x : CoherentMap adjunctionShape Y),
        (coherentNat.evalAt (G := Y') (op (arrowIndex 2)) la).app (op ⦋0⦌)
            ((coherentNat.postcomp adjunctionShape g).app (op ⦋0⦌) x) =
          (g.app (op (arrowIndex 2))).app (op ⦋0⦌)
            ((coherentNat.evalAt (G := Y) (op (arrowIndex 2)) la).app (op ⦋0⦌) x) := fun g x =>
      congrArg (fun t => t.app (op ⦋0⦌) x) (coherentNat.postcomp_evalAt g (op (arrowIndex 2)) la)
    refine (congrArg SSet.π₀.mk ((hev _ _).trans (congrArg _ (hev _ _)))).trans ?_
    refine ((SSet.mapπ₀_mk _ _).symm.trans (congrArg (SSet.mapπ₀ _) ?_)).trans
      (SSet.mapπ₀_mk _ _)
    refine ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ _) hb).trans
      (SSet.mapπ₀_mk _ _))).trans hι
  · have h := congrArg (SSet.mapπ₀ (coherentNat.postcomp monadShape
      (Canon.InjectiveReplacement.map (E.partι.app (1 : ℕ))))) (π₀_mk_precomp_eq monadToAdjunction
        ((coherentNat.postcomp adjunctionShape (E.incl.app (1 : ℕ))).app (op ⦋0⦌) b) haP)
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.postcomp_ofNatTrans, Category.assoc] at h
    refine h.trans (congrArg SSet.π₀.mk ?_)
    have hpre : ∀ {Y Y' : NUpleSimplicialSpace.{0} 3} (g : Y ⟶ Y')
        (x : CoherentMap adjunctionShape Y),
        (coherentNat.precomp monadToAdjunction Y').app (op ⦋0⦌)
            ((coherentNat.postcomp adjunctionShape g).app (op ⦋0⦌) x) =
          (coherentNat.postcomp monadShape g).app (op ⦋0⦌)
            ((coherentNat.precomp monadToAdjunction Y).app (op ⦋0⦌) x) := fun g x =>
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (coherentNat.precomp_postcomp monadToAdjunction g) (op ⦋0⦌)) x).symm
    have hpost : ∀ {Y Y' Y'' : NUpleSimplicialSpace.{0} 3} (g : Y ⟶ Y') (g' : Y' ⟶ Y'')
        (x : CoherentMap monadShape Y),
        (coherentNat.postcomp monadShape g').app (op ⦋0⦌)
            ((coherentNat.postcomp monadShape g).app (op ⦋0⦌) x) =
          (coherentNat.postcomp monadShape (g ≫ g')).app (op ⦋0⦌) x := fun g g' x =>
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (coherentNat.postcomp_comp monadShape g g') (op ⦋0⦌)) x).symm
    rw [hpre, hpost, hpost, hpost]
    exact congrArg (fun g => (coherentNat.postcomp monadShape g).app (op ⦋0⦌) _)
      ((congrArg (_ ≫ ·) (Canon.InjectiveReplacement.unit_map (E.partι.app (1 : ℕ)))).trans
        (Category.assoc _ _ _).symm)

end HigherFusion.FusEmbedding

end
