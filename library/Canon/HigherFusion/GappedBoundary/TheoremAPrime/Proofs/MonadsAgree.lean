import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ExactLeftArrow
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.PartPullback
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.TruncationFibrant
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.UnitClassSummand
import Canon.HigherFusion.GappedBoundary.TheoremAPrime.Proofs.PairedMonad
import Canon.HigherFusion.GappedBoundary.TheoremAPrime.Proofs.PairedSetup

/-!
# The monads of an arrow and of a regular arrow agree

* `HigherFusion.FusEmbedding.exists_monad_agreement`: the monad of an adjunction at a nonzero
  arrow out of a unit into an object with a dual is that of every adjunction at some regular arrow.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open CobordismProgram TensorCat HigherFusion.BarResolution
open TensorCat.TCPresentation (homSpaceArrow)
open HigherFusion.AdjunctionCells (one two left)
open HigherFusion.SplitColimits (leftArrow)

noncomputable section

namespace HigherFusion

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- A unit of the fibrant part is the image of a unit of the part, up to homotopy. -/
theorem FusEmbedding.exists_isUnitObj_preimage {x : (fibrantModel (E.part.obj (1 : ℕ))).Obj}
    (hx : IsUnitObj (fibrantGamma E.part) (m := (1 : ℕ)) x) :
    ∃ u : (E.part.obj (1 : ℕ)).Obj, IsUnitObj E.part u ∧
      IsEquivalentObj (fibrantModel (E.part.obj (1 : ℕ)))
        (objMap (toFibrantModel (E.part.obj (1 : ℕ))) u) x := by
  have hc := (isSymmetricMonoidalComplete_fibrantGamma E.part_complete).2 (1 : ℕ)
  obtain ⟨c, hc'⟩ := (isWeakEquivalence_toFibrantModel (E.part.obj (1 : ℕ))
    (op (zeroIndex 3))).bijective_mapπ₀.2 (SSet.π₀.mk x)
  induction c with | _ u
  rw [SSet.mapπ₀_mk] at hc'
  obtain ⟨hS, e, he⟩ := hx
  refine ⟨u, E.isUnitObj_of_toFibrantModel ⟨hS, e,
    (isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).2 ?_⟩,
    (isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).2 hc'⟩
  exact ((isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).1 he).trans hc'.symm

set_option maxHeartbeats 1600000 in
-- the hypotheses at the fibrant part are compared with those of the part of its embedding
/-- **The monad of an arrow is that of a regular arrow**, given whiskering bijections of paired
modules and regular factors in the fibrant part. -/
theorem FusEmbedding.exists_monad_agreement (hN : IsNCategory (C.obj (1 : ℕ)))
    (hbij : ∀ (G : fibrantModel (E.part.obj (1 : ℕ)) ⊗ fibrantModel (E.part.obj (1 : ℕ)) ⟶
        fibrantModel (E.part.obj (1 : ℕ)))
      (aL av : adjunctionShape ⟶ fibrantModel (E.part.obj (1 : ℕ))),
      lift (𝟙 _) (toPointShape _ ≫
        pointMap (fibrantModel (E.part.obj (1 : ℕ))) (objMap av one)) ≫ G = 𝟙 _ →
      (∃ y₀, IsSplitInclusion (n := 0) (isCompleteNFoldSegal_homSpace
          (isCompleteNFoldSegal_fibrantModel (E.part_complete.2 (1 : ℕ)))
          (objMap av one) (objMap av one)) y₀ ∧
        ∃ (i : y₀ ⟶ unitClass av (objMap_homSpaceMap_idHom av one))
          (r : unitClass av (objMap_homSpaceMap_idHom av one) ⟶ y₀), i ≫ r = 𝟙 y₀) →
      ∀ ν' h, HasWhiskerBijection (cellClassesπ ((NUpleSimplicialSpace.truncation 2 1).map
        (lift (rightModuleIncl ≫ moduleToAdjunction ≫ aL)
          (collapseModule ((av.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌)
            FreeAdjunctionCell.leftAdjoint)) ≫ G)) ν' h))
    (hregular : ∀ {u x s : (fibrantModel (E.part.obj (1 : ℕ))).Obj},
      IsUnitObj (fibrantGamma E.part) (m := (1 : ℕ)) u → ∀ {m : (E.model.obj (1 : ℕ)).Obj},
      Nonempty (hoCat.mk (objMap (E.fibrantPart.incl.app (1 : ℕ)) m) ≅ hoCat.mk s) →
      ∀ {f : ((fibrantModel (E.part.obj (1 : ℕ))).homSpace u x).Obj},
      ¬ Subsingleton
        (End (hoCat.mk (((fibrantModel (E.part.obj (1 : ℕ))).homSpace u x).idHom f))) →
      ∀ (W : ((fibrantModel (E.part.obj (1 : ℕ))).homSpace u s).Obj)
        (H : hoCat (((fibrantModel (E.part.obj (1 : ℕ))).homSpace u x).homSpace f f) ⥤
          hoCat (((fibrantModel (E.part.obj (1 : ℕ))).homSpace u s).homSpace W W)),
      LiftsMonoidally
          (isCompleteNFoldSegal_homSpace (E.fibrantPart.part_complete.2 (1 : ℕ)) u x)
          (isCompleteNFoldSegal_homSpace (E.fibrantPart.part_complete.2 (1 : ℕ)) u s) H →
      (∀ {a : hoCat (closedTwo ((fibrantGamma E.part).map (SegalGamma.unitHom (1 : ℕ))))}
        (φ : a ⟶ a) {g g'} (η θ : g ⟶ g'),
        IsUnitMultiple φ η θ → IsUnitMultiple φ (H.map η) (H.map θ)) →
      H.IsLeftAdjoint →
      ∃ (Ψ : FinTensorCat.{0, 0, 1} ℂ) (p : (fibrantModel (E.part.obj (1 : ℕ))).Obj)
        (r : ((fibrantModel (E.part.obj (1 : ℕ))).homSpace u p).Obj)
        (π' : ((fibrantModel (E.part.obj (1 : ℕ))).homSpace p s).Obj),
        IsFusionCat Ψ ∧
        E.fibrantPart.IsArrowValue (regularFromVect Ψ) (objMap (homSpaceArrow _ _ _)
          (objMap (homSpaceMap (E.fibrantPart.partι.app (1 : ℕ)) u p) r)) ∧
        HasWhiskerFactor (n := 0) (E.fibrantPart.part_complete.2 (1 : ℕ)) H r π')
    {z z' d : (E.part.obj (1 : ℕ)).Obj} {e : (E.model.obj (1 : ℕ)).Obj}
    (hd : IsUnitObj E.part d)
    (hzz : @ExactPairing _ _ (tensorCategory E.part_complete) (hoCat.mk z) (hoCat.mk z'))
    (he : letI := tensorCategory E.part_complete
      Nonempty (hoCat.mk (objMap (E.incl.app (1 : ℕ)) e) ≅ hoCat.mk z ⊗ hoCat.mk z'))
    (f : ((E.part.obj (1 : ℕ)).homSpace d z).Obj)
    (hf : ¬ Subsingleton (End (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace d z).idHom f)))) :
    ∃ (Ψ : FinTensorCat.{0, 0, 1} ℂ) (a p : (E.part.obj (1 : ℕ)).Obj)
      (r : ((E.part.obj (1 : ℕ)).homSpace a p).Obj),
      IsFusionCat Ψ ∧ IsUnitObj E.part a ∧
      E.IsArrowValue (regularFromVect Ψ) (objMap (homSpaceArrow _ _ _)
        (objMap (homSpaceMap (E.partι.app (1 : ℕ)) a p) r)) ∧
      ∀ aP : adjunctionShape ⟶ fibrantModel (E.part.obj (1 : ℕ)),
        SSet.π₀.mk ((aP.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌)
            FreeAdjunctionCell.leftAdjoint) =
          SSet.π₀.mk (((toFibrantModel (E.part.obj (1 : ℕ))).app
            (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌)
              (objMap (homSpaceArrow _ a p) r)) →
        ∃ aL : adjunctionShape ⟶ fibrantModel (E.part.obj (1 : ℕ)),
          SSet.π₀.mk ((aL.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌)
              FreeAdjunctionCell.leftAdjoint) =
            SSet.π₀.mk (((toFibrantModel (E.part.obj (1 : ℕ))).app
              (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌)
                (objMap (homSpaceArrow _ d z) f)) ∧
          SSet.π₀.mk (coherentNat.ofNatTrans (monadToAdjunction ≫ aL)) =
            SSet.π₀.mk (coherentNat.ofNatTrans (monadToAdjunction ≫ aP)) := by
  obtain ⟨G, aL, av, hL, hu, hv, hfL, hfv, hG, iS⟩ := E.exists_pairedSetup
    hd hzz he f hf
  have fX := isInjectivelyFibrant_fibrantModel (E.part_complete.2 (1 : ℕ))
  have hX := isCompleteNFoldSegal_fibrantModel (E.part_complete.2 (1 : ℕ))
  obtain ⟨u, hu₀, hav⟩ := E.exists_isUnitObj_preimage hv
  have el : objMap (homSpaceMap av one two) left = leftArrow av rfl rfl :=
    SplitColimits.objMap_segArrow av 0 1 _ rfl rfl _ AdjunctionCells.homCell_left
  have hy := E.exists_splitInclusion_unitClass hX av hu₀ hav fun h => hfv (by
    rw [← el]
    exact h)
  obtain ⟨Ψ, p', c, hc, hΨ, hval, hmon⟩ := E.fibrantPart.exists_regular_monad_of_paired fX
    (E.isNCategory_fibrantModel_part hN) G aL av hG hu rfl (hbij G aL av hG hy)
    (hregular hu iS hfL)
  obtain ⟨a, p₀, r₀, ha, hr₀, hr⟩ := E.exists_arrowValue_part hu (arrowAt c hc) hval
  refine ⟨Ψ, a, p₀, r₀, hΨ, ha, hr₀, fun aP hP => ⟨aL, hL, ?_⟩⟩
  obtain ⟨a', ha', hca, -, -⟩ := exists_exact_leftArrow fX aP c ((hP.trans hr).trans
    (congrArg SSet.π₀.mk (SplitColimits.homCell_arrowAt c hc)))
  refine (hmon a' hca).trans ?_
  have h := congrArg (SSet.mapπ₀ (coherentNat.precomp monadToAdjunction _)) ha'
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans,
    coherentNat.precomp_ofNatTrans] at h
  exact h

end HigherFusion

end
