/-
Strict walking adjunctions at given 1-morphisms.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.PartTheory
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.Replacement
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.CoherentExtension

/-!
# Strict adjunctions

In an injectively fibrant complete 3-fold Segal space whose 1-morphisms have adjoints every
1-morphism is, up to a path, the left adjoint of a strict map out of the walking adjunction.

* `HigherFusion.exists_strictAdjunction`
* `HigherFusion.FusEmbedding.exists_strictAdjunction_part`: in the fibrant model of the fully
  dualizable part.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismProgram

noncomputable section

namespace HigherFusion

/-- **Every 1-morphism is the left adjoint of a strict adjunction.** -/
theorem exists_strictAdjunction {X : NUpleSimplicialSpace.{0} 3}
    (fX : Canon.IsInjectivelyFibrant X) (hX : IsCompleteNFoldSegal X) (hX₁ : AdmitsAdjoints 1 X)
    (a₀ : (X.obj (op (arrowIndex 2))) _⦋0⦌) :
    ∃ a : adjunctionShape ⟶ X, SSet.π₀.mk ((a.app (op (arrowIndex 2))).app (op ⦋0⦌)
      FreeAdjunctionCell.leftAdjoint) = SSet.π₀.mk a₀ := by
  obtain ⟨b, hb⟩ := exists_coherentMap_leftAdjoint adjunctionExtension hX hX₁ a₀
  obtain ⟨a, ha⟩ := Condensation.exists_ofNatTrans_eq fX (SSet.π₀.mk b)
  refine ⟨a, Eq.trans ?_ hb⟩
  have h := congrArg (SSet.mapπ₀ (coherentNat.evalAt (G := X) (op (arrowIndex 2))
    (FreeAdjunctionCell.leftAdjoint :
      (adjunctionShape.obj (op (arrowIndex 2))) _⦋0⦌))) ha
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  exact (congrArg SSet.π₀.mk (coherentNat.evalAt_ofNatTrans a _ _).symm).trans h

/-- In the fibrant model of the fully dualizable part every 1-morphism is the left adjoint of a
strict adjunction. -/
theorem FusEmbedding.exists_strictAdjunction_part
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
    (a₀ : ((fibrantModel (E.part.obj (1 : ℕ))).obj (op (arrowIndex 2))) _⦋0⦌) :
    ∃ a : adjunctionShape ⟶ fibrantModel (E.part.obj (1 : ℕ)),
      SSet.π₀.mk ((a.app (op (arrowIndex 2))).app (op ⦋0⦌)
        FreeAdjunctionCell.leftAdjoint) = SSet.π₀.mk a₀ := by
  obtain ⟨hD, hd⟩ := Arm.complete_and_hasDuals E.isPart
  exact exists_strictAdjunction (isInjectivelyFibrant_fibrantModel (hD.2 (1 : ℕ)))
    (isCompleteNFoldSegal_fibrantModel (hD.2 (1 : ℕ)))
    (AdmitsAdjointCells.admitsAdjoints
      (isInjectivelyFibrant_fibrantModel (hD.2 (1 : ℕ))).kanComplex_obj
      ((admitsAdjointCells_cells_iff 1 (toFibrantModel _) (fun K => (hD.2 (1 : ℕ)).2.1 K.unop)
        (isInjectivelyFibrant_fibrantModel (hD.2 (1 : ℕ))).kanComplex_obj
        (isWeakEquivalence_toFibrantModel _)).1
        (CobordismGeneral.Values.admitsAdjointCells_of_forall_isAdjointPair
          (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by decide)
            ((hD.2 (1 : ℕ)).2.2 (1 : Fin 3)) (op ⦋1⦌))
          (hd.2 1 (by decide) (by decide))))) a₀

end HigherFusion

end
