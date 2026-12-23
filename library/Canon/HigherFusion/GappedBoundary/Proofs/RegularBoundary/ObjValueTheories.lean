import Canon.FusionFieldTheory.GradedVect.Proofs.Main.FramedTheory
import Canon.HigherFusion.GappedBoundary.BoundaryTheory
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.FusArrow
import Canon.Lemmas.CobordismGeneral.TheoriesKan
import Canon.Lemmas.HigherCat.LoopActionUnit

/-!
# Framed theories with value a fusion category at the point

## Main results

* `HigherFusion.FusEmbedding.isEquivalentObj_of_isObjValue_evalPoint`: two are equivalent.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherBord CobordismProgram TensorCat

noncomputable section

namespace HigherFusion.FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
  {Φ : FinTensorCat.{0, 0, 1} ℂ}

/-- Two framed theories with value the same fusion category at the point are equivalent. -/
theorem isEquivalentObj_of_isObjValue_evalPoint
    {T T' : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj}
    (h : E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T))
    (h' : E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T')) :
    IsEquivalentObj (symmMonoidalFun (PBordFrGamma 3 3) C) T T' := by
  obtain ⟨hC, -⟩ := E.isPart
  obtain ⟨y, hy, hyT⟩ := h
  obtain ⟨y', hy', hyT'⟩ := h'
  have he := (isEquivalentObj_iff_of_isCompleteNFoldSegal E.pres.complete _ _).1
    (isEquivalentObj_trans_of_isCompleteNFoldSegal E.pres.complete hy (isEquivalentObj_symm hy'))
  have hyy : SSet.π₀.mk y = SSet.π₀.mk y' :=
    (E.toFus_weakEquivalence (1 : ℕ) (op (zeroIndex 3))).bijective_mapπ₀.1
      (π₀_mk_fusGamma_obj_eq E.pres he)
  have hev : IsEquivalentObj (C.obj (1 : ℕ))
      ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T)
      ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T') :=
    isEquivalentObj_trans_of_isCompleteNFoldSegal (hC.2 _) (isEquivalentObj_symm hyT)
      (isEquivalentObj_trans_of_isCompleteNFoldSegal (hC.2 _)
        ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) _ _).2
          (congrArg (SSet.mapπ₀ (((E.incl ≫ E.partι).app (1 : ℕ)).app (op (zeroIndex 3)))) hyy))
        hyT')
  have := CobordismGeneral.kanComplex_symmMonoidalFun_core (PBordFrGamma 3 3) hC
  exact isEquivalentObj_of_nonempty_edge _ (nonempty_edge_of_π₀_mk_eq
    (K := (symmMonoidalFun (PBordFrGamma 3 3) C).core)
    (FusionFieldTheory.π₀_mk_framedTheory_eq_of_isEquivalentObj (by decide) hC _ _ hev))

end HigherFusion.FusEmbedding
