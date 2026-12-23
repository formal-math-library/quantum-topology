import Canon.HigherFusion.GappedBoundary.BoundaryTheory
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.EmbeddingBoundary
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowBetweenEnds

/-!
# Existence of the theory of a fusion category with its regular boundary

In a symmetric monoidal 3-category with an embedding of `Fus`, a fusion category is the value at
the point of a framed theory, and each such theory has a boundary theory whose value at the
point is the regular module.

## Main results

* `HigherFusion.FusEmbedding.exists_isObjValue_evalPoint`
* `HigherFusion.FusEmbedding.exists_isFramedBoundaryTheory_regular`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherBord CobordismProgram TensorCat

noncomputable section

namespace HigherFusion.FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
  {Φ : FinTensorCat.{0, 0, 1} ℂ}

/-- A fusion category is the value at the point of a framed theory. -/
theorem exists_isObjValue_evalPoint (hΦ : IsFusionCat Φ) :
    ∃ T : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj,
      E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T) := by
  obtain ⟨hC, -⟩ := E.isPart
  obtain ⟨x, T, ⟨y, hy, hyx⟩, hT⟩ := (exists_regularBoundaryTheory_of_fusEmbedding E hΦ).1
  exact ⟨T, y, hy, isEquivalentObj_trans_of_isCompleteNFoldSegal (hC.2 _) hyx
    (isEquivalentObj_symm hT)⟩

/-- A framed theory with value a fusion category at the point has a boundary theory whose value at
the point is the regular module. -/
theorem exists_isFramedBoundaryTheory_regular (hΦ : IsFusionCat Φ)
    {T : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj}
    (hT : E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T)) :
    ∃ Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj, IsFramedBoundaryTheory Zb T ∧
      ∃ (x y : (C.obj (1 : ℕ)).Obj) (f : ((C.obj (1 : ℕ)).homSpace x y).Obj)
        (M : FinBimodCat ℂ (FinTensorCat.vect ℂ) Φ),
        IsBoundaryValue Zb f ∧ IsRegularModule M ∧
          E.IsArrowValue M (objMap (TCPresentation.homSpaceArrow _ x y) f) := by
  obtain ⟨M, a, hM, ha, Zb, hb, hv⟩ :=
    (exists_regularBoundaryTheory_of_fusEmbedding E hΦ).2 _ T hT (IsEquivalentObj.refl _ _)
  obtain ⟨x, y, f, rfl⟩ := exists_homSpaceArrow_eq (C.obj (1 : ℕ)) a
  exact ⟨Zb, hb, x, y, f, M, hv, hM, ha⟩

end HigherFusion.FusEmbedding
