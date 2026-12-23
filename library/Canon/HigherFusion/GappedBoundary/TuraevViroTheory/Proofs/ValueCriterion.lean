/-
Turaev–Viro theories in a 3-category are the images of the theories with codomain `Fus`.
-/
import Canon.Bordism.Higher.CobordismHypothesis.Proofs
import Canon.Bridge.Proofs.HigherBord.Completion.FunctorCategoryComplete
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.ModelDuals
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.ObjValueTheories
import Canon.HigherFusion.GappedBoundary.TuraevViroTheory
import Canon.Lemmas.FurtherTheory.ImageTheory

/-!
# Turaev–Viro theories factor through `Fus`

A theory in `C` whose value at the point is the image of `Φ` is equivalent to the composite of a
theory with codomain `Fus` and value `Φ` with the inclusion: the model of `Fus` has duals, so by
the cobordism hypothesis it has a theory with that value, and theories in `C` with one value are
equivalent.

## Main results

* `HigherFusion.FusEmbedding.isTuraevViroTheory_iff_exists_equivalent_theoryIn`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord
  TensorCat

noncomputable section

namespace HigherFusion.FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {E : FusEmbedding C}
  {Φ : FinTensorCat.{0, 0, 1} ℂ}

/-- The Turaev–Viro theories of `Φ` in `C` are exactly the theories equivalent to the composite
with the inclusion of a theory with codomain `Fus` and value `Φ` at the point. -/
theorem isTuraevViroTheory_iff_exists_equivalent_theoryIn
    {T : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj} :
    E.IsTuraevViroTheory Φ T ↔
      ∃ T₀ : (symmMonoidalFun (PBordFrGamma 3 3) E.embedding.model).Obj,
        IsEquivalentObj (E.tc.obj (1 : ℕ))
          (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))
            ((PBordFrGamma.evalPoint 3 E.model).app (op ⦋0⦌) T₀)) (E.pres.obj Φ) ∧
          IsEquivalentObj (symmMonoidalFun (PBordFrGamma 3 3) C) (E.theoryIn T₀) T := by
  have hC := E.isPart.1
  refine ⟨fun ⟨y, hy, hyT⟩ => ?_, fun ⟨T₀, h₀, hT⟩ => ⟨_, h₀, ?_⟩⟩
  · obtain ⟨q, hq⟩ := (((cobordism_hypothesis_framed_proved 3 E.model E.model_complete).2
      E.hasDuals_model).2).bijective_mapπ₀.2 (SSet.π₀.mk y)
    obtain ⟨T₀, rfl⟩ := SSet.π₀.mk_surjective q
    rw [SSet.mapπ₀_mk] at hq
    have h₀ : IsEquivalentObj (E.tc.obj (1 : ℕ))
        (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))
          ((PBordFrGamma.evalPoint 3 E.model).app (op ⦋0⦌) T₀)) (E.pres.obj Φ) := by
      refine isEquivalentObj_trans_of_isCompleteNFoldSegal E.pres.complete ?_ hy
      refine (isEquivalentObj_iff_of_isCompleteNFoldSegal E.pres.complete _ _).2 ?_
      exact congrArg
        (SSet.mapπ₀ (((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)).app (op (zeroIndex 3)))) hq
    refine ⟨T₀, h₀, E.isEquivalentObj_of_isObjValue_evalPoint ⟨_, h₀, ?_⟩ ⟨y, hy, hyT⟩⟩
    exact (evalPoint_imageTheory (E.incl ≫ E.partι) T₀).symm ▸ IsEquivalentObj.refl _ _
  · refine (evalPoint_imageTheory (E.incl ≫ E.partι) T₀) ▸
      (isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) _ _).2 ?_
    exact congrArg (SSet.mapπ₀ (PBordFrGamma.evalPoint 3 C))
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal
        (isCompleteNFoldSegal_symmMonoidalFun_pBordFrGamma (by decide) hC).1 _ _).1 hT)

end HigherFusion.FusEmbedding

end
