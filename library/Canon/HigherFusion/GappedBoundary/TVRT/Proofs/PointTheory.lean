/-
Turaev–Viro theories in a model of `Fus`.
-/
import Canon.Bordism.Higher.CobordismHypothesis.Proofs
import Canon.Bridge.Proofs.HigherBord.Completion.FunctorCategoryComplete
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.ModelDuals
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.RegularArrowModel
import Canon.HigherFusion.GappedBoundary.TVRT
import Canon.Lemmas.FurtherTheory.ImageTheory

/-!
# Theories with values in `Fus` with a given fusion category at the point

* `FieldTheoryResults.TVRT.exists_theory_evalPoint`: every object of a target with duals is the value at the
  point of a theory.
* `FieldTheoryResults.TVRT.exists_turaevViroTheory_forall_iff`: every fusion category is the value at the
  point of exactly one Turaev–Viro theory, up to equivalence.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace HigherBord TensorCat HigherFusion
open FusionFieldTheory.Dualizable (hom_app_map_apply)

noncomputable section

namespace FieldTheoryResults.TVRT

/-- In a target with duals every object is the value at the point of a framed theory, by the
cobordism hypothesis. -/
theorem exists_theory_evalPoint {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hA : IsSymmetricMonoidalComplete A) (hd : HasDuals A) (x : (A.obj (1 : ℕ)).Obj) :
    ∃ T : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj,
      IsEquivalentObj (A.obj (1 : ℕ)) ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) T) x := by
  obtain ⟨q, hq⟩ := ((cobordism_hypothesis_framed_proved 3 A hA).2 hd).2.bijective_mapπ₀.2
    (SSet.π₀.mk x)
  obtain ⟨T, rfl⟩ := SSet.π₀.mk_surjective q
  exact ⟨T, (isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) _ _).2 hq⟩

/-- Every fusion category is the value at the point of a theory with values in `Fus`, because the
model has duals. -/
theorem exists_turaevViroTheory {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
    {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ) :
    ∃ T : HigherFusion.TVRT.TuraevViroTheory E, IsEquivalentObj (E.tc.obj (1 : ℕ))
      (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))
        ((PBordFrGamma.evalPoint 3 E.model).app (op ⦋0⦌) T)) (E.pres.obj Φ) := by
  obtain ⟨-, a, -, ha, -⟩ := exists_regularArrow_model E hΦ
  let y := ((E.model.obj (1 : ℕ)).map (HalfInterval.targetHom 2).op).app (op ⦋0⦌) a
  have hy : IsEquivalentObj (E.tc.obj (1 : ℕ))
      (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y) (E.pres.obj Φ) := by
    refine (isEquivalentObj_iff_of_isCompleteNFoldSegal E.pres.complete _ _).2 ?_
    refine (congrArg SSet.π₀.mk (hom_app_map_apply (HalfInterval.targetHom 2).op a)).trans ?_
    exact (congrArg (SSet.mapπ₀ ((E.tc.obj (1 : ℕ)).map (HalfInterval.targetHom 2).op)) ha).trans
      (π₀_mk_targetMap_labelPoint E.pres _)
  obtain ⟨T, hT⟩ := exists_theory_evalPoint E.model_complete E.hasDuals_model y
  exact ⟨T, isEquivalentObj_trans_of_isCompleteNFoldSegal E.pres.complete
    (IsEquivalentObj.map ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) hT) hy⟩

/-- **For every fusion category `Φ` there is a Turaev–Viro theory with value `Φ` at the point, and
it is unique up to equivalence.** -/
theorem exists_turaevViroTheory_forall_iff {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (E : FusEmbedding C) {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ) :
    ∃ T : HigherFusion.TVRT.TuraevViroTheory E, ∀ T' : HigherFusion.TVRT.TuraevViroTheory E,
      IsEquivalentObj (E.tc.obj (1 : ℕ)) (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))
          ((PBordFrGamma.evalPoint 3 E.model).app (op ⦋0⦌) T')) (E.pres.obj Φ) ↔
        IsEquivalentObj (symmMonoidalFun (PBordFrGamma 3 3) E.model) T' T := by
  obtain ⟨T, hT⟩ := exists_turaevViroTheory E hΦ
  have hc := E.pres.complete
  have := hc.1.kanComplex_level (op (zeroIndex 3))
  have hm := (isCompleteNFoldSegal_symmMonoidalFun_pBordFrGamma (by decide) E.model_complete).1
  have hp := ((cobordism_hypothesis_framed_proved 3 E.model E.model_complete).2
    E.hasDuals_model).2.bijective_mapπ₀.1
  refine ⟨T, fun T' => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine (isEquivalentObj_iff_of_isCompleteNFoldSegal hm _ _).2 (hp ?_)
    refine (E.toFus_weakEquivalence (1 : ℕ) (op (zeroIndex 3))).bijective_mapπ₀.1 ?_
    refine CobordismLow.DimensionTwo.DualPart.injective_mapπ₀_of_componentInclusion
      (isComponentInclusion_fusGamma E.pres (1 : ℕ) (op (zeroIndex 3))) ?_
    exact ((isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).1 h).trans
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).1 hT).symm
  · refine isEquivalentObj_trans_of_isCompleteNFoldSegal hc
      (IsEquivalentObj.map ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) ?_) hT
    exact (isEquivalentObj_iff_of_isCompleteNFoldSegal (E.model_complete.2 (1 : ℕ)) _ _).2
      (congrArg (SSet.mapπ₀ (PBordFrGamma.evalPoint 3 E.model))
        ((isEquivalentObj_iff_of_isCompleteNFoldSegal hm _ _).1 h))

/-- Every fusion category is the value at the point of a theory in the ambient 3-category that comes
from `Fus`. -/
theorem exists_theoryIn_isObjValue {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (E : FusEmbedding C) {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ) :
    ∃ T, E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) (E.theoryIn T)) :=
  have ⟨T, hT⟩ := exists_turaevViroTheory E hΦ
  ⟨T, _, hT, (evalPoint_imageTheory (E.incl ≫ E.partι) T).symm ▸ IsEquivalentObj.refl _ _⟩

end FieldTheoryResults.TVRT

end
