/-
The 2-morphisms of Fus out of the identity of the unit.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.FusSplitting
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.UnitFamilies
import Canon.Lemmas.FurtherProofs.TVRT.Labels.Proofs.RegularArrows

/-!
# The endomorphisms of the unit of `Fus` are finite semisimple categories

* `Supplements.arrows_model`: in the model of `Fus`, the categories of 2-morphisms out of the
  identity of a unit are the finite semisimple ones.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
  HigherFusion HigherFusion.FusEmbedding FusionFieldTheory FurtherNotions
open FurtherProofs.TVRT (exists_endsTransfer)

noncomputable section

namespace Supplements

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- The 2-morphisms out of the identity of a unit in the model of `Fus` are the finite semisimple
categories. -/
theorem arrows_model {v : (E.model.obj (1 : ℕ)).Obj} (hv : IsUnitObj E.model v) :
    let arrows := fun k => hoCat (((E.model.obj (1 : ℕ)).homSpace v v).homSpace
      ((E.model.obj (1 : ℕ)).idHom v) k)
    (∀ k, ∃ N : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ),
      TensorCat.IsSemisimple N.carrier ∧ Nonempty (arrows k ≌ N.carrier)) ∧
    ∀ N : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ),
      TensorCat.IsSemisimple N.carrier → ∃ k, Nonempty (arrows k ≌ N.carrier) := by
  let P := E.pres
  have hA : IsCompleteNFoldSegal (E.tc.obj (1 : ℕ)) := P.complete
  let τ := (E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)
  obtain ⟨γ, γ₀, γ₁⟩ := Core.exists_pathUple_obj hA (isEquivalentObj_vect_of_isUnitObj E hv)
  let q₀ := homSpaceMapOfEq (pathUple.ev (E.tc.obj (1 : ℕ)) 0) γ₀ γ₀
  let q₁ := homSpaceMapOfEq (pathUple.ev (E.tc.obj (1 : ℕ)) 1) γ₁ γ₁
  let jT := homSpaceMapOfEq τ (rfl : objMap τ v = _) (rfl : objMap τ v = _)
  have hq₀ := Core.isWeakEquivalence_homSpaceMapOfEq_ev hA 0 γ₀ γ₀
  have hq₁ := Core.isWeakEquivalence_homSpaceMapOfEq_ev hA 1 γ₁ γ₁
  have hV := isCompleteNFoldSegal_homSpace hA (P.obj (FinTensorCat.vect ℂ))
    (P.obj (FinTensorCat.vect ℂ))
  have hT := isCompleteNFoldSegal_homSpace hA (objMap τ v) (objMap τ v)
  have hγ := isCompleteNFoldSegal_homSpace (Core.isCompleteNFoldSegal_pathUple hA) γ γ
  let i := (pathUple (E.tc.obj (1 : ℕ))).idHom γ
  let l := (E.model.obj (1 : ℕ)).idHom v
  have hid₀ : objMap q₀ i = objMap jT l :=
    (objMap_homSpaceMapOfEq_idHom _ γ₀).trans (objMap_homSpaceMapOfEq_idHom τ rfl).symm
  have hid₁ : objMap q₁ i = (E.tc.obj (1 : ℕ)).idHom (P.obj (FinTensorCat.vect ℂ)) :=
    objMap_homSpaceMapOfEq_idHom _ γ₁
  have key : ∀ k g (N : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ)),
      IsEquivalentObj _ (objMap q₀ g) (objMap jT k) → IsEquivalentObj _ (objMap q₁ g) (P.one N) →
        Nonempty (hoCat (((E.model.obj (1 : ℕ)).homSpace v v).homSpace l k) ≌ N.carrier) := by
    intro k g N h₀ h₁
    have e₁ : (hoCat.map (homSpaceMapOfEq jT (x := l) (y := k) rfl rfl)).IsEquivalence :=
      E.isEquivalence_twoHomMap_tc (f := l) (f' := k) rfl rfl rfl rfl
    have e₂ := Core.isEquivalence_map_homSpaceMapOfEq hγ hT hq₀ hid₀ (rfl : objMap q₀ g = _)
    have e₃ := Core.isEquivalence_map_homSpaceMapOfEq hγ hV hq₁ (rfl : objMap q₁ i = _)
      (rfl : objMap q₁ g = _)
    obtain ⟨T, hT', -⟩ := exists_endsTransfer hT (IsEquivalentObj.refl _ (objMap jT l)) h₀
    obtain ⟨U, hU, -⟩ := exists_endsTransfer hV
      (hid₁ ▸ isEquivalentObj_symm (P.one_regular _) : IsEquivalentObj _ (objMap q₁ i) _) h₁
    have e₄ := isEquivalence_threeFunctor P (FinBimodCat.regular (FinTensorCat.vect ℂ)) N
    have e₅ := isEquivalence_evalAt_unit N
    exact ⟨((hoCat.map (homSpaceMapOfEq jT (x := l) (y := k) rfl rfl)).asEquivalence.trans
      T.asEquivalence.symm).trans
        ((hoCat.map (homSpaceMapOfEq q₀ hid₀ (rfl : objMap q₀ g = _))).asEquivalence.symm.trans
          (((hoCat.map (homSpaceMapOfEq q₁ (rfl : objMap q₁ i = _)
            (rfl : objMap q₁ g = _))).asEquivalence.trans U.asEquivalence).trans
              ((threeFunctor P _ N).asEquivalence.symm.trans
                (ArrowModule.evalAt N (M := FinBimodCat.regular (FinTensorCat.vect ℂ))
                  (MonoidalCategory.tensorUnit (FinTensorCat.vect ℂ).carrier)).asEquivalence)))⟩
  refine ⟨fun k => ?_, fun N hN => ?_⟩
  · obtain ⟨g, hg⟩ := (Core.objMap_bijective_of_isWeakEquivalence hγ hT q₀ (hq₀ _)).2 (objMap jT k)
    obtain ⟨N, hN⟩ := P.one_essSurj (objMap q₁ g)
    exact ⟨N, isSemisimple_of_mem_fusArrows P N (mem_fusArrows_of_π₀_mk_eq P
      (E.homSpaceArrow_toTC_mem k) (π₀_mk_homSpaceArrow_eq hA γ₀ γ₁ hg (isEquivalentObj_symm hN))),
        key k g N hg (isEquivalentObj_symm hN)⟩
  · obtain ⟨g, hg⟩ := (Core.objMap_bijective_of_isWeakEquivalence hγ hV q₁ (hq₁ _)).2 (P.one N)
    obtain ⟨k, ⟨e⟩⟩ := E.exists_model_of_mem_fusArrows (x := v) (y := v) (objMap q₀ g)
      (mem_fusArrows_of_π₀_mk_eq P (f' := objMap (TCPresentation.homSpaceArrow _ _ _) (P.one N))
        ⟨_, _, N, isFusionCat_vectCat, isFusionCat_vectCat, hN, IsEquivalentObj.refl _ _⟩
        (π₀_mk_homSpaceArrow_eq hA γ₀ γ₁ (IsEquivalentObj.refl _ _) hg).symm)
    exact ⟨k, key k g N (isEquivalentObj_symm (isEquivalentObj_of_hoCat_iso hT e)) hg⟩

end Supplements

end
