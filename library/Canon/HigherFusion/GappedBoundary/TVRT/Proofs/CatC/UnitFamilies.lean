/-
The 1-morphisms from a unit to itself in the model of `Fus`.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.UnitDecomposition.UnitTransfer
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.VectorLoops

/-!
# The 1-morphisms from a unit to itself in the model of `Fus`

In the model of `Fus` that an embedding carries, the 1-morphisms from a unit to itself are
semisimple bimodule categories over vector spaces.

## Main results

* `FurtherNotions.hasVectorLoops_model`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
  HigherFusion HigherFusion.FusEmbedding
open FusionFieldTheory FusionFieldTheory.Dualizable

noncomputable section

namespace Supplements

/-- Arrows at the two ends of a family of arrows over paths lie in one component. -/
theorem π₀_mk_homSpaceArrow_eq {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X)
    {γ : (pathUple X).Obj} {x y : X.Obj} (γ₀ : objMap (pathUple.ev X 0) γ = x)
    (γ₁ : objMap (pathUple.ev X 1) γ = y) {g : ((pathUple X).homSpace γ γ).Obj}
    {f : (X.homSpace x x).Obj} {f' : (X.homSpace y y).Obj}
    (h₀ : IsEquivalentObj _ (objMap (homSpaceMapOfEq (pathUple.ev X 0) γ₀ γ₀) g) f)
    (h₁ : IsEquivalentObj _ (objMap (homSpaceMapOfEq (pathUple.ev X 1) γ₁ γ₁) g) f') :
    SSet.π₀.mk (objMap (TCPresentation.homSpaceArrow X x x) f) =
      SSet.π₀.mk (objMap (TCPresentation.homSpaceArrow X y y) f') := by
  have key := fun {z : X.Obj} {a b : (X.homSpace z z).Obj} (h : IsEquivalentObj _ a b) =>
    HigherCat.Bridge.π₀_mk_app_eq ((TCPresentation.homSpaceArrow X z z).app (op (zeroIndex 2)))
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hX z z) _ _).1 h)
  refine (key h₀).symm.trans (Eq.trans ?_ (key h₁))
  refine (congrArg SSet.π₀.mk
    (homSpaceArrow_app_homSpaceMapOfEq _ γ₀ γ₀ (op (zeroIndex 2)) g)).trans (Eq.trans ?_
      (congrArg SSet.π₀.mk (homSpaceArrow_app_homSpaceMapOfEq _ γ₁ γ₁ (op (zeroIndex 2)) g)).symm)
  exact π₀_mk_pathSpace_ev _ _

end Supplements

namespace FurtherNotions

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- A unit of the model of `Fus` is the category of vector spaces. -/
theorem isEquivalentObj_vect_of_isUnitObj {u : (E.model.obj (1 : ℕ)).Obj}
    (hu : IsUnitObj E.model u) : IsEquivalentObj (E.tc.obj (1 : ℕ))
      (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) u)
      (E.pres.obj (FinTensorCat.vect ℂ)) := by
  obtain ⟨-, e, he⟩ := hu
  obtain ⟨-, v, hv⟩ := E.pres.obj_vect
  have hA := E.pres.complete
  refine isEquivalentObj_trans_of_isCompleteNFoldSegal hA
    (IsEquivalentObj.map ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) (isEquivalentObj_symm he))
    (isEquivalentObj_trans_of_isCompleteNFoldSegal hA ?_ hv)
  exact congrArg (fun t => objMap t e) ((E.toFus ≫ fusGamma.ι E.pres).naturality
    (SegalGamma.unitHom (1 : ℕ))) ▸ isEquivalentObj_unit_image E.pres.monoidal _ v

/-- **The 1-morphisms from a unit to itself** in the model of `Fus` are semisimple bimodule
categories over vector spaces. -/
theorem hasVectorLoops_model : HasVectorLoops E.model_complete := by
  intro v hu κ k
  let P := E.pres
  have hv := isEquivalentObj_vect_of_isUnitObj E hu
  have hA : IsCompleteNFoldSegal (E.tc.obj (1 : ℕ)) := P.complete
  let τ := (E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)
  obtain ⟨γ, γ₀, γ₁⟩ := Core.exists_pathUple_obj hA hv
  let q₀ := homSpaceMapOfEq (pathUple.ev (E.tc.obj (1 : ℕ)) 0) γ₀ γ₀
  let q₁ := homSpaceMapOfEq (pathUple.ev (E.tc.obj (1 : ℕ)) 1) γ₁ γ₁
  let jT := homSpaceMapOfEq τ (rfl : objMap τ v = _) (rfl : objMap τ v = _)
  have hq₀ := Core.isWeakEquivalence_homSpaceMapOfEq_ev hA 0 γ₀ γ₀
  have hq₁ := Core.isWeakEquivalence_homSpaceMapOfEq_ev hA 1 γ₁ γ₁
  have hV := isCompleteNFoldSegal_homSpace hA (P.obj (FinTensorCat.vect ℂ))
    (P.obj (FinTensorCat.vect ℂ))
  have hT := isCompleteNFoldSegal_homSpace hA (objMap τ v) (objMap τ v)
  have hγ := isCompleteNFoldSegal_homSpace (Core.isCompleteNFoldSegal_pathUple hA) γ γ
  have hK := isCompleteNFoldSegal_homSpace (E.model_complete.2 (1 : ℕ)) v v
  have hid₀ : objMap q₀ ((pathUple (E.tc.obj (1 : ℕ))).idHom γ) =
      objMap jT ((E.model.obj (1 : ℕ)).idHom v) :=
    (objMap_homSpaceMapOfEq_idHom _ γ₀).trans (objMap_homSpaceMapOfEq_idHom τ rfl).symm
  have hid₁ : objMap q₁ ((pathUple (E.tc.obj (1 : ℕ))).idHom γ) =
      (E.tc.obj (1 : ℕ)).idHom (P.obj (FinTensorCat.vect ℂ)) :=
    objMap_homSpaceMapOfEq_idHom _ γ₁
  have key : ∀ k : ((E.model.obj (1 : ℕ)).homSpace v v).Obj,
      ∃ (g : ((pathUple (E.tc.obj (1 : ℕ))).homSpace γ γ).Obj)
        (M : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ)),
        IsEquivalentObj _ (objMap q₀ g) (objMap jT k) ∧ IsEquivalentObj _ (objMap q₁ g) (P.one M) ∧
          (k = (E.model.obj (1 : ℕ)).idHom v → M = FinBimodCat.regular (FinTensorCat.vect ℂ)) := by
    intro k
    by_cases hk : k = (E.model.obj (1 : ℕ)).idHom v
    · refine ⟨(pathUple (E.tc.obj (1 : ℕ))).idHom γ, _, ?_, ?_, fun _ => rfl⟩
      · rw [hk, ← hid₀]
        exact IsEquivalentObj.refl _ _
      · rw [hid₁]
        exact isEquivalentObj_symm (P.one_regular _)
    · obtain ⟨g, hg⟩ := (Core.objMap_bijective_of_isWeakEquivalence hγ hT q₀ (hq₀ _)).2
        (objMap jT k)
      obtain ⟨M, hM⟩ := P.one_essSurj (objMap q₁ g)
      exact ⟨g, M, hg, isEquivalentObj_symm hM, fun h => absurd h hk⟩
  choose g M hg hM hr using fun i => key (k i)
  have hss (i) : TensorCat.IsSemisimple (M i).carrier :=
    isSemisimple_of_mem_fusArrows P (M i) (mem_fusArrows_of_π₀_mk_eq P
      (E.homSpaceArrow_toTC_mem (k i))
      (Supplements.π₀_mk_homSpaceArrow_eq hA γ₀ γ₁ (hg i) (hM i)))
  refine ⟨M, hss, hr, ?_⟩
  have : ∀ a a', (hoCat.map (homSpaceMapOfEq q₁ (x := a) (y := a') rfl rfl)).IsEquivalence :=
    fun a a' => Core.isEquivalence_map_homSpaceMapOfEq hγ hV hq₁ rfl rfl
  have : ∀ a a', (hoCat.map (homSpaceMapOfEq q₀ (x := a) (y := a') rfl rfl)).IsEquivalence :=
    fun a a' => Core.isEquivalence_map_homSpaceMapOfEq hγ hT hq₀ rfl rfl
  have : ∀ a a', (hoCat.map (homSpaceMapOfEq jT (x := a) (y := a') rfl rfl)).IsEquivalence :=
    fun a a' => E.isEquivalence_twoHomMap_tc (f := a) (f' := a') rfl rfl rfl rfl
  have : ∀ a a', (hoCat.map (homSpaceMapOfEq (𝟙 ((E.model.obj (1 : ℕ)).homSpace v v)) (x := a)
    (y := a') rfl rfl)).IsEquivalence := fun a a' => Core.isEquivalence_map_homSpaceMapOfEq hK hK
      (fun M => isWeakEquivalence_id _) rfl rfl
  exact nonempty_transfer_along hK hT hK jT (𝟙 _) k (fun i => IsEquivalentObj.refl _ _)
    (fun i => IsEquivalentObj.refl _ _) (nonempty_transfer_along hγ hV hT q₁ q₀ g hM hg
      ⟨twoTransfer P _⟩)

end FurtherNotions
