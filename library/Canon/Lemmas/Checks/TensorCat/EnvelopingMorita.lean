/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Agreement.Morita.ModuleModel
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.SurfaceDefects.IndecomposableUnit
import Canon.TensorCat.FusionMorita

/-!
# Bimodule endofunctors and the product of the acting categories

Let `M` be an indecomposable semisimple bimodule category between fusion categories `A` and `B`
over an algebraically closed field of characteristic zero.  Its bimodule endofunctors, with the
product `F ⊗ G = G ∘ F`, act on `M` from the right and commute with the action of `A ⊠ Bᵐᵖ`.

* `Checks.isFusionMoritaEquivalent_oppositeEndCat`: `M` makes `A ⊠ Bᵐᵖ` Morita equivalent to this
  category, so that `M` is an invertible bimodule category between the two.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v

namespace Checks

variable {k : Type w} [Field k] [IsAlgClosed k]

/-- A presentation of a product of fusion categories presents a fusion category. -/
theorem isFusion_of_product {C D E : FinTensorCat.{w, v, v + 1} k} [IsFusion k C.carrier]
    [IsFusion k D.carrier] (P : FinTensorCat.Product C D E) : IsFusion k E.carrier := by
  have := P.isSemisimple
  have hE := E.isMultifusion_of_isSemisimple
  have hC : Simple (𝟙_ C.carrier) := simple_unit k
  have hD : Simple (𝟙_ D.carrier) := simple_unit k
  have hT := P.isDeligneProduct
  have : Simple (P.functor.obj (𝟙_ C.carrier, 𝟙_ D.carrier)) := hT.simple_obj_multifusion
  have : Simple (𝟙_ E.carrier) := Simple.of_iso (Functor.Monoidal.εIso P.functor)
  exact { hE with unit_end := IsLocallyFinite.bijective_algebraMap_end k _ }

variable [CharZero k] {A B : FinTensorCat.{w, v, v} k} [IsFusion k A.carrier]
  [IsFusion k B.carrier]

/-- An indecomposable semisimple bimodule category makes the product of the first acting category
and the opposite of the second Morita equivalent to its bimodule endofunctors. -/
theorem isFusionMoritaEquivalent_oppositeEndCat {E : FinTensorCat.{w, v, v + 1} k}
    (P : FinTensorCat.Product A.ulift B.ulift.mop E) {M : FinBimodCat k A B}
    [IsSemisimple M.carrier] (hM : M.IsIndecomposable) :
    IsFusionMoritaEquivalent k E.carrier M.oppositeEndCat := by
  have hF := hM.isFusion_oppositeEndCat
  have : IsFusion k A.ulift.carrier := (isTensorEquivalent_of_functor A.uliftUp).isFusion
  have : IsFusion k B.ulift.carrier := (isTensorEquivalent_of_functor B.uliftUp).isFusion
  have : IsFusion k B.ulift.mop.carrier := IsFusion.mop k B.ulift.carrier
  have hE := isFusion_of_product P
  have := M.isSemisimple_ulift
  let _ := P.envelopingModuleAction M.ulift
  have := P.actionLinear_envelopingAction M.ulift
  let G : (ModuleEnd k E.carrier M.ulift.carrier)ᴹᵒᵖ ⥤ M.ulift.oppositeEndCat :=
    P.ofModuleEnd M.ulift
  let _ : G.Monoidal := P.ofModuleEndMonoidal M.ulift
  have : G.IsEquivalence := P.isEquivalence_ofModuleEnd M.ulift
  have : G.Additive := ⟨BimoduleFunctor.hom_ext (by ext m; rfl)⟩
  have : G.Linear k := ⟨fun _ _ => BimoduleFunctor.hom_ext (by ext m; rfl)⟩
  have h : IsTensorEquivalent k M.oppositeEndCat (ModuleEnd k E.carrier M.ulift.carrier)ᴹᵒᵖ :=
    M.isTensorEquivalent_oppositeEndCat_ulift.trans (isTensorEquivalent_of_functor G).symm
  have := M.ulift.isFiniteAbelian
  have := isExactModuleCategory_of_isSemisimple k E.carrier M.ulift.carrier
  have := h.isFusion
  exact ⟨hE, hF, M.ulift.carrier, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    RefAgreement.isIndecomposableModuleCategory_of_isTensor (k := k) M.ulift.carrier, h⟩

end Checks
