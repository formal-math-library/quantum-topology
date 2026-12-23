import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.BaseChange
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.TensorHom
import Canon.Lemmas.RingTheory.BaseChangeMapTensor

/-!
# The projection formula along an affine morphism

For `h : X ⟶ Y`, a module `M` on `Y` and a module `N` on `X`, there is a natural map
`M ⊗ h_* N ⟶ h_* (h^* M ⊗ N)`. It is an isomorphism when `h` is affine and both modules are
quasi-coherent.

## Main results

* `Scheme.Modules.projectionFormulaHom`, `Scheme.Modules.projectionFormulaHom_naturality`
* `Scheme.Modules.isIso_projectionFormulaHom`
-/

universe u

open CategoryTheory TopologicalSpace Opposite TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (h : X ⟶ Y) (M : Y.Modules) (N : X.Modules)

/-- The pairing of a section of `M` with a section of a direct image, in sections of
`h^* M ⊗ N`. -/
def projectionPairing (U : Y.Opens) :
    Γ(M, U) →ₗ[Γ(Y, U)] Γ((pushforward h).obj N, U) →ₗ[Γ(Y, U)]
      Γ((pushforward h).obj (tensorObj ((pullback h).obj M) N), U) :=
  LinearMap.mk₂ _
    (fun m (n : Γ(N, h ⁻¹ᵁ U)) ↦
      (tensorProductSection ((pullback h).obj M) N (h ⁻¹ᵁ U)
        (pullbackSectionHom h M le_rfl m ⊗ₜ n) :
          Γ(tensorObj ((pullback h).obj M) N, h ⁻¹ᵁ U)))
    (fun m₁ m₂ n ↦ by simp only [map_add, add_tmul])
    (fun r m n ↦ by
      change tensorProductSection _ _ _ _ = h.app U r • _
      rw [← tensorProductSection_smul, smul_tmul', pullbackSection_smul, h.appLE_eq_app])
    (fun m n₁ n₂ ↦ by
      change tensorProductSection _ _ _ (_ ⊗ₜ[Γ(X, h ⁻¹ᵁ U)]
        ((show Γ(N, h ⁻¹ᵁ U) from n₁) + (show Γ(N, h ⁻¹ᵁ U) from n₂))) = _
      rw [tmul_add, map_add])
    (fun r m n ↦ by
      change tensorProductSection _ _ _ (_ ⊗ₜ[Γ(X, h ⁻¹ᵁ U)]
        (h.app U r • (show Γ(N, h ⁻¹ᵁ U) from n))) = h.app U r • _
      rw [tmul_smul, tensorProductSection_smul])

/-- The pairing is compatible with restriction. -/
lemma sectionRes_projectionPairing (U V : Y.Opens) (hVU : V ≤ U) (m : Γ(M, U))
    (n : Γ((pushforward h).obj N, U)) :
    sectionRes ((pushforward h).obj (tensorObj ((pullback h).obj M) N)) hVU
        (projectionPairing h M N U m n) =
      projectionPairing h M N V (sectionRes M hVU m)
        (sectionRes ((pushforward h).obj N) hVU n) := by
  change (tensorObj ((pullback h).obj M) N).res (h.preimage_mono hVU)
        (tensorProductSection _ _ (h ⁻¹ᵁ U)
          (pullbackSectionHom h M le_rfl m ⊗ₜ (show Γ(N, h ⁻¹ᵁ U) from n))) =
      tensorProductSection _ _ (h ⁻¹ᵁ V)
        (pullbackSectionHom h M le_rfl (M.res hVU m) ⊗ₜ
          N.res (h.preimage_mono hVU) (show Γ(N, h ⁻¹ᵁ U) from n))
  rw [res_tensorProductSection_tmul, res_pullbackSection, pullbackSection_res]

/-- The canonical map `M ⊗ h_* N ⟶ h_* (h^* M ⊗ N)` of the projection formula. -/
def projectionFormulaHom :
    tensorObj M ((pushforward h).obj N) ⟶
      (pushforward h).obj (tensorObj ((pullback h).obj M) N) :=
  tensorDesc (projectionPairing h M N) (sectionRes_projectionPairing h M N)

/-- The projection formula map on pure tensors. -/
lemma projectionFormulaHom_tensorProductSection (U : Y.Opens) (m : Γ(M, U))
    (n : Γ(N, h ⁻¹ᵁ U)) :
    (projectionFormulaHom h M N).app U
        (tensorProductSection M ((pushforward h).obj N) U
          (m ⊗ₜ (show Γ((pushforward h).obj N, U) from n))) =
      tensorProductSection ((pullback h).obj M) N (h ⁻¹ᵁ U)
        (pullbackSectionHom h M le_rfl m ⊗ₜ n) :=
  tensorDesc_tensorProductSection (N := (pushforward h).obj N) (projectionPairing h M N)
    (sectionRes_projectionPairing h M N) U m n

variable {M N} in
/-- The projection formula map is natural in both modules. -/
lemma projectionFormulaHom_naturality {M' : Y.Modules} {N' : X.Modules} (φ : M ⟶ M')
    (ψ : N ⟶ N') :
    tensorMap φ ((pushforward h).map ψ) ≫ projectionFormulaHom h M' N' =
      projectionFormulaHom h M N ≫
        (pushforward h).map (tensorMap ((pullback h).map φ) ψ) := by
  refine tensor_hom_ext fun U m n ↦ ?_
  simp only [Hom.comp_app, ConcreteCategory.comp_apply]
  rw [tensorMap_tensorProductSection]
  refine (projectionFormulaHom_tensorProductSection h M' N' U _ _).trans ?_
  refine Eq.trans ?_ (congrArg (((pushforward h).map (tensorMap ((pullback h).map φ) ψ)).app U)
    (projectionFormulaHom_tensorProductSection h M N U m n)).symm
  change _ = (tensorMap ((pullback h).map φ) ψ).app (h ⁻¹ᵁ U) (tensorProductSection _ _ _ _)
  rw [tensorMap_tensorProductSection, pullbackSection_naturality]
  rfl

/-- On sections over an affine open the projection formula map is bijective. -/
theorem bijective_projectionFormulaHom_app [IsAffineHom h] [M.IsQuasicoherent]
    [N.IsQuasicoherent] {U : Y.Opens} (hU : IsAffineOpen U) :
    Function.Bijective ((projectionFormulaHom h M N).app U) := by
  have : ((pushforward h).obj N).IsQuasicoherent := isQuasicoherent_pushforward_obj h
  have : ((pullback h).obj M).IsQuasicoherent := isQuasicoherent_pullback_obj h M
  let : Module Γ(Y, U) Γ(N, h ⁻¹ᵁ U) := Module.compHom _ (h.appLE U (h ⁻¹ᵁ U) le_rfl).hom
  let e : Γ(N, h ⁻¹ᵁ U) ≃ₗ[Γ(Y, U)] Γ((pushforward h).obj N, U) :=
    { AddEquiv.refl _ with
      map_smul' := fun r n ↦ congrArg (fun a : Γ(X, h ⁻¹ᵁ U) ↦ a • n)
        (ConcreteCategory.congr_hom (h.appLE_eq_app (U := U)) r) }
  let w : Γ(M, U) ⊗[Γ(Y, U)] Γ(N, h ⁻¹ᵁ U) →+
      Γ((pullback h).obj M, h ⁻¹ᵁ U) ⊗[Γ(X, h ⁻¹ᵁ U)] Γ(N, h ⁻¹ᵁ U) :=
    TensorProduct.liftAddHom
      (AddMonoidHom.mk' (fun m ↦ AddMonoidHom.mk' (fun n ↦ pullbackSectionHom h M le_rfl m ⊗ₜ n)
        (TensorProduct.tmul_add _)) fun a b ↦ by ext n; simp [add_tmul])
      fun r m n ↦ by
        change pullbackSectionHom h M le_rfl (r • m) ⊗ₜ n =
          pullbackSectionHom h M le_rfl m ⊗ₜ (h.appLE U (h ⁻¹ᵁ U) le_rfl r • n)
        rw [pullbackSection_smul, smul_tmul]
  have hw : Function.Bijective w :=
    (isBaseChangeMap_pullbackSection h M hU (hU.preimage h) le_rfl).bijective_of_tensor
      (fun _ _ ↦ rfl) w fun _ _ ↦ rfl
  have key : ∀ x, (projectionFormulaHom h M N).app U
      (tensorProductSection M ((pushforward h).obj N) U (TensorProduct.congr (.refl _ _) e x)) =
      tensorProductSection ((pullback h).obj M) N (h ⁻¹ᵁ U) (w x) := fun x ↦ by
    induction x with
    | zero => simp only [map_zero]
    | tmul m n => exact projectionFormulaHom_tensorProductSection h M N U m n
    | add x y hx hy => simp only [map_add, hx, hy]
  have hT := (bijective_tensorProductSection M ((pushforward h).obj N) hU).comp
    (TensorProduct.congr (LinearEquiv.refl Γ(Y, U) Γ(M, U)) e).bijective
  refine (Function.Bijective.of_comp_iff _ hT).1 ?_
  refine (funext key : (projectionFormulaHom h M N).app U ∘ _ = _) ▸ ?_
  exact (bijective_tensorProductSection _ _ (hU.preimage h)).comp hw

/-- **Projection formula**: for an affine morphism and quasi-coherent modules the canonical map
is an isomorphism. -/
theorem isIso_projectionFormulaHom [IsAffineHom h] [M.IsQuasicoherent] [N.IsQuasicoherent] :
    IsIso (projectionFormulaHom h M N) :=
  isIso_of_bijective_app_affine _ IsAffineOpen
    (fun x U hx ↦ by
      obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hle⟩ :=
        Y.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ (U : Set Y) from hx) U.isOpen
      exact ⟨V, hV, hxV, hle⟩)
    fun _ hV ↦ bijective_projectionFormulaHom_app h M N hV

end AlgebraicGeometry.Scheme.Modules
