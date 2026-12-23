import Canon.Algebra.Lie.Bialgebra.QuasiPoisson


namespace LieAlgebra

open TensorProduct

variable {R : Type*} {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

theorem cartanTrivector_swap_two_three (c : L ⊗[R] L) :
    (TensorProduct.comm R L L).toLinearMap.lTensor L (cartanTrivector R c) =
      -cartanTrivector R c := by
  have key : (TensorProduct.comm R L L).toLinearMap.lTensor L ∘ₗ
      ((LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L).rTensor (L ⊗[R] L) ∘ₗ
        (TensorProduct.tensorTensorTensorComm R L L L L).toLinearMap) =
      -(((LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L).rTensor (L ⊗[R] L) ∘ₗ
        (TensorProduct.tensorTensorTensorComm R L L L L).toLinearMap) ∘ₗ
          (TensorProduct.comm R (L ⊗[R] L) (L ⊗[R] L)).toLinearMap) := by
    refine TensorProduct.ext_fourfold' fun a b e f => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.neg_apply,
      TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.comm_tmul,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LieModuleHom.coe_toLinearMap,
      LieModule.toModuleHom_apply]
    rw [← lie_skew a e, TensorProduct.neg_tmul]
  have h := LinearMap.congr_fun key (c ⊗ₜ[R] c)
  simpa [cartanTrivector] using h

theorem cartanTrivector_lie_eq_zero (c : L ⊗[R] L) (hinv : ∀ x : L, ⁅x, c⁆ = 0) (x : L) :
    ⁅x, cartanTrivector R c⁆ = 0 := by
  have key : LieModule.toEnd R L (L ⊗[R] (L ⊗[R] L)) x ∘ₗ
      ((LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L).rTensor (L ⊗[R] L) ∘ₗ
        (TensorProduct.tensorTensorTensorComm R L L L L).toLinearMap) =
      ((LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L).rTensor (L ⊗[R] L) ∘ₗ
        (TensorProduct.tensorTensorTensorComm R L L L L).toLinearMap) ∘ₗ
          LieModule.toEnd R L ((L ⊗[R] L) ⊗[R] (L ⊗[R] L)) x := by
    refine TensorProduct.ext_fourfold' fun a b e f => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LieModule.toEnd_apply_apply,
      TensorProduct.LieModule.lie_tmul_right, TensorProduct.add_tmul, TensorProduct.tmul_add,
      map_add, TensorProduct.tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul,
      LieModuleHom.coe_toLinearMap, LieModule.toModuleHom_apply]
    rw [leibniz_lie x a e, TensorProduct.add_tmul]
    abel
  have h := LinearMap.congr_fun key (c ⊗ₜ[R] c)
  simp only [LinearMap.comp_apply, LieModule.toEnd_apply_apply,
    TensorProduct.LieModule.lie_tmul_right, hinv, TensorProduct.zero_tmul,
    TensorProduct.tmul_zero, add_zero, map_zero] at h
  exact h

theorem cartanTrivector_swap_one_two (c : L ⊗[R] L) (hsymm : TensorProduct.comm R L L c = c)
    (hinv : ∀ x : L, ⁅x, c⁆ = 0) :
    TensorProduct.assoc R L L L ((TensorProduct.comm R L L).toLinearMap.rTensor L
      ((TensorProduct.assoc R L L L).symm (cartanTrivector R c))) = -cartanTrivector R c := by
  have hK : ((TensorProduct.assoc R L L L).toLinearMap ∘ₗ
      (LieModule.toModuleHom R L (L ⊗[R] L) : L ⊗[R] (L ⊗[R] L) →ₗ[R] L ⊗[R] L).rTensor L ∘ₗ
        (TensorProduct.rightComm R L L (L ⊗[R] L)).toLinearMap) (c ⊗ₜ[R] c) = 0 := by
    have : ∀ u : L ⊗[R] L, ((LieModule.toModuleHom R L (L ⊗[R] L) :
        L ⊗[R] (L ⊗[R] L) →ₗ[R] L ⊗[R] L).rTensor L ∘ₗ
          (TensorProduct.rightComm R L L (L ⊗[R] L)).toLinearMap) (u ⊗ₜ[R] c) = 0 := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [hinv]
      | add u v hu hv => simpa [TensorProduct.add_tmul] using congrArg₂ (· + ·) hu hv
    simp only [LinearMap.comp_apply] at this ⊢
    rw [this, map_zero]
  have key : (TensorProduct.assoc R L L L).toLinearMap ∘ₗ
      (LieModule.toModuleHom R L (L ⊗[R] L) : L ⊗[R] (L ⊗[R] L) →ₗ[R] L ⊗[R] L).rTensor L ∘ₗ
        (TensorProduct.rightComm R L L (L ⊗[R] L)).toLinearMap =
      (TensorProduct.comm R L L).toLinearMap.lTensor L ∘ₗ
        ((LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L).rTensor (L ⊗[R] L) ∘ₗ
          (TensorProduct.tensorTensorTensorComm R L L L L).toLinearMap) -
      (TensorProduct.assoc R L L L).toLinearMap ∘ₗ
        (TensorProduct.comm R L L).toLinearMap.rTensor L ∘ₗ
          (TensorProduct.assoc R L L L).symm.toLinearMap ∘ₗ
            ((LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L).rTensor (L ⊗[R] L) ∘ₗ
              (TensorProduct.tensorTensorTensorComm R L L L L).toLinearMap) ∘ₗ
                (TensorProduct.comm R (L ⊗[R] L) (L ⊗[R] L)).toLinearMap ∘ₗ
                  (TensorProduct.comm R L L).toLinearMap.lTensor (L ⊗[R] L) := by
    refine TensorProduct.ext_fourfold' fun a b e f => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.sub_apply,
      TensorProduct.rightComm_tmul, TensorProduct.tensorTensorTensorComm_tmul,
      TensorProduct.comm_tmul, TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LieModuleHom.coe_toLinearMap,
      LieModule.toModuleHom_apply, TensorProduct.LieModule.lie_tmul_right,
      TensorProduct.add_tmul, map_add]
    rw [← lie_skew f a, TensorProduct.neg_tmul, TensorProduct.tmul_neg, sub_neg_eq_add]
  have h := LinearMap.congr_fun key (c ⊗ₜ[R] c)
  rw [hK] at h
  have h23 := cartanTrivector_swap_two_three (R := R) c
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.lTensor_tmul, hsymm, TensorProduct.comm_tmul] at h
  simp only [cartanTrivector, LinearMap.comp_apply, LinearEquiv.coe_coe] at h23 ⊢
  rw [h23, eq_comm, sub_eq_zero] at h
  exact h.symm

theorem cartanTrivector_antisymm_and_invariant (c : L ⊗[R] L)
    (hsymm : TensorProduct.comm R L L c = c) (hinv : ∀ x : L, ⁅x, c⁆ = 0) :
    (TensorProduct.comm R L L).toLinearMap.lTensor L (cartanTrivector R c) =
        -cartanTrivector R c ∧
      TensorProduct.assoc R L L L ((TensorProduct.comm R L L).toLinearMap.rTensor L
        ((TensorProduct.assoc R L L L).symm (cartanTrivector R c))) = -cartanTrivector R c ∧
      ∀ x : L, ⁅x, cartanTrivector R c⁆ = 0 :=
  ⟨cartanTrivector_swap_two_three c, cartanTrivector_swap_one_two c hsymm hinv,
    cartanTrivector_lie_eq_zero c hinv⟩

end LieAlgebra
