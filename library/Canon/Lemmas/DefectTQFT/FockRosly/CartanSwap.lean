/-
The flip composed with the Cartan part of the R-matrix.
-/
import Canon.Lemmas.DefectTQFT.FockRosly.HighestUnique

/-!
# The flip after the Cartan part of the R-matrix

For weight representations `M`, `N` the map `cartanSwap M N` sends `v ⊗ w` of weights `l`, `m` to
`q ^ (l, m) w ⊗ v`. It carries the coproduct at `q⁻¹` of `M ⊗ N` to the coproduct of `N ⊗ M`.

## Main results

* `DefectTQFT.FockRosly.cartanSwap_comp_tensorFInv`
* `DefectTQFT.FockRosly.cartanSwap_comp_tensorEInv`
-/

open PowerSeries QuantumGroup QuantumGroup.HadicWeightRep TensorProduct

noncomputable section

namespace DefectTQFT.FockRosly

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  (M N : HadicWeightRep Λ B α)

/-- The flip after the Cartan part `q ^ t₀` of the R-matrix. -/
def cartanSwap : M.M ⊗[ℂ⟦X⟧] N.M →ₗ[ℂ⟦X⟧] N.M ⊗[ℂ⟦X⟧] M.M :=
  TensorProduct.lift (weightExtend M fun l =>
    ((TensorProduct.mk ℂ⟦X⟧ N.M M.M).flip.compl₂ (N.K l)) ∘ₗ (weightSpace M.H l).subtype)

/-- The inverse of `cartanSwap M N`. -/
def cartanUnswap : N.M ⊗[ℂ⟦X⟧] M.M →ₗ[ℂ⟦X⟧] M.M ⊗[ℂ⟦X⟧] N.M :=
  TensorProduct.lift (weightExtend N fun m =>
    ((TensorProduct.mk ℂ⟦X⟧ M.M N.M).flip.compl₂ (M.K (-m))) ∘ₗ (weightSpace N.H m).subtype)

variable {M N} {l m : Module.Dual ℂ 𝔥} {v : M.M} {w : N.M}

/-- The values of the Cartan swap. -/
theorem cartanSwap_tmul (hv : v ∈ weightSpace M.H l) (hw : w ∈ weightSpace N.H m) :
    cartanSwap M N (v ⊗ₜ[ℂ⟦X⟧] w) = (hadicPow (pairing B l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v) := by
  rw [cartanSwap, lift.tmul, weightExtend_apply M _ hv, LinearMap.comp_apply,
    LinearMap.compl₂_apply, Submodule.subtype_apply, LinearMap.flip_apply, mk_apply,
    N.K_apply l m w hw, smul_tmul', pairing_comm B m l]

/-- The values of the inverse of the Cartan swap. -/
theorem cartanUnswap_tmul (hv : v ∈ weightSpace M.H l) (hw : w ∈ weightSpace N.H m) :
    cartanUnswap M N (w ⊗ₜ[ℂ⟦X⟧] v) = (hadicPow (-pairing B l m) : ℂ⟦X⟧) • (v ⊗ₜ[ℂ⟦X⟧] w) := by
  rw [cartanUnswap, lift.tmul, weightExtend_apply N _ hw, LinearMap.comp_apply,
    LinearMap.compl₂_apply, Submodule.subtype_apply, LinearMap.flip_apply, mk_apply,
    M.K_apply (-m) l v hv, smul_tmul', pairing_neg_right]

variable (M N)

/-- The inverse followed by the Cartan swap is the identity. -/
@[simp]
theorem cartanSwap_comp_cartanUnswap : cartanSwap M N ∘ₗ cartanUnswap M N = LinearMap.id :=
  ext_tmul_weight N M fun m l w v hw hv => by
    rw [LinearMap.comp_apply, cartanUnswap_tmul hv hw, map_smul, cartanSwap_tmul hv hw, smul_smul,
      ← Units.val_mul, ← hadicPow_add, neg_add_cancel, hadicPow_zero, Units.val_one, one_smul,
      LinearMap.id_apply]

/-- The Cartan swap followed by its inverse is the identity. -/
@[simp]
theorem cartanUnswap_comp_cartanSwap : cartanUnswap M N ∘ₗ cartanSwap M N = LinearMap.id :=
  ext_tmul_weight M N fun l m v w hv hw => by
    rw [LinearMap.comp_apply, cartanSwap_tmul hv hw, map_smul, cartanUnswap_tmul hv hw, smul_smul,
      ← Units.val_mul, ← hadicPow_add, add_neg_cancel, hadicPow_zero, Units.val_one, one_smul,
      LinearMap.id_apply]

/-- The inverse followed by the Cartan swap, on vectors. -/
@[simp]
theorem cartanSwap_cartanUnswap (z : N.M ⊗[ℂ⟦X⟧] M.M) :
    cartanSwap M N (cartanUnswap M N z) = z :=
  LinearMap.congr_fun (cartanSwap_comp_cartanUnswap M N) z

/-- The Cartan swap followed by its inverse, on vectors. -/
@[simp]
theorem cartanUnswap_cartanSwap (z : M.M ⊗[ℂ⟦X⟧] N.M) :
    cartanUnswap M N (cartanSwap M N z) = z :=
  LinearMap.congr_fun (cartanUnswap_comp_cartanSwap M N) z

/-- The Cartan swap commutes with the Cartan subalgebra. -/
theorem cartanSwap_comp_tensorH (x : 𝔥) :
    cartanSwap M N ∘ₗ tensorH M N x = tensorH N M x ∘ₗ cartanSwap M N :=
  ext_tmul_weight M N fun l m v w hv hw => by
    simp only [LinearMap.comp_apply, mem_weightSpace.1 (tmul_mem_weightSpace M N hv hw) x,
      map_smul, cartanSwap_tmul hv hw, mem_weightSpace.1 (tmul_mem_weightSpace N M hw hv) x,
      add_comm m l]
    rw [smul_comm]

/-- The Cartan swap carries the coproduct of `F i` at `q⁻¹` to that of `F i`. -/
theorem cartanSwap_comp_tensorFInv (i : ι) :
    cartanSwap M N ∘ₗ tensorFInv M N i = tensorF N M i ∘ₗ cartanSwap M N :=
  ext_tmul_weight M N fun l m v w hv hw => by
    have hFv := F_mem_weightSpace M i hv
    have hFw := F_mem_weightSpace N i hw
    simp only [LinearMap.comp_apply, tensorFInv, LinearMap.add_apply, map_tmul,
      Module.End.one_apply, M.K_apply _ l v hv, ← smul_tmul', map_add, map_smul,
      cartanSwap_tmul hFv hw, cartanSwap_tmul hv hFw, cartanSwap_tmul hv hw, tensorF_tmul i hw,
      smul_add, smul_smul, ← Units.val_mul, ← hadicPow_add]
    rw [add_comm]
    congr 4 <;>
      (simp only [pairing_sub_left, pairing_sub_right, pairing_neg_right, pairing_comm B m (α i),
        pairing_comm B l (α i)]; ring)

/-- The Cartan swap carries the coproduct of `E i` at `q⁻¹` to that of `E i`. -/
theorem cartanSwap_comp_tensorEInv (i : ι) :
    cartanSwap M N ∘ₗ tensorEInv M N i = tensorE N M i ∘ₗ cartanSwap M N :=
  ext_tmul_weight M N fun l m v w hv hw => by
    have hEv := E_mem_weightSpace M i hv
    have hEw := E_mem_weightSpace N i hw
    simp only [LinearMap.comp_apply, tensorEInv, LinearMap.add_apply, map_tmul,
      Module.End.one_apply, N.K_apply _ m w hw, tmul_smul, map_add, map_smul,
      cartanSwap_tmul hEv hw, cartanSwap_tmul hv hEw, cartanSwap_tmul hv hw, tensorE_tmul i w hv,
      smul_add, smul_smul, ← Units.val_mul, ← hadicPow_add]
    rw [add_comm]
    congr 4 <;>
      simp only [pairing_add_left, pairing_add_right, pairing_neg_right, pairing_comm B m (α i),
        pairing_comm B l (α i)]
    all_goals ring

end DefectTQFT.FockRosly
