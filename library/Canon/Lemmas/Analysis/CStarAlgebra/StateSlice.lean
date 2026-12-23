/-
Slice maps of states on minimal tensor products.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.Slice
import Canon.Lemmas.Analysis.CStarAlgebra.States

/-!
# Slice maps of states

For a state `φ` the maps `a ⊗ b ↦ φ a • b` and `b ⊗ a ↦ φ a • b` extend to contractions on the
minimal tensor product, and for two states `φ`, `ψ` the functional `φ ⊗ ψ` is a state.

## Main definitions

* `CStarMinTensor.swap`: the flip `a ⊗ b ↦ b ⊗ a`.
* `CStarMinTensor.leftSlice`, `CStarMinTensor.rightSlice`: the slice maps `φ ⊗ id`, `id ⊗ φ`.
* `CStarMinTensor.prodState φ ψ`: the product functional.
-/

noncomputable section

open scoped TensorProduct InnerProductSpace
open CStarAlgebra

universe u

namespace CStarRepPair

variable {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]

/-- The pair with the two representations exchanged. -/
def swap (P : CStarRepPair B A) : CStarRepPair A B where
  H := P.K
  K := P.H
  left := P.right
  right := P.left

/-- Exchanging the representations does not change the norm of a tensor. -/
theorem norm_tensorHom_comm_le (P : CStarRepPair B A) (x : A ⊗[ℂ] B) :
    ‖P.tensorHom (Algebra.TensorProduct.comm ℂ A B x)‖ ≤ ‖P.swap.tensorHom x‖ := by
  have key : ∀ v : P.K ⊗[ℂ] P.H,
      P.tensorHom (Algebra.TensorProduct.comm ℂ A B x) (TensorProduct.comm ℂ P.K P.H v) =
        TensorProduct.comm ℂ P.K P.H (P.swap.tensorHom x v) := by
    intro v
    induction x using TensorProduct.induction_on with
    | zero => simp; exact (map_zero (TensorProduct.comm ℂ P.K P.H)).symm
    | add y z hy hz =>
      rw [map_add, map_add, add_apply, hy, hz]
      exact ((congrArg _ (congrArg (fun T => T v) (map_add P.swap.tensorHom y z))).trans
        (map_add (TensorProduct.comm ℂ P.K P.H) _ _)).symm
    | tmul a b =>
      induction v using TensorProduct.induction_on with
      | zero =>
        exact (map_zero (P.tensorHom _)).trans
          ((congrArg _ (map_zero (P.swap.tensorHom (a ⊗ₜ b)))).trans (map_zero _)).symm
      | add y z hy hz =>
        refine ((congrArg _ (map_add _ y z)).trans (map_add _ _ _)).trans ?_
        rw [hy, hz]
        exact ((congrArg _ (map_add (P.swap.tensorHom (a ⊗ₜ b)) y z)).trans (map_add _ _ _)).symm
      | tmul k h =>
        rw [Algebra.TensorProduct.comm_tmul, TensorProduct.comm_tmul]
        refine (P.tensorHom_tmul_apply b a h k).trans ?_
        refine ((congrArg _ (P.swap.tensorHom_tmul_apply a b k h)).trans ?_).symm
        exact TensorProduct.comm_tmul _ _ _ _ _
  refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun w => ?_
  obtain ⟨v, rfl⟩ := (TensorProduct.commIsometry ℂ P.K P.H).surjective w
  rw [TensorProduct.commIsometry_apply, key]
  refine le_of_eq_of_le ((TensorProduct.commIsometry ℂ P.K P.H).norm_map _) ?_
  refine ((P.swap.tensorHom x).le_opNorm v).trans_eq ?_
  exact congrArg (_ * ·) ((TensorProduct.commIsometry ℂ P.K P.H).norm_map v).symm

end CStarRepPair

namespace CStarMinTensor

variable {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]

/-- Continuous linear maps out of the minimal tensor product that agree on elementary tensors
are equal. -/
theorem clm_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S T : CStarMinTensor A B →L[ℂ] E} (h : ∀ a b, S (tmul a b) = T (tmul a b)) : S = T := by
  refine DFunLike.ext' (denseRange_ofAlgTensor.equalizer S.continuous T.continuous (funext ?_))
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => exact h a b
  | add y z hy hz =>
    simp only [Function.comp_apply] at *
    rw [map_add, map_add, map_add, hy, hz]

section Swap

variable (A B)

/-- The flip of the algebraic tensor product, as a `*`-homomorphism. -/
def algSwap : A ⊗[ℂ] B →⋆ₐ[ℂ] B ⊗[ℂ] A where
  __ := (Algebra.TensorProduct.comm ℂ A B).toAlgHom
  map_star' x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [TensorProduct.star_tmul]
    | add y z hy hz =>
      simp only [AlgHom.toFun_eq_coe] at *
      rw [star_add, map_add, map_add, star_add, hy, hz]

/-- The flip does not increase the spatial norm. -/
theorem spatial_algSwap_le (x : A ⊗[ℂ] B) :
    ‖(ofAlgTensor B A).comp (algSwap A B) x‖ ≤ CStarSeminorm.spatial A B x :=
  (norm_ofAlgTensor (algSwap A B x)).trans_le
    (ciSup_le fun P => (P.norm_tensorHom_comm_le x).trans (P.swap.norm_le_iSup x))

/-- The flip `a ⊗ b ↦ b ⊗ a` of minimal tensor products. -/
def swap : CStarMinTensor A B →⋆ₐ[ℂ] CStarMinTensor B A :=
  (CStarSeminorm.spatial A B).extend _ (spatial_algSwap_le A B)

variable {A B}

/-- The flip of an elementary tensor. -/
theorem swap_tmul (a : A) (b : B) : swap A B (tmul a b) = tmul b a :=
  (CStarSeminorm.spatial A B).extend_toCompletion _ (spatial_algSwap_le A B) (a ⊗ₜ b)

/-- The flip as a continuous linear map. -/
def swapCLM : CStarMinTensor A B →L[ℂ] CStarMinTensor B A :=
  LinearMap.mkContinuous { toFun := swap A B, map_add' := map_add _, map_smul' := map_smul _ } 1
    fun x => (one_mul ‖x‖).symm ▸ NonUnitalStarAlgHom.norm_apply_le (swap A B) x

/-- The continuous linear flip is the flip. -/
theorem swapCLM_apply (x : CStarMinTensor A B) : swapCLM x = swap A B x := rfl

end Swap

open Classical in
/-- The slice `φ ⊗ id`, which is the extension of `a ⊗ b ↦ φ a • b` where this is bounded, as it is
for states, and zero otherwise. -/
def leftSlice (φ : StrongDual ℂ A) : CStarMinTensor A B →L[ℂ] B :=
  if h : ∃ S : CStarMinTensor A B →L[ℂ] B, ∀ a b, S (tmul a b) = φ a • b then h.choose else 0

/-- The slice `id ⊗ φ`. -/
def rightSlice (φ : StrongDual ℂ B) : CStarMinTensor A B →L[ℂ] A :=
  (leftSlice φ).comp swapCLM

variable {φ : StrongDual ℂ A} {ψ : StrongDual ℂ B}

/-- A state has a contractive slice map. -/
theorem exists_slice (hφ : IsState φ.toLinearMap) :
    ∃ S : CStarMinTensor A B →L[ℂ] B, (∀ a b, S (tmul a b) = φ a • b) ∧ ∀ z, ‖S z‖ ≤ ‖z‖ := by
  obtain ⟨H, _, _, _, π, Ω, hΩ, h⟩ := hφ.exists_gns
  refine ⟨vectorSlice π Ω, fun a b => by rw [vectorSlice_tmul, ← h]; rfl, fun z => ?_⟩
  refine denseRange_ofAlgTensor.induction_on z
    (isClosed_le (by fun_prop) continuous_norm) fun x => ?_
  rw [vectorSlice_ofAlgTensor]
  simpa [hΩ] using norm_algSlice_le π Ω x

/-- The left slice map on an elementary tensor. -/
theorem leftSlice_tmul (hφ : IsState φ.toLinearMap) (a : A) (b : B) :
    leftSlice φ (tmul a b) = φ a • b := by
  obtain ⟨S, hS, -⟩ := exists_slice (B := B) hφ
  have h' : ∃ S : CStarMinTensor A B →L[ℂ] B, ∀ a b, S (tmul a b) = φ a • b := ⟨S, hS⟩
  rw [leftSlice, dif_pos h']
  exact h'.choose_spec a b

/-- The left slice map is contractive. -/
theorem norm_leftSlice_apply_le (hφ : IsState φ.toLinearMap) (z : CStarMinTensor A B) :
    ‖leftSlice φ z‖ ≤ ‖z‖ := by
  obtain ⟨S, hS, hn⟩ := exists_slice (B := B) hφ
  rw [show leftSlice φ = S from clm_ext fun a b => by rw [leftSlice_tmul hφ, hS]]
  exact hn z

/-- The right slice map on an elementary tensor. -/
theorem rightSlice_tmul (hψ : IsState ψ.toLinearMap) (a : A) (b : B) :
    rightSlice ψ (tmul a b) = ψ b • a := by
  rw [rightSlice, ContinuousLinearMap.comp_apply, swapCLM_apply, swap_tmul, leftSlice_tmul hψ]

/-- The slice is a module map for `1 ⊗ b` on the right. -/
theorem leftSlice_mul_inr (hφ : IsState φ.toLinearMap) (z : CStarMinTensor A B) (b : B) :
    leftSlice φ (z * tmul 1 b) = leftSlice φ z * b := by
  refine DFunLike.congr_fun (clm_ext (S := (leftSlice φ).comp
    ((ContinuousLinearMap.mul ℂ _).flip (tmul 1 b)))
    (T := ((ContinuousLinearMap.mul ℂ B).flip b).comp (leftSlice φ)) fun a c => ?_) z
  simp [tmul_mul_tmul, leftSlice_tmul hφ]

/-- The slice is a module map for `a ⊗ 1` on the left. -/
theorem rightSlice_inl_mul (hψ : IsState ψ.toLinearMap) (a : A) (z : CStarMinTensor A B) :
    rightSlice ψ (tmul a 1 * z) = a * rightSlice ψ z := by
  refine DFunLike.congr_fun (clm_ext (S := (rightSlice ψ).comp
    (ContinuousLinearMap.mul ℂ _ (tmul a 1)))
    (T := (ContinuousLinearMap.mul ℂ A a).comp (rightSlice ψ)) fun c b => ?_) z
  simp [tmul_mul_tmul, rightSlice_tmul hψ]

/-- The slice is a module map for `a ⊗ 1` on the right. -/
theorem rightSlice_mul_inl (hψ : IsState ψ.toLinearMap) (z : CStarMinTensor A B) (a : A) :
    rightSlice ψ (z * tmul a 1) = rightSlice ψ z * a := by
  refine DFunLike.congr_fun (clm_ext (S := (rightSlice ψ).comp
    ((ContinuousLinearMap.mul ℂ _).flip (tmul a 1)))
    (T := ((ContinuousLinearMap.mul ℂ A).flip a).comp (rightSlice ψ)) fun c b => ?_) z
  simp [tmul_mul_tmul, rightSlice_tmul hψ]

/-- The slice is a module map for `1 ⊗ b` on the left. -/
theorem leftSlice_inr_mul (hφ : IsState φ.toLinearMap) (b : B) (z : CStarMinTensor A B) :
    leftSlice φ (tmul 1 b * z) = b * leftSlice φ z := by
  refine DFunLike.congr_fun (clm_ext (S := (leftSlice φ).comp
    (ContinuousLinearMap.mul ℂ _ (tmul 1 b)))
    (T := (ContinuousLinearMap.mul ℂ B b).comp (leftSlice φ)) fun a c => ?_) z
  simp [tmul_mul_tmul, leftSlice_tmul hφ]

/-- The slice of a state respects the involution. -/
theorem leftSlice_star (hφ : IsState φ.toLinearMap) (z : CStarMinTensor A B) :
    leftSlice φ (star z) = star (leftSlice φ z) := by
  refine denseRange_ofAlgTensor.induction_on z (isClosed_eq (by fun_prop) (by fun_prop))
    fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    change leftSlice φ (star (tmul a b)) = star (leftSlice φ (tmul a b))
    rw [star_tmul, leftSlice_tmul hφ, leftSlice_tmul hφ, hφ.map_star, star_smul]
  | add y w hy hw => simp only [map_add, star_add, hy, hw]

/-- The slice of a state respects the involution. -/
theorem rightSlice_star (hψ : IsState ψ.toLinearMap) (z : CStarMinTensor A B) :
    rightSlice ψ (star z) = star (rightSlice ψ z) := by
  rw [rightSlice, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, swapCLM_apply,
    swapCLM_apply, StarHomClass.map_star (swap A B), leftSlice_star hψ]

variable (φ ψ) in
/-- The functional `φ ⊗ ψ`. -/
def prodState : StrongDual ℂ (CStarMinTensor A B) := ψ.comp (leftSlice φ)

/-- The product state is the second state after the slice of the first. -/
theorem prodState_apply (z : CStarMinTensor A B) : prodState φ ψ z = ψ (leftSlice φ z) := rfl

/-- The product state on an elementary tensor. -/
theorem prodState_tmul (hφ : IsState φ.toLinearMap) (a : A) (b : B) :
    prodState φ ψ (tmul a b) = φ a * ψ b := by
  rw [prodState_apply, leftSlice_tmul hφ, map_smul, smul_eq_mul]

/-- The product functional is also the composite with the other slice. -/
theorem prodState_eq_comp_rightSlice (hφ : IsState φ.toLinearMap) (hψ : IsState ψ.toLinearMap)
    (z : CStarMinTensor A B) : prodState φ ψ z = φ (rightSlice ψ z) := by
  refine DFunLike.congr_fun (clm_ext (S := prodState φ ψ) (T := φ.comp (rightSlice ψ))
    fun a b => ?_) z
  rw [prodState_tmul hφ, ContinuousLinearMap.comp_apply, rightSlice_tmul hψ, map_smul,
    smul_eq_mul, mul_comm]

/-- The product of two states is a state. -/
theorem isState_prodState (hφ : IsState φ.toLinearMap) (hψ : IsState ψ.toLinearMap) :
    IsState (prodState φ ψ).toLinearMap := by
  refine hψ.comp _ (norm_leftSlice_apply_le hφ) ?_
  rw [← tmul_one_one, leftSlice_tmul hφ, hφ.map_one, one_smul]

end CStarMinTensor
