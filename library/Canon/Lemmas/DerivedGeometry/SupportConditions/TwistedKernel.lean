import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Twisting a module over a Koszul algebra by a kernel

A dg module over the Koszul algebra `B⟨e₁, …, eₙ⟩`, `d eᵢ = fᵢ`, is a `B`-module with a
differential `d` and odd operators `eᵢ`; let `τ` be its parity. A kernel is a module with a
differential and odd operators with zero commutator with it, that is, a dg module over the
exterior algebra of the group of self-intersection. The twist of `C` by a kernel `Q` is
`C ⊗ Q`, with differential `d ⊗ 1 + τ ⊗ d` and operators `eᵢ ⊗ 1 + τ ⊗ ηᵢ`: the pullback along
the action of the group. It is a functor of both, and a contraction of `Q` contracts it.
-/

open scoped TensorProduct

namespace DerivedGeometry.SupportConditions

variable {B : Type*} [CommRing B] {n : ℕ}

/-- A dg module over the Koszul algebra of `f`, given by its differential, the actions of the odd
generators and the parity. -/
structure KoszulModule (f : Fin n → B) (C : Type*) [AddCommGroup C] [Module B C] where
  /-- The differential. -/
  d : C →ₗ[B] C
  /-- The generators. -/
  e : Fin n → C →ₗ[B] C
  /-- The parity. -/
  τ : C →ₗ[B] C
  d_d : ∀ c, d (d c) = 0
  e_e : ∀ i j c, e i (e j c) + e j (e i c) = 0
  e_self : ∀ i c, e i (e i c) = 0
  d_e : ∀ i c, d (e i c) + e i (d c) = f i • c
  τ_τ : ∀ c, τ (τ c) = c
  τ_d : ∀ c, τ (d c) + d (τ c) = 0
  τ_e : ∀ i c, τ (e i c) + e i (τ c) = 0

namespace KoszulModule

variable {f : Fin n → B} {C D Q R : Type*} [AddCommGroup C] [Module B C] [AddCommGroup D]
  [Module B D] [AddCommGroup Q] [Module B Q] [AddCommGroup R] [Module B R]

/-- Extend a family of operators on pure tensors to all tensors. -/
theorem tensor_ext_apply {φ ψ : C ⊗[B] Q →ₗ[B] D} (h : ∀ c q, φ (c ⊗ₜ q) = ψ (c ⊗ₜ q))
    (z : C ⊗[B] Q) : φ z = ψ z :=
  DFunLike.congr_fun (TensorProduct.ext' h) z

variable (K : KoszulModule f C) (L : KoszulModule (0 : Fin n → B) Q)

/-- The twist of a module by a kernel. -/
noncomputable def twist : KoszulModule f (C ⊗[B] Q) where
  d := TensorProduct.map K.d LinearMap.id + TensorProduct.map K.τ L.d
  e i := TensorProduct.map (K.e i) LinearMap.id + TensorProduct.map K.τ (L.e i)
  τ := TensorProduct.map K.τ L.τ
  d_d z := by
    induction z with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
    | tmul c q =>
      simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, map_add,
        K.d_d, K.τ_τ, L.d_d, TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add, add_zero,
        ← TensorProduct.add_tmul, K.τ_d]
  e_e i j z := by
    induction z with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add]
      rw [add_add_add_comm, ha, hb, add_zero]
    | tmul c q =>
      simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, map_add,
        K.τ_τ]
      have h₁ := congrArg (· ⊗ₜ[B] q) (K.e_e i j c)
      have h₂ := congrArg (c ⊗ₜ[B] ·) (L.e_e i j q)
      have h₃ := congrArg (· ⊗ₜ[B] L.e j q) (K.τ_e i c)
      have h₄ := congrArg (· ⊗ₜ[B] L.e i q) (K.τ_e j c)
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.zero_tmul,
        TensorProduct.tmul_zero] at h₁ h₂ h₃ h₄
      linear_combination (norm := abel) h₁ + h₂ + h₃ + h₄
  e_self i z := by
    induction z with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
    | tmul c q =>
      simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, map_add,
        K.e_self, K.τ_τ, L.e_self, TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add,
        add_zero, ← TensorProduct.add_tmul, K.τ_e]
  d_e i z := by
    induction z with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add, smul_add]
      rw [add_add_add_comm, ha, hb]
    | tmul c q =>
      simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, map_add,
        K.τ_τ]
      have h₁ := congrArg (· ⊗ₜ[B] q) (K.d_e i c)
      have h₂ := congrArg (c ⊗ₜ[B] ·) (L.d_e i q)
      have h₃ := congrArg (· ⊗ₜ[B] L.e i q) (K.τ_d c)
      have h₄ := congrArg (· ⊗ₜ[B] L.d q) (K.τ_e i c)
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.zero_tmul,
        TensorProduct.tmul_zero, Pi.zero_apply, zero_smul, ← TensorProduct.smul_tmul'] at h₁ h₂ h₃ h₄
      linear_combination (norm := abel) h₁ + h₂ + h₃ + h₄
  τ_τ z := by
    induction z with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul c q => simp only [TensorProduct.map_tmul, K.τ_τ, L.τ_τ]
  τ_d z := by
    induction z with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add]
      rw [add_add_add_comm, ha, hb, add_zero]
    | tmul c q =>
      simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, map_add]
      have h₁ := congrArg (· ⊗ₜ[B] L.τ q) (K.τ_d c)
      have h₂ := congrArg (c ⊗ₜ[B] ·) (L.τ_d q)
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.zero_tmul,
        TensorProduct.tmul_zero, K.τ_τ] at h₁ h₂ ⊢
      linear_combination (norm := abel) h₁ + h₂
  τ_e i z := by
    induction z with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add]
      rw [add_add_add_comm, ha, hb, add_zero]
    | tmul c q =>
      simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, map_add]
      have h₁ := congrArg (· ⊗ₜ[B] L.τ q) (K.τ_e i c)
      have h₂ := congrArg (c ⊗ₜ[B] ·) (L.τ_e i q)
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.zero_tmul,
        TensorProduct.tmul_zero, K.τ_τ] at h₁ h₂ ⊢
      linear_combination (norm := abel) h₁ + h₂

/-- The differential of a twist. -/
theorem twist_d_tmul (c : C) (q : Q) :
    (K.twist L).d (c ⊗ₜ q) = K.d c ⊗ₜ q + K.τ c ⊗ₜ L.d q := rfl

/-- The operators of a twist. -/
theorem twist_e_tmul (i : Fin n) (c : C) (q : Q) :
    (K.twist L).e i (c ⊗ₜ q) = K.e i c ⊗ₜ q + K.τ c ⊗ₜ L.e i q := rfl

/-- Twisting is natural in the kernel: a map of kernels gives a map of twists. -/
theorem twist_map_kernel (L' : KoszulModule (0 : Fin n → B) R) (φ : Q →ₗ[B] R)
    (hd : ∀ q, φ (L.d q) = L'.d (φ q)) (he : ∀ i q, φ (L.e i q) = L'.e i (φ q)) :
    (∀ z, φ.lTensor C ((K.twist L).d z) = (K.twist L').d (φ.lTensor C z)) ∧
      ∀ i z, φ.lTensor C ((K.twist L).e i z) = (K.twist L').e i (φ.lTensor C z) := by
  refine ⟨fun z => ?_, fun i z => ?_⟩
  · refine tensor_ext_apply (φ := φ.lTensor C ∘ₗ (K.twist L).d)
      (ψ := (K.twist L').d ∘ₗ φ.lTensor C) (fun c q => ?_) z
    simp [twist_d_tmul, hd]
  · refine tensor_ext_apply (φ := φ.lTensor C ∘ₗ (K.twist L).e i)
      (ψ := (K.twist L').e i ∘ₗ φ.lTensor C) (fun c q => ?_) z
    simp [twist_e_tmul, he]

/-- A contraction of the kernel onto cycles killed by the operators contracts the twist: if
`i : B → Q` is killed by the differential and the operators and `h` is a homotopy from the
identity to `i ∘ p`, then `1 ⊗ i` is a map of modules from `C`, `1 ⊗ p` one of complexes, and
`τ ⊗ h` a homotopy from the identity to their composite. -/
theorem twist_contraction (i : B →ₗ[B] Q) (p : Q →ₗ[B] B) (h : Q →ₗ[B] Q)
    (hdi : ∀ r, L.d (i r) = 0) (hei : ∀ j r, L.e j (i r) = 0) (hpd : ∀ q, p (L.d q) = 0)
    (hh : ∀ q, L.d (h q) + h (L.d q) = q - i (p q)) :
    let P : C ⊗[B] Q →ₗ[B] C := (TensorProduct.rid B C).toLinearMap ∘ₗ p.lTensor C
    let I : C →ₗ[B] C ⊗[B] Q := i.lTensor C ∘ₗ (TensorProduct.rid B C).symm.toLinearMap
    let H : C ⊗[B] Q →ₗ[B] C ⊗[B] Q := TensorProduct.map K.τ h
    (∀ c, I (K.d c) = (K.twist L).d (I c)) ∧ (∀ j c, I (K.e j c) = (K.twist L).e j (I c)) ∧
      (∀ z, P ((K.twist L).d z) = K.d (P z)) ∧
      ∀ z, (K.twist L).d (H z) + H ((K.twist L).d z) = z - I (P z) := by
  intro P I H
  refine ⟨fun c => by simp [I, twist_d_tmul, hdi], fun j c => by simp [I, twist_e_tmul, hei],
    fun z => tensor_ext_apply (φ := P ∘ₗ (K.twist L).d) (ψ := K.d ∘ₗ P)
      (fun c q => by simp [P, twist_d_tmul, hpd]) z, fun z => ?_⟩
  refine tensor_ext_apply (φ := (K.twist L).d ∘ₗ H + H ∘ₗ (K.twist L).d)
    (ψ := LinearMap.id - I ∘ₗ P) (fun c q => ?_) z
  have h₁ := congrArg (· ⊗ₜ[B] h q) (K.τ_d c)
  have h₂ := congrArg (c ⊗ₜ[B] ·) (hh q)
  have h₃ : I (P (c ⊗ₜ q)) = c ⊗ₜ i (p q) := by
    simp only [P, I, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul, TensorProduct.rid_symm_apply, map_smul]
    rw [← TensorProduct.tmul_smul, ← map_smul, smul_eq_mul, mul_one]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_sub,
    TensorProduct.zero_tmul] at h₁ h₂
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_coe,
    id_eq, h₃, H, TensorProduct.map_tmul, twist_d_tmul, map_add, K.τ_τ]
  linear_combination (norm := abel) h₁ + h₂

end KoszulModule

end DerivedGeometry.SupportConditions
