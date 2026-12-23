import Canon.CategoryTheory.Monoidal.Rigid.Antisymmetrizer
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.LinearCombination

open TensorProduct PiTensorProduct

namespace Equiv.Perm

variable (k : Type*) [Field k] [CharZero k] (J : Type*) [Fintype J] [DecidableEq J]

/-- Degenerate case: for `♯J ≤ 1` (in particular `J = ∅`) the antisymmetrizer is `1`, since
`♯J! = 1` and `S(J)` is trivial.
Catalogue: nt-def-antisymmetrizer-alternating-idempotent. -/
theorem antisymmetrizer_of_subsingleton [Subsingleton J] : antisymmetrizer k J = 1 := by
  have : Subsingleton (Perm J) := ⟨fun σ τ => Equiv.ext fun x => Subsingleton.elim _ _⟩
  have hf : (Fintype.card J).factorial = 1 :=
    Nat.factorial_eq_one.mpr (Fintype.card_le_one_iff_subsingleton.mpr inferInstance)
  rw [antisymmetrizer, hf, Nat.cast_one, inv_one, one_smul, MonoidAlgebra.one_def,
    Fintype.sum_subsingleton _ (1 : Perm J)]
  simp

/-- Characterisation: `A_J` is an idempotent of `k[S(J)]`, `A_J * A_J = A_J`, for every finite
set `J`.
Catalogue: nt-def-antisymmetrizer-alternating-idempotent. -/
theorem antisymmetrizer_mul_self :
    antisymmetrizer k J * antisymmetrizer k J = antisymmetrizer k J := by
  obtain ⟨S, hS⟩ : ∃ S : MonoidAlgebra k (Perm J),
      S = ∑ σ : Perm J, MonoidAlgebra.single σ ((sign σ : ℤ) : k) := ⟨_, rfl⟩
  have hτ : ∀ τ : Perm J, S * MonoidAlgebra.single τ ((sign τ : ℤ) : k) = S := by
    intro τ
    rw [hS, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
    simp only [MonoidAlgebra.single_mul_single, Equiv.coe_mulRight, sign_mul, Units.val_mul,
      Int.cast_mul]
  have key : S * S = ((Fintype.card J).factorial : k) • S := by
    calc S * S = S * ∑ τ : Perm J, MonoidAlgebra.single τ ((sign τ : ℤ) : k) := by rw [← hS]
      _ = ∑ τ : Perm J, S * MonoidAlgebra.single τ ((sign τ : ℤ) : k) := Finset.mul_sum _ _ _
      _ = ∑ _τ : Perm J, S := Finset.sum_congr rfl fun τ _ => hτ τ
      _ = ((Fintype.card J).factorial : k) • S := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Nat.cast_smul_eq_nsmul]
  have hne : ((Fintype.card J).factorial : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [antisymmetrizer, ← hS, smul_mul_assoc, mul_smul_comm, key, smul_smul, smul_smul,
    mul_assoc, inv_mul_cancel₀ hne, mul_one]

end Equiv.Perm

namespace PiTensorProduct

/-- Test (`V = k`, `dim V = 1`): for `♯J ≥ 2`, `A_J` acts by zero on `k^{⊗J}`, since
`Λ^{♯J} k = 0`.
Catalogue: nt-def-antisymmetrizer-alternating-idempotent. -/
theorem antisymmetrize_baseRing_eq_zero (k : Type*) [Field k] [CharZero k] (J : Type*)
    [Fintype J] [DecidableEq J] (hJ : 1 < Fintype.card J) : antisymmetrize k J k = 0 := by
  have key : ∀ u : J → k, tprod k u = (∏ i, u i) • tprod k (fun _ : J => (1 : k)) := by
    intro u
    rw [← MultilinearMap.map_smul_univ]
    simp
  have hρ : ∀ σ : Equiv.Perm J, permRepresentation k J k σ = 1 := by
    intro σ
    refine PiTensorProduct.ext (MultilinearMap.ext fun u => ?_)
    have h1 := key (fun i => u (σ.symm i))
    rw [Equiv.prod_comp σ.symm u] at h1
    exact (reindex_tprod (R := k) (s := fun _ : J => k) σ u).trans (h1.trans (key u).symm)
  have hsum : ∑ σ : Equiv.Perm J, ((Equiv.Perm.sign σ : ℤ) : k) = 0 := by
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card hJ
    have h2 : ∑ σ : Equiv.Perm J, ((Equiv.Perm.sign σ : ℤ) : k) =
        ∑ σ : Equiv.Perm J, -((Equiv.Perm.sign σ : ℤ) : k) :=
      Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap a b)) _ _ fun σ => by
        simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab]
    rw [Finset.sum_neg_distrib] at h2
    have h3 : (2 : k) * ∑ σ : Equiv.Perm J, ((Equiv.Perm.sign σ : ℤ) : k) = 0 := by
      linear_combination h2
    exact (mul_eq_zero.mp h3).resolve_left two_ne_zero
  rw [antisymmetrize, Equiv.Perm.antisymmetrizer, map_smul, map_sum]
  simp only [Representation.asAlgebraHom_single, hρ]
  rw [← Finset.sum_smul, hsum, zero_smul, smul_zero]

/-- Characterisation: on a pure tensor, `A_J (⊗ⱼ vⱼ) = (1/♯J!) Σ_σ s(σ) ⊗ⱼ v_{σ⁻¹ j}`; the
symmetric group permutes the factors.
Catalogue: nt-def-antisymmetrizer-alternating-idempotent. -/
theorem antisymmetrize_tprod (k : Type*) [Field k] [CharZero k] (J : Type*) [Fintype J]
    [DecidableEq J] (V : Type*) [AddCommGroup V] [Module k V] (v : J → V) :
    antisymmetrize k J V (tprod k v) = ((Fintype.card J).factorial : k)⁻¹ •
      ∑ σ : Equiv.Perm J, ((Equiv.Perm.sign σ : ℤ) : k) • tprod k (fun j => v (σ⁻¹ j)) := by
  rw [antisymmetrize, Equiv.Perm.antisymmetrizer, map_smul, map_sum, LinearMap.smul_apply,
    LinearMap.sum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
  rw [Representation.asAlgebraHom_single, LinearMap.smul_apply]
  exact congrArg _ (reindex_tprod (R := k) (s := fun _ : J => V) σ v)

/-- Characterisation: `V^{⊗({0} ∪ J)} ≅ V ⊗ V^{⊗J}` sends `⊗ᵢ vᵢ` to `v₀ ⊗ (⊗ⱼ vⱼ)`: the slot
`none` is the slot `0` and the others keep their labels.
Catalogue: nt-con-the-operator-c-j-t-u-built-from-coevaluation-u-powers-of-t-a. -/
theorem optionEquivTensor_tprod (k : Type*) [CommRing k] (V : Type*) [AddCommGroup V] [Module k V]
    (J : Type*) (v : Option J → V) :
    optionEquivTensor k V J (tprod k v) = v none ⊗ₜ tprod k (fun j => v (some j)) := by
  simp only [optionEquivTensor, LinearEquiv.trans_apply, reindex_tprod, tmulEquiv_symm_apply,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, subsingletonEquiv_apply_tprod,
    TensorProduct.comm_tmul]
  rfl

end PiTensorProduct

namespace Module.End

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Characterisation: when `U` is `A ⊗ B` on `V ⊗ V^{⊗J}`, `C_J(T, U) = tr(T^{⊗J} ∘ B) · A`
(the trace over the `J` factors only).
Catalogue: nt-con-the-operator-c-j-t-u-built-from-coevaluation-u-powers-of-t-a. -/
theorem contractTensorPower_of_conj_eq_map (J : Type*) [Finite J] (T A : Module.End k V)
    (B : Module.End k (⨂[k] _ : J, V)) (U : Module.End k (⨂[k] _ : Option J, V))
    (hU : (optionEquivTensor k V J).conj U = TensorProduct.map A B) :
    contractTensorPower J T U =
      LinearMap.trace k (⨂[k] _ : J, V) (PiTensorProduct.map (fun _ : J => T) ∘ₗ B) • A := by
  classical
  ext v
  simp only [contractTensorPower, hU, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul, coevaluation_apply_one,
    TensorProduct.tmul_sum, map_sum, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
    TensorProduct.map_tmul, TensorProduct.assoc_tmul, contractRight_apply, TensorProduct.rid_tmul,
    LinearMap.smul_apply]
  rw [← Finset.sum_smul, LinearMap.trace_eq_matrix_trace k (Basis.ofVectorSpace k _)]
  simp [Matrix.trace, LinearMap.toMatrix_apply]

/-- Easiest instance, `J` a point and `U = Id`: `C_{pt}(T, Id) = tr(T) · Id_V`.
Catalogue: nt-con-the-operator-c-j-t-u-built-from-coevaluation-u-powers-of-t-a. -/
theorem contractTensorPower_unit_one (T : Module.End k V) :
    contractTensorPower Unit T 1 = LinearMap.trace k V T • 1 := by
  have hT : (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : Unit => V) ()).conj
      (PiTensorProduct.map fun _ : Unit => T) = T := by
    ext v
    simp
  rw [contractTensorPower_of_conj_eq_map Unit T LinearMap.id LinearMap.id 1
      (by rw [TensorProduct.map_id]; exact LinearEquiv.conj_id _),
    LinearMap.comp_id,
    ← LinearMap.trace_conj' (PiTensorProduct.map fun _ : Unit => T)
      (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : Unit => V) ()), hT,
    Module.End.one_eq_id]

end Module.End
