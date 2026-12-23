/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Integer exponents from natural exponents

A family that is independent over the integers together with all monomials with natural exponents
in some non-zero weights is independent with all Laurent monomials in them, and an element whose
product with one monomial is a combination of such products is a combination with Laurent
monomials.

## Main results

* `Cluster.linearIndependent_zpow_mul_of_pow`, `Cluster.mem_span_zpow_mul_of_mul_pow`.
-/

namespace Cluster

variable {κ J K : Type*} [Fintype κ] [Field K] {b : κ → K} {v : J → K}

/-- A monomial with natural exponents as one with integer exponents. -/
theorem finsuppProd_pow_eq_prod_zpow (b : κ → K) (q : κ →₀ ℕ) :
    (q.prod fun s k => b s ^ k) = ∏ s, b s ^ (q s : ℤ) := by
  simp [Finsupp.prod_fintype, zpow_natCast]

/-- **Independence with natural exponents gives independence with integer exponents.** -/
theorem linearIndependent_zpow_mul_of_pow (hb : ∀ s, b s ≠ 0)
    (h : LinearIndependent ℤ fun t : J × (κ →₀ ℕ) => v t.1 * t.2.prod fun s k => b s ^ k) :
    LinearIndependent ℤ fun t : J × (κ → ℤ) => (∏ s, b s ^ t.2 s) * v t.1 := by
  classical
  rw [linearIndependent_iff']
  intro S g hg t₀ ht₀
  let N : κ → ℕ := fun s => ∑ t ∈ S, (t.2 s).natAbs
  have hN : ∀ t ∈ S, ∀ s, (t.2 s).natAbs ≤ N s := fun t ht s =>
    Finset.single_le_sum (f := fun t : J × (κ → ℤ) => (t.2 s).natAbs) (fun _ _ => Nat.zero_le _) ht
  let e : J × (κ → ℤ) → J × (κ →₀ ℕ) := fun t =>
    (t.1, Finsupp.equivFunOnFinite.symm fun s => (t.2 s + N s).toNat)
  have hex : ∀ t ∈ S, ∀ s, ((e t).2 s : ℤ) = t.2 s + N s := fun t ht s => by
    have := hN t ht s
    simp [e]
    omega
  have hinj : Function.Injective fun t : S => e t := by
    rintro ⟨t, ht⟩ ⟨t', ht'⟩ he
    refine Subtype.ext (Prod.ext (congrArg Prod.fst he :) (funext fun s => ?_))
    have h1 := hex t ht s
    rw [show e t = e t' from he, hex t' ht' s] at h1
    show t.2 s = t'.2 s
    omega
  refine Fintype.linearIndependent_iff.1 (h.comp _ hinj) (fun t => g t) ?_ ⟨t₀, ht₀⟩
  have h0 := congrArg (· * ∏ s, b s ^ (N s : ℤ)) hg
  simp only [Finset.sum_mul, zero_mul, smul_mul_assoc] at h0
  rw [← h0, ← S.sum_coe_sort]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Function.comp_apply, finsuppProd_pow_eq_prod_zpow, hex t.1 t.2,
    zpow_add₀ (hb _), Finset.prod_mul_distrib]
  simp only [e]
  congr 1
  ring

/-- **An element whose product with a monomial is a combination with natural exponents is a
combination with integer exponents.** -/
theorem mem_span_zpow_mul_of_mul_pow (hb : ∀ s, b s ≠ 0) {z : K} (q : κ →₀ ℕ)
    (h : (z * q.prod fun s k => b s ^ k) ∈ Submodule.span ℤ
      (Set.range fun t : J × (κ →₀ ℕ) => v t.1 * t.2.prod fun s k => b s ^ k)) :
    z ∈ Submodule.span ℤ (Set.range fun t : J × (κ → ℤ) => (∏ s, b s ^ t.2 s) * v t.1) := by
  let m : K →ₗ[ℤ] K := LinearMap.mulRight ℤ (∏ s, b s ^ (-(q s : ℤ)))
  have hle : Submodule.span ℤ
      (Set.range fun t : J × (κ →₀ ℕ) => v t.1 * t.2.prod fun s k => b s ^ k) ≤
      (Submodule.span ℤ
        (Set.range fun t : J × (κ → ℤ) => (∏ s, b s ^ t.2 s) * v t.1)).comap m := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨j, r⟩, rfl⟩
    refine Submodule.subset_span ⟨(j, fun s => (r s : ℤ) + -(q s : ℤ)), ?_⟩
    simp only [m, LinearMap.mulRight_apply, finsuppProd_pow_eq_prod_zpow,
      zpow_add₀ (hb _), Finset.prod_mul_distrib]
    ring
  have hz := hle h
  have h1 : (∏ s, b s ^ (q s : ℤ)) * ∏ s, b s ^ (-(q s : ℤ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun s _ => by rw [← zpow_add₀ (hb s), add_neg_cancel, zpow_zero]
  rwa [Submodule.mem_comap, LinearMap.mulRight_apply, finsuppProd_pow_eq_prod_zpow, mul_assoc, h1,
    mul_one] at hz

end Cluster
