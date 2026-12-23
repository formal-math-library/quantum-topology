/-
The expansion of a linear form on the quantum group of `sl₂` in monomials of `O_q(SL₂)`.
-/
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.Values

/-!
# Linear forms on `U_q(sl₂)` as combinations of monomials of `O_q(SL₂)`

Let `φ` be a linear form on the quantum group `U` of `sl₂` with `φ (x K) = q ^ m φ x`.  It is
determined by its values at the products `F ^ i E ^ j`, and also by its values at the products
`E ^ j F ^ i`.  If finitely many of these values are not zero, then `φ` is the linear form of a
combination of monomials `c ^ i a ^ e b ^ j`, or of monomials `c ^ i d ^ e b ^ j`, provided the
exponents `e` that the weight `m` prescribes are not negative.

## Main results

* `IsPairing.eq_sum_monomial_a`: the expansion in monomials `c ^ i a ^ e b ^ j`.
* `IsPairing.eq_sum_monomial_d`: the expansion in monomials `c ^ i d ^ e b ^ j`.
-/

open scoped TensorProduct

namespace ComparisonTheorems.KashiwaraBasis

open QuantumGroup QuantumSlTwo OqSL2

variable {k : Type*} [Field k] {q : kˣ}
  {D : QuantumSlTwo q →ₐ[k] QuantumSlTwo q ⊗[k] QuantumSlTwo q}
  {ρ : QuantumSlTwo q →ₐ[k] Matrix (Fin 2) (Fin 2) k}
  {Ψ : OqSL2 k q⁻¹ →ₗ[k] Module.Dual k (QuantumSlTwo q)}

/-- The value at `F ^ i (K ^ s K⁻¹ ^ r) E ^ j` of a linear form of right weight `m`. -/
theorem apply_wordFE {φ : QuantumSlTwo q →ₗ[k] k} {m : ℤ}
    (hφ : ∀ x, φ (x * K q) = ((q ^ m : kˣ) : k) * φ x) (i s r j : ℕ) :
    φ (wordFE q i s r j) =
      ((q ^ ((2 * (j : ℤ) + m) * ((s : ℤ) - r)) : kˣ) : k) * φ (F q ^ i * E q ^ j) := by
  rw [wordFE, mul_assoc, torus_mul_E_pow, mul_smul_comm, map_smul, smul_eq_mul, ← mul_assoc,
    apply_mul_torus hφ, ← mul_assoc, ← Units.val_mul, ← zpow_mul, ← zpow_add, ← add_mul]

/-- The value at `E ^ j (K ^ s K⁻¹ ^ r) F ^ i` of a linear form of right weight `m`. -/
theorem apply_wordEF {φ : QuantumSlTwo q →ₗ[k] k} {m : ℤ}
    (hφ : ∀ x, φ (x * K q) = ((q ^ m : kˣ) : k) * φ x) (j s r i : ℕ) :
    φ (wordEF q j s r i) =
      ((q ^ ((-2 * (i : ℤ) + m) * ((s : ℤ) - r)) : kˣ) : k) * φ (E q ^ j * F q ^ i) := by
  rw [wordEF, mul_assoc, torus_mul_F_pow, mul_smul_comm, map_smul, smul_eq_mul, ← mul_assoc,
    apply_mul_torus hφ, ← mul_assoc, ← Units.val_mul, ← zpow_mul, ← zpow_add, ← add_mul]

/-- A linear form on the quantum group of `sl₂` of right weight `m` is the linear form of a
combination of monomials `c ^ l a ^ e b ^ n` with `l + e = n + m`, if its values at the elements
`F ^ i E ^ j` are those of the combination. -/
theorem IsPairing.eq_sum_monomial_a (h : IsPairing D ρ Ψ) {φ : QuantumSlTwo q →ₗ[k] k} {m : ℤ}
    (hφ : ∀ x, φ (x * K q) = ((q ^ m : kˣ) : k) * φ x) {ι : Type*} (T : Finset ι) (l e n : ι → ℕ)
    (g : ι → k) (he : ∀ t ∈ T, (l t : ℤ) + e t = n t + m)
    (hval : ∀ i j, φ (F q ^ i * E q ^ j) =
      ∑ t ∈ T, if i = l t ∧ j = n t then g t * (qFactorial q (l t) * qFactorial q (n t)) else 0) :
    φ = ∑ t ∈ T, g t • Ψ (c ^ l t * a ^ e t * b ^ n t) := by
  refine dual_ext_F_K_E fun i s r j => ?_
  rw [apply_wordFE hφ, hval, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [LinearMap.smul_apply, h.monomial_a_wordFE, smul_eq_mul]
  split_ifs with h1
  · rw [h1.2, mul_comm, mul_assoc, mul_assoc, mul_assoc]
    have h2 := he t ht
    congr 5
    push_cast
    congr 1
    omega
  · rw [mul_zero, mul_zero]

/-- A linear form on the quantum group of `sl₂` of right weight `m` is the linear form of a
combination of monomials `c ^ l d ^ e b ^ n` with `e + m + n = l`, if its values at the elements
`E ^ j F ^ i` are those of the combination. -/
theorem IsPairing.eq_sum_monomial_d (h : IsPairing D ρ Ψ) {φ : QuantumSlTwo q →ₗ[k] k} {m : ℤ}
    (hφ : ∀ x, φ (x * K q) = ((q ^ m : kˣ) : k) * φ x) {ι : Type*} (T : Finset ι) (l e n : ι → ℕ)
    (g : ι → k) (he : ∀ t ∈ T, (n t : ℤ) + e t + m = l t)
    (hval : ∀ j i, φ (E q ^ j * F q ^ i) =
      ∑ t ∈ T, if i = l t ∧ j = n t then g t * (qFactorial q (l t) * qFactorial q (n t)) else 0) :
    φ = ∑ t ∈ T, g t • Ψ (c ^ l t * d ^ e t * b ^ n t) := by
  refine dual_ext_E_K_F fun j s r i => ?_
  rw [apply_wordEF hφ, hval, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [LinearMap.smul_apply, h.monomial_d_wordEF, smul_eq_mul]
  split_ifs with h1
  · rw [h1.1, mul_comm, mul_assoc, mul_assoc, mul_assoc]
    have h2 := he t ht
    congr 5
    push_cast
    congr 1
    omega
  · rw [mul_zero, mul_zero]

end ComparisonTheorems.KashiwaraBasis
