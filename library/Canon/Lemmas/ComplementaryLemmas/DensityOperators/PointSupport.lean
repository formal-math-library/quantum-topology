/-
Differential operators from the functions on a curve to a point.
-/
import Canon.DerivedGeometry.DifferentialOperator
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Differential operators supported at a point of a curve

Let `A` be the functions on a curve with a coordinate `t` that vanishes at a point.  A differential
operator from `A` to a vector space on which `A` acts by its values at the point is a combination of
the derivatives at the point.
-/

open DerivedGeometry

namespace ComplementaryLemmas.PointSupport

variable {k A D : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A] [AddCommGroup D]
  [Module k D] [Module A D] [IsScalarTower k A D] {d : Derivation k A A} {t : A} {ε : A →ₐ[k] k}

omit [CharZero k] in
/-- An operator of order at most `n` vanishes on the multiples of `t ^ (n + 1)`. -/
theorem apply_pow_mul_eq_zero (hD : ∀ x : D, t • x = 0) {n : ℕ} {φ : A →ₗ[k] D}
    (hφ : IsDifferentialOperatorLE A n φ) (g : A) : φ (t ^ (n + 1) * g) = 0 := by
  induction n generalizing φ g with
  | zero => rw [zero_add, pow_one, ← smul_eq_mul, hφ, hD]
  | succ n ih =>
    have h := ih (hφ t) g
    rwa [scalarCommutator_apply, hD, sub_zero, smul_eq_mul, ← mul_assoc, ← pow_succ'] at h

omit [CharZero k] in
/-- Derivatives of multiples of a power of `t`. -/
theorem exists_iterate_eq_mul (ht : d t = 1) (m j : ℕ) (g : A) :
    ∃ g', d^[j] (t ^ (m + j) * g) = t ^ m * g' := by
  induction j generalizing g with
  | zero => exact ⟨g, rfl⟩
  | succ j ih =>
    have h : d (t ^ (m + (j + 1)) * g) = t ^ (m + j) * ((m + j + 1 : ℕ) * g + t * d g) := by
      rw [Derivation.leibniz, Derivation.leibniz_pow, ht, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
        smul_eq_mul, mul_one, ← add_assoc, Nat.add_sub_cancel, pow_succ]
      ring
    rw [Function.iterate_succ_apply, h]
    exact ih _

omit [CharZero k] in
/-- The derivative of order `j` of `t ^ j`. -/
theorem iterate_pow_self (ht : d t = 1) (j : ℕ) : d^[j] (t ^ j) = (j.factorial : A) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : d (t ^ (j + 1)) = (j + 1) • t ^ j := by
      rw [Derivation.leibniz_pow, ht, smul_eq_mul, mul_one, Nat.add_sub_cancel]
    rw [Function.iterate_succ_apply, h, iterate_map_nsmul, ih, nsmul_eq_mul, Nat.factorial_succ,
      Nat.cast_mul]

omit [CharZero k] in
/-- The values at the point of the derivatives of the powers of `t`. -/
theorem eval_iterate_pow (ht : d t = 1) (h0 : ε t = 0) (i j : ℕ) :
    ε (d^[i] (t ^ j)) = if i = j then (i.factorial : k) else 0 := by
  rcases lt_trichotomy i j with h | rfl | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    obtain ⟨g, hg⟩ := exists_iterate_eq_mul (g := 1) ht (m + 1) i
    rw [mul_one, show m + 1 + i = i + m + 1 by ring] at hg
    rw [hg, if_neg h.ne, map_mul, map_pow, h0, zero_pow (Nat.succ_ne_zero m), zero_mul]
  · rw [iterate_pow_self ht, if_pos rfl, map_natCast]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    have hz (m : ℕ) : d^[m] 0 = 0 := iterate_map_zero d m
    rw [show j + m + 1 = m + 1 + j by ring, Function.iterate_add_apply, iterate_pow_self ht,
      Function.iterate_succ_apply, Derivation.map_natCast, hz, map_zero, if_neg (by omega)]

omit [CharZero k] in
/-- **Taylor's formula**: modulo `t ^ n` every function is a polynomial in `t`. -/
theorem exists_eq_sum_add (hdiv : ∀ f : A, ∃ g, f = algebraMap k A (ε f) + t * g) (n : ℕ) (f : A) :
    ∃ (c : ℕ → k) (g : A), f = ∑ j ∈ Finset.range n, c j • t ^ j + t ^ n * g := by
  induction n with
  | zero => exact ⟨0, f, by simp⟩
  | succ n ih =>
    obtain ⟨c, g, h⟩ := ih
    obtain ⟨g', hg'⟩ := hdiv g
    refine ⟨fun j => if j = n then ε g else c j, g', ?_⟩
    have h1 : ∑ j ∈ Finset.range n, (if j = n then ε g else c j) • t ^ j =
        ∑ j ∈ Finset.range n, c j • t ^ j :=
      Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.mem_range.1 hj).ne]
    dsimp only
    rw [Finset.sum_range_succ, h1, if_pos rfl, Algebra.smul_def]
    linear_combination h + t ^ n * hg'

/-- **An operator of order at most `n` is a combination of the derivatives of order at most `n` at
the point.** -/
theorem eq_sum_of_isDifferentialOperatorLE (hD : ∀ x : D, t • x = 0) (ht : d t = 1) (h0 : ε t = 0)
    (hdiv : ∀ f : A, ∃ g, f = algebraMap k A (ε f) + t * g) {n : ℕ} {φ : A →ₗ[k] D}
    (hφ : IsDifferentialOperatorLE A n φ) (f : A) :
    φ f = ∑ j ∈ Finset.range (n + 1), ε (d^[j] f) • (j.factorial : k)⁻¹ • φ (t ^ j) := by
  obtain ⟨c, g, h⟩ := exists_eq_sum_add hdiv (n + 1) f
  have hc (j : ℕ) (hj : j ∈ Finset.range (n + 1)) : ε (d^[j] f) = c j * (j.factorial : k) := by
    have hL (a : A) : ε (d^[j] a) = (ε.toLinearMap ∘ₗ (d : A →ₗ[k] A) ^ j) a := by
      rw [LinearMap.comp_apply, Module.End.pow_apply]
      rfl
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hj)
    obtain ⟨g', hg'⟩ := exists_iterate_eq_mul ht (m + 1) j g
    rw [hL, h, map_add, map_sum, ← hL, hm, show j + m + 1 = m + 1 + j by ring, hg', map_mul,
      map_pow, h0, zero_pow (Nat.succ_ne_zero m), zero_mul, add_zero, Finset.sum_eq_single j]
    · rw [map_smul, ← hL, eval_iterate_pow ht h0, if_pos rfl, smul_eq_mul]
    · intro i _ hi
      rw [map_smul, ← hL, eval_iterate_pow ht h0, if_neg hi.symm, smul_zero]
    · intro h
      exact (h (Finset.mem_range.2 (by omega))).elim
  rw [Finset.sum_congr rfl fun j hj => by rw [hc j hj, smul_smul, mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 j.factorial_ne_zero), mul_one]]
  conv_lhs => rw [h, map_add, map_sum, apply_pow_mul_eq_zero hD hφ, add_zero]
  exact Finset.sum_congr rfl fun j _ => map_smul φ _ _

omit [Module A D] [IsScalarTower k A D] in
/-- The derivatives at the point are linearly independent. -/
theorem eq_zero_of_sum_eq_zero (ht : d t = 1) (h0 : ε t = 0) {s : Finset ℕ} {x : ℕ → D}
    (h : ∀ f : A, ∑ j ∈ s, ε (d^[j] f) • x j = 0) {j : ℕ} (hj : j ∈ s) : x j = 0 := by
  have h1 := h (t ^ j)
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [eval_iterate_pow ht h0, if_neg hi, zero_smul])
    fun h => (h hj).elim, eval_iterate_pow ht h0, if_pos rfl] at h1
  exact (smul_eq_zero_iff_right (Nat.cast_ne_zero.2 j.factorial_ne_zero)).1 h1

omit [CharZero k] in
/-- The derivative of order `j` at the point is a differential operator of order at most `j`. -/
theorem isDifferentialOperatorLE_eval_iterate (hD : ∀ (a : A) (x : D), a • x = ε a • x) (j : ℕ)
    (x : D) : IsDifferentialOperatorLE A j
      ((ε.toLinearMap ∘ₗ (d : A →ₗ[k] A) ^ j).smulRight x) := by
  have h1 : IsDifferentialOperatorLE A 1 (d : A →ₗ[k] A) := fun a b c => by
    simp only [scalarCommutator_apply, Derivation.coeFn_coe, smul_eq_mul, Derivation.leibniz]
    ring
  have h2 (j : ℕ) : IsDifferentialOperatorLE A j ((d : A →ₗ[k] A) ^ j) := by
    induction j with
    | zero => exact fun _ _ => rfl
    | succ j ih => exact pow_succ (d : A →ₗ[k] A) j ▸ ih.comp h1
  have h3 : IsDifferentialOperatorLE A 0 (ε.toLinearMap.smulRight x) := fun a b => by
    simp [hD, mul_smul]
  have h4 := h3.comp (h2 j)
  rwa [zero_add] at h4

end ComplementaryLemmas.PointSupport
