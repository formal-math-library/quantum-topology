import Canon.Lemmas.DerivedGeometry.DeRhamLine.Taylor

/-!
# Taylor transport along a sum of commuting operators

The transport by `e` along the sum of two commuting operators is the composite of the transports
along each of them.

## Main results

* `DerivedGeometry.DeRhamLine.taylor_add_operator`
-/

noncomputable section

open Finset

namespace DerivedGeometry.DeRhamLine

universe u v z

variable {k : Type u} [CommRing k] {A : Type v} [CommRing A] [Algebra ℚ A] [Algebra k A]
  {M : Type z} [AddCommGroup M] [Module k M]
  {Q : Type*} [AddCommGroup Q] [Module k Q] [Module A Q] [IsScalarTower k A Q]

/-- The product of two divided powers. -/
theorem dividedPow_mul_dividedPow (e : A) (i j : ℕ) :
    dividedPow e i * dividedPow e j = ((i + j).choose i : A) * dividedPow e (i + j) := by
  have h : algebraMap ℚ A (i.factorial : ℚ)⁻¹ * algebraMap ℚ A (j.factorial : ℚ)⁻¹ =
      ((i + j).choose i : A) * algebraMap ℚ A ((i + j).factorial : ℚ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ A), ← map_mul, ← map_mul]
    congr 1
    have h₁ : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
    have h₂ : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
    have h₃ : ((i + j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (i + j).factorial_ne_zero
    have h₄ : ((i + j).choose i : ℚ) * i.factorial * j.factorial = (i + j).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
      rw [Nat.add_sub_cancel_left] at this
      exact_mod_cast this
    field_simp
    linear_combination -h₄
  calc _ = (algebraMap ℚ A (i.factorial : ℚ)⁻¹ * algebraMap ℚ A (j.factorial : ℚ)⁻¹) *
        e ^ (i + j) := by rw [dividedPow, dividedPow, pow_add]; ring
    _ = _ := by rw [h, dividedPow, mul_assoc]

/-- **Transport along a sum of commuting operators.** -/
theorem taylor_add_operator {d d' : Module.End k M} (hc : Commute d d') {e : A} {n : ℕ}
    (hn : e ^ n = 0) (ψ : M →ₗ[k] Q) (m : M) :
    taylor (d + d') e ψ m = ∑ i ∈ range n, dividedPow e i • taylor d e ψ ((d' ^ i) m) := by
  simp_rw [taylor_apply d hn, smul_sum, smul_smul, ← Module.End.mul_apply]
  rw [taylor_apply (d + d') hn]
  have hlhs : ∀ N ∈ range n, dividedPow e N • ψ (((d + d') ^ N) m) =
      ∑ i ∈ range (N + 1),
        (dividedPow e i * dividedPow e (N - i)) • ψ ((d ^ (N - i) * d' ^ i) m) := fun N _ => by
    rw [add_comm d d', hc.symm.add_pow, LinearMap.sum_apply, map_sum, smul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [dividedPow_mul_dividedPow, Nat.add_sub_cancel' hi', mul_smul]
    rw [show d' ^ i * d ^ (N - i) = d ^ (N - i) * d' ^ i from (hc.symm.pow_pow _ _).eq]
    rw [← nsmul_eq_mul', LinearMap.smul_apply, map_nsmul, smul_comm, Nat.cast_smul_eq_nsmul]
  rw [sum_congr rfl hlhs, sum_range_diag_flip n
    fun i j => (dividedPow e i * dividedPow e j) • ψ ((d ^ j * d' ^ i) m)]
  refine sum_congr rfl fun i _ => sum_subset (range_subset_range.2 (Nat.sub_le _ _)) ?_
  intro j _ hj
  rw [dividedPow_mul_dividedPow, dividedPow_eq_zero hn (by simp only [mem_range] at hj; omega),
    mul_zero, zero_smul]

end DerivedGeometry.DeRhamLine

end
