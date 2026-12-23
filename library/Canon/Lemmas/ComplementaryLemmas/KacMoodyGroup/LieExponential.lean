import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.DividedFamily
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Exponentials of locally nilpotent endomorphisms

Let `x` be a locally nilpotent endomorphism of a vector space over a field of characteristic zero,
and `y` an endomorphism killed by a power of `ad x`. Then
`exp(a x) y = (∑ a^n / n! ad(x)^n y) exp(a x)`.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas.KacMoodyGroup

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {x y : Module.End F V}

/-- The Leibniz rule for powers. -/
lemma pow_apply_apply (n : ℕ) (v : V) : (x ^ n) (y v) = ∑ p ∈ Finset.antidiagonal n,
    n.choose p.1 • ((LieAlgebra.ad F (Module.End F V) x) ^ p.1) y ((x ^ p.2) v) :=
  LieModule.toEnd_pow_lie (R := F) (M := V) x y v n

/-- A vector killed by a power of `x` is mapped to such a vector by each endomorphism killed by a
power of `ad x`. -/
theorem exists_pow_apply_apply (hy : ∃ n, ((LieAlgebra.ad F (Module.End F V) x) ^ n) y = 0) {v : V}
    (hv : ∃ n, (x ^ n) v = 0) : ∃ n, (x ^ n) (y v) = 0 := by
  obtain ⟨m, hm⟩ := hy
  obtain ⟨n, hn⟩ := hv
  refine ⟨m + n, (pow_apply_apply _ v).trans (Finset.sum_eq_zero fun p hp ↦ ?_)⟩
  have hp := Finset.mem_antidiagonal.1 hp
  rcases le_or_gt m p.1 with h | h
  · rw [Module.End.pow_map_zero_of_le h hm, LinearMap.zero_apply, smul_zero]
  · rw [Module.End.pow_map_zero_of_le (by omega : n ≤ p.2) hn, map_zero, smul_zero]

variable [CharZero F]

/-- The formula `exp(a x) y = (∑ a^n / n! ad(x)^n y) exp(a x)`. -/
theorem exp_apply_apply (hx : ∀ v, ∃ n, (x ^ n) v = 0) {N : ℕ}
    (hy : ((LieAlgebra.ad F (Module.End F V) x) ^ N) y = 0) (a : F) (v : V) :
    (DividedFamily.ofNilpotent x hx).exp (.ofAdd a) (y v) = (∑ n ∈ Finset.range N,
      a ^ n • dividedPower (LieAlgebra.ad F (Module.End F V) x) n y)
        ((DividedFamily.ofNilpotent x hx).exp (.ofAdd a) v) := by
  set d := DividedFamily.ofNilpotent x hx with hd
  obtain ⟨M, hM⟩ := d.finite v
  have h1 (n : ℕ) : d.op n (y v) = ∑ p ∈ Finset.antidiagonal n,
      dividedPower (LieAlgebra.ad F (Module.End F V) x) p.1 y (d.op p.2 v) := by
    change (n.factorial : F)⁻¹ • (x ^ n) (y v) = _
    rw [pow_apply_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    change _ = (p.1.factorial : F)⁻¹ • ((LieAlgebra.ad F (Module.End F V) x) ^ p.1) y
      ((p.2.factorial : F)⁻¹ • (x ^ p.2) v)
    rw [map_smul, ← Nat.cast_smul_eq_nsmul F, smul_smul, smul_smul]
    congr 1
    rw [← Finset.mem_antidiagonal.1 hp]
    have h := congrArg (Nat.cast (R := F)) (Nat.add_choose_mul_factorial_mul_factorial p.1 p.2)
    rw [← Nat.choose_symm_add] at h
    push_cast at h
    have h1 : (p.1.factorial : F) ≠ 0 := by exact_mod_cast p.1.factorial_ne_zero
    have h2 : (p.2.factorial : F) ≠ 0 := by exact_mod_cast p.2.factorial_ne_zero
    have h3 : ((p.1 + p.2).factorial : F) ≠ 0 := by exact_mod_cast (p.1 + p.2).factorial_ne_zero
    field_simp
    linear_combination h
  have h2 (i j : ℕ) (hij : N + M ≤ i + j) :
      dividedPower (LieAlgebra.ad F (Module.End F V) x) i y (d.op j v) = 0 := by
    rcases le_or_gt N i with hi | hi
    · rw [dividedPower, LinearMap.smul_apply, Module.End.pow_map_zero_of_le hi hy, smul_zero,
        LinearMap.zero_apply]
    · rw [hM j (by omega), map_zero]
  have h3 (n : ℕ) (hn : N + M ≤ n) : d.op n (y v) = 0 := by
    rw [h1]
    exact Finset.sum_eq_zero fun p hp ↦ h2 _ _ (hn.trans_eq (Finset.mem_antidiagonal.1 hp).symm)
  have h4 : ∑ n ∈ Finset.range N, a ^ n • dividedPower (LieAlgebra.ad F (Module.End F V) x) n y =
      ∑ n ∈ Finset.range (N + M), a ^ n •
        dividedPower (LieAlgebra.ad F (Module.End F V) x) n y := by
    refine Finset.sum_subset (Finset.range_mono (Nat.le_add_right N M)) fun n _ hn ↦ ?_
    rw [dividedPower, LinearMap.smul_apply, Module.End.pow_map_zero_of_le (by simpa using hn) hy,
      smul_zero, smul_zero]
  rw [d.exp_apply _ h3, d.exp_apply (N := N + M) _ fun n hn ↦ hM n (by omega), h4, map_sum,
    ← Finset.sum_congr rfl fun _ _ ↦ (LinearMap.sum_apply _ _ _).symm, Finset.sum_comm,
    sum_square _ _ fun i j hij ↦ by
      rw [map_smul, LinearMap.smul_apply, h2 i j hij, smul_zero, smul_zero]]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [h1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [map_smul, LinearMap.smul_apply, smul_smul, mul_comm, ← pow_add, Finset.mem_antidiagonal.1 hp]

end ComplementaryLemmas.KacMoodyGroup
