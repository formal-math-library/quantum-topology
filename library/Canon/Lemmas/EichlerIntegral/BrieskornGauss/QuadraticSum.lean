/-
Quadratic exponential sums over a primitive root of unity in a field.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Ring.Periodic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quadratic sums at a root of unity

Let `ρ` be a primitive root of unity of order `2 L` with `L` even.  The map `n ↦ ρ ^ n²` has the
period `L`, and the sum of `ρ ^ n²` over a period times that of `ρ ^ (-n²)` is `L`.

* `EichlerIntegral.sum_range_add_of_periodic`, `EichlerIntegral.sum_range_neg_of_periodic`: sums
  over a period do not see shifts and reflections;
* `EichlerIntegral.sum_zpow_sq_mul_sum_zpow_neg_sq`: the product of the two quadratic sums;
* `EichlerIntegral.sum_zpow_mul_eq_ite`: orthogonality of the powers.
-/

open Finset

namespace EichlerIntegral

section Periodic

variable {M : Type*} [AddCommMonoid M] {f : ℤ → M} {p : ℕ}

/-- A sum over a period is unchanged by a shift of the variable. -/
theorem sum_range_add_of_periodic (hf : Function.Periodic f (p : ℤ)) (s : ℤ) :
    ∑ x ∈ range p, f ((x : ℤ) + s) = ∑ x ∈ range p, f x := by
  have step : ∀ t : ℤ, ∑ x ∈ range p, f ((x : ℤ) + (t + 1)) = ∑ x ∈ range p, f ((x : ℤ) + t) := by
    intro t
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [sum_range_succ, sum_range_succ' (fun x : ℕ => f ((x : ℤ) + t))]
    congr 1
    · exact sum_congr rfl fun x _ => by push_cast; ring_nf
    · rw [show ((m : ℤ) + (t + 1)) = ((0 : ℕ) : ℤ) + t + ((m + 1 : ℕ) : ℤ) by push_cast; ring]
      exact hf _
  induction s using Int.induction_on with
  | zero => simp
  | succ n ih => rw [step, ih]
  | pred n ih => rw [← ih, ← step (-(n : ℤ) - 1)]; simp

/-- A sum over a period is unchanged by a reflection of the variable. -/
theorem sum_range_neg_of_periodic (hf : Function.Periodic f (p : ℤ)) :
    ∑ x ∈ range p, f (-(x : ℤ)) = ∑ x ∈ range p, f x := by
  rw [← sum_range_add_of_periodic hf 1, ← sum_range_reflect (fun x : ℕ => f ((x : ℤ) + 1)) p]
  refine sum_congr rfl fun x hx => ?_
  rw [← hf (-(x : ℤ))]
  congr 1
  have := mem_range.1 hx
  omega

/-- A sum over a product of two lengths is a double sum. -/
theorem sum_range_mul_eq (f : ℤ → M) (p m : ℕ) :
    ∑ n ∈ range (p * m), f n = ∑ t ∈ range p, ∑ i ∈ range m, f ((t : ℤ) + p * i) := by
  rw [sum_comm]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    push_cast
    ring_nf

end Periodic

variable {K : Type*} [Field K] {ρ : K} {m : ℕ}

/-- Integer powers of a root of unity depend only on the exponent modulo the order. -/
theorem zpow_eq_of_dvd_sub (hρ : IsPrimitiveRoot ρ m) (hm : 0 < m) {x y : ℤ}
    (h : (m : ℤ) ∣ x - y) : ρ ^ x = ρ ^ y := by
  have h1 : ρ ^ (x - y) = 1 := (hρ.zpow_eq_one_iff_dvd _).2 h
  rw [← sub_add_cancel x y, zpow_add₀ (hρ.ne_zero hm.ne'), h1, one_mul]

/-- The sum of the powers `ρ ^ (n t)` over a full period vanishes unless `ρ ^ t = 1`. -/
theorem sum_zpow_mul_eq_ite (hρ : IsPrimitiveRoot ρ m) (t : ℤ) :
    ∑ n ∈ range m, ρ ^ (t * (n : ℤ)) = if (m : ℤ) ∣ t then (m : K) else 0 := by
  simp only [zpow_mul, zpow_natCast]
  split_ifs with h
  · simp [(hρ.zpow_eq_one_iff_dvd t).2 h]
  · have h1 : ρ ^ t ≠ 1 := fun e => h ((hρ.zpow_eq_one_iff_dvd t).1 e)
    rw [geom_sum_eq h1, ← zpow_natCast (ρ ^ t) m, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      hρ.pow_eq_one, one_zpow, sub_self, zero_div]

/-- The quadratic phase has the period `L`. -/
theorem zpow_mul_sq_periodic {L : ℕ} (hρ : IsPrimitiveRoot ρ (2 * L)) (hL : 0 < L) (he : 2 ∣ L)
    (e : ℤ) : Function.Periodic (fun n : ℤ => ρ ^ (e * n ^ 2)) (L : ℤ) := by
  intro n
  obtain ⟨l, rfl⟩ := he
  refine zpow_eq_of_dvd_sub hρ (by omega) ⟨e * n + e * l, ?_⟩
  push_cast
  ring

/-- **The two quadratic sums multiply to `L`.** -/
theorem sum_zpow_sq_mul_sum_zpow_neg_sq {L : ℕ} (hρ : IsPrimitiveRoot ρ (2 * L)) (hL : 0 < L)
    (he : 2 ∣ L) :
    (∑ n ∈ range L, ρ ^ ((n : ℤ) ^ 2)) * ∑ n ∈ range L, ρ ^ (-(n : ℤ) ^ 2) = L := by
  have hρ0 : ρ ≠ 0 := hρ.ne_zero (by omega)
  have hsq : IsPrimitiveRoot (ρ ^ 2) L := hρ.pow (by omega) rfl
  have hh : ∀ n : ℕ, ρ ^ (-(n : ℤ) ^ 2) * ∑ h ∈ range L, ρ ^ ((h : ℤ) ^ 2) =
      ∑ h ∈ range L, ρ ^ ((h : ℤ) ^ 2) * (ρ ^ 2) ^ ((h : ℤ) * n) := fun n => by
    have hp : Function.Periodic (fun k : ℤ => ρ ^ (k ^ 2)) (L : ℤ) := by
      simpa using zpow_mul_sq_periodic hρ hL he 1
    rw [← sum_range_add_of_periodic hp n, mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [← zpow_natCast ρ 2, ← zpow_mul, ← zpow_add₀ hρ0, ← zpow_add₀ hρ0]
    congr 1
    push_cast
    ring
  rw [mul_comm, sum_mul, sum_congr rfl fun n _ => hh n, sum_comm]
  simp only [← mul_sum, sum_zpow_mul_eq_ite hsq]
  rw [sum_eq_single 0]
  · simp
  · intro h hh' h0
    rw [if_neg, mul_zero]
    intro hd
    have := Int.le_of_dvd (by omega) hd
    have := mem_range.1 hh'
    omega
  · intro h
    exact absurd (mem_range.2 hL) h

/-- A quadratic sum is not zero. -/
theorem sum_zpow_neg_sq_ne_zero [CharZero K] {L : ℕ} (hρ : IsPrimitiveRoot ρ (2 * L)) (hL : 0 < L)
    (he : 2 ∣ L) : ∑ n ∈ range L, ρ ^ (-(n : ℤ) ^ 2) ≠ 0 := fun h => by
  have := sum_zpow_sq_mul_sum_zpow_neg_sq hρ hL he
  rw [h, mul_zero] at this
  exact (Nat.cast_ne_zero.2 hL.ne') this.symm

end EichlerIntegral
