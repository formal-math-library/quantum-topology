/-
Finite sums of products of integers of a ring.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.Cast.Lemmas

/-!
# Finite sums of products of integers of a ring

Let `f` be a function on a finite set whose values in a ring are (images of) integers.

## Main statements

* `Finset.exists_intCast_sum_mul`: a sum of products of two such functions is an integer.
* `Finset.exists_natCast_sum_mul_self`: the sum of the squares of `f` is a natural number.
* `Finset.eq_zero_of_sum_mul_self_eq_zero_of_intCast`: in characteristic zero the sum of the
  squares of `f` vanishes only if `f` vanishes.
-/

namespace Finset

variable {ι K : Type*} [Ring K] {s : Finset ι} {f h : ι → K}

/-- A sum of products of integers of a ring is an integer of the ring. -/
theorem exists_intCast_sum_mul (hf : ∀ i ∈ s, ∃ n : ℤ, f i = n)
    (hh : ∀ i ∈ s, ∃ n : ℤ, h i = n) : ∃ m : ℤ, ∑ i ∈ s, f i * h i = m := by
  refine Finset.sum_induction _ (fun x : K => ∃ m : ℤ, x = m) ?_ ⟨0, by rw [Int.cast_zero]⟩ ?_
  · rintro a b ⟨m, rfl⟩ ⟨m', rfl⟩
    exact ⟨m + m', by rw [Int.cast_add]⟩
  · intro i hi
    obtain ⟨n, hn⟩ := hf i hi
    obtain ⟨n', hn'⟩ := hh i hi
    exact ⟨n * n', by rw [hn, hn', Int.cast_mul]⟩

/-- A sum of squares of integers of a ring is a natural number of the ring. -/
theorem exists_natCast_sum_mul_self (hf : ∀ i ∈ s, ∃ n : ℤ, f i = n) :
    ∃ N : ℕ, ∑ i ∈ s, f i * f i = N := by
  refine Finset.sum_induction _ (fun x : K => ∃ N : ℕ, x = N) ?_ ⟨0, by rw [Nat.cast_zero]⟩ ?_
  · rintro a b ⟨m, rfl⟩ ⟨m', rfl⟩
    exact ⟨m + m', by rw [Nat.cast_add]⟩
  · intro i hi
    obtain ⟨n, hn⟩ := hf i hi
    refine ⟨n.natAbs * n.natAbs, ?_⟩
    rw [hn, Nat.cast_mul, ← Int.cast_natCast (R := K) n.natAbs, ← Int.cast_mul, ← Int.cast_mul,
      Int.natAbs_mul_self']

/-- In a ring of characteristic zero a sum of squares of integers vanishes only if all its
terms vanish. -/
theorem eq_zero_of_sum_mul_self_eq_zero_of_intCast [CharZero K]
    (hf : ∀ i ∈ s, ∃ n : ℤ, f i = n) (h0 : ∑ i ∈ s, f i * f i = 0) : ∀ i ∈ s, f i = 0 := by
  classical
  have h1 : ∀ i, ∃ n : ℤ, i ∈ s → f i = n := fun i => by
    by_cases hi : i ∈ s
    · obtain ⟨n, hn⟩ := hf i hi
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose n hn using h1
  have h2 : ((∑ i ∈ s, n i * n i : ℤ) : K) = 0 := by
    rw [← h0, Int.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hn i hi, Int.cast_mul]
  have h3 : ∑ i ∈ s, n i * n i = 0 := by exact_mod_cast h2
  intro i hi
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (n i)).1 h3 i hi
  rw [hn i hi, mul_self_eq_zero.1 h4, Int.cast_zero]

end Finset
