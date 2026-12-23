/-
The logarithm given by divided powers.
-/
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Basic

/-!
# The logarithm of an ideal with divided powers

In a ring in which some factorial is zero, the series of the logarithm of `1 + z` makes sense for
the elements `z` of an ideal with divided powers: it is the sum of `(-1)ⁿ n! γ_{n+1}(z)`.

## Main results

All names are in `ComplementaryLemmas.DividedPowerLog`.

* `log h z`: the logarithm of `1 + z`; `map_log`.
* `log_add_add_mul`: the logarithm of a product is the sum of the logarithms.
* `exists_factorial_eq_zero`: if `p` is nilpotent, some factorial is zero.
-/

open Finset Ideal

noncomputable section

namespace ComplementaryLemmas.DividedPowerLog

variable {A : Type*} [CommRing A] {I : Ideal A} (h : DividedPowers I)

/-- If a power of `p` is zero, some factorial is zero. -/
theorem exists_factorial_eq_zero {p : ℕ} (hp0 : 0 < p) (hp : IsNilpotent (p : A)) :
    ∃ N : ℕ, (N.factorial : A) = 0 := by
  obtain ⟨e, he⟩ := hp
  have key (e : ℕ) : p ^ e ∣ (p * e).factorial := by
    induction e with
    | zero => exact one_dvd _
    | succ e ih =>
      exact (mul_dvd_mul ih (Nat.dvd_factorial hp0 le_rfl)).trans
        (Nat.factorial_mul_factorial_dvd_factorial_add (p * e) p)
  obtain ⟨m, hm⟩ := key e
  exact ⟨p * e, by rw [hm, Nat.cast_mul, Nat.cast_pow, he, zero_mul]⟩

/-- **The logarithm of `1 + z`**, by the divided powers of `z`. -/
def log (z : A) : A :=
  ∑ᶠ n : ℕ, (-1) ^ n * (n.factorial : A) * h (n + 1) z

/-- The logarithm for divided powers that are zero from order two on. -/
theorem log_eq_self {z : A} (hz : z ∈ I) (hz2 : ∀ n, 2 ≤ n → h n z = 0) : log h z = z := by
  refine (finsum_eq_single _ 0 fun n hn => ?_).trans ?_
  · rw [hz2 _ (by omega), mul_zero]
  · rw [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, one_mul, zero_add, h.dpow_one hz]

theorem log_zero : log h 0 = 0 :=
  log_eq_self h I.zero_mem fun _ hn => h.dpow_eval_zero (by omega)

variable {N : ℕ}

/-- The binomial series with a nilpotent argument. -/
theorem one_sub_pow_mul_sum {x : A} (hx : x ^ N = 0) (a : ℕ) :
    (1 - x) ^ (a + 1) * ∑ m ∈ range N, ((a + m).choose a : A) * x ^ m = 1 := by
  induction a with
  | zero =>
    simp only [zero_add, pow_one, Nat.choose_zero_right, Nat.cast_one, one_mul]
    rw [mul_neg_geom_sum, hx, sub_zero]
  | succ a ih =>
    refine Eq.trans ?_ ih
    rw [pow_succ (1 - x) (a + 1), mul_assoc]
    congr 1
    have h1 : ∑ m ∈ range N, ((a + 1 + m).choose (a + 1) : A) * x ^ m * x =
        ∑ m ∈ range N, ((a + m).choose (a + 1) : A) * x ^ m := by
      have h2 := sum_range_succ (fun m => ((a + m).choose (a + 1) : A) * x ^ m) N
      have h3 := sum_range_succ' (fun m => ((a + m).choose (a + 1) : A) * x ^ m) N
      rw [hx, mul_zero, add_zero] at h2
      rw [← h2, h3, add_zero, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
      refine sum_congr rfl fun m _ => ?_
      rw [pow_succ, mul_assoc, add_right_comm, add_assoc]
    rw [sub_mul, one_mul, mul_comm x, sum_mul, h1, ← sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [add_right_comm, Nat.choose_succ_succ, Nat.cast_add]
    ring

variable (hN : (N.factorial : A) = 0)

include hN

/-- The factorials of larger numbers are zero. -/
theorem factorial_eq_zero {n : ℕ} (hn : N ≤ n) : (n.factorial : A) = 0 := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial hn
  rw [hm, Nat.cast_mul, hN, zero_mul]

/-- The logarithm as a finite sum. -/
theorem log_eq_sum (z : A) :
    log h z = ∑ n ∈ range N, (-1) ^ n * (n.factorial : A) * h (n + 1) z :=
  finsum_eq_sum_of_support_subset _ fun n hn => by
    rw [coe_range, Set.mem_Iio]
    by_contra hn'
    refine hn ?_
    change (-1) ^ n * (n.factorial : A) * h (n + 1) z = 0
    rw [factorial_eq_zero hN (not_lt.1 hn'), mul_zero, zero_mul]

include h in
/-- The elements of the ideal are nilpotent. -/
theorem pow_eq_zero {z : A} (hz : z ∈ I) : z ^ N = 0 := by
  rw [← h.factorial_mul_dpow_eq_pow hz, hN, zero_mul]

/-- Maps that keep the divided powers keep the logarithm. -/
theorem map_log {B : Type*} [CommRing B] {J : Ideal B} {h' : DividedPowers J} {f : A →+* B}
    (hf : h.IsDPMorphism h' f) {z : A} (hz : z ∈ I) : f (log h z) = log h' (f z) := by
  have hN' : (N.factorial : B) = 0 := by rw [← map_natCast f, hN, map_zero]
  rw [log_eq_sum h hN, log_eq_sum h' hN', map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [map_mul, map_mul, map_pow, map_neg, map_one, map_natCast, hf.dpow_comp z hz]

/-- **The logarithm of a product is the sum of the logarithms**. -/
theorem log_add_add_mul {z w : A} (hz : z ∈ I) (hw : w ∈ I) :
    log h (z + w + z * w) = log h z + log h w := by
  have h1 : z + w + z * w = (1 + w) * z + w := by ring
  have hz' : (1 + w) * z ∈ I := I.mul_mem_left _ hz
  have hwN : (-w) ^ N = 0 := by rw [neg_pow, pow_eq_zero h hN hw, mul_zero]
  let f (a m : ℕ) : A :=
    (-1) ^ (a + m) * ((a + m).factorial : A) * (h (a + 1) ((1 + w) * z) * h m w)
  have h2 (n : ℕ) : (-1) ^ n * (n.factorial : A) * h (n + 1) (z + w + z * w) =
      (∑ a ∈ range (n + 1), f a (n - a)) + (-1) ^ n * (n.factorial : A) * h (n + 1) w := by
    rw [h1, h.dpow_add' hz' hw, sum_range_succ', h.dpow_zero hz', one_mul, Nat.sub_zero, mul_add,
      mul_sum]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    have ha' : a + (n - a) = n := Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 ha))
    change _ = (-1) ^ (a + (n - a)) * ((a + (n - a)).factorial : A) * _
    rw [ha', Nat.add_sub_add_right]
  have h3 (a : ℕ) : ∑ m ∈ range (N - a), f a m = (-1) ^ a * (a.factorial : A) * h (a + 1) z := by
    have h4 : ∑ m ∈ range (N - a), f a m = ∑ m ∈ range N, f a m :=
      sum_subset (range_mono (Nat.sub_le _ _)) fun m _ hm => by
        change (-1) ^ (a + m) * ((a + m).factorial : A) * _ = 0
        rw [factorial_eq_zero hN (by rw [mem_range] at hm; omega), mul_zero, zero_mul]
    have h5 (m : ℕ) : f a m = (-1) ^ a * (a.factorial : A) * h (a + 1) z *
        ((1 - -w) ^ (a + 1) * (((a + m).choose a : A) * (-w) ^ m)) := by
      change (-1) ^ (a + m) * ((a + m).factorial : A) * (h (a + 1) ((1 + w) * z) * h m w) = _
      rw [h.dpow_mul hz, ← Nat.add_choose_mul_factorial_mul_factorial, neg_pow w,
        ← h.factorial_mul_dpow_eq_pow hw, Nat.cast_mul, Nat.cast_mul, Nat.choose_symm_add]
      ring
    rw [h4, sum_congr rfl fun m _ => h5 m, ← mul_sum, ← mul_sum, one_sub_pow_mul_sum hwN, mul_one]
  rw [log_eq_sum h hN, log_eq_sum h hN, log_eq_sum h hN, sum_congr rfl fun n _ => h2 n,
    sum_add_distrib, sum_range_diag_flip, sum_congr rfl fun a _ => h3 a]

end ComplementaryLemmas.DividedPowerLog
