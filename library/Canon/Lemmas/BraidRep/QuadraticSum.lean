/-
Quadratic sums of the powers of elements that commute up to a root of unity.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Ring

/-!
# Quadratic sums

Let `u` and `v` be elements of an algebra with `u ^ m = v ^ m = 1` and `u v = q ^ 2 v u`, where `q`
is a root of unity of order `m` or, for even `m`, of order `2 m`.  The sums of `q ^ (j ^ 2) u ^ j`
and `q ^ (j ^ 2) v ^ j` over a period satisfy the braid relation, and the sums for `q` and `q⁻¹`
have the product `m`.

## Main definition

* `BraidRep.quadraticSum m q u`: the sum of `q ^ (j ^ 2) u ^ j` over `j` from `0` to `m - 1`.

## Main results

* `BraidRep.quadraticSum_braid`: the braid relation.
* `BraidRep.quadraticSum_mul_inv`: the product of the sums for inverse roots of unity.
* `BraidRep.smul_quadraticSum_braid`, `BraidRep.smul_quadraticSum_mul_inv`: the same for the sums
  divided by the square root of `m`.
-/

namespace BraidRep

open Finset

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {m : ℕ}

/-- The sum of `q ^ (j ^ 2) u ^ j` over `j` from `0` to `m - 1`. -/
def quadraticSum (m : ℕ) (q : R) (u : A) : A :=
  ∑ j ∈ range m, q ^ j ^ 2 • u ^ j

/-- The sum of a function of period `m` over a period does not depend on the starting point. -/
theorem sum_add_period {M : Type*} [AddCommGroup M] {f : ℕ → M} (h : ∀ j, f (j + m) = f j)
    (c : ℕ) : ∑ j ∈ range m, f (j + c) = ∑ j ∈ range m, f j := by
  induction c with
  | zero => rfl
  | succ c ih =>
    have h1 := sum_range_succ (fun j => f (j + c)) m
    have h2 := sum_range_succ' (fun j => f (j + c)) m
    have h3 : f (m + c) = f (0 + c) := by rw [add_comm m c, h, Nat.zero_add]
    rw [← ih]
    have : ∑ j ∈ range m, f (j + (c + 1)) + f (0 + c) =
        ∑ j ∈ range m, f (j + c) + f (0 + c) := by
      rw [← h3, ← h1, h2]
      simp only [h3, add_assoc, add_comm 1 c]
    exact add_right_cancel this

/-- The summands of a quadratic sum have the period `m`. -/
theorem quadraticSum_summand_add {q : R} {u : A} (h1 : q ^ (2 * m) = 1) (h2 : q ^ m ^ 2 = 1)
    (hu : u ^ m = 1) (j : ℕ) : q ^ (j + m) ^ 2 • u ^ (j + m) = q ^ j ^ 2 • u ^ j := by
  rw [show (j + m) ^ 2 = j ^ 2 + 2 * m * j + m ^ 2 by ring, pow_add, pow_add, pow_mul, h1, h2,
    one_pow, mul_one, mul_one, pow_add, hu, mul_one]

/-- The quadratic sums of commuting elements commute. -/
theorem quadraticSum_commute {u v : A} (h : Commute u v) (q r : R) :
    Commute (quadraticSum m q u) (quadraticSum m r v) :=
  Commute.sum_left _ _ _ fun j _ => Commute.sum_right _ _ _ fun k _ =>
    ((h.pow_pow j k).smul_left _).smul_right _

/-- Multiples of the quadratic sums of commuting elements commute. -/
theorem smul_quadraticSum_commute {u v : A} (h : Commute u v) (q r s t : R) :
    Commute (s • quadraticSum m q u) (t • quadraticSum m r v) :=
  ((quadraticSum_commute h q r).smul_left s).smul_right t

/-- A power of `u` passes `v` with a power of `q ^ 2`. -/
theorem pow_mul_eq_smul {q : R} {u v : A} (h : u * v = q ^ 2 • (v * u)) (j : ℕ) :
    u ^ j * v = q ^ (2 * j) • (v * u ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
      mul_assoc, ← pow_succ, ← pow_add]
    congr 2
    ring

/-- The element `u` passes a power of `v` with a power of `q ^ 2`. -/
theorem mul_pow_eq_smul {q : R} {u v : A} (h : u * v = q ^ 2 • (v * u)) (j : ℕ) :
    u * v ^ j = q ^ (2 * j) • (v ^ j * u) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
      ← mul_assoc, ← pow_add]
    congr 2

/-- The element `v` passes the quadratic sum of `u` at the cost of a factor `q u`. -/
theorem smul_quadraticSum_mul_mul {q : R} {u v : A} (h1 : q ^ (2 * m) = 1) (h2 : q ^ m ^ 2 = 1)
    (hu : u ^ m = 1) (h : u * v = q ^ 2 • (v * u)) :
    q • (quadraticSum m q u * v * u) = v * quadraticSum m q u := by
  have : ∀ j, q • (q ^ j ^ 2 • u ^ j * v * u) = v * (q ^ (j + 1) ^ 2 • u ^ (j + 1)) := fun j => by
    rw [smul_mul_assoc, pow_mul_eq_smul h, smul_smul, smul_mul_assoc, smul_smul, mul_smul_comm,
      mul_assoc, ← pow_succ]
    congr 1
    ring
  rw [quadraticSum, sum_mul, sum_mul, smul_sum, sum_congr rfl fun j _ => this j, ← mul_sum,
    sum_add_period (f := fun j => q ^ j ^ 2 • u ^ j) (quadraticSum_summand_add h1 h2 hu) 1]

/-- The quadratic sum of `v` passes the element `u` at the cost of a factor `q v`. -/
theorem smul_mul_mul_quadraticSum {q : R} {u v : A} (h1 : q ^ (2 * m) = 1) (h2 : q ^ m ^ 2 = 1)
    (hv : v ^ m = 1) (h : u * v = q ^ 2 • (v * u)) :
    q • (v * (u * quadraticSum m q v)) = quadraticSum m q v * u := by
  have : ∀ j, q • (v * (u * (q ^ j ^ 2 • v ^ j))) = q ^ (j + 1) ^ 2 • v ^ (j + 1) * u := fun j => by
    rw [mul_smul_comm, mul_pow_eq_smul h, smul_smul, mul_smul_comm, smul_smul, smul_mul_assoc,
      ← mul_assoc v, ← pow_succ']
    congr 1
    ring
  rw [quadraticSum, mul_sum, mul_sum, smul_sum, sum_congr rfl fun j _ => this j, ← sum_mul,
    sum_add_period (f := fun j => q ^ j ^ 2 • v ^ j) (quadraticSum_summand_add h1 h2 hv) 1]

/-- The quadratic sum written with the inverse powers. -/
theorem quadraticSum_reflect {q : R} {u : A} (h1 : q ^ (2 * m) = 1) (h2 : q ^ m ^ 2 = 1)
    (hu : u ^ m = 1) : ∑ j ∈ range m, q ^ j ^ 2 • u ^ (m - j) = quadraticSum m q u := by
  have : ∀ j ∈ range m, q ^ j ^ 2 • u ^ (m - j) =
      (fun i => q ^ (i + 1) ^ 2 • u ^ (i + 1)) (m - 1 - j) := fun j hj => by
    have hj' := mem_range.1 hj
    have e : m - 1 - j + 1 = m - j := by omega
    obtain ⟨k, rfl⟩ : ∃ k, m = j + k := ⟨m - j, by omega⟩
    have hk : q ^ k ^ 2 = q ^ j ^ 2 := by
      have h3 : q ^ (k ^ 2 + 2 * (j + k) * j) = q ^ (j ^ 2 + (j + k) ^ 2) := by
        congr 1
        ring
      rwa [pow_add, pow_mul, h1, one_pow, mul_one, pow_add, h2, mul_one] at h3
    simp only [e, Nat.add_sub_cancel_left, hk]
  rw [sum_congr rfl this, sum_range_reflect (fun i => q ^ (i + 1) ^ 2 • u ^ (i + 1)),
    sum_add_period (f := fun j => q ^ j ^ 2 • u ^ j) (quadraticSum_summand_add h1 h2 hu) 1,
    quadraticSum]

/-- **The braid relation.**  The quadratic sums of two elements `u` and `v` with `u v = q ^ 2 v u`
satisfy the relation of neighbouring generators of the braid group. -/
theorem quadraticSum_braid {q : R} {u v : A} (h1 : q ^ (2 * m) = 1) (h2 : q ^ m ^ 2 = 1)
    (hu : u ^ m = 1) (hv : v ^ m = 1) (h : u * v = q ^ 2 • (v * u)) :
    quadraticSum m q u * quadraticSum m q v * quadraticSum m q u =
      quadraticSum m q v * quadraticSum m q u * quadraticSum m q v := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [quadraticSum]
  set U := quadraticSum m q u with hU
  set V := quadraticSum m q v with hV
  have hvU : q • (U * v * u) = v * U := smul_quadraticSum_mul_mul h1 h2 hu h
  have hVu : q • (v * (u * V)) = V * u := smul_mul_mul_quadraticSum h1 h2 hv h
  have hcomm : u * U = U * u := (Commute.sum_right _ _ _ fun j _ =>
    ((Commute.refl u).pow_right j).smul_right _)
  have hv' : v ^ (m - 1) * v = 1 := by rw [← pow_succ, Nat.sub_add_cancel hm, hv]
  have key : u * (V * U) * v = V * U := by
    have e1 : v * (u * (V * U) * v) = v * (V * U) := by
      have : q • (v * (u * V)) * (U * v) = V * u * (U * v) := by rw [hVu]
      have e2 : q ^ 2 • (v * (u * (V * U) * v)) = q • (V * u * (U * v)) := by
        rw [← this, smul_mul_assoc, smul_smul, ← pow_two]
        simp only [mul_assoc]
      have e3 : q • (V * u * (U * v)) = q ^ 2 • (V * (q • (U * v * u))) := by
        rw [mul_smul_comm, mul_assoc V u, ← mul_assoc u U, hcomm, mul_assoc U u, h, mul_smul_comm,
          mul_smul_comm, smul_smul, smul_smul, mul_comm q, mul_assoc U v u]
      have e4 : q ^ 2 • (v * (u * (V * U) * v)) = q ^ 2 • (v * (V * U)) := by
        rw [e2, e3, hvU, ← mul_assoc, ← mul_assoc, show V * v = v * V from
          (Commute.sum_left _ _ _ fun j _ => ((Commute.refl v).pow_left j).smul_left _)]
      have hq : q ^ (2 * (m - 1)) * q ^ 2 = 1 := by
        rw [← pow_add, show 2 * (m - 1) + 2 = 2 * m by omega, h1]
      calc v * (u * (V * U) * v) = (q ^ (2 * (m - 1)) * q ^ 2) • (v * (u * (V * U) * v)) := by
            rw [hq, one_smul]
        _ = v * (V * U) := by rw [mul_smul, e4, ← mul_smul, hq, one_smul]
    calc u * (V * U) * v = v ^ (m - 1) * v * (u * (V * U) * v) := by rw [hv', one_mul]
      _ = V * U := by rw [mul_assoc, e1, ← mul_assoc, hv', one_mul]
  have hpow : ∀ j, u ^ j * (V * U) * v ^ j = V * U := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      calc u ^ (j + 1) * (V * U) * v ^ (j + 1) = u ^ j * (u * (V * U) * v) * v ^ j := by
            rw [pow_succ, pow_succ']
            simp only [mul_assoc]
        _ = V * U := by rw [key, ih]
  have : V * U * V = (∑ j ∈ range m, q ^ j ^ 2 • u ^ (m - j)) * (V * U) := by
    refine (mul_sum _ _ _).trans (Eq.trans (sum_congr rfl fun j hj => ?_) (sum_mul _ _ _).symm)
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    calc V * U * v ^ j = u ^ (m - j) * u ^ j * (V * U) * v ^ j := by
          rw [← pow_add, Nat.sub_add_cancel (mem_range.1 hj).le, hu, one_mul]
      _ = u ^ (m - j) * (u ^ j * (V * U) * v ^ j) := by simp only [mul_assoc]
      _ = u ^ (m - j) * (V * U) := by rw [hpow]
  rw [this, quadraticSum_reflect h1 h2 hu, ← hU, mul_assoc]

/-- If `q ^ 2` is a primitive `m`-th root of unity of a domain and `q r = 1`, the quadratic sums for
`q` and `r` have the product `m`. -/
theorem quadraticSum_mul_inv [IsDomain R] {q r : R} {u : A} (hqr : q * r = 1)
    (h1 : IsPrimitiveRoot (q ^ 2) m) (h2 : q ^ m ^ 2 = 1) (hu : u ^ m = 1) :
    quadraticSum m q u * quadraticSum m r u = m := by
  have h1' : q ^ (2 * m) = 1 := by rw [pow_mul, h1.pow_eq_one]
  have hterm : ∀ k ∈ range m, ∑ j ∈ range m, (q ^ j ^ 2 • u ^ j) * (r ^ k ^ 2 • u ^ k) =
      ∑ j ∈ range m, ((q ^ (2 * j)) ^ (m - 1 - k + 1) * q ^ j ^ 2) • u ^ j := fun k hk => by
    have hk' := mem_range.1 hk
    have per : ∀ j, (q ^ (j + m) ^ 2 • u ^ (j + m)) * (r ^ k ^ 2 • u ^ k) =
        (q ^ j ^ 2 • u ^ j) * (r ^ k ^ 2 • u ^ k) := fun j => by
      rw [quadraticSum_summand_add h1' h2 hu]
    rw [← sum_add_period (f := fun j => (q ^ j ^ 2 • u ^ j) * (r ^ k ^ 2 • u ^ k)) per (m - k)]
    refine sum_congr rfl fun j _ => ?_
    obtain ⟨i, rfl⟩ : ∃ i, m = k + i := ⟨m - k, by omega⟩
    have e1 : u ^ (j + i) * u ^ k = u ^ j := by
      rw [← pow_add, add_assoc, add_comm i k, pow_add, hu, mul_one]
    have e2 : q ^ i ^ 2 = q ^ k ^ 2 := by
      have h3 : q ^ (i ^ 2 + 2 * (k + i) * k) = q ^ (k ^ 2 + (k + i) ^ 2) := by
        congr 1
        ring
      rwa [pow_add, pow_mul, h1', one_pow, mul_one, pow_add, h2, mul_one] at h3
    have e3 : q ^ k ^ 2 * r ^ k ^ 2 = 1 := by rw [← mul_pow, hqr, one_pow]
    rw [Nat.add_sub_cancel_left, smul_mul_smul_comm, e1, show k + i - 1 - k + 1 = i by omega,
      show (j + i) ^ 2 = j ^ 2 + 2 * j * i + i ^ 2 by ring, pow_add, e2, mul_assoc, e3, mul_one,
      pow_add, pow_mul, mul_comm]
  have hgeom : ∀ j ∈ range m, j ≠ 0 → ∑ k ∈ range m, (q ^ (2 * j)) ^ (m - 1 - k + 1) = 0 :=
    fun j hj hj0 => by
    have hne : q ^ (2 * j) - 1 ≠ 0 := by
      rw [pow_mul]
      exact sub_ne_zero.2 (h1.pow_ne_one_of_pos_of_lt hj0 (mem_range.1 hj))
    rw [sum_range_reflect (fun k => (q ^ (2 * j)) ^ (k + 1))]
    refine mul_right_cancel₀ hne ?_
    simp only [pow_succ _ _, ← sum_mul]
    rw [zero_mul, mul_right_comm, geom_sum_mul, ← pow_mul, mul_right_comm, pow_mul, h1', one_pow,
      sub_self, zero_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [quadraticSum]
  calc quadraticSum m q u * quadraticSum m r u
      = ∑ k ∈ range m, ∑ j ∈ range m, (q ^ j ^ 2 • u ^ j) * (r ^ k ^ 2 • u ^ k) := by
        rw [quadraticSum, quadraticSum, mul_sum]
        exact sum_congr rfl fun k _ => sum_mul ..
    _ = ∑ j ∈ range m, ((∑ k ∈ range m, (q ^ (2 * j)) ^ (m - 1 - k + 1)) * q ^ j ^ 2) •
          u ^ j := by
        rw [sum_congr rfl hterm, sum_comm]
        exact sum_congr rfl fun j _ => by rw [← sum_smul, ← sum_mul]
    _ = m := by
        rw [sum_eq_single_of_mem 0 (mem_range.2 hm) fun j hj hj0 => by
          rw [hgeom j hj hj0, zero_mul, zero_smul]]
        simp [Nat.cast_smul_eq_nsmul]

/-- The square of a root of unity of order `m` or, for even `m`, of order `2 m` has the order `m`,
and its power `m ^ 2` is one. -/
theorem isPrimitiveRoot_sq {q : R} [NeZero m]
    (hq : IsPrimitiveRoot q (if Even m then 2 * m else m)) :
    IsPrimitiveRoot (q ^ 2) m ∧ q ^ m ^ 2 = 1 := by
  split_ifs at hq with h
  · obtain ⟨k, hk⟩ := h
    exact ⟨hq.pow (Nat.mul_pos two_pos (NeZero.pos m)) rfl,
      (hq.pow_eq_one_iff_dvd _).2 ⟨k, by rw [hk]; ring⟩⟩
  · exact ⟨hq.pow_of_coprime 2 (Nat.coprime_two_left.2 (Nat.not_even_iff_odd.1 h)),
      (hq.pow_eq_one_iff_dvd _).2 (dvd_pow_self m two_ne_zero)⟩

section Complex

variable [Algebra ℂ A] [NeZero m] {q : ℂ}

/-- The quadratic sums for `q` and `q⁻¹`, divided by the square root of `m`, are inverse to each
other. -/
theorem smul_quadraticSum_mul_inv (hq : IsPrimitiveRoot q (if Even m then 2 * m else m)) {u : A}
    (hu : u ^ m = 1) :
    ((√m : ℝ) : ℂ)⁻¹ • quadraticSum m q u * ((√m : ℝ) : ℂ)⁻¹ • quadraticSum m q⁻¹ u = 1 := by
  have hs : ((√m : ℝ) : ℂ) ^ 2 = m := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg m), Complex.ofReal_natCast]
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hq0 : q ≠ 0 := by
    rintro rfl
    have := (isPrimitiveRoot_sq hq).2
    rw [zero_pow (pow_ne_zero 2 (NeZero.ne m))] at this
    exact zero_ne_one this
  rw [smul_mul_smul_comm, quadraticSum_mul_inv (mul_inv_cancel₀ hq0) (isPrimitiveRoot_sq hq).1
    (isPrimitiveRoot_sq hq).2 hu, ← map_natCast (algebraMap ℂ A), Algebra.algebraMap_eq_smul_one,
    smul_smul, ← mul_inv, ← pow_two, hs, inv_mul_cancel₀ hm, one_smul]

/-- The braid relation for the multiples of the quadratic sums by a number. -/
theorem smul_quadraticSum_braid (s : ℂ) (hq : IsPrimitiveRoot q (if Even m then 2 * m else m))
    {u v : A} (hu : u ^ m = 1) (hv : v ^ m = 1) (h : u * v = q ^ 2 • (v * u)) :
    s • quadraticSum m q u * s • quadraticSum m q v * s • quadraticSum m q u =
      s • quadraticSum m q v * s • quadraticSum m q u * s • quadraticSum m q v := by
  have h1 : q ^ (2 * m) = 1 := by rw [pow_mul, (isPrimitiveRoot_sq hq).1.pow_eq_one]
  simp only [smul_mul_assoc, mul_smul_comm]
  rw [quadraticSum_braid h1 (isPrimitiveRoot_sq hq).2 hu hv h]

end Complex

end BraidRep
