/-
The finite cyclotomic series of the trefoil at a root of unity.
-/
import Canon.Lemmas.EichlerIntegral.BrieskornGauss.Laplace

/-!
# The cyclotomic series of the trefoil

Let `a` be a primitive root of unity of order `4 r`, `q = a⁴` and

`C N = ∑_{j<r} q^j ∏_{i=1}^{j} (1 - q^(i+N)) (1 - q^(i-N))`.

The twisted values `E N = a^(-6N²) (a^(2N) - a^(-2N)) C N` satisfy the recursion of first order
`E N + E (N-1) = a^(-2(3N²-5N+4)) - a^(-2(3N²-N+2))`, so their Fourier sums over a period are
Gaussian sums.

* `EichlerIntegral.trefoilTwist_add_sub_one`: the recursion;
* `EichlerIntegral.one_add_zpow_mul_trefoilFourier`: its Fourier transform;
* `EichlerIntegral.sum_gauss_mul_trefoilTwist`: the average against `a^(5N²) (a^(2N) - a^(-2N))`,
  through the Laplace transform.
-/

open Finset

namespace EichlerIntegral

variable {K : Type*} [Field K] {a : K} {r : ℕ}

/-- The finite cyclotomic series of the trefoil with colour `N`, in `q = a⁴`. -/
def trefoilSum (a : K) (r : ℕ) (N : ℤ) : K :=
  ∑ j ∈ range r, a ^ (4 * (j : ℤ)) *
    ∏ i ∈ range j, ((1 - a ^ (4 * ((i : ℤ) + 1 + N))) * (1 - a ^ (4 * ((i : ℤ) + 1 - N))))

/-- The cyclotomic series with the twist `a^(-6N²) (a^(2N) - a^(-2N))`. -/
def trefoilTwist (a : K) (r : ℕ) (N : ℤ) : K :=
  a ^ (-6 * N ^ 2) * (a ^ (2 * N) - a ^ (-2 * N)) * trefoilSum a r N

/-- The right-hand side of the recursion. -/
def trefoilStep (a : K) (N : ℤ) : K :=
  a ^ (-2 * (3 * N ^ 2 - 5 * N + 4)) - a ^ (-2 * (3 * N ^ 2 - N + 2))

/-- The Fourier sums of the twisted values over the period `2 r`. -/
def trefoilFourier (a : K) (r : ℕ) (t : ℤ) : K :=
  ∑ N ∈ range (2 * r), trefoilTwist a r N * a ^ (2 * t * (N : ℤ))

/-- A product over `r` consecutive exponents contains a vanishing factor. -/
theorem prod_range_one_sub_zpow_eq_zero (ha : IsPrimitiveRoot a (4 * r)) (hr : 0 < r) (c : ℤ) :
    ∏ i ∈ range r, (1 - a ^ (4 * ((i : ℤ) + c))) = 0 := by
  have hr' : (r : ℤ) ≠ 0 := by omega
  have h1 := Int.emod_nonneg (-c) hr'
  have h2 := Int.emod_lt_of_pos (-c) (by omega : (0 : ℤ) < r)
  refine prod_eq_zero (mem_range.2 (show ((-c) % r).toNat < r by omega)) (sub_eq_zero.2 ?_)
  rw [Int.toNat_of_nonneg h1, eq_comm, ha.zpow_eq_one_iff_dvd, Int.emod_def]
  exact ⟨-((-c) / r), by push_cast; ring⟩

/-- **The recursion of first order.** -/
theorem trefoilTwist_add_sub_one (ha : IsPrimitiveRoot a (4 * r)) (hr : 0 < r) (N : ℤ) :
    trefoilTwist a r N + trefoilTwist a r (N - 1) = trefoilStep a N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have h0 : a ≠ 0 := ha.ne_zero (by omega)
  set P := a ^ (-6 * N ^ 2 - 2 * N) with hP
  set y := a ^ (4 * N) with hy
  set w := a ^ (4 * (1 - N)) with hw
  set Q := a ^ (4 : ℤ) with hQ
  set qi := a ^ (-8 : ℤ) with hqi
  have h1 : w * y = Q := by rw [hw, hy, hQ, ← zpow_add₀ h0]; ring_nf
  have h2 : qi * Q ^ 2 = 1 := by
    rw [hqi, hQ, ← zpow_natCast (a ^ (4 : ℤ)) 2, ← zpow_mul, ← zpow_add₀ h0]; norm_num
  have eN : a ^ (-6 * N ^ 2) * (a ^ (2 * N) - a ^ (-2 * N)) = P * (y - 1) := by
    simp only [hP, hy, mul_sub, mul_one, ← zpow_add₀ h0]; ring_nf
  have eM : a ^ (-6 * (N - 1) ^ 2) * (a ^ (2 * (N - 1)) - a ^ (-2 * (N - 1))) =
      P * y ^ 4 * qi * (1 - w) := by
    simp only [hP, hy, hw, hqi, mul_sub, mul_one, ← zpow_natCast (a ^ (4 * N)) 4, ← zpow_mul,
      ← zpow_add₀ h0]
    ring_nf
  have eh : trefoilStep a N = P * y ^ 3 * qi - P * y * Q * qi := by
    simp only [trefoilStep, hP, hy, hQ, hqi, ← zpow_natCast (a ^ (4 * N)) 3, ← zpow_mul,
      ← zpow_add₀ h0]
    ring_nf
  set M : ℕ → K := fun j => (∏ i ∈ range j, (1 - a ^ (4 * ((i : ℤ) + 1 + N)))) *
    ∏ i ∈ range j, (1 - a ^ (4 * ((i : ℤ) + 2 - N))) with hM
  set κ : ℕ → K := fun j => P * (1 - y) * (1 - w) * M j with hκ
  set R := y * (Q - y ^ 2) * qi with hR
  have hstep : ∀ j : ℕ, P * (y - 1) * (a ^ (4 * ((j + 1 : ℕ) : ℤ)) * ∏ i ∈ range (j + 1),
        ((1 - a ^ (4 * ((i : ℤ) + 1 + N))) * (1 - a ^ (4 * ((i : ℤ) + 1 - N))))) +
      P * y ^ 4 * qi * (1 - w) * (a ^ (4 * ((j + 1 : ℕ) : ℤ)) * ∏ i ∈ range (j + 1),
        ((1 - a ^ (4 * ((i : ℤ) + 1 + (N - 1)))) * (1 - a ^ (4 * ((i : ℤ) + 1 - (N - 1)))))) =
      R * (κ (j + 1) - κ j) := by
    intro j
    set z := a ^ (4 * ((j + 1 : ℕ) : ℤ)) with hz
    have f1 : 1 - a ^ (4 * ((j : ℤ) + 1 + N)) = 1 - z * y := by
      rw [hz, hy, ← zpow_add₀ h0]; push_cast; ring_nf
    have f2 : 1 - a ^ (4 * ((j : ℤ) + 2 - N)) = 1 - z * w := by
      rw [hz, hw, ← zpow_add₀ h0]; push_cast; ring_nf
    have p1 : ∏ i ∈ range (j + 1), (1 - a ^ (4 * ((i : ℤ) + 1 - N))) =
        (∏ i ∈ range j, (1 - a ^ (4 * ((i : ℤ) + 2 - N)))) * (1 - w) := by
      rw [prod_range_succ', hw]
      exact congrArg₂ _ (prod_congr rfl fun i _ => by push_cast; ring_nf) (by simp)
    have p2 : ∏ i ∈ range (j + 1), (1 - a ^ (4 * ((i : ℤ) + 1 + (N - 1)))) =
        (∏ i ∈ range j, (1 - a ^ (4 * ((i : ℤ) + 1 + N)))) * (1 - y) := by
      rw [prod_range_succ', hy]
      exact congrArg₂ _ (prod_congr rfl fun i _ => by push_cast; ring_nf) (by simp)
    have p3 : ∏ i ∈ range (j + 1), (1 - a ^ (4 * ((i : ℤ) + 1 - (N - 1)))) =
        (∏ i ∈ range j, (1 - a ^ (4 * ((i : ℤ) + 2 - N)))) * (1 - z * w) := by
      rw [prod_range_succ, ← f2]
      congr 1
      · exact prod_congr rfl fun i _ => by ring_nf
      · ring_nf
    rw [prod_mul_distrib, prod_mul_distrib, p1, p2, p3, prod_range_succ, f1]
    simp only [hκ, hM, hR]
    rw [prod_range_succ, prod_range_succ, f1, f2]
    linear_combination (P * (1 - y) * (1 - w) *
        (∏ i ∈ range j, (1 - a ^ (4 * ((i : ℤ) + 1 + N)))) *
        (∏ i ∈ range j, (1 - a ^ (4 * ((i : ℤ) + 2 - N))))) *
      (z * qi * (-(y ^ 3 * z) + (Q - y ^ 2) * (1 - z * y)) * h1 + z * (1 - z * y) * h2)
  have hlast : κ n = 0 := by
    have h := prod_range_one_sub_zpow_eq_zero ha hr N
    rw [prod_range_succ'] at h
    have e : ∏ i ∈ range n, (1 - a ^ (4 * (((i + 1 : ℕ) : ℤ) + N))) =
        ∏ i ∈ range n, (1 - a ^ (4 * ((i : ℤ) + 1 + N))) :=
      prod_congr rfl fun i _ => by push_cast; ring_nf
    rw [e, Nat.cast_zero, zero_add, ← hy] at h
    simp only [hκ, hM]
    linear_combination (P * (1 - w) * ∏ i ∈ range n, (1 - a ^ (4 * ((i : ℤ) + 2 - N)))) * h
  rw [trefoilTwist, trefoilTwist, trefoilSum, trefoilSum, eN, eM, sum_range_succ', sum_range_succ',
    mul_add, mul_add, add_add_add_comm, mul_sum, mul_sum, ← sum_add_distrib,
    sum_congr rfl fun j _ => hstep j, ← mul_sum, sum_range_sub, hlast, eh]
  simp only [hκ, hM, hR, range_zero, prod_empty, mul_one, Nat.cast_zero, mul_zero, zpow_zero]
  linear_combination P * qi * (-(y ^ 3) + (1 - y) * (Q - y ^ 2)) * h1 + P * (1 - y) * h2

/-- The recursion's right-hand side has the period `2 r`. -/
theorem trefoilStep_periodic (ha : IsPrimitiveRoot a (4 * r)) (hr : 0 < r) :
    Function.Periodic (trefoilStep a) ((2 * r : ℕ) : ℤ) := fun N => by
  rw [trefoilStep, trefoilStep]
  congr 1
  · exact zpow_eq_of_dvd_sub ha (by omega) ⟨-6 * N - 6 * r + 5, by push_cast; ring⟩
  · exact zpow_eq_of_dvd_sub ha (by omega) ⟨-6 * N - 6 * r + 1, by push_cast; ring⟩

/-- The twisted values have the period `2 r`. -/
theorem trefoilTwist_periodic (ha : IsPrimitiveRoot a (4 * r)) (hr : 0 < r) :
    Function.Periodic (trefoilTwist a r) ((2 * r : ℕ) : ℤ) := fun N => by
  have h4 : 0 < 4 * r := by omega
  rw [trefoilTwist, trefoilTwist, trefoilSum, trefoilSum]
  congr 1
  · congr 1
    · exact zpow_eq_of_dvd_sub ha h4 ⟨-6 * N - 6 * r, by push_cast; ring⟩
    · congr 1
      · exact zpow_eq_of_dvd_sub ha h4 ⟨1, by push_cast; ring⟩
      · exact zpow_eq_of_dvd_sub ha h4 ⟨-1, by push_cast; ring⟩
  · refine sum_congr rfl fun j _ => congrArg _ (prod_congr rfl fun i _ => ?_)
    rw [zpow_eq_of_dvd_sub ha h4 (x := 4 * ((i : ℤ) + 1 + (N + ((2 * r : ℕ) : ℤ))))
        (y := 4 * ((i : ℤ) + 1 + N)) ⟨2, by push_cast; ring⟩,
      zpow_eq_of_dvd_sub ha h4 (x := 4 * ((i : ℤ) + 1 - (N + ((2 * r : ℕ) : ℤ))))
        (y := 4 * ((i : ℤ) + 1 - N)) ⟨-2, by push_cast; ring⟩]

/-- The twisted values are odd in the colour. -/
theorem trefoilTwist_neg (N : ℤ) : trefoilTwist a r (-N) = -trefoilTwist a r N := by
  have h : trefoilSum a r (-N) = trefoilSum a r N :=
    sum_congr rfl fun j _ => congrArg _ (prod_congr rfl fun i _ => by
      rw [mul_comm]; simp only [sub_neg_eq_add, ← sub_eq_add_neg])
  rw [trefoilTwist, trefoilTwist, h]
  ring_nf

/-- **The Fourier transform of the recursion.** -/
theorem one_add_zpow_mul_trefoilFourier (ha : IsPrimitiveRoot a (4 * r)) (hr : 0 < r) (t : ℤ) :
    (1 + a ^ (2 * t)) * trefoilFourier a r t =
      ∑ N ∈ range (2 * r), trefoilStep a N * a ^ (2 * t * (N : ℤ)) := by
  have h0 : a ≠ 0 := ha.ne_zero (by omega)
  have hp : Function.Periodic (fun N : ℤ => trefoilTwist a r N * a ^ (2 * t * N))
      ((2 * r : ℕ) : ℤ) := fun N => by
    simp only
    rw [trefoilTwist_periodic ha hr]
    exact congrArg _ (zpow_eq_of_dvd_sub ha (by omega) ⟨t, by push_cast; ring⟩)
  have hsh := sum_range_add_of_periodic hp (-1)
  rw [trefoilFourier, add_mul, one_mul]
  conv_lhs => arg 2; rw [← hsh]
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun N _ => ?_
  rw [← trefoilTwist_add_sub_one ha hr, add_mul, ← sub_eq_add_neg, mul_left_comm, ← zpow_add₀ h0]
  ring_nf

/-- The Fourier sums vanish at the multiples of `r`. -/
theorem trefoilFourier_eq_zero [CharZero K] (ha : IsPrimitiveRoot a (4 * r)) (hr : 0 < r) {t : ℤ}
    (ht : (r : ℤ) ∣ t) : trefoilFourier a r t = 0 := by
  obtain ⟨s, rfl⟩ := ht
  have hp : Function.Periodic (fun N : ℤ => trefoilTwist a r N * a ^ (2 * (r * s) * N))
      ((2 * r : ℕ) : ℤ) := fun N => by
    simp only
    rw [trefoilTwist_periodic ha hr]
    exact congrArg _ (zpow_eq_of_dvd_sub ha (by omega) ⟨r * s, by push_cast; ring⟩)
  have h := sum_range_neg_of_periodic hp
  have e : ∀ N : ℤ, trefoilTwist a r (-N) * a ^ (2 * ((r : ℤ) * s) * -N) =
      -(trefoilTwist a r N * a ^ (2 * ((r : ℤ) * s) * N)) := fun N => by
    rw [trefoilTwist_neg, zpow_eq_of_dvd_sub ha (by omega) (x := 2 * ((r : ℤ) * s) * -N)
      (y := 2 * ((r : ℤ) * s) * N) ⟨-(s * N), by push_cast; ring⟩, neg_mul]
  simp only [e, sum_neg_distrib] at h
  exact CharZero.eq_neg_self_iff.1 h.symm

/-- **The average of the twisted values against the quintic Gaussian.** -/
theorem sum_gauss_mul_trefoilTwist (ha : IsPrimitiveRoot a (4 * r)) (hr : 0 < r) :
    ∑ N ∈ range (2 * r),
        a ^ (5 * (N : ℤ) ^ 2) * (a ^ (2 * (N : ℤ)) - a ^ (-2 * (N : ℤ))) * trefoilTwist a r N =
      -2 * (∑ N ∈ range (2 * r), a ^ (-(N : ℤ) ^ 2)) *
        ∑ j ∈ range r, (a ^ 4) ^ j * ∏ i ∈ Icc (j + 1) (2 * j + 1), (1 - (a ^ 4) ^ i) := by
  have h0 : a ≠ 0 := ha.ne_zero (by omega)
  have e : ∀ j : ℕ, (a ^ 4) ^ j = a ^ (4 * (j : ℤ)) := fun j => by
    rw [← pow_mul, ← zpow_natCast]; push_cast; ring_nf
  have H := sum_twist_mul_prod ha hr
  generalize ∑ N ∈ range (2 * r), a ^ (-(N : ℤ) ^ 2) = Γ at H ⊢
  simp only [trefoilTwist, trefoilSum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [e j]
  rw [mul_left_comm, ← H j, mul_sum]
  refine sum_congr rfl fun N _ => ?_
  have e5 : a ^ (5 * (N : ℤ) ^ 2) * a ^ (-6 * (N : ℤ) ^ 2) = a ^ (-(N : ℤ) ^ 2) := by
    rw [← zpow_add₀ h0]; ring_nf
  rw [← e5]
  ring

end EichlerIntegral
