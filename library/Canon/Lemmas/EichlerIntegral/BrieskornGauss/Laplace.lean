/-
Gaussian averages of products of consecutive factors `1 - q^i x` at a root of unity.
-/
import Canon.Lemmas.EichlerIntegral.BrieskornGauss.QuadraticSum
import Mathlib.Tactic.FieldSimp

/-!
# The Laplace transform at a root of unity

Let `a` be a primitive root of unity of order `4 r` and `q = a⁴`.  The sums
`Ψ n c = ∑_{N mod 2r} a^(-N²) ∏_{i<n} (1 - q^(c+i+N))` satisfy two recursions in the length `n`,
which give `Ψ (2j+1)` at the three places next to the centre `-3j - 1` in closed form.  So

`∑_{N mod 2r} a^(-N²) (a^(2N) - a^(-2N))² ∏_{i=1}^{j} (1 - q^(i+N)) (1 - q^(i-N))`

is `-2 Γ (1 - q^(j+1)) ⋯ (1 - q^(2j+1))`, with `Γ = ∑_{N mod 2r} a^(-N²)`.

* `EichlerIntegral.laplaceSum`: the sums `Ψ`;
* `EichlerIntegral.sum_twist_mul_prod`: the displayed evaluation.
-/

open Finset

namespace EichlerIntegral

variable {K : Type*} [Field K] {a : K} {r : ℕ}

/-- The Gaussian average over `N` modulo `2 r` of `∏_{i<n} (1 - q^(c+i+N))`, where `q = a⁴`. -/
def laplaceSum (a : K) (r n : ℕ) (c : ℤ) : K :=
  ∑ N ∈ range (2 * r), a ^ (-(N : ℤ) ^ 2) * ∏ i ∈ range n, (1 - a ^ (4 * (c + i + N)))

/-- The summand of the average has the period `2 r`. -/
theorem laplaceTerm_periodic (ha : IsPrimitiveRoot a (4 * r)) (hr : 0 < r) (n : ℕ) (c : ℤ) :
    Function.Periodic
      (fun N : ℤ => a ^ (-N ^ 2) * ∏ i ∈ range n, (1 - a ^ (4 * (c + i + N))))
      ((2 * r : ℕ) : ℤ) := by
  intro N
  have h4 : 0 < 4 * r := by omega
  simp only
  congr 1
  · exact zpow_eq_of_dvd_sub ha h4 ⟨-(N + r), by push_cast; ring⟩
  · exact prod_congr rfl fun i _ => congrArg _ (zpow_eq_of_dvd_sub ha h4 ⟨2, by push_cast; ring⟩)

/-- Multiplication by `q ^ N` shifts the first index by `2`, with the factor `q`. -/
theorem sum_twist_mul_zpow_mul_prod (ha : IsPrimitiveRoot a (4 * r)) (hr : 0 < r) (n : ℕ)
    (c : ℤ) :
    ∑ N ∈ range (2 * r), a ^ (-(N : ℤ) ^ 2) * a ^ (4 * (N : ℤ)) *
        ∏ i ∈ range n, (1 - a ^ (4 * (c + i + N))) =
      a ^ (4 : ℤ) * laplaceSum a r n (c + 2) := by
  have h0 : a ≠ 0 := ha.ne_zero (by omega)
  have hp : Function.Periodic
      (fun N : ℤ => a ^ (-N ^ 2) * a ^ (4 * N) * ∏ i ∈ range n, (1 - a ^ (4 * (c + i + N))))
      ((2 * r : ℕ) : ℤ) := fun N => by
    have h4 : 0 < 4 * r := by omega
    simp only
    congr 1
    · congr 1
      · exact zpow_eq_of_dvd_sub ha h4 ⟨-(N + r), by push_cast; ring⟩
      · exact zpow_eq_of_dvd_sub ha h4 ⟨2, by push_cast; ring⟩
    · exact prod_congr rfl fun i _ => congrArg _ (zpow_eq_of_dvd_sub ha h4 ⟨2, by push_cast; ring⟩)
  rw [← sum_range_add_of_periodic hp 2, laplaceSum, mul_sum]
  refine sum_congr rfl fun N _ => ?_
  rw [← zpow_add₀ h0, ← mul_assoc, ← zpow_add₀ h0]
  congr 1
  · congr 1
    ring
  · exact prod_congr rfl fun i _ => by ring_nf

/-- The first recursion: the last factor split off. -/
theorem laplaceSum_succ (ha : IsPrimitiveRoot a (4 * r)) (hr : 0 < r) (n : ℕ) (c : ℤ) :
    laplaceSum a r (n + 1) c =
      laplaceSum a r n c - a ^ (4 * (c + n + 1)) * laplaceSum a r n (c + 2) := by
  have h0 : a ≠ 0 := ha.ne_zero (by omega)
  have e : a ^ (4 * (c + n + 1)) = a ^ (4 * (c + n)) * a ^ (4 : ℤ) := by
    rw [← zpow_add₀ h0]; ring_nf
  rw [e, mul_assoc, ← sum_twist_mul_zpow_mul_prod ha hr, laplaceSum, laplaceSum, mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun N _ => ?_
  rw [prod_range_succ, show a ^ (4 * (c + n + N)) = a ^ (4 * (c + n)) * a ^ (4 * (N : ℤ)) by
    rw [← zpow_add₀ h0]; ring_nf]
  ring

/-- The second recursion: the first factor split off. -/
theorem laplaceSum_succ' (ha : IsPrimitiveRoot a (4 * r)) (hr : 0 < r) (n : ℕ) (c : ℤ) :
    laplaceSum a r (n + 1) c =
      laplaceSum a r n (c + 1) - a ^ (4 * (c + 1)) * laplaceSum a r n (c + 3) := by
  have h0 : a ≠ 0 := ha.ne_zero (by omega)
  have e : a ^ (4 * (c + 1)) = a ^ (4 * c) * a ^ (4 : ℤ) := by
    rw [← zpow_add₀ h0]; ring_nf
  rw [e, mul_assoc, show c + 3 = c + 1 + 2 by ring, ← sum_twist_mul_zpow_mul_prod ha hr,
    laplaceSum, laplaceSum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun N _ => ?_
  have hs : ∀ i ∈ range n, 1 - a ^ (4 * (c + ((i + 1 : ℕ) : ℤ) + N)) =
      1 - a ^ (4 * (c + 1 + i + N)) := fun i _ => by push_cast; ring_nf
  rw [prod_range_succ', prod_congr rfl hs, Nat.cast_zero, add_zero,
    show a ^ (4 * (c + N)) = a ^ (4 * c) * a ^ (4 * (N : ℤ)) by rw [← zpow_add₀ h0]; ring_nf]
  ring

/-- The value at the right end of the three central places. -/
def laplaceValue (a : K) (r : ℕ) : ℕ → K
  | 0 => (∑ N ∈ range (2 * r), a ^ (-(N : ℤ) ^ 2)) * (1 - a ^ (4 : ℤ))
  | j + 1 => -(a ^ (4 * (-3 * (j : ℤ) - 2)) * (1 + a ^ (4 * ((j : ℤ) + 1))) *
      (1 - a ^ (4 * (2 * (j : ℤ) + 3)))) * laplaceValue a r j

/-- The three central values of odd length. -/
theorem laplaceSum_centre (ha : IsPrimitiveRoot a (4 * r)) (hr : 0 < r) (j : ℕ) :
    laplaceSum a r (2 * j + 1) (-3 * j - 2) =
        -(a ^ (4 * (-2 * (j : ℤ) - 1)) * laplaceValue a r j) ∧
      laplaceSum a r (2 * j + 1) (-3 * j - 1) = 0 ∧
      laplaceSum a r (2 * j + 1) (-3 * j) = laplaceValue a r j := by
  have h0 : a ≠ 0 := ha.ne_zero (by omega)
  induction j with
  | zero =>
    have h : ∀ c : ℤ, laplaceSum a r 1 c =
        (1 - a ^ (4 * (c + 1))) * ∑ N ∈ range (2 * r), a ^ (-(N : ℤ) ^ 2) := fun c => by
      rw [laplaceSum_succ ha hr]
      simp [laplaceSum, sub_mul]
    refine ⟨?_, ?_, ?_⟩ <;> rw [show 2 * 0 + 1 = 1 from rfl, h]
    · simp only [laplaceValue]
      norm_num
      field_simp
      ring
    · norm_num
    · simp only [laplaceValue]
      norm_num
      ring
  | succ j ih =>
    obtain ⟨iA, iB, iC⟩ := ih
    generalize hc : laplaceValue a r j = c at iA iC
    set n := 2 * j + 1 with hn
    have hn' : (n : ℤ) = 2 * j + 1 := by rw [hn]; push_cast; ring
    have L1 : ∀ (m : ℕ) (x : ℤ), laplaceSum a r (m + 1) x =
        laplaceSum a r m x - a ^ (4 * (x + m + 1)) * laplaceSum a r m (x + 2) :=
      laplaceSum_succ ha hr
    have L2 : ∀ (m : ℕ) (x : ℤ), laplaceSum a r (m + 1) x =
        laplaceSum a r m (x + 1) - a ^ (4 * (x + 1)) * laplaceSum a r m (x + 3) :=
      laplaceSum_succ' ha hr
    -- the two outer values of length `2 j + 1`
    have c0 := (L1 n (-3 * j - 3)).symm.trans (L2 n (-3 * j - 3))
    rw [show (-3 * (j : ℤ) - 3) + 2 = -3 * j - 1 by ring,
      show (-3 * (j : ℤ) - 3) + 1 = -3 * j - 2 by ring,
      show (-3 * (j : ℤ) - 3) + 3 = -3 * j by ring, iA, iB, iC, mul_zero, sub_zero] at c0
    have c4 := (L1 n (-3 * j - 2)).symm.trans (L2 n (-3 * j - 2))
    rw [show (-3 * (j : ℤ) - 2) + 2 = -3 * j by ring,
      show (-3 * (j : ℤ) - 2) + 1 = -3 * j - 1 by ring,
      show (-3 * (j : ℤ) - 2) + 3 = -3 * j + 1 by ring, iA, iB, iC, hn', zero_sub] at c4
    have e4 : laplaceSum a r n (-3 * j + 1) = a ^ (4 * (3 * (j : ℤ) + 1)) *
        ((a ^ (4 * (-(j : ℤ))) + a ^ (4 * (-2 * (j : ℤ) - 1))) * c) := by
      have h1 : a ^ (4 * (3 * (j : ℤ) + 1)) * a ^ (4 * (-3 * (j : ℤ) - 1)) = 1 := by
        rw [← zpow_add₀ h0]; ring_nf; simp
      rw [show -3 * (j : ℤ) - 2 + (2 * j + 1) + 1 = -(j : ℤ) by ring] at c4
      linear_combination (a ^ (4 * (3 * (j : ℤ) + 1))) * c4 -
        laplaceSum a r n (-3 * j + 1) * h1
    -- the four values of length `2 j + 2`
    have q4 : laplaceSum a r (n + 1) (-3 * j - 4) = laplaceSum a r n (-3 * j - 3) := by
      rw [L2, show (-3 * (j : ℤ) - 4) + 3 = -3 * j - 1 by ring, iB, mul_zero, sub_zero,
        show (-3 * (j : ℤ) - 4) + 1 = -3 * j - 3 by ring]
    have q3 : laplaceSum a r (n + 1) (-3 * j - 3) = laplaceSum a r n (-3 * j - 3) := by
      rw [L1, show (-3 * (j : ℤ) - 3) + 2 = -3 * j - 1 by ring, iB, mul_zero, sub_zero]
    have q2 : laplaceSum a r (n + 1) (-3 * j - 2) =
        -(a ^ (4 * (-2 * (j : ℤ) - 1)) * c) - a ^ (4 * (-(j : ℤ))) * c := by
      rw [L1, show (-3 * (j : ℤ) - 2) + 2 = -3 * j by ring, iA, iC, hn',
        show -3 * (j : ℤ) - 2 + (2 * j + 1) + 1 = -(j : ℤ) by ring]
    have q1 : laplaceSum a r (n + 1) (-3 * j - 1) =
        -(a ^ (4 * (-(j : ℤ) + 1)) * laplaceSum a r n (-3 * j + 1)) := by
      rw [L1, show (-3 * (j : ℤ) - 1) + 2 = -3 * j + 1 by ring, iB, zero_sub, hn',
        show -3 * (j : ℤ) - 1 + (2 * j + 1) + 1 = -(j : ℤ) + 1 by ring]
    have hm : ((n + 1 : ℕ) : ℤ) = 2 * j + 2 := by rw [hn]; push_cast; ring
    rw [show 2 * (j + 1) + 1 = n + 1 + 1 by omega,
      show -3 * ((j + 1 : ℕ) : ℤ) - 2 = -3 * j - 5 by push_cast; ring,
      show -3 * ((j + 1 : ℕ) : ℤ) - 1 = -3 * j - 4 by push_cast; ring,
      show -3 * ((j + 1 : ℕ) : ℤ) = -3 * j - 3 by push_cast; ring,
      show 4 * (-2 * ((j + 1 : ℕ) : ℤ) - 1) = 4 * (-2 * (j : ℤ) - 3) by push_cast; ring]
    refine ⟨?_, ?_, ?_⟩
    · rw [L2, show (-3 * (j : ℤ) - 5) + 1 = -3 * j - 4 by ring,
        show (-3 * (j : ℤ) - 5) + 3 = -3 * j - 2 by ring, q4, c0, q2, laplaceValue, hc]
      simp only [neg_mul, mul_add, mul_sub, sub_mul, add_mul,
        neg_sub, mul_neg, mul_one, ← mul_assoc, ← zpow_add₀ h0]
      ring_nf
    · rw [L1, show (-3 * (j : ℤ) - 4) + 2 = -3 * j - 2 by ring, q4, c0, q2, hm,
        show -3 * (j : ℤ) - 4 + (2 * j + 2) + 1 = -(j : ℤ) - 1 by ring]
      simp only [mul_sub, mul_neg, ← mul_assoc, ← zpow_add₀ h0]
      ring_nf
    · rw [L1, show (-3 * (j : ℤ) - 3) + 2 = -3 * j - 1 by ring, q3, c0, q1, e4, hm,
        show -3 * (j : ℤ) - 3 + (2 * j + 2) + 1 = -(j : ℤ) by ring, laplaceValue, hc]
      simp only [neg_mul, mul_add, mul_sub, add_mul, sub_mul, mul_one, mul_neg,
        sub_neg_eq_add, neg_sub, ← mul_assoc, ← zpow_add₀ h0]
      ring_nf

/-- The central value in closed form. -/
theorem laplaceValue_eq (ha : IsPrimitiveRoot a (4 * r)) (hr : 0 < r) (j : ℕ) :
    laplaceValue a r j = (-1) ^ j * a ^ (-2 * (j : ℤ) * (3 * j + 1)) *
      (∑ N ∈ range (2 * r), a ^ (-(N : ℤ) ^ 2)) *
        ∏ i ∈ Icc (j + 1) (2 * j + 1), (1 - (a ^ 4) ^ i) := by
  have h0 : a ≠ 0 := ha.ne_zero (by omega)
  have hq : ∀ i : ℕ, (a ^ 4) ^ i = a ^ (4 * (i : ℤ)) := fun i => by
    rw [← pow_mul, ← zpow_natCast]; push_cast; ring_nf
  induction j with
  | zero => simp [laplaceValue]
  | succ j ih =>
    rw [laplaceValue, ih]
    have e1 : Icc (j + 1 + 1) (2 * (j + 1) + 1) =
        insert (2 * j + 2) (insert (2 * j + 3) (Icc (j + 2) (2 * j + 1))) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have e2 : Icc (j + 1) (2 * j + 1) = insert (j + 1) (Icc (j + 2) (2 * j + 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [e1, e2, prod_insert (by simp [mem_Icc]), prod_insert (by simp [mem_Icc]),
      prod_insert (by simp [mem_Icc]; try omega)]
    have k1 : (a ^ 4) ^ (2 * j + 2) = a ^ (4 * ((j : ℤ) + 1)) * a ^ (4 * ((j : ℤ) + 1)) := by
      rw [hq, ← zpow_add₀ h0]; push_cast; ring_nf
    have k2 : (a ^ 4) ^ (2 * j + 3) = a ^ (4 * (2 * (j : ℤ) + 3)) := by
      rw [hq]; push_cast; ring_nf
    have k3 : (a ^ 4) ^ (j + 1) = a ^ (4 * ((j : ℤ) + 1)) := by
      rw [hq]; push_cast; ring_nf
    have k4 : a ^ (-2 * ((j + 1 : ℕ) : ℤ) * (3 * ((j + 1 : ℕ) : ℤ) + 1)) =
        a ^ (4 * (-3 * (j : ℤ) - 2)) * a ^ (-2 * (j : ℤ) * (3 * j + 1)) := by
      rw [← zpow_add₀ h0]; push_cast; ring_nf
    rw [k1, k2, k3, k4]
    ring

/-- A pair of factors of the cyclotomic product, written symmetrically. -/
theorem sub_mul_prod_range (ha0 : a ≠ 0) (N : ℤ) (j : ℕ) :
    (a ^ (2 * N) - a ^ (-2 * N)) *
        ∏ i ∈ range j, ((1 - a ^ (4 * ((i : ℤ) + 1 + N))) * (1 - a ^ (4 * ((i : ℤ) + 1 - N)))) =
      -((-1) ^ j * a ^ (2 * (j : ℤ) * (j + 1)) * a ^ (-2 * (2 * (j : ℤ) + 1) * N)) *
        ∏ i ∈ range (2 * j + 1), (1 - a ^ (4 * (-(j : ℤ) + i + N))) := by
  induction j with
  | zero =>
    have h : a ^ (4 * N) = a ^ (2 * N) * a ^ (2 * N) := by rw [← zpow_add₀ ha0]; ring_nf
    have h' : a ^ (-2 * N) * a ^ (2 * N) = 1 := by rw [← zpow_add₀ ha0]; ring_nf; simp
    simp only [range_zero, prod_empty, mul_one, pow_zero, Nat.cast_zero, mul_zero, zpow_zero,
      one_mul, zero_add, range_one, prod_singleton, neg_zero, h]
    linear_combination (-(a ^ (2 * N))) * h'
  | succ j ih =>
    have e : ∀ i ∈ range (2 * j + 1),
        1 - a ^ (4 * (-((j + 1 : ℕ) : ℤ) + ((i + 1 : ℕ) : ℤ) + N)) =
          1 - a ^ (4 * (-(j : ℤ) + i + N)) := fun i _ => by push_cast; ring_nf
    have e' : ∏ i ∈ range (2 * (j + 1) + 1), (1 - a ^ (4 * (-((j + 1 : ℕ) : ℤ) + i + N))) =
        (∏ i ∈ range (2 * j + 1), (1 - a ^ (4 * (-(j : ℤ) + i + N)))) *
          (1 - a ^ (4 * (-((j + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) + N))) *
            (1 - a ^ (4 * (-((j + 1 : ℕ) : ℤ) + ((2 * j + 1 + 1 : ℕ) : ℤ) + N))) := by
      rw [← prod_congr rfl e,
        ← prod_range_succ' (fun i : ℕ => 1 - a ^ (4 * (-((j + 1 : ℕ) : ℤ) + i + N))) (2 * j + 1),
        ← prod_range_succ (fun i : ℕ => 1 - a ^ (4 * (-((j + 1 : ℕ) : ℤ) + i + N))),
        show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring]
    rw [prod_range_succ, ← mul_assoc, ih, e']
    push_cast
    generalize ∏ i ∈ range (2 * j + 1), (1 - a ^ (4 * (-(j : ℤ) + i + N))) = P
    have e1 : a ^ (4 * ((j : ℤ) + 1 - N)) * a ^ (4 * (-((j : ℤ) + 1) + 0 + N)) = 1 := by
      rw [← zpow_add₀ ha0]; ring_nf; simp
    have e2 : a ^ (2 * ((j : ℤ) + 1) * ((j : ℤ) + 1 + 1)) *
        a ^ (-2 * (2 * ((j : ℤ) + 1) + 1) * N) =
        a ^ (2 * (j : ℤ) * (j + 1)) * a ^ (-2 * (2 * (j : ℤ) + 1) * N) *
          a ^ (4 * ((j : ℤ) + 1 - N)) := by
      simp only [← zpow_add₀ ha0]; ring_nf
    rw [mul_assoc _ (a ^ (2 * ((j : ℤ) + 1) * ((j : ℤ) + 1 + 1))), e2,
      show (-((j : ℤ) + 1) + (2 * j + 1 + 1) + N) = (j : ℤ) + 1 + N by ring]
    generalize a ^ (4 * ((j : ℤ) + 1 + N)) = V
    generalize a ^ (4 * (-((j : ℤ) + 1) + 0 + N)) = U at e1 ⊢
    generalize a ^ (4 * ((j : ℤ) + 1 - N)) = T at e1 ⊢
    linear_combination ((-1) ^ j * a ^ (2 * (j : ℤ) * (j + 1)) *
      a ^ (-2 * (2 * (j : ℤ) + 1) * N) * P * (1 - V)) * e1

/-- **The Laplace transform of a cyclotomic product.** -/
theorem sum_twist_mul_prod (ha : IsPrimitiveRoot a (4 * r)) (hr : 0 < r) (j : ℕ) :
    ∑ N ∈ range (2 * r), a ^ (-(N : ℤ) ^ 2) * (a ^ (2 * (N : ℤ)) - a ^ (-2 * (N : ℤ))) ^ 2 *
        ∏ i ∈ range j, ((1 - a ^ (4 * ((i : ℤ) + 1 + N))) * (1 - a ^ (4 * ((i : ℤ) + 1 - N)))) =
      -2 * (∑ N ∈ range (2 * r), a ^ (-(N : ℤ) ^ 2)) *
        ∏ i ∈ Icc (j + 1) (2 * j + 1), (1 - (a ^ 4) ^ i) := by
  have h0 : a ≠ 0 := ha.ne_zero (by omega)
  obtain ⟨hA, -, hC⟩ := laplaceSum_centre ha hr j
  have hs : ∀ s : ℤ, ∑ N ∈ range (2 * r), a ^ (-(N : ℤ) ^ 2) * a ^ (-4 * s * N) *
      ∏ i ∈ range (2 * j + 1), (1 - a ^ (4 * (-(j : ℤ) + i + N))) =
      a ^ (4 * s ^ 2) * laplaceSum a r (2 * j + 1) (-(j : ℤ) - 2 * s) := fun s => by
    rw [laplaceSum, ← sum_range_add_of_periodic
      (laplaceTerm_periodic ha hr (2 * j + 1) (-(j : ℤ) - 2 * s)) (2 * s), mul_sum]
    refine sum_congr rfl fun N _ => ?_
    rw [← zpow_add₀ h0, ← mul_assoc, ← zpow_add₀ h0]
    congr 1
    · congr 1
      ring
    · exact prod_congr rfl fun i _ => by ring_nf
  have hsum : ∑ N ∈ range (2 * r), a ^ (-(N : ℤ) ^ 2) *
      (a ^ (2 * (N : ℤ)) - a ^ (-2 * (N : ℤ))) ^ 2 *
        ∏ i ∈ range j, ((1 - a ^ (4 * ((i : ℤ) + 1 + N))) * (1 - a ^ (4 * ((i : ℤ) + 1 - N)))) =
      (-1) ^ j * a ^ (2 * (j : ℤ) * (j + 1)) *
        (a ^ (4 * ((j : ℤ) + 1) ^ 2) * laplaceSum a r (2 * j + 1) (-(j : ℤ) - 2 * (j + 1)) -
          a ^ (4 * (j : ℤ) ^ 2) * laplaceSum a r (2 * j + 1) (-(j : ℤ) - 2 * j)) := by
    rw [← hs, ← hs, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun N _ => ?_
    have h1 := sub_mul_prod_range h0 (N : ℤ) j
    have h2 : a ^ (-2 * (2 * (j : ℤ) + 1) * N) * a ^ (2 * (N : ℤ)) = a ^ (-4 * (j : ℤ) * N) := by
      rw [← zpow_add₀ h0]; ring_nf
    have h3 : a ^ (-2 * (2 * (j : ℤ) + 1) * N) * a ^ (-2 * (N : ℤ)) =
        a ^ (-4 * ((j : ℤ) + 1) * N) := by
      rw [← zpow_add₀ h0]; ring_nf
    linear_combination (a ^ (-(N : ℤ) ^ 2) * (a ^ (2 * (N : ℤ)) - a ^ (-2 * (N : ℤ)))) * h1 -
      ((-1) ^ j * a ^ (2 * (j : ℤ) * (j + 1)) * a ^ (-(N : ℤ) ^ 2) *
        ∏ i ∈ range (2 * j + 1), (1 - a ^ (4 * (-(j : ℤ) + i + N)))) * (h2 - h3)
  rw [hsum, show -(j : ℤ) - 2 * (j + 1) = -3 * j - 2 by ring,
    show -(j : ℤ) - 2 * j = -3 * j by ring, hA, hC, laplaceValue_eq ha hr]
  have e1 : a ^ (4 * ((j : ℤ) + 1) ^ 2) * a ^ (4 * (-2 * (j : ℤ) - 1)) = a ^ (4 * (j : ℤ) ^ 2) := by
    rw [← zpow_add₀ h0]; ring_nf
  have e2 : a ^ (2 * (j : ℤ) * (j + 1)) * a ^ (4 * (j : ℤ) ^ 2) *
      a ^ (-2 * (j : ℤ) * (3 * j + 1)) = 1 := by
    rw [← zpow_add₀ h0, ← zpow_add₀ h0]; ring_nf; simp
  have e3 : ((-1 : K) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; simp
  generalize ∑ N ∈ range (2 * r), a ^ (-(N : ℤ) ^ 2) = Γ
  generalize ∏ i ∈ Icc (j + 1) (2 * j + 1), (1 - (a ^ 4) ^ i) = P
  generalize a ^ (4 * ((j : ℤ) + 1) ^ 2) = A at e1 ⊢
  generalize a ^ (4 * (-2 * (j : ℤ) - 1)) = B at e1 ⊢
  generalize a ^ (4 * (j : ℤ) ^ 2) = C at e1 e2 ⊢
  generalize a ^ (2 * (j : ℤ) * (j + 1)) = D at e2 ⊢
  generalize a ^ (-2 * (j : ℤ) * (3 * j + 1)) = F at e2 ⊢
  linear_combination (-((-1) ^ j * (-1) ^ j * D * F * Γ * P)) * e1 -
    2 * ((-1) ^ j * (-1) ^ j) * Γ * P * e2 - 2 * Γ * P * e3

end EichlerIntegral
