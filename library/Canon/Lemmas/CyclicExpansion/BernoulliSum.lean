import Mathlib.NumberTheory.ZetaValues

/-!
# Bernoulli sums over the powers of a root of unity

Let `y ^ N = 1` and `(y - 1) u = 1` in a real algebra.  The sums `T j = ∑_{k < N} B_j(k/N) y ^ k` of
values of Bernoulli polynomials are polynomials in `u`: `T 1 = u`, and summation by parts gives
`T j` from the earlier ones.  So a power `u ^ j` is a combination, with coefficients that depend
neither on `N` nor on `y`, of the `N ^ (l - 1) T l` with `1 ≤ l ≤ j`.

## Main results

* `CyclicExpansion.bernoulliFun_add`: the addition formula of the Bernoulli polynomials.
* `CyclicExpansion.exists_pow_eq_sum_bernoulliSum`: powers of `u` as Bernoulli sums.
-/

noncomputable section

namespace CyclicExpansion

open Finset

/-- The addition formula `B_j(x + h) = ∑_l (j choose l) h ^ (j - l) B_l(x)`. -/
theorem bernoulliFun_add (j : ℕ) (x h : ℝ) :
    bernoulliFun j (x + h) =
      ∑ l ∈ range (j + 1), (j.choose l : ℝ) * h ^ (j - l) * bernoulliFun l x := by
  induction j generalizing x h with
  | zero => simp
  | succ j ih =>
    let F : ℝ → ℝ := fun s => bernoulliFun (j + 1) (x + s) -
      ∑ l ∈ range (j + 2), ((j + 1).choose l : ℝ) * s ^ (j + 1 - l) * bernoulliFun l x
    have hF : ∀ s, HasDerivAt F 0 s := fun s => by
      have h1 : HasDerivAt (fun s => bernoulliFun (j + 1) (x + s))
          ((j + 1 : ℕ) * bernoulliFun j (x + s)) s :=
        (hasDerivAt_bernoulliFun (j + 1) (x + s)).comp_const_add x s
      have h2 : HasDerivAt
          (fun s => ∑ l ∈ range (j + 2), ((j + 1).choose l : ℝ) * s ^ (j + 1 - l) *
            bernoulliFun l x)
          (∑ l ∈ range (j + 2), ((j + 1).choose l : ℝ) *
            (((j + 1 - l : ℕ) : ℝ) * s ^ (j + 1 - l - 1)) * bernoulliFun l x) s :=
        HasDerivAt.fun_sum fun l _ => ((hasDerivAt_pow _ s).const_mul _).mul_const _
      refine (h1.sub h2).congr_deriv ?_
      rw [ih, sum_range_succ _ (j + 1), mul_sum, Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero,
        zero_mul, add_zero, sub_eq_zero]
      refine sum_congr rfl fun l hl => ?_
      have hl' : l < j + 1 := mem_range.1 hl
      have hc := Nat.choose_mul_succ_eq j l
      have hc' : (j.choose l : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((j + 1).choose l : ℝ) * ((j + 1 - l : ℕ) : ℝ) := by exact_mod_cast hc
      rw [show j + 1 - l - 1 = j - l by omega]
      linear_combination (s ^ (j - l) * bernoulliFun l x) * hc'
    have h0 : F h = F 0 :=
      is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt) (fun s => (hF s).deriv) h 0
    have hz : F 0 = 0 := by
      show bernoulliFun (j + 1) (x + 0) - _ = _
      rw [add_zero, sum_eq_single (j + 1), Nat.choose_self, Nat.sub_self]
      · simp
      · intro l hl hne
        have : j + 1 - l ≠ 0 := by have := mem_range.1 hl; omega
        simp [zero_pow this]
      · simp
    exact sub_eq_zero.1 (h0.trans hz)

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- The sum `∑_{k < N} B_j(k/N) y ^ k`. -/
def bernoulliSum (N : ℕ) (y : R) (j : ℕ) : R :=
  ∑ k ∈ range N, bernoulliFun j ((k : ℝ) / N) • y ^ k

variable {N : ℕ} {y u : R}

/-- The powers of a root of unity other than one sum to zero. -/
theorem bernoulliSum_zero (hy : y ^ N = 1) (hu : (y - 1) * u = 1) : bernoulliSum N y 0 = 0 := by
  have h : (y - 1) * bernoulliSum N y 0 = 0 := by
    simp only [bernoulliSum, bernoulliFun_zero, one_smul]
    rw [mul_geom_sum, hy, sub_self]
  calc bernoulliSum N y 0 = u * ((y - 1) * bernoulliSum N y 0) := by
        rw [← mul_assoc, mul_comm u, hu, one_mul]
    _ = 0 := by rw [h, mul_zero]

/-- Summation by parts: `(y - 1) T j` in terms of the differences of the values. -/
theorem sub_one_mul_bernoulliSum (hy : y ^ N = 1) (hN : N ≠ 0) (j : ℕ) :
    (y - 1) * bernoulliSum N y j = (if j = 1 then (1 : ℝ) else 0) • (1 : R) -
      y * ∑ l ∈ range j, ((j.choose l : ℝ) * ((N : ℝ)⁻¹) ^ (j - l)) • bernoulliSum N y l := by
  have htel : ∑ k ∈ range N, (bernoulliFun j (((k + 1 : ℕ) : ℝ) / N) • y ^ (k + 1) -
      bernoulliFun j ((k : ℝ) / N) • y ^ k) = (if j = 1 then (1 : ℝ) else 0) • (1 : R) := by
    rw [sum_range_sub fun k => bernoulliFun j ((k : ℝ) / N) • y ^ k]
    simp only [Nat.cast_zero, zero_div, pow_zero, hy,
      div_self ((Nat.cast_ne_zero (R := ℝ)).2 hN), bernoulliFun_eval_one, add_smul,
      add_sub_cancel_left]
  have hdiff : ∀ k : ℕ, ∑ l ∈ range j, ((j.choose l : ℝ) * ((N : ℝ)⁻¹) ^ (j - l)) •
      (bernoulliFun l ((k : ℝ) / N) • y ^ k) =
      (bernoulliFun j (((k + 1 : ℕ) : ℝ) / N) - bernoulliFun j ((k : ℝ) / N)) • y ^ k := fun k => by
    simp only [smul_smul, ← sum_smul]
    congr 1
    rw [Nat.cast_add, Nat.cast_one, add_div, one_div, bernoulliFun_add, sum_range_succ]
    simp
  rw [← htel]
  simp only [bernoulliSum, smul_sum]
  rw [sum_comm (s := range j), sum_congr rfl fun k _ => hdiff k, mul_sum, mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [mul_sub, mul_smul_comm, ← pow_succ', sub_mul, one_mul, sub_smul, smul_sub]
  abel

/-- The first sum is the inverse of `y - 1`. -/
theorem bernoulliSum_one (hy : y ^ N = 1) (hu : (y - 1) * u = 1) (hN : N ≠ 0) :
    bernoulliSum N y 1 = u := by
  have h : (y - 1) * bernoulliSum N y 1 = 1 := by
    rw [sub_one_mul_bernoulliSum hy hN, sum_range_one, bernoulliSum_zero hy hu]
    simp
  calc bernoulliSum N y 1 = u * ((y - 1) * bernoulliSum N y 1) := by
        rw [← mul_assoc, mul_comm u, hu, one_mul]
    _ = u := by rw [h, mul_one]

/-- The recursion for the scaled sums, as a formula for `u` times the last earlier one. -/
theorem mul_smul_bernoulliSum (hy : y ^ N = 1) (hu : (y - 1) * u = 1) (hN : N ≠ 0) {j : ℕ}
    (hj : 2 ≤ j) :
    -((1 + u) * ∑ l ∈ Icc 1 (j - 1), (j.choose l : ℝ) • ((N : ℝ) ^ (l - 1) • bernoulliSum N y l)) =
      (N : ℝ) ^ (j - 1) • bernoulliSum N y j := by
  have hyu : y * u = 1 + u := by linear_combination hu
  have h : bernoulliSum N y j = -((1 + u) *
      ∑ l ∈ range j, ((j.choose l : ℝ) * ((N : ℝ)⁻¹) ^ (j - l)) • bernoulliSum N y l) :=
    calc bernoulliSum N y j = u * ((y - 1) * bernoulliSum N y j) := by
          rw [← mul_assoc, mul_comm u, hu, one_mul]
      _ = _ := by
          rw [sub_one_mul_bernoulliSum hy hN, if_neg (by omega), zero_smul, zero_sub, mul_neg,
            ← mul_assoc, mul_comm u, hyu]
  rw [h, smul_neg, ← mul_smul_comm, smul_sum, range_eq_Ico,
    sum_eq_sum_Ico_succ_bot (by omega), bernoulliSum_zero hy hu, smul_zero, smul_zero, zero_add]
  congr 2
  refine sum_congr (by ext l; simp; omega) fun l hl => ?_
  simp only [mem_Ico] at hl
  rw [smul_smul, smul_smul, mul_left_comm, inv_pow]
  congr 2
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hN'), ← pow_add]
  congr 1
  omega

/-- Powers of `u` are combinations of the scaled sums, with universal coefficients, of which the
last is not zero. -/
theorem exists_pow_eq_sum_bernoulliSum {j : ℕ} (hj : 1 ≤ j) :
    ∃ c : ℕ → ℝ, c j ≠ 0 ∧ ∀ (R : Type) [CommRing R] [Algebra ℝ R] (N : ℕ) (y u : R),
      N ≠ 0 → y ^ N = 1 → (y - 1) * u = 1 →
      u ^ j = ∑ l ∈ Icc 1 j, c l • ((N : ℝ) ^ (l - 1) • bernoulliSum N y l) := by
  classical
  -- it suffices to express `u` times each scaled sum
  suffices key : ∀ m, 1 ≤ m → ∃ c : ℕ → ℝ, c (m + 1) ≠ 0 ∧ ∀ (R : Type) [CommRing R] [Algebra ℝ R]
      (N : ℕ) (y u : R), N ≠ 0 → y ^ N = 1 → (y - 1) * u = 1 →
      u * ((N : ℝ) ^ (m - 1) • bernoulliSum N y m) =
        ∑ l ∈ Icc 1 (m + 1), c l • ((N : ℝ) ^ (l - 1) • bernoulliSum N y l) by
    induction j, hj using Nat.le_induction with
    | base =>
      refine ⟨fun _ => 1, one_ne_zero, fun R _ _ N y u hN hy hu => ?_⟩
      simp [bernoulliSum_one hy hu hN]
    | succ j hj ih =>
      obtain ⟨c, hc0, hc⟩ := ih
      choose! d hd0 hd using key
      refine ⟨fun l => ∑ m ∈ Icc 1 j, if l ≤ m + 1 then c m * d m l else 0, ?_,
        fun R _ _ N y u hN hy hu => ?_⟩
      · show (∑ m ∈ Icc 1 j, if j + 1 ≤ m + 1 then c m * d m (j + 1) else 0) ≠ 0
        rw [sum_eq_single_of_mem j (mem_Icc.2 ⟨hj, le_rfl⟩)
          (fun m hm hne => if_neg (by rw [mem_Icc] at hm; omega)), if_pos le_rfl]
        exact mul_ne_zero hc0 (hd0 j hj)
      rw [pow_succ', hc R N y u hN hy hu, mul_sum]
      calc ∑ m ∈ Icc 1 j, u * c m • ((N : ℝ) ^ (m - 1) • bernoulliSum N y m)
          = ∑ m ∈ Icc 1 j, ∑ l ∈ Icc 1 (j + 1),
              (if l ≤ m + 1 then c m * d m l else 0) •
                ((N : ℝ) ^ (l - 1) • bernoulliSum N y l) := by
            refine sum_congr rfl fun m hm => ?_
            rw [mem_Icc] at hm
            rw [mul_smul_comm, hd m hm.1 R N y u hN hy hu, smul_sum,
              ← sum_subset (Icc_subset_Icc_right (by omega : m + 1 ≤ j + 1))
                fun l hl hl' => by
                  simp only [mem_Icc, not_and, not_le] at hl hl'
                  rw [if_neg (by omega), zero_smul]]
            refine sum_congr rfl fun l hl => ?_
            rw [if_pos (mem_Icc.1 hl).2, mul_smul]
        _ = _ := by rw [sum_comm]; simp only [sum_smul]
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    choose! d hd0 hd using ih
    refine ⟨fun l => (m + 1 : ℝ)⁻¹ *
      (-(if l = m + 1 then 1 else 0) - (if l ≤ m then ((m + 1).choose l : ℝ) else 0) -
        ∑ i ∈ Ico 1 m, if l ≤ i + 1 then ((m + 1).choose i : ℝ) * d i l else 0), ?_,
      fun R _ _ N y u hN hy hu => ?_⟩
    · show _ * (-(if m + 1 = m + 1 then (1 : ℝ) else 0) - _ - _) ≠ 0
      rw [if_pos rfl, if_neg (by omega), sum_eq_zero fun i hi =>
        if_neg (by rw [mem_Ico] at hi; omega), sub_zero, sub_zero]
      exact mul_ne_zero (inv_ne_zero (by positivity)) (neg_ne_zero.2 one_ne_zero)
    set X : ℕ → R := fun l => (N : ℝ) ^ (l - 1) • bernoulliSum N y l
    have hrec := mul_smul_bernoulliSum hy hu hN (j := m + 1) (by omega)
    rw [Nat.add_sub_cancel, add_mul, one_mul] at hrec
    have hlow : ∀ i ∈ Ico 1 m, ((m + 1).choose i : ℝ) • (u * X i) = ∑ l ∈ Icc 1 (m + 1),
        (if l ≤ i + 1 then ((m + 1).choose i : ℝ) * d i l else 0) • X l := fun i hi => by
      rw [mem_Ico] at hi
      rw [hd i hi.2 hi.1 R N y u hN hy hu, smul_sum,
        ← sum_subset (Icc_subset_Icc_right (by omega : i + 1 ≤ m + 1)) fun l hl hl' => by
          simp only [mem_Icc, not_and, not_le] at hl hl'
          rw [if_neg (by omega), zero_smul]]
      exact sum_congr rfl fun l hl => by rw [if_pos (mem_Icc.1 hl).2, mul_smul]
    have hsplit : ∀ F : ℕ → R, ∑ l ∈ Icc 1 m, F l = ∑ l ∈ Ico 1 m, F l + F m := fun F => by
      rw [← Finset.Ico_insert_right hm, sum_insert (by simp), add_comm]
    have hu' : u * ∑ l ∈ Icc 1 m, ((m + 1).choose l : ℝ) • X l =
        ∑ i ∈ Ico 1 m, ((m + 1).choose i : ℝ) • (u * X i) + ((m : ℝ) + 1) • (u * X m) := by
      rw [hsplit, mul_add, mul_sum, Nat.choose_succ_self_right, mul_smul_comm]
      simp only [mul_smul_comm, Nat.cast_add, Nat.cast_one]
    rw [hu'] at hrec
    have hmul : ((m : ℝ) + 1) • (u * X m) = -X (m + 1) -
        ∑ l ∈ Icc 1 m, ((m + 1).choose l : ℝ) • X l -
        ∑ i ∈ Ico 1 m, ((m + 1).choose i : ℝ) • (u * X i) := by
      show _ = -((N : ℝ) ^ (m + 1 - 1) • _) - _ - _
      rw [Nat.add_sub_cancel, ← hrec]
      abel
    show u * X m = ∑ l ∈ Icc 1 (m + 1), _ • X l
    rw [← inv_smul_smul₀ (show ((m : ℝ) + 1) ≠ 0 by positivity) (u * X m), hmul,
      sum_congr rfl hlow, sum_comm (s := Ico 1 m)]
    simp only [mul_smul, sub_smul, neg_smul, sum_smul, ← smul_sum]
    congr 1
    rw [sum_sub_distrib, sum_sub_distrib, sum_neg_distrib,
      sum_Icc_succ_top (by omega : 1 ≤ m + 1) fun l => (if l = m + 1 then (1 : ℝ) else 0) • X l,
      sum_Icc_succ_top (by omega : 1 ≤ m + 1)
        fun l => (if l ≤ m then ((m + 1).choose l : ℝ) else 0) • X l]
    have hzero : ∑ l ∈ Icc 1 m, (if l = m + 1 then (1 : ℝ) else 0) • X l = 0 :=
      sum_eq_zero fun l hl => by rw [if_neg (by simp at hl; omega), zero_smul]
    have hle : ∑ l ∈ Icc 1 m, (if l ≤ m then ((m + 1).choose l : ℝ) else 0) • X l =
        ∑ l ∈ Icc 1 m, ((m + 1).choose l : ℝ) • X l :=
      sum_congr rfl fun l hl => by rw [if_pos (mem_Icc.1 hl).2]
    rw [hzero, hle, zero_add, if_pos rfl, one_smul, if_neg (by omega : ¬m + 1 ≤ m), zero_smul,
      add_zero]

end CyclicExpansion
