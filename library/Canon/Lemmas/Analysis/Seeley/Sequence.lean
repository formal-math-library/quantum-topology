/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Lagrange

/-!
# Seeley's sequence

A sequence of reals `c` all of whose moments against the nodes `-2 ^ k` are `1`, with
absolutely convergent moment series (Seeley 1964): `c k` is the limit, as `N` grows, of the
value at `1` of the `k`-th Lagrange basis polynomial of the nodes `-2 ^ j`, `j < N`.

## Main results

* `SeeleyExtension.IsSeeleySeq`: the property of the sequence.
* `SeeleyExtension.exists_isSeeleySeq`: such a sequence exists.
-/

open Finset Filter
open scoped Topology

namespace SeeleyExtension

/-- A sequence of reals all of whose moments against the nodes `-2 ^ k` are `1`, the series of
the moments converging absolutely. -/
structure IsSeeleySeq (c : ℕ → ℝ) : Prop where
  /-- The series of the moments converge absolutely. -/
  summable : ∀ n : ℕ, Summable fun k : ℕ => |c k| * (2 : ℝ) ^ (k * n)
  /-- All the moments are `1`. -/
  tsum_eq : ∀ n : ℕ, ∑' k : ℕ, c k * (-(2 : ℝ) ^ k) ^ n = 1

/-- A sequence with Seeley's property is absolutely summable. -/
theorem IsSeeleySeq.summable_abs {c : ℕ → ℝ} (hc : IsSeeleySeq c) :
    Summable fun k : ℕ => |c k| := by
  simpa using hc.summable 0

/-- The sum of a sequence with Seeley's property is `1`. -/
theorem IsSeeleySeq.tsum_eq_one {c : ℕ → ℝ} (hc : IsSeeleySeq c) : ∑' k : ℕ, c k = 1 := by
  simpa using hc.tsum_eq 0

/-- If `c` has Seeley's property, so has the sequence `c k * (-2 ^ k)`: its moments are those
of `c`, shifted by one. -/
theorem IsSeeleySeq.shift {c : ℕ → ℝ} (hc : IsSeeleySeq c) :
    IsSeeleySeq fun k : ℕ => c k * (-(2 : ℝ) ^ k) := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · refine (hc.summable (n + 1)).congr fun k => ?_
    rw [abs_mul, abs_neg, abs_pow, abs_two, mul_assoc, ← pow_add, Nat.mul_succ, add_comm]
  · rw [← hc.tsum_eq (n + 1)]
    exact tsum_congr fun k => by rw [pow_succ']; ring

/-- The factor of the node `-2 ^ j` in the value at `1` of the Lagrange basis polynomial of
the node `-2 ^ k`. -/
noncomputable def seeleyFactor (k j : ℕ) : ℝ :=
  (1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k)

/-- The value at `1` of the Lagrange basis polynomial of the node `-2 ^ k` among the nodes
`-2 ^ j`, `j < N`. -/
noncomputable def seeleyPartial (k N : ℕ) : ℝ :=
  ∏ j ∈ (range N).erase k, seeleyFactor k j

/-- The product of the factors of the nodes below `-2 ^ k`. -/
noncomputable def seeleyHead (k : ℕ) : ℝ :=
  ∏ j ∈ range k, seeleyFactor k j

/-- The product of the factors of the first `M` nodes above `-2 ^ k`. -/
noncomputable def seeleyTail (k M : ℕ) : ℝ :=
  ∏ i ∈ range M, seeleyFactor k (k + 1 + i)

/-- The bound `∏ i < k, 2 * (1 / 2) ^ i` of the product of the factors of the nodes below
`-2 ^ k`. -/
noncomputable def seeleyBound (k : ℕ) : ℝ :=
  ∏ i ∈ range k, (2 * (1 / 2 : ℝ) ^ i)

/-- The moments of the Lagrange weights: the values at `1` of the Lagrange basis polynomials of
the nodes `-2 ^ k`, `k < N`, integrate the powers below `N` exactly. -/
theorem sum_seeleyPartial_mul_pow {n N : ℕ} (h : n < N) :
    ∑ k ∈ range N, seeleyPartial k N * (-(2 : ℝ) ^ k) ^ n = 1 := by
  classical
  have hinj : Set.InjOn (fun j : ℕ => -(2 : ℝ) ^ j) (range N : Set ℕ) := by
    intro a _ b _ hab
    exact pow_right_injective₀ (zero_lt_two' ℝ) (by norm_num) (neg_injective hab)
  have hdeg : ((Polynomial.X : Polynomial ℝ) ^ n).degree < #(range N) := by
    rw [Polynomial.degree_X_pow, card_range]
    exact_mod_cast h
  have key := Lagrange.eq_interpolate_of_eval_eq (r := fun i : ℕ => (-(2 : ℝ) ^ i) ^ n)
    hinj hdeg fun i _ => by rw [Polynomial.eval_pow, Polynomial.eval_X]
  have key' := congrArg (Polynomial.eval 1) key
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow] at key'
  rw [key']
  refine sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm, Lagrange.basis, Polynomial.eval_prod,
    seeleyPartial]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  rw [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, seeleyFactor, div_eq_inv_mul]
  congr 1
  · congr 1
    ring
  · ring

/-- Above `k`, the value of the `k`-th Lagrange weight is the product of the factors of the
nodes below and of the nodes above `-2 ^ k`. -/
theorem seeleyPartial_eq {k N : ℕ} (h : k < N) :
    seeleyPartial k N = seeleyHead k * seeleyTail k (N - (k + 1)) := by
  have hs : (range N).erase k = range k ∪ Ico (k + 1) N := by
    ext j
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hd : Disjoint (range k) (Ico (k + 1) N) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    simp only [mem_range, mem_Ico] at hj hj'
    exact hj.not_ge (Nat.le_of_succ_le hj'.1)
  rw [seeleyPartial, hs, prod_union hd, prod_Ico_eq_prod_range]
  rfl

/-- The basic estimate: `(1 + 2 ^ j) / (2 ^ (j + 1 + i) - 2 ^ j)` is at most `2 * (1 / 2) ^ i`,
and its denominator is positive. -/
theorem seeley_core (j i : ℕ) :
    0 < (2 : ℝ) ^ (j + 1 + i) - (2 : ℝ) ^ j ∧
      (1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ (j + 1 + i) - (2 : ℝ) ^ j) ≤
        2 * (1 / 2 : ℝ) ^ i := by
  have ha : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ one_le_two
  have hb : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ one_le_two
  have hc : (1 / 2 : ℝ) ^ i * (2 : ℝ) ^ i = 1 := by
    rw [← mul_pow]
    norm_num
  have hc0 : (0 : ℝ) < (1 / 2 : ℝ) ^ i := by positivity
  have hc1 : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have e : (2 : ℝ) ^ (j + 1 + i) = 2 * (2 : ℝ) ^ j * (2 : ℝ) ^ i := by ring
  have hpos : 0 < (2 : ℝ) ^ (j + 1 + i) - (2 : ℝ) ^ j := by
    rw [e]
    nlinarith
  refine ⟨hpos, ?_⟩
  rw [div_le_iff₀ hpos, e]
  have e' : 2 * (1 / 2 : ℝ) ^ i * (2 * (2 : ℝ) ^ j * (2 : ℝ) ^ i - (2 : ℝ) ^ j) =
      4 * (2 : ℝ) ^ j * ((1 / 2 : ℝ) ^ i * (2 : ℝ) ^ i) -
        2 * (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ i := by
    ring
  rw [e', hc]
  nlinarith

/-- A factor of a node above `-2 ^ k` lies between `1` and `1 + 2 * (1 / 2) ^ i`. -/
theorem seeleyFactor_above (k i : ℕ) :
    1 ≤ seeleyFactor k (k + 1 + i) ∧
      seeleyFactor k (k + 1 + i) ≤ 1 + 2 * (1 / 2 : ℝ) ^ i := by
  obtain ⟨hpos, hle⟩ := seeley_core k i
  have e : seeleyFactor k (k + 1 + i) =
      1 + (1 + (2 : ℝ) ^ k) / ((2 : ℝ) ^ (k + 1 + i) - (2 : ℝ) ^ k) := by
    rw [seeleyFactor]
    field_simp
    ring
  rw [e]
  refine ⟨?_, by linarith⟩
  have : 0 ≤ (1 + (2 : ℝ) ^ k) / ((2 : ℝ) ^ (k + 1 + i) - (2 : ℝ) ^ k) := by positivity
  linarith

/-- A factor of a node below `-2 ^ k` is at most `2 * (1 / 2) ^ (k - 1 - j)` in absolute
value. -/
theorem abs_seeleyFactor_below {k j : ℕ} (h : j < k) :
    |seeleyFactor k j| ≤ 2 * (1 / 2 : ℝ) ^ (k - 1 - j) := by
  obtain ⟨hpos, hle⟩ := seeley_core j (k - 1 - j)
  have hk : j + 1 + (k - 1 - j) = k := by omega
  rw [hk] at hpos hle
  have e : seeleyFactor k j = -((1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ k - (2 : ℝ) ^ j)) := by
    rw [seeleyFactor, ← neg_sub ((2 : ℝ) ^ k) ((2 : ℝ) ^ j), div_neg]
  have h0 : 0 ≤ (1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ k - (2 : ℝ) ^ j) := by positivity
  rw [e, abs_neg, abs_of_nonneg h0]
  exact hle

/-- The product of the factors of the nodes below `-2 ^ k` is bounded by `seeleyBound k`. -/
theorem abs_seeleyHead_le (k : ℕ) : |seeleyHead k| ≤ seeleyBound k := by
  rw [seeleyHead, abs_prod, seeleyBound,
    ← prod_range_reflect (fun i => 2 * (1 / 2 : ℝ) ^ i) k]
  exact prod_le_prod (fun j _ => abs_nonneg _) fun j hj =>
    abs_seeleyFactor_below (mem_range.1 hj)

/-- The products of the factors of the nodes above `-2 ^ k` are at least `1`. -/
theorem one_le_seeleyTail (k M : ℕ) : 1 ≤ seeleyTail k M := by
  rw [seeleyTail]
  calc (1 : ℝ) = ∏ _i ∈ range M, (1 : ℝ) := prod_const_one.symm
    _ ≤ ∏ i ∈ range M, seeleyFactor k (k + 1 + i) :=
      prod_le_prod (fun _ _ => zero_le_one) fun i _ => (seeleyFactor_above k i).1

/-- The products of the factors of the nodes above `-2 ^ k` are at most `exp 4`. -/
theorem seeleyTail_le (k M : ℕ) : seeleyTail k M ≤ Real.exp 4 := by
  rw [seeleyTail]
  calc ∏ i ∈ range M, seeleyFactor k (k + 1 + i)
      ≤ ∏ i ∈ range M, Real.exp (2 * (1 / 2 : ℝ) ^ i) :=
        prod_le_prod (fun i _ => zero_le_one.trans (seeleyFactor_above k i).1) fun i _ =>
          (seeleyFactor_above k i).2.trans (by
            have := Real.add_one_le_exp (2 * (1 / 2 : ℝ) ^ i)
            linarith)
    _ = Real.exp (∑ i ∈ range M, 2 * (1 / 2 : ℝ) ^ i) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp 4 := by
        rw [Real.exp_le_exp, ← mul_sum]
        have := sum_geometric_two_le M
        linarith

/-- The products of the factors of the nodes above `-2 ^ k` increase with the number of the
nodes. -/
theorem monotone_seeleyTail (k : ℕ) : Monotone (seeleyTail k) := by
  refine monotone_nat_of_le_succ fun M => ?_
  rw [seeleyTail, seeleyTail, prod_range_succ]
  exact le_mul_of_one_le_right (zero_le_one.trans (one_le_seeleyTail k M))
    (seeleyFactor_above k M).1

/-- The products of the factors of the nodes above `-2 ^ k` are bounded. -/
theorem bddAbove_range_seeleyTail (k : ℕ) : BddAbove (Set.range (seeleyTail k)) :=
  ⟨Real.exp 4, by
    rintro _ ⟨M, rfl⟩
    exact seeleyTail_le k M⟩

/-- The `k`-th term of Seeley's sequence: the limit of the values at `1` of the Lagrange basis
polynomials of the node `-2 ^ k`. -/
noncomputable def seeleySeq (k : ℕ) : ℝ :=
  seeleyHead k * ⨆ M, seeleyTail k M

/-- The Lagrange weights of the node `-2 ^ k` converge to the `k`-th term of Seeley's
sequence. -/
theorem tendsto_seeleyPartial (k : ℕ) :
    Tendsto (fun N => seeleyPartial k N) atTop (𝓝 (seeleySeq k)) := by
  have h1 : Tendsto (fun N => seeleyTail k (N - (k + 1))) atTop (𝓝 (⨆ M, seeleyTail k M)) :=
    (tendsto_atTop_ciSup (monotone_seeleyTail k) (bddAbove_range_seeleyTail k)).comp
      (tendsto_sub_atTop_nat (k + 1))
  refine (h1.const_mul (seeleyHead k)).congr' ?_
  filter_upwards [eventually_gt_atTop k] with N hN
  exact (seeleyPartial_eq hN).symm

/-- The Lagrange weights of the node `-2 ^ k`, among more than `k` nodes, are bounded by
`exp 4 * seeleyBound k`. -/
theorem abs_seeleyPartial_le {k N : ℕ} (h : k < N) :
    |seeleyPartial k N| ≤ Real.exp 4 * seeleyBound k := by
  rw [seeleyPartial_eq h, abs_mul, abs_of_nonneg (zero_le_one.trans (one_le_seeleyTail k _)),
    mul_comm]
  exact mul_le_mul (seeleyTail_le k _) (abs_seeleyHead_le k) (abs_nonneg _)
    (Real.exp_pos 4).le

/-- The terms of Seeley's sequence are bounded by `exp 4 * seeleyBound k`. -/
theorem abs_seeleySeq_le (k : ℕ) : |seeleySeq k| ≤ Real.exp 4 * seeleyBound k :=
  le_of_tendsto ((continuous_abs.tendsto _).comp (tendsto_seeleyPartial k)) <| by
    filter_upwards [eventually_gt_atTop k] with N hN
    exact abs_seeleyPartial_le hN

/-- The bounds of the terms of Seeley's sequence are nonnegative. -/
theorem seeleyBound_nonneg (k : ℕ) : 0 ≤ seeleyBound k :=
  prod_nonneg fun _ _ => by positivity

/-- The bounds of the terms of Seeley's sequence decay faster than every geometric sequence
grows. -/
theorem summable_seeleyBound (n : ℕ) :
    Summable fun k : ℕ => Real.exp 4 * seeleyBound k * (2 : ℝ) ^ (k * n) := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop (n + 2)] with k hk
  have h0 : ∀ m : ℕ, 0 ≤ Real.exp 4 * seeleyBound m * (2 : ℝ) ^ (m * n) := fun m =>
    mul_nonneg (mul_nonneg (Real.exp_pos 4).le (seeleyBound_nonneg m)) (by positivity)
  rw [Real.norm_of_nonneg (h0 _), Real.norm_of_nonneg (h0 _)]
  have e : Real.exp 4 * seeleyBound (k + 1) * (2 : ℝ) ^ ((k + 1) * n) =
      2 * (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ n *
        (Real.exp 4 * seeleyBound k * (2 : ℝ) ^ (k * n)) := by
    rw [seeleyBound, prod_range_succ, ← seeleyBound]
    ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (h0 k)
  have hk' : (2 : ℝ) ^ (n + 2) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ one_le_two hk
  have hc : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  have hc0 : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  have e2 : (2 : ℝ) ^ (n + 2) = 4 * (2 : ℝ) ^ n := by ring
  rw [e2] at hk'
  nlinarith

/-- The absolute value of a power of a node. -/
theorem abs_node_pow (k n : ℕ) : |(-(2 : ℝ) ^ k) ^ n| = (2 : ℝ) ^ (k * n) := by
  rw [abs_pow, abs_neg, abs_pow, abs_two, ← pow_mul]

/-- **Seeley's sequence exists**: a sequence all of whose moments against the nodes `-2 ^ k`
are `1`, with absolutely convergent moment series. -/
theorem exists_isSeeleySeq : ∃ c : ℕ → ℝ, IsSeeleySeq c := by
  refine ⟨seeleySeq, fun n => ?_, fun n => ?_⟩
  · refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (summable_seeleyBound n)
    exact mul_le_mul_of_nonneg_right (abs_seeleySeq_le k) (by positivity)
  · let F : ℕ → ℕ → ℝ := fun N k =>
      if k < N then seeleyPartial k N * (-(2 : ℝ) ^ k) ^ n else 0
    have hlim : Tendsto (fun N => ∑' k, F N k) atTop
        (𝓝 (∑' k, seeleySeq k * (-(2 : ℝ) ^ k) ^ n)) := by
      refine tendsto_tsum_of_dominated_convergence (summable_seeleyBound n) (fun k => ?_)
        (Eventually.of_forall fun N k => ?_)
      · refine ((tendsto_seeleyPartial k).mul_const _).congr' ?_
        filter_upwards [eventually_gt_atTop k] with N hN
        exact (if_pos hN).symm
      · by_cases hk : k < N
        · rw [show F N k = seeleyPartial k N * (-(2 : ℝ) ^ k) ^ n from if_pos hk,
            Real.norm_eq_abs, abs_mul, abs_node_pow]
          exact mul_le_mul_of_nonneg_right (abs_seeleyPartial_le hk) (by positivity)
        · rw [show F N k = 0 from if_neg hk, norm_zero]
          exact mul_nonneg (mul_nonneg (Real.exp_pos 4).le (seeleyBound_nonneg k))
            (by positivity)
    have hone : ∀ᶠ N in atTop, ∑' k, F N k = 1 := by
      filter_upwards [eventually_gt_atTop n] with N hN
      rw [tsum_eq_sum (s := range N) fun k hk => if_neg (by simpa using hk)]
      rw [← sum_seeleyPartial_mul_pow hN]
      exact sum_congr rfl fun k hk => if_pos (mem_range.1 hk)
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hone.mono fun N h => h.symm))

end SeeleyExtension
