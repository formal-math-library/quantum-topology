import Canon.KZ.Associator
import Canon.Lemmas.KZAssociator.ModelAsymptotic
import Canon.Lemmas.KZAssociator.Solutions
import Canon.NumberTheory.MultipleZeta.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Order.Fin.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The coefficients of the associator at the convergent words

A word in the letters `A` and `B` that begins with `A` and ends in `B` is a product of blocks
`A ⋯ A B ⋯ B`.  Its coefficient in the Knizhnik–Zamolodchikov associator is up to sign the multiple
zeta value whose exponents are read off from the lengths of the blocks.

The coefficient of the solution normalised at `0` is a power series whose coefficients are got by
partial sums and divisions, one for each letter (`wordSum`).  A multiple zeta value, summed first
over the tuples with a given largest entry, is the sum of the same sequence (`lastSum`).  At the
other singular point the power series tends to the coefficient of the associator.

## Main results

* `Checks.KZCoefficients.tsum_lastSum_reverse`: the sum of the sequence is the multiple zeta
  value.
* `Checks.KZCoefficients.hasSum_wordSum`: the coefficient of the associator is up to sign the sum
  of the coefficients of the power series.
* `Checks.KZCoefficients.wordSum_blockWord`: these are the terms of the multiple zeta value.
-/

namespace Checks.KZCoefficients

section NestedSums

open Finset
open scoped ENNReal

/-- The part of the series of a multiple zeta value that belongs to the largest summation index
`n`; the exponents are listed from the one of the largest index downwards. -/
noncomputable def lastSum : List ℕ → ℕ → ℝ≥0∞
  | [], n => if n = 0 then 1 else 0
  | a :: t, n => ((n : ℝ≥0∞) ^ a)⁻¹ * ∑ m ∈ range n, lastSum t m

/-- The increasing tuples of positive integers below a bound. -/
def IsBelow {k : ℕ} (N : ℕ∞) (e : Fin k → ℕ) : Prop :=
  StrictMono e ∧ ∀ i, 0 < e i ∧ (e i : ℕ∞) < N

/-- A tuple is increasing and below a bound when its last entry is positive and below the bound
and the others are increasing and below the last one. -/
theorem isBelow_snoc {k : ℕ} {N : ℕ∞} (n : ℕ) (e : Fin k → ℕ) :
    IsBelow N (Fin.snoc (α := fun _ => ℕ) e n) ↔ (0 < n ∧ (n : ℕ∞) < N) ∧ IsBelow n e := by
  constructor
  · rintro ⟨h1, h2⟩
    have hl := h2 (Fin.last k)
    rw [Fin.snoc_last] at hl
    refine ⟨hl, fun i j hij => ?_, fun i => ?_⟩
    · have h := h1 (Fin.castSucc_lt_castSucc_iff.2 hij)
      rwa [Fin.snoc_castSucc, Fin.snoc_castSucc] at h
    · have h := h1 (Fin.castSucc_lt_last i)
      have h' := (h2 i.castSucc).1
      rw [Fin.snoc_castSucc] at h'
      rw [Fin.snoc_castSucc, Fin.snoc_last] at h
      exact ⟨h', Nat.cast_lt.2 h⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · induction j using Fin.lastCases with
      | last =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (lt_irrefl _)
        | cast i =>
          rw [Fin.snoc_castSucc, Fin.snoc_last]
          exact Nat.cast_lt.1 (h2 i).2
      | cast j =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (not_lt.2 (Fin.castSucc_lt_last j).le)
        | cast i =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact h1 (Fin.castSucc_lt_castSucc_iff.1 hij)
    · induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        exact h0
      | cast i =>
        rw [Fin.snoc_castSucc]
        exact ⟨(h2 i).1, (h2 i).2.trans h0.2⟩

open Classical in
/-- The sum of the products of inverse powers over the increasing tuples of positive integers
below a bound. -/
noncomputable def tupleSum {k : ℕ} (σ : Fin k → ℕ) (N : ℕ∞) : ℝ≥0∞ :=
  ∑' e : Fin k → ℕ, if IsBelow N e then ∏ i, ((e i : ℝ≥0∞) ^ σ i)⁻¹ else 0

/-- There is one empty tuple. -/
theorem tupleSum_zero (σ : Fin 0 → ℕ) (N : ℕ∞) : tupleSum σ N = 1 := by
  rw [tupleSum, tsum_eq_single default fun e he => absurd (Subsingleton.elim e default) he,
    if_pos ⟨fun i => i.elim0, fun i => i.elim0⟩, univ_eq_empty, prod_empty]

/-- The sum over the tuples is a sum over the largest entry. -/
theorem tupleSum_succ {k : ℕ} (σ : Fin (k + 1) → ℕ) (N : ℕ∞) :
    tupleSum σ N = ∑' n : ℕ, if 0 < n ∧ (n : ℕ∞) < N then
      ((n : ℝ≥0∞) ^ σ (Fin.last k))⁻¹ * tupleSum (fun i => σ i.castSucc) n else 0 := by
  classical
  rw [tupleSum, ← (Fin.snocEquiv fun _ => ℕ).tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun n => ?_
  split_ifs with h
  · rw [tupleSum, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun e => ?_
    change (if IsBelow N (Fin.snoc (α := fun _ => ℕ) e n) then _ else _) = _
    by_cases he : IsBelow (n : ℕ∞) e
    · rw [if_pos ((isBelow_snoc n e).2 ⟨h, he⟩), if_pos he, Fin.prod_univ_castSucc, mul_comm]
      simp
    · rw [if_neg fun h' => he ((isBelow_snoc n e).1 h').2, if_neg he, mul_zero]
  · refine ENNReal.tsum_eq_zero.2 fun e => if_neg fun h' => h ((isBelow_snoc n e).1 h').1

/-- The sum over the tuples below a positive bound is the sum of the sequence `lastSum` below
the bound. -/
theorem tupleSum_eq {k : ℕ} (σ : Fin k → ℕ) (N : ℕ∞) (hN : 0 < N) :
    tupleSum σ N = ∑' n : ℕ, if (n : ℕ∞) < N then lastSum (List.ofFn σ).reverse n else 0 := by
  induction k generalizing N with
  | zero =>
    rw [tupleSum_zero, tsum_eq_single 0, if_pos (by exact_mod_cast hN)]
    · simp [lastSum]
    · intro n hn
      simp [lastSum, hn]
  | succ k ih =>
    rw [tupleSum_succ]
    refine tsum_congr fun n => ?_
    have hl : (List.ofFn σ).reverse =
        σ (Fin.last k) :: (List.ofFn fun i : Fin k => σ i.castSucc).reverse := by
      rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]
      rfl
    rw [hl, lastSum]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · by_cases h : (n : ℕ∞) < N
      · rw [if_pos ⟨hn, h⟩, if_pos h, ih _ _ (by exact_mod_cast hn)]
        congr 1
        rw [tsum_eq_sum (s := range n)]
        · exact sum_congr rfl fun m hm => if_pos (Nat.cast_lt.2 (mem_range.1 hm))
        · exact fun m hm => if_neg fun h' => hm (mem_range.2 (Nat.cast_lt.1 h'))
      · rw [if_neg fun h' => h h'.2, if_neg h]

/-- The sum over all tuples is the sum over the increasing families of positive integers. -/
theorem tsum_orderEmbedding {k : ℕ} (σ : Fin k → ℕ) :
    ∑' e : Fin k ↪o ℕ+, ∏ i, (((e i : ℕ) : ℝ≥0∞) ^ σ i)⁻¹ = tupleSum σ ⊤ := by
  classical
  have hinj : Function.Injective fun (e : Fin k ↪o ℕ+) (i : Fin k) => ((e i : ℕ+) : ℕ) :=
    fun e e' h => DFunLike.ext _ _ fun i => PNat.coe_injective (congrFun h i)
  rw [tupleSum, ← hinj.tsum_eq]
  · refine tsum_congr fun e => (if_pos ⟨fun i j hij => ?_, fun i => ⟨(e i).pos, ?_⟩⟩).symm
    · exact e.strictMono hij
    · exact WithTop.coe_lt_top _
  · intro e he
    rw [Function.mem_support] at he
    have h : IsBelow ⊤ e := by
      by_contra h
      exact he (if_neg h)
    exact ⟨OrderEmbedding.ofStrictMono (fun i => (⟨e i, (h.2 i).1⟩ : ℕ+)) fun i j hij => h.1 hij,
      rfl⟩

/-- The members of the sequence `lastSum` are finite. -/
theorem lastSum_ne_top (t : List ℕ) (n : ℕ) : lastSum t n ≠ ⊤ := by
  induction t generalizing n with
  | nil =>
    rw [lastSum]
    split_ifs
    · exact ENNReal.one_ne_top
    · exact ENNReal.zero_ne_top
  | cons a t ih =>
    rw [lastSum]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (pow_ne_zero _ ?_))
        (ENNReal.sum_ne_top.2 fun m _ => ih m)
      exact_mod_cast hn.ne'

/-- A multiple zeta value is the sum of the sequence `lastSum`. -/
theorem tsum_lastSum_reverse (s : List ℕ) :
    ∑' n : ℕ, (lastSum s.reverse n).toReal = multipleZeta s := by
  have h1 := tupleSum_eq (fun i : Fin s.length => s[i]) ⊤ (by simp)
  have h2 : List.ofFn (fun i : Fin s.length => s[i]) = s := List.ofFn_getElem
  rw [← tsum_orderEmbedding, h2] at h1
  have h3 := congrArg ENNReal.toReal h1
  rw [ENNReal.tsum_toReal_eq, ENNReal.tsum_toReal_eq] at h3
  · rw [multipleZeta]
    refine Eq.trans (tsum_congr fun n => ?_) (h3.symm.trans (tsum_congr fun e => ?_))
    · exact congrArg ENNReal.toReal (if_pos (ENat.natCast_lt_top n)).symm
    · rw [ENNReal.toReal_prod]
      refine prod_congr rfl fun i _ => ?_
      rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast]
  · intro n
    split_ifs
    · exact lastSum_ne_top _ _
    · exact ENNReal.zero_ne_top
  · intro e
    refine ENNReal.prod_ne_top fun i _ => ENNReal.inv_ne_top.2 (pow_ne_zero _ ?_)
    exact_mod_cast (e i).pos.ne'

end NestedSums

section Words

open Finset KZAssociator

/-- The coefficients, up to sign, of the power series at a word in the letters `A = 0` and
`B = 1`: a first letter `A` divides by the index, a first letter `B` also takes partial sums. -/
noncomputable def wordSum : List (Fin 2) → ℕ → ℝ
  | [], n => if n = 0 then 1 else 0
  | x :: w, n => (n : ℝ)⁻¹ * if x = 0 then wordSum w n else ∑ m ∈ range n, wordSum w m

/-- The coefficients of a letter. -/
theorem repr_letter (x : Fin 2) (w : List (Fin 2)) :
    (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).repr (letter x : FreeAlgebra ℂ (Fin 2))
      (FreeMonoid.ofList w) = if w = [x] then 1 else 0 := by
  classical
  have h : (letter x : FreeAlgebra ℂ (Fin 2)) =
      FreeAlgebra.basisFreeMonoid ℂ (Fin 2) (FreeMonoid.of x) := by
    rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_eval_of]
    rfl
  rw [h, Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr ⟨fun e => e.symm, fun e => e.symm⟩ rfl rfl

/-- The coefficients of the product of a letter with a series. -/
theorem repr_letter_mul (x y : Fin 2) (w : List (Fin 2)) (c : FreeAlgebra ℂ (Fin 2)) :
    (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).repr ((letter x : FreeAlgebra ℂ (Fin 2)) * c)
      (FreeMonoid.ofList (y :: w)) =
      if y = x then (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).repr c (FreeMonoid.ofList w)
        else 0 := by
  rw [FreeAlgebra.repr_mul_of_mem_gradedPart (letter x).2]
  change (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).repr (letter x : FreeAlgebra ℂ (Fin 2))
    (FreeMonoid.ofList [y]) * (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).repr c
      (FreeMonoid.ofList w) = _
  rw [repr_letter]
  by_cases h : y = x
  · rw [if_pos (by rw [h]), if_pos h, one_mul]
  · rw [if_neg (by simpa using h), if_neg h, zero_mul]

/-- A product with the letter `A` on the right has no words that end in `B`. -/
theorem repr_mul_letter_zero {d : ℕ} {c : FreeAlgebra ℂ (Fin 2)}
    (hc : c ∈ FreeAlgebra.gradedPart ℂ (Fin 2) d) {w : List (Fin 2)} (hw : w.length = d + 1)
    (h : w.getLast? = some 1) :
    (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).repr (c * (letter (0 : Fin 2) : FreeAlgebra ℂ (Fin 2)))
      (FreeMonoid.ofList w) = 0 := by
  rw [FreeAlgebra.repr_mul_of_mem_gradedPart hc]
  change _ * (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).repr (letter (0 : Fin 2) :
    FreeAlgebra ℂ (Fin 2)) (FreeMonoid.ofList (w.drop d)) = 0
  rw [repr_letter, if_neg, mul_zero]
  intro h0
  have h1 : (w.drop d).getLast? = some 1 := by
    rw [List.getLast?_drop, if_neg (by omega), h]
  rw [h0] at h1
  simp at h1

/-- The coefficients of the power series factor of the solution normalised at `0`, at a word that
is empty or ends in `B`. -/
theorem repr_coef (w : List (Fin 2)) (hw : w = [] ∨ w.getLast? = some 1) (n : ℕ) :
    (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).repr
      (coef (letter (0 : Fin 2)) (fun _ => -letter 1) w.length n) (FreeMonoid.ofList w) =
      (-1) ^ w.count 1 * (wordSum w n : ℂ) := by
  classical
  induction w generalizing n with
  | nil =>
    have h1 : (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).repr 1 (FreeMonoid.ofList []) = 1 := by
      have h : (1 : FreeAlgebra ℂ (Fin 2)) = FreeAlgebra.basisFreeMonoid ℂ (Fin 2) 1 := by
        rw [FreeAlgebra.basisFreeMonoid_apply, map_one]
      rw [h, Module.Basis.repr_self]
      exact Finsupp.single_eq_same
    rcases n with _ | n
    · rw [List.length_nil, coef_zero_zero, h1, wordSum]
      simp
    · rw [List.length_nil, coef_zero_succ, wordSum]
      simp
  | cons x w ih =>
    have hlast : (x :: w).getLast? = some 1 := hw.resolve_left (List.cons_ne_nil _ _)
    have hw' : w = [] ∨ w.getLast? = some 1 := by
      rcases w with _ | ⟨y, w⟩
      · exact Or.inl rfl
      · exact Or.inr (by rwa [List.getLast?_cons_cons] at hlast)
    rcases n with _ | n
    · rw [List.length_cons, coef_succ_zero, wordSum]
      simp
    · rw [List.length_cons, coef_succ_succ, map_smul, map_add, map_sub, map_sum,
        Finsupp.smul_apply, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.finsetSum_apply,
        repr_letter_mul, repr_mul_letter_zero (coef_mem _ _ _ _) rfl hlast, ih hw', sub_zero]
      have h2 : ∀ p ∈ antidiagonal n, (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).repr
          (((-letter 1 : FreeAlgebra.gradedPart ℂ (Fin 2) 1) : FreeAlgebra ℂ (Fin 2)) *
            coef (letter (0 : Fin 2)) (fun _ => -letter 1) w.length p.2)
          (FreeMonoid.ofList (x :: w)) =
          if x = 1 then -((-1) ^ w.count 1 * (wordSum w p.2 : ℂ)) else 0 := by
        intro p _
        rw [Submodule.coe_neg, neg_mul, map_neg, Finsupp.neg_apply, repr_letter_mul, ih hw']
        split_ifs
        · rfl
        · exact neg_zero
      rw [sum_congr rfl h2, wordSum]
      fin_cases x
      · simp
        ring
      · have h3 : ∑ p ∈ antidiagonal n, (-1) ^ w.count 1 * (wordSum w p.2 : ℂ) =
            (-1) ^ w.count 1 * ∑ m ∈ range (n + 1), (wordSum w m : ℂ) := by
          rw [← Finset.Nat.sum_antidiagonal_swap, mul_sum]
          exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
            (fun p => (-1) ^ w.count 1 * (wordSum w p.1 : ℂ)) n
        simp only [Fin.mk_one, Fin.isValue, one_ne_zero, if_false, if_true, zero_add,
          sum_neg_distrib, smul_eq_mul, Nat.cast_add, Nat.cast_one, Complex.ofReal_mul,
          Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
          Complex.ofReal_sum, List.count_cons_self, h3, pow_succ]
        ring

end Words

section Limit

open Finset Filter Topology KZAssociator

/-- A power series with nonnegative coefficients that has a limit at the end `1` of its interval
of convergence converges there, to this limit. -/
theorem hasSum_of_tendsto {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {l : ℝ}
    (hs : ∀ t : ℝ, 0 < t → t < 1 → Summable fun n => f n * t ^ n)
    (h : Tendsto (fun ε : ℝ => ∑' n, f n * (1 - ε) ^ n) (𝓝[>] 0) (𝓝 l)) : HasSum f l := by
  have hle : ∀ u : Finset ℕ, ∑ n ∈ u, f n ≤ l := by
    intro u
    have h1 : Tendsto (fun ε : ℝ => ∑ n ∈ u, f n * (1 - ε) ^ n) (𝓝[>] 0) (𝓝 (∑ n ∈ u, f n)) := by
      have h2 : Continuous fun ε : ℝ => ∑ n ∈ u, f n * (1 - ε) ^ n := by fun_prop
      have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using h3
    refine le_of_tendsto_of_tendsto h1 h ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    exact (hs (1 - ε) (by linarith [hε.2]) (by linarith [hε.1])).sum_le_tsum u fun n _ =>
      mul_nonneg (hf n) (pow_nonneg (by linarith [hε.2]) n)
  have hsum : Summable f := summable_of_sum_le hf hle
  have h1 := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hsum.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 : Continuous fun ε : ℝ => 1 - ε := by fun_prop
      have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using h4
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : (0 : ℝ) < ε := hε
      simpa using hε'
  have h3 := tendsto_nhds_unique (h1.comp h2) h
  rw [← h3]
  exact hsum.hasSum

/-- The coefficients of the power series are nonnegative. -/
theorem wordSum_nonneg (w : List (Fin 2)) (n : ℕ) : 0 ≤ wordSum w n := by
  induction w generalizing n with
  | nil =>
    rw [wordSum]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  | cons x w ih =>
    rw [wordSum]
    refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) ?_
    split_ifs
    · exact ih n
    · exact sum_nonneg fun m _ => ih m

/-- Multiplication by an exponential of `A` on the right does not change the coefficients at the
words that end in `B`. -/
theorem repr_component_mul_expS (S : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) (c : ℂ)
    {w : List (Fin 2)} (h : w.getLast? = some 1) :
    (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).repr
      (GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) w.length
        (S * expS (letter 0) c)) (FreeMonoid.ofList w) =
    (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).repr
      (GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) w.length S)
        (FreeMonoid.ofList w) := by
  rw [GradedCompletion.component_mul, map_sum, Finsupp.finsetSum_apply,
    sum_eq_single (w.length, 0)]
  · rw [component_zero_expS, mul_one]
  · intro p hp hne
    have hsum : p.1 + p.2 = w.length := mem_antidiagonal.1 hp
    obtain ⟨j, hj⟩ : ∃ j, p.2 = j + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h0 => hne (Prod.ext ?_ h0)
      simpa [h0] using hsum
    rw [component_expS, mul_smul_comm, map_smul, Finsupp.smul_apply, hj,
      pow_succ (letter (0 : Fin 2) : FreeAlgebra ℂ (Fin 2)), ← mul_assoc,
      repr_mul_letter_zero (d := p.1 + j) _ (by omega) h, smul_zero]
    exact SetLike.mul_mem_graded (GradedCompletion.component_mem _ _) (pow_mem_graded_one _ _)
  · intro h0
    exact absurd (mem_antidiagonal.2 (add_zero _)) h0

/-- Multiplication by an exponential of `B` on the left does not change the coefficients at the
words that begin with `A`. -/
theorem repr_component_expS_mul (S : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) (c : ℂ)
    (w : List (Fin 2)) :
    (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).repr
      (GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) (w.length + 1)
        (expS (letter 1) c * S)) (FreeMonoid.ofList (0 :: w)) =
    (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).repr
      (GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) (w.length + 1) S)
        (FreeMonoid.ofList (0 :: w)) := by
  rw [GradedCompletion.component_mul, map_sum, Finsupp.finsetSum_apply,
    sum_eq_single (0, w.length + 1)]
  · rw [component_zero_expS, one_mul]
  · intro p hp hne
    have hsum : p.1 + p.2 = w.length + 1 := mem_antidiagonal.1 hp
    obtain ⟨j, hj⟩ : ∃ j, p.1 = j + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h0 => hne (Prod.ext h0 ?_)
      simpa [h0] using hsum
    rw [component_expS, smul_mul_assoc, map_smul, Finsupp.smul_apply, hj,
      pow_succ' (letter (1 : Fin 2) : FreeAlgebra ℂ (Fin 2)), mul_assoc, repr_letter_mul,
      if_neg (by decide), smul_zero]
  · intro h0
    exact absurd (mem_antidiagonal.2 (zero_add _)) h0

/-- **The coefficients of the associator at the convergent words.**  At a word that begins with
`A` and ends in `B` the series of the coefficients of the solution normalised at `0` converges, and
its sum is up to sign the coefficient of the associator. -/
theorem hasSum_wordSum {w : List (Fin 2)} (h : (0 :: w).getLast? = some 1) :
    ∃ l : ℝ, HasSum (wordSum (0 :: w)) l ∧
      (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).repr
        (GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) (w.length + 1)
          (kzPhi (letter 0) (letter 1))) (FreeMonoid.ofList (0 :: w)) =
        (-1) ^ w.count 1 * (l : ℂ) := by
  set κ := (FreeAlgebra.basisFreeMonoid ℂ (Fin 2)).coord (FreeMonoid.ofList (0 :: w)) with hκ
  set φ := κ (GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) (w.length + 1)
    (kzPhi (letter 0) (letter 1))) with hφ
  -- the power series of the solution normalised at `0`
  have hco : ∀ n, κ (coef (letter (0 : Fin 2)) (fun _ => -letter 1) (w.length + 1) n) =
      (-1) ^ w.count 1 * (wordSum (0 :: w) n : ℂ) := fun n => by
    have h1 := repr_coef (0 :: w) (Or.inr h) n
    rwa [List.count_cons_of_ne (by decide)] at h1
  have hconv := wConv_coef (letter (0 : Fin 2)) (wConv_const_neg (letter (1 : Fin 2)))
    (w.length + 1)
  have hsummable : ∀ t : ℝ, 0 < t → t < 1 → Summable fun n => wordSum (0 :: w) n * t ^ n := by
    intro t ht0 ht1
    have h1 := (hconv κ).summable_norm (z := t) (by
      rwa [Complex.norm_real, Real.norm_of_nonneg ht0.le])
    refine (summable_congr fun n => ?_).1 h1
    rw [hco, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht0.le,
      Real.norm_of_nonneg (wordSum_nonneg _ _)]
  have h0 : ∀ t : ℝ, 0 < t → t < 1 →
      κ (GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) (w.length + 1)
        (kzG0 (letter 0) (letter 1) t)) =
      (-1) ^ w.count 1 * ((∑' n, wordSum (0 :: w) n * t ^ n : ℝ) : ℂ) := by
    intro t ht0 ht1
    have h1 := repr_component_mul_expS (solP (letter (0 : Fin 2)) (fun _ => -letter 1) t)
      (Complex.log t) h
    rw [component_solP] at h1
    refine h1.trans ?_
    have h2 := apply_psum (FreeAlgebra.gradedPart ℂ (Fin 2) (w.length + 1)) (coef_mem _ _ _)
      hconv (z := t) (by rwa [Complex.norm_real, Real.norm_of_nonneg ht0.le]) κ
    refine h2.trans ?_
    rw [Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [hco, Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]
  -- the limit at the singular point `1`
  have hu : (fun ε : ℝ => (ε : ℂ)) ∈ negligible := by
    refine mem_negligible_of_le (α := 1) (C := 1) one_pos ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : (0 : ℝ) < ε := hε
    rw [Complex.norm_real, Real.norm_of_nonneg hε'.le, Real.rpow_one, one_mul]
  have hlog : (fun ε : ℝ => Complex.log (ε : ℂ)) ∈ tempered := by
    refine mem_tempered_congr log_mem_tempered ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : (0 : ℝ) < ε := hε
    exact (Complex.ofReal_log hε'.le).symm
  have h1 : Tendsto (fun ε : ℝ => κ (GradedCompletion.component
      (FreeAlgebra.gradedPart ℂ (Fin 2)) (w.length + 1)
        (kzG0 (letter 0) (letter 1) ((1 - ε : ℝ) : ℂ)))) (𝓝[>] 0) (𝓝 φ) := by
    have h2 := IsNegligible.tendsto_apply
      ((asympEq_kzG1 (letter (0 : Fin 2)) (letter 1) hu hlog).mul_const
        (kzPhi (letter 0) (letter 1))) LinearMap.id κ (w.length + 1)
    have h3 := h2.add_const φ
    rw [zero_add] at h3
    refine h3.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    have h4 := kzG0_eq_kzG1_mul_kzPhi (letter (0 : Fin 2)) (letter 1)
      (ofReal_mem_lens (t := 1 - ε) (by linarith [hε.2]) (by linarith [hε.1]))
    have h5 := repr_component_expS_mul (kzPhi (letter (0 : Fin 2)) (letter 1))
      (Complex.log (ε : ℂ)) w
    rw [h4, LinearMap.id_apply, map_sub, map_sub, Complex.ofReal_sub, Complex.ofReal_one]
    rw [sub_add_eq_add_sub, add_sub_assoc, hφ]
    refine add_eq_left.2 (sub_eq_zero.2 h5.symm)
  -- the two together
  have h2 : Tendsto (fun ε : ℝ => ((∑' n, wordSum (0 :: w) n * (1 - ε) ^ n : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 ((-1) ^ w.count 1 * φ)) := by
    refine (h1.const_mul ((-1) ^ w.count 1)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    rw [h0 (1 - ε) (by linarith [hε.2]) (by linarith [hε.1]), ← mul_assoc, ← mul_pow]
    norm_num
  have h3 : Tendsto (fun ε : ℝ => ∑' n, wordSum (0 :: w) n * (1 - ε) ^ n) (𝓝[>] 0)
      (𝓝 ((-1) ^ w.count 1 * φ).re) := by
    have h4 := (Complex.continuous_re.tendsto _).comp h2
    exact h4
  have h4 : ((-1) ^ w.count 1 * φ).im = 0 := by
    have h5 := (Complex.continuous_im.tendsto _).comp h2
    refine tendsto_nhds_unique h5 ?_
    simp only [Function.comp_def, Complex.ofReal_im]
    exact tendsto_const_nhds
  refine ⟨_, hasSum_of_tendsto (wordSum_nonneg _) hsummable h3, ?_⟩
  have h5 : (((-1) ^ w.count 1 * φ).re : ℂ) = (-1) ^ w.count 1 * φ := Complex.ext rfl h4.symm
  change φ = _
  rw [h5, ← mul_assoc, ← mul_pow]
  norm_num

end Limit

section Convergent

open Finset KZAssociator

/-- The word with blocks of the given lengths, in the letters `A = 0` and `B = 1`. -/
def blockWord (L : List (ℕ × ℕ)) : List (Fin 2) :=
  (L.map fun x => List.replicate x.1 0 ++ List.replicate x.2 1).flatten

/-- The exponents of the multiple zeta value that belongs to a word with blocks of the given
lengths. -/
def blockIndex (L : List (ℕ × ℕ)) : List ℕ :=
  (L.map fun x => List.replicate (x.2 - 1) 1 ++ [x.1 + 1]).reverse.flatten

/-- A real number of the sequence `lastSum`, from the shorter index. -/
theorem toReal_lastSum_cons (a : ℕ) (t : List ℕ) (n : ℕ) :
    (lastSum (a :: t) n).toReal = ((n : ℝ) ^ a)⁻¹ * ∑ m ∈ range n, (lastSum t m).toReal := by
  rw [lastSum, ENNReal.toReal_mul, ENNReal.toReal_sum fun m _ => lastSum_ne_top t m,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast]

/-- The letters `A ⋯ A B` divide by a power of the index after a partial sum. -/
theorem wordSum_replicate_append (a : ℕ) (w : List (Fin 2)) (n : ℕ) :
    wordSum (List.replicate a 0 ++ 1 :: w) n =
      ((n : ℝ) ^ (a + 1))⁻¹ * ∑ m ∈ range n, wordSum w m := by
  induction a with
  | zero => simp [wordSum]
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append, wordSum, if_pos rfl, ih, ← mul_assoc, ← mul_inv,
      ← pow_succ']

/-- The coefficients of the power series at a word with nonempty blocks are the numbers whose sum is
the multiple zeta value. -/
theorem wordSum_blockWord (L : List (ℕ × ℕ)) (hL : ∀ x ∈ L, 0 < x.1 ∧ 0 < x.2) (n : ℕ) :
    wordSum (blockWord L) n = (lastSum (blockIndex L).reverse n).toReal := by
  have hrev : (blockIndex L).reverse =
      (L.map fun x => (x.1 + 1) :: List.replicate (x.2 - 1) 1).flatten := by
    rw [blockIndex, List.reverse_flatten, List.map_reverse, List.reverse_reverse, List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    simp
  rw [hrev]
  clear hrev
  have hstep : ∀ (a : ℕ) (w : List (Fin 2)) (t : List ℕ),
      (∀ n, wordSum w n = (lastSum t n).toReal) → ∀ n,
      wordSum (List.replicate a 0 ++ 1 :: w) n = (lastSum ((a + 1) :: t) n).toReal := by
    intro a w t h n
    rw [wordSum_replicate_append, toReal_lastSum_cons]
    simp only [h]
  have hones : ∀ (k : ℕ) (w : List (Fin 2)) (t : List ℕ),
      (∀ n, wordSum w n = (lastSum t n).toReal) → ∀ n,
      wordSum (List.replicate k 1 ++ w) n = (lastSum (List.replicate k 1 ++ t) n).toReal := by
    intro k w t h
    induction k with
    | zero => exact h
    | succ k ih => exact hstep 0 _ _ ih
  induction L generalizing n with
  | nil =>
    simp only [blockWord, List.map_nil, List.flatten_nil, wordSum, lastSum]
    split_ifs <;> simp
  | cons x L ih =>
    have hx := hL x (List.mem_cons_self ..)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hx.2.ne'
    have h1 := hstep x.1 _ _ (hones k _ _ (ih fun y hy => hL y (List.mem_cons_of_mem x hy))) n
    have h2 : blockWord (x :: L) =
        List.replicate x.1 0 ++ 1 :: (List.replicate k 1 ++ blockWord L) := by
      rw [blockWord, List.map_cons, List.flatten_cons, hk, List.replicate_succ]
      simp [blockWord]
    rw [h2, h1, List.map_cons, List.flatten_cons, hk]
    rfl

/-- The number of letters `B` in a word with blocks of the given lengths. -/
theorem count_blockWord (L : List (ℕ × ℕ)) :
    (blockWord L).count 1 = (L.map Prod.snd).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have h : blockWord (x :: L) =
        (List.replicate x.1 0 ++ List.replicate x.2 1) ++ blockWord L := by
      rw [blockWord, List.map_cons, List.flatten_cons]
      rfl
    rw [h, List.count_append, List.count_append, ih, List.map_cons, List.sum_cons]
    simp [List.count_replicate]

end Convergent

end Checks.KZCoefficients
