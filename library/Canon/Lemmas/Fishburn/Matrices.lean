import Canon.Lemmas.Fishburn.Series
import Mathlib.Algebra.Order.Antidiag.Finsupp

/-!
# Counting Fishburn matrices

A Fishburn matrix is an upper triangular matrix of natural numbers without a zero row or a zero
column. Inclusion and exclusion over the rows and columns, and the removal of the top row, show
that the matrices with entry sum `n` are counted by the coefficient of `t ^ n` in
`∑ ∏ (1 - (1 - t) ^ i)`.

* `Fishburn.fishburnMatrices`: the Fishburn matrices of a given size and entry sum.
* `Fishburn.sum_card_fishburnMatrices`: the count.
-/

namespace Fishburn

open Finset PowerSeries

variable {k : ℕ}

/-- The places `(i, j)`, `i ≤ j`, of an upper triangular matrix. -/
def upperCells (k : ℕ) : Finset (Fin k × Fin k) :=
  univ.filter fun p => p.1 ≤ p.2

/-- The upper triangular `k`-by-`k` matrices of natural numbers with entry sum `n` and without
a zero row or a zero column. -/
def fishburnMatrices (k n : ℕ) : Finset (Fin k × Fin k →₀ ℕ) :=
  ((upperCells k).finsuppAntidiag n).filter fun M =>
    (∀ i, ∃ j, M (i, j) ≠ 0) ∧ ∀ j, ∃ i, M (i, j) ≠ 0

/-- The number of kept columns among those at or right of the column `i`. -/
def keptFrom (e : Fin k → Bool) (i : Fin k) : ℕ :=
  ∑ j, if i ≤ j then (if e j then 1 else 0) else 0

/-- The number of kept columns. -/
def kept (e : Fin k → Bool) : ℕ := ∑ j, if e j then 1 else 0

/-- The signed series of the matrices without a zero row whose entries lie in kept columns. -/
noncomputable def colTerm (e : Fin k → Bool) : ℤ⟦X⟧ :=
  (∏ j, if e j then 1 else -1) * ∏ i, (geomSeries ^ keptFrom e i - 1)

/-- The number of matrices on a set of places with entry sum `n` is a coefficient of a power of
`1 / (1 - t)`. -/
theorem card_finsuppAntidiag_eq_coeff {ι : Type*} [DecidableEq ι] (s : Finset ι) (n : ℕ) :
    ((s.finsuppAntidiag n).card : ℤ) = coeff n (geomSeries ^ s.card) := by
  rw [← prod_const, coeff_prod]
  simp [geomSeries]

/-- Inclusion and exclusion for a property that every index has. -/
theorem ite_forall_not_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → Prop)
    [DecidablePred p] :
    (if ∀ i, ¬p i then (1 : ℤ) else 0) =
      ∑ t ∈ (univ : Finset ι).powerset, (-1) ^ t.card * (if ∀ i ∈ t, p i then 1 else 0) := by
  calc (if ∀ i, ¬p i then (1 : ℤ) else 0) = ∏ i, (-(if p i then (1 : ℤ) else 0) + 1) := by
        split_ifs with h
        · exact (prod_eq_one fun i _ => by simp [h i]).symm
        · push Not at h
          obtain ⟨i, hi⟩ := h
          exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm
    _ = _ := by
        rw [prod_add]
        refine sum_congr rfl fun t _ => ?_
        simp_rw [prod_const_one, mul_one, prod_neg, prod_boole]
        congr

/-- The Fishburn matrices of size `k` are counted by the sum of the signed series. -/
theorem card_fishburnMatrices_eq_coeff (k n : ℕ) :
    ((fishburnMatrices k n).card : ℤ) = coeff n (∑ e : Fin k → Bool, colTerm e) := by
  have hfilter : ∀ (S R : Finset (Fin k)),
      ((upperCells k).finsuppAntidiag n).filter (fun M => (∀ i ∈ R, ∀ j, M (i, j) = 0) ∧ ∀ j ∈ S, ∀ i, M (i, j) = 0) =
        ((upperCells k).filter fun p => p.1 ∉ R ∧ p.2 ∉ S).finsuppAntidiag n := by
    intro S R
    ext M
    simp only [mem_filter, mem_finsuppAntidiag, subset_iff, Finsupp.mem_support_iff]
    constructor
    · rintro ⟨⟨hsum, hsupp⟩, hR, hS⟩
      refine ⟨?_, fun p hp =>
        ⟨hsupp hp, fun h => hp (hR p.1 h p.2), fun h => hp (hS p.2 h p.1)⟩⟩
      rw [← hsum]
      refine sum_subset (filter_subset _ _) fun p hp hp' => ?_
      by_contra h
      exact hp' (mem_filter.2 ⟨hp, fun h' => h (hR p.1 h' p.2), fun h' => h (hS p.2 h' p.1)⟩)
    · rintro ⟨hsum, hsupp⟩
      refine ⟨⟨?_, fun p hp => (hsupp hp).1⟩, fun i hi j => ?_, fun j hj i => ?_⟩
      · rw [← hsum]
        symm
        refine sum_subset (filter_subset _ _) fun p _ hp' => ?_
        by_contra h
        exact hp' (mem_filter.2 (hsupp h))
      · by_contra h
        exact (hsupp h).2.1 hi
      · by_contra h
        exact (hsupp h).2.2 hj
  have hind : ∀ M : Fin k × Fin k →₀ ℕ,
      (if (∀ i, ∃ j, M (i, j) ≠ 0) ∧ ∀ j, ∃ i, M (i, j) ≠ 0 then (1 : ℤ) else 0) =
        ∑ S ∈ (univ : Finset (Fin k)).powerset, ∑ R ∈ (univ : Finset (Fin k)).powerset,
          (-1) ^ S.card * (-1) ^ R.card *
            if (∀ i ∈ R, ∀ j, M (i, j) = 0) ∧ ∀ j ∈ S, ∀ i, M (i, j) = 0 then 1 else 0 := by
    intro M
    have hr := ite_forall_not_eq_sum fun i => ∀ j, M (i, j) = 0
    have hc := ite_forall_not_eq_sum fun j => ∀ i, M (i, j) = 0
    simp only [not_forall] at hr hc
    rw [ite_and, show ∀ (P : Prop) [Decidable P] (x : ℤ),
      (if P then x else 0) = (if P then 1 else 0) * x by intros; simp, hr, hc, mul_comm,
      Finset.sum_mul_sum]
    refine sum_congr rfl fun S _ => sum_congr rfl fun R _ => ?_
    split_ifs <;> first | ring1 | tauto
  rw [fishburnMatrices, card_filter, Nat.cast_sum]
  simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hind]
  rw [sum_comm, map_sum]
  let f : (Fin k → Bool) ≃ Finset (Fin k) :=
    { toFun := fun e => univ.filter fun j => e j = false
      invFun := fun S j => decide (j ∉ S)
      left_inv := fun e => by ext j; simp
      right_inv := fun S => by ext j; simp }
  rw [powerset_univ]
  refine (Fintype.sum_equiv f _ _ fun e => ?_).symm
  rw [sum_comm]
  simp_rw [← Finset.mul_sum, sum_boole, hfilter, card_finsuppAntidiag_eq_coeff]
  rw [colTerm]
  simp_rw [sub_eq_neg_add]
  rw [prod_add, Finset.mul_sum, map_sum, powerset_univ]
  refine sum_congr rfl fun R _ => ?_
  have hcard : ((upperCells k).filter fun p => p.1 ∉ R ∧ p.2 ∉ f e).card =
      ∑ i ∈ univ \ R, keptFrom e i := by
    rw [card_filter, upperCells, sum_filter, Fintype.sum_prod_type, ← sum_sdiff (subset_univ R),
      sum_eq_zero (s := R) fun i hi => sum_eq_zero fun j _ => by simp [hi], add_zero]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
    simp only [mem_sdiff, mem_univ, true_and] at hi
    simp [f, hi]
  have hsign : (∏ j, if e j then (1 : ℤ⟦X⟧) else -1) = C ((-1 : ℤ) ^ (f e).card) := by
    rw [prod_ite, prod_const_one, one_mul, prod_const, map_pow, map_neg, map_one]
    congr 2
    ext j
    simp [f]
  have hone : ∏ _i ∈ R, (-1 : ℤ⟦X⟧) = C ((-1 : ℤ) ^ R.card) := by
    rw [prod_const, map_pow, map_neg, map_one]
  rw [hsign, hone, prod_pow_eq_pow_sum, ← hcard, ← mul_assoc, ← map_mul, coeff_C_mul]

/-- The signed series with `c` kept columns. -/
noncomputable def keptTerm (k c : ℕ) : ℤ⟦X⟧ :=
  ∑ e : Fin k → Bool, if kept e = c then colTerm e else 0

/-- The series with no columns at all. -/
theorem keptTerm_zero (c : ℕ) : keptTerm 0 c = if c = 0 then 1 else 0 := by
  rw [keptTerm, Fintype.sum_unique]
  rcases c with _ | c <;> simp [kept, colTerm]

/-- Removing the top row. -/
theorem keptTerm_succ (k c : ℕ) : keptTerm (k + 1) c =
    (geomSeries ^ c - 1) * ((if c = 0 then 0 else keptTerm k (c - 1)) - keptTerm k c) := by
  have hkept : ∀ (b : Bool) (e : Fin k → Bool),
      kept (Fin.cons b e : Fin (k + 1) → Bool) = (if b then 1 else 0) + kept e := by
    intro b e
    simp only [kept, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hterm : ∀ (b : Bool) (e : Fin k → Bool), colTerm (Fin.cons b e : Fin (k + 1) → Bool) =
      (if b then 1 else -1) *
        (geomSeries ^ kept (Fin.cons b e : Fin (k + 1) → Bool) - 1) * colTerm e := by
    intro b e
    have h0 : keptFrom (Fin.cons b e : Fin (k + 1) → Bool) 0 =
        kept (Fin.cons b e : Fin (k + 1) → Bool) := by
      simp [keptFrom, kept]
    have h1 : ∀ i, keptFrom (Fin.cons b e : Fin (k + 1) → Bool) (Fin.succ i) = keptFrom e i := by
      intro i
      simp [keptFrom, Fin.sum_univ_succ, Fin.succ_le_succ_iff]
    rw [colTerm, colTerm, Fin.prod_univ_succ, Fin.prod_univ_succ, h0]
    simp only [Fin.cons_zero, Fin.cons_succ, h1]
    ring
  calc keptTerm (k + 1) c = ∑ b : Bool, ∑ e : Fin k → Bool,
        if (if b then 1 else 0) + kept e = c then
          (if b then 1 else -1) * (geomSeries ^ c - 1) * colTerm e else 0 := by
        rw [← Fintype.sum_prod_type', keptTerm]
        refine (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (k + 1) => Bool) _ _ fun p => ?_).symm
        change _ = if kept (Fin.cons p.1 p.2 : Fin (k + 1) → Bool) = c then
          colTerm (Fin.cons p.1 p.2 : Fin (k + 1) → Bool) else 0
        rw [hterm, hkept]
        split_ifs <;> simp_all
    _ = _ := by
        rw [Fintype.sum_bool, mul_sub (geomSeries ^ c - 1)]
        simp only [if_true, Bool.false_eq_true, if_false, zero_add]
        rw [sub_eq_add_neg ((geomSeries ^ c - 1) * _)]
        congr 1
        · rcases c with _ | c
          · simp
          · rw [if_neg (Nat.succ_ne_zero c), keptTerm, Finset.mul_sum]
            refine sum_congr rfl fun e _ => ?_
            simp only [show 1 + kept e = c + 1 ↔ kept e = c by omega, Nat.add_sub_cancel,
              mul_ite, mul_zero, one_mul]
        · rw [keptTerm, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine sum_congr rfl fun e _ => ?_
          split_ifs <;> ring

/-- At most `k` columns are kept. -/
theorem kept_le (e : Fin k → Bool) : kept e ≤ k :=
  (sum_le_sum fun j _ => by split_ifs <;> omega).trans (le_of_eq (by simp : ∑ _j : Fin k, 1 = k))

/-- A series with `k` columns is divisible by `t ^ k`. -/
theorem X_pow_dvd_keptTerm (k c : ℕ) : (X : ℤ⟦X⟧) ^ k ∣ keptTerm k c := by
  refine dvd_sum fun e _ => ?_
  split_ifs
  · refine Dvd.dvd.mul_left ?_ _
    have h := prod_dvd_prod_of_dvd (fun _ => (X : ℤ⟦X⟧))
      (fun i => geomSeries ^ keptFrom e i - 1) (s := univ)
      fun i _ => X_dvd_geomSeries_pow_sub_one _
    simpa using h
  · exact dvd_zero _

/-- The series with `c` kept columns agree with `∏ (1 - (1 - t) ^ i)` up to the order `N`. -/
theorem X_pow_dvd_sum_keptTerm_sub (N c : ℕ) :
    (X : ℤ⟦X⟧) ^ (N + 1) ∣ ∑ k ∈ range (N + 1), keptTerm k c - fishburnProd c := by
  have hrec : ∀ c, ∑ k ∈ range (N + 1), keptTerm k c + keptTerm (N + 1) c =
      (geomSeries ^ c - 1) * ((if c = 0 then 0 else ∑ k ∈ range (N + 1), keptTerm k (c - 1)) -
        ∑ k ∈ range (N + 1), keptTerm k c) + (if c = 0 then 1 else 0) := by
    intro c
    rw [← sum_range_succ, sum_range_succ' (fun k => keptTerm k c) (N + 1), keptTerm_zero]
    congr 1
    simp only [keptTerm_succ, ← Finset.mul_sum, sum_sub_distrib]
    split_ifs <;> simp
  induction c with
  | zero =>
    have h := hrec 0
    simp only [pow_zero, sub_self, zero_mul, if_true, zero_add] at h
    rw [fishburnProd, prod_range_zero, ← h, show ∀ a b : ℤ⟦X⟧, a - (a + b) = -b by intros; ring]
    exact (X_pow_dvd_keptTerm (N + 1) 0).neg_right
  | succ c ih =>
    have h := hrec (c + 1)
    rw [if_neg (Nat.succ_ne_zero c), if_neg (Nat.succ_ne_zero c), Nat.add_sub_cancel,
      add_zero] at h
    have hv : (1 - X : ℤ⟦X⟧) ^ (c + 1) * geomSeries ^ (c + 1) = 1 := by
      rw [← mul_pow, mul_comm, geomSeries_mul_one_sub, one_pow]
    have key : ∑ k ∈ range (N + 1), keptTerm k (c + 1) - fishburnProd (c + 1) =
        (1 - (1 - X) ^ (c + 1)) * (∑ k ∈ range (N + 1), keptTerm k c - fishburnProd c) -
          (1 - X) ^ (c + 1) * keptTerm (N + 1) (c + 1) := by
      rw [show fishburnProd (c + 1) = fishburnProd c * (1 - (1 - X) ^ (c + 1)) from
        prod_range_succ _ _]
      linear_combination (1 - X) ^ (c + 1) * h +
        (∑ k ∈ range (N + 1), keptTerm k c - ∑ k ∈ range (N + 1), keptTerm k (c + 1)) * hv
    rw [key]
    exact dvd_sub (ih.mul_left _) ((X_pow_dvd_keptTerm _ _).mul_left _)

/-- **The Fishburn numbers**: the matrices of entry sum `n` are counted by the coefficient of
`t ^ n` in `∑ ∏ (1 - (1 - t) ^ i)`. -/
theorem sum_card_fishburnMatrices (n : ℕ) :
    ((∑ k ∈ range (n + 1), (fishburnMatrices k n).card : ℕ) : ℤ) =
      coeff n (∑ m ∈ range (n + 1), fishburnProd m) := by
  have hsplit : ∀ k ∈ range (n + 1),
      ∑ e : Fin k → Bool, colTerm e = ∑ c ∈ range (n + 1), keptTerm k c := by
    intro k hk
    rw [Finset.mem_range] at hk
    simp only [keptTerm]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_ite_eq, if_pos (Finset.mem_range.2 ((kept_le e).trans_lt hk))]
  rw [Nat.cast_sum, sum_congr rfl fun k _ => card_fishburnMatrices_eq_coeff k n, ← map_sum,
    sum_congr rfl hsplit, sum_comm]
  refine sub_eq_zero.1 ?_
  rw [← map_sub, ← sum_sub_distrib]
  exact X_pow_dvd_iff.1 (dvd_sum fun c _ => X_pow_dvd_sum_keptTerm_sub n c) n (Nat.lt_succ_self n)

end Fishburn
