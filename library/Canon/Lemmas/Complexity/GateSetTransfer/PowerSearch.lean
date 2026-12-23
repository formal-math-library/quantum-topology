import Canon.Lemmas.UnitaryApprox.NumericPolyTime
import Canon.Lemmas.UnitaryApprox.Recurrence
import Canon.Lemmas.UnitaryApprox.ProductError
import Canon.Lemmas.Complexity.PolyTime.Raw

/-!
# The search for a power of a unitary matrix near the identity

Some power `g ^ m`, `1 ≤ m`, of a unitary matrix `g` is close to the identity, with `m` bounded
by a polynomial in the inverse of the distance (`UnitaryApprox.exists_pow_near_one`). This file
finds such an exponent by a search that a machine can run: the powers of a numeric approximation
`A` of `g` (`UnitaryApprox.NumMat`) are compared with the identity in exact arithmetic, and the
first exponent that passes the test is kept.

* `UnitaryApprox.search test B`: the first number among `1, …, B`, in unary, that passes a test.
* `UnitaryApprox.powTest A P`: the test `‖A ^ j - 1‖ ≤ 3 / (4 P)` in the Frobenius norm.
* `UnitaryApprox.sqrt_sum_normSq_pow_search_sub_one_le`: if the approximation is fine enough,
  the exponent `m` found among `1, …, (6 d P + 1) ^ (2 d²)`, for matrices of size `d`, has
  `‖g ^ m - 1‖ ≤ 1 / P`.
* `UnitaryApprox.polyTime_search_powTest`: the search is computed in polynomial time.
-/

namespace UnitaryApprox

open Complexity Complexity.PCode

/-! ### The first number that passes a test -/

/-- One round of the search for the first number, in unary, that passes a test: the counter
grows by one, and the new count becomes the result if there is no result yet and the count
passes the test. -/
def searchStep (test : List Unit → Bool) (s : List Unit × List Unit) : List Unit × List Unit :=
  (() :: s.1, bif s.2.isEmpty && test (() :: s.1) then () :: s.1 else s.2)

/-- The first number among `1, …, B`, in unary, that passes a test, and the empty list if there
is none. -/
def search (test : List Unit → Bool) (B : ℕ) : List Unit :=
  ((searchStep test)^[B] ([], [])).2

/-- After `B` rounds of the search the counter is `B`, and either there is no result and no
number among `1, …, B` passes the test, or the result is a number among `1, …, B` that passes
the test. -/
theorem searchStep_iterate (test : List Unit → Bool) (B : ℕ) :
    ((searchStep test)^[B] ([], [])).1 = List.replicate B () ∧
      ((((searchStep test)^[B] ([], [])).2 = [] ∧
          ∀ j, 1 ≤ j → j ≤ B → test (List.replicate j ()) = false) ∨
        (1 ≤ ((searchStep test)^[B] ([], [])).2.length ∧
          ((searchStep test)^[B] ([], [])).2.length ≤ B ∧
          test ((searchStep test)^[B] ([], [])).2 = true)) := by
  induction B with
  | zero =>
    refine ⟨rfl, Or.inl ⟨rfl, fun j h1 h0 => ?_⟩⟩
    omega
  | succ B ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := ih
    generalize (searchStep test)^[B] ([], []) = s at h1 h2
    obtain ⟨c, r⟩ := s
    simp only at h1 h2
    subst h1
    have hc : () :: List.replicate B () = List.replicate (B + 1) () := rfl
    refine ⟨hc, ?_⟩
    show (_ ∧ _) ∨ _
    rcases h2 with ⟨rfl, hno⟩ | ⟨hr1, hr2, hr3⟩
    · by_cases ht : test (List.replicate (B + 1) ()) = true
      · refine Or.inr ?_
        have hnew : (searchStep test (List.replicate B (), [])).2 = List.replicate (B + 1) () := by
          simp [searchStep, hc, ht]
        rw [hnew]
        exact ⟨by simp, by simp, ht⟩
      · refine Or.inl ⟨?_, fun j hj1 hj2 => ?_⟩
        · simp [searchStep, hc, ht]
        · rcases Nat.lt_or_ge j (B + 1) with hlt | hge
          · exact hno j hj1 (by omega)
          · have : j = B + 1 := by omega
            subst this
            simpa using ht
    · refine Or.inr ?_
      have hne : r.isEmpty = false := by
        cases r with
        | nil => simp at hr1
        | cons a r => rfl
      have hnew : (searchStep test (List.replicate B (), r)).2 = r := by
        simp [searchStep, hne]
      rw [hnew]
      exact ⟨hr1, by omega, hr3⟩

/-- The result of the search is at most `B`. -/
theorem length_search_le (test : List Unit → Bool) (B : ℕ) : (search test B).length ≤ B := by
  rcases (searchStep_iterate test B).2 with ⟨h, -⟩ | ⟨-, h, -⟩
  · show ((searchStep test)^[B] ([], [])).2.length ≤ B
    rw [h]
    exact Nat.zero_le B
  · exact h

/-- If some number among `1, …, B` passes the test, the result of the search is at least one and
passes the test. -/
theorem search_spec {test : List Unit → Bool} {B : ℕ}
    (h : ∃ j, 1 ≤ j ∧ j ≤ B ∧ test (List.replicate j ()) = true) :
    1 ≤ (search test B).length ∧ test (search test B) = true := by
  obtain ⟨j, hj1, hj2, hj3⟩ := h
  rcases (searchStep_iterate test B).2 with ⟨-, hno⟩ | ⟨h1, -, h3⟩
  · rw [hno j hj1 hj2] at hj3
    exact absurd hj3 (by simp)
  · exact ⟨h1, h3⟩

/-! ### The powers of a numeric matrix -/

section Numeric

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The test of the search for a power near the identity: the power of the numeric matrix `A`
with the exponent `c`, in unary, lies within Frobenius distance `3 / (4 P)` of the identity. The
power is the numeric matrix of the word of `c` copies of one letter and the distance is compared
in exact arithmetic. -/
def powTest (A : NumMat ι) (P : ℕ) (c : List Unit) : Bool :=
  costLE (sqCost (numWord (fun _ : Unit => A) c) NumMat.one) (9, 0, 4 * P)

/-- The numeric matrix of the word of `c` copies of one letter writes the power. -/
theorem val_numWord_const (A : NumMat ι) (c : List Unit) :
    (numWord (fun _ : Unit => A) c).val = A.val ^ c.length := by
  rw [val_numWord, List.map_const', List.prod_replicate]

/-- The test of the search holds exactly if the power of the matrix written by `A` lies within
Frobenius distance `3 / (4 P)` of the identity. -/
theorem powTest_eq_true_iff {A : NumMat ι} (hA : 0 < A.2) {P : ℕ} (hP : 1 ≤ P) (c : List Unit) :
    powTest A P c = true ↔
      ∑ i, ∑ k, Complex.normSq ((A.val ^ c.length - 1) i k) ≤ (3 / (4 * (P : ℝ))) ^ 2 := by
  have hw : 0 < (numWord (fun _ : Unit => A) c).2 := numWord_snd_pos (fun _ => hA) c
  have h1 : 0 < (NumMat.one : NumMat ι).2 := Nat.one_pos
  have hthr : costVal (9, 0, 4 * P) = (3 / (4 * (P : ℝ))) ^ 2 := by
    unfold costVal
    push_cast
    ring
  unfold powTest
  rw [← costVal_le_iff (by rw [sqCost_snd_snd]; exact Nat.mul_pos hw h1)
    (show 0 < 4 * P by omega), costVal_sqCost _ _ hw h1, val_numWord_const, NumMat.val_one, hthr]

omit [DecidableEq ι] in
/-- A matrix whose entries are within `δ` of the entries of another lies within Frobenius
distance `card ι * δ` of it. -/
theorem sqrt_sum_normSq_sub_le_card_mul {A g : Matrix ι ι ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i k, ‖A i k - g i k‖ ≤ δ) :
    Real.sqrt (∑ i, ∑ k, Complex.normSq ((A - g) i k)) ≤ Fintype.card ι * δ := by
  rw [show (Fintype.card ι : ℝ) * δ = Real.sqrt ((Fintype.card ι * δ) ^ 2) from
    (Real.sqrt_sq (by positivity)).symm]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ∑ k, Complex.normSq ((A - g) i k) ≤ ∑ _i : ι, ∑ _k : ι, δ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        rw [Matrix.sub_apply, Complex.normSq_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) (h i k) 2
    _ = (Fintype.card ι * δ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- The powers of a matrix within Frobenius distance `η` of a unitary matrix `g` lie within
`2 * j * η` of the powers of `g`, as long as `2 * j * η ≤ 1`. -/
theorem sqrt_sum_normSq_pow_sub_pow_le {A g : Matrix ι ι ℂ}
    (hg : g ∈ Matrix.unitaryGroup ι ℂ) {η : ℝ} (hη : 0 ≤ η)
    (h : Real.sqrt (∑ i, ∑ k, Complex.normSq ((A - g) i k)) ≤ η) (j : ℕ)
    (hj : 2 * (j : ℝ) * η ≤ 1) :
    Real.sqrt (∑ i, ∑ k, Complex.normSq ((A ^ j - g ^ j) i k)) ≤ 2 * (j : ℝ) * η := by
  have key := sqrt_sum_normSq_prod_map_sub_prod_map_le_mul (M := fun _ : Unit => g)
    (N := fun _ : Unit => A) (fun _ => hg) (fun _ => h) (List.replicate j ()) hη
    (by simpa using hj)
  simpa [List.map_replicate, List.prod_replicate] using key

omit [DecidableEq ι] in
/-- The Frobenius distance is symmetric. -/
theorem sum_normSq_sub_comm (X Y : Matrix ι ι ℂ) :
    ∑ i, ∑ k, Complex.normSq ((X - Y) i k) = ∑ i, ∑ k, Complex.normSq ((Y - X) i k) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← neg_sub Y X, Matrix.neg_apply, Complex.normSq_neg]

/-- **The exponent found by the search.** Let `g` be a unitary matrix of size `d`, let `A` be a
numeric matrix with a positive denominator whose entries are within `δ` of those of `g`, and let
the search run over the exponents `1, …, B` with `(6 d P + 1) ^ (2 d²) ≤ B` and
`8 B d P δ ≤ 1`. Then the exponent `m` that it finds is at least one and `g ^ m` lies within
Frobenius distance `1 / P` of the identity. -/
theorem sqrt_sum_normSq_pow_search_sub_one_le [Nonempty ι] {g : Matrix ι ι ℂ}
    (hg : g ∈ Matrix.unitaryGroup ι ℂ) {P : ℕ} (hP : 1 ≤ P) {A : NumMat ι} (hA : 0 < A.2)
    {δ : ℝ} (hδ : 0 ≤ δ) (hAg : ∀ i k, ‖A.val i k - g i k‖ ≤ δ) {B : ℕ}
    (hB : (6 * Fintype.card ι * P + 1) ^ (2 * Fintype.card ι ^ 2) ≤ B)
    (hδB : 8 * (B : ℝ) * Fintype.card ι * P * δ ≤ 1) :
    1 ≤ (search (powTest A P) B).length ∧
      Real.sqrt (∑ i, ∑ k,
        Complex.normSq ((g ^ (search (powTest A P) B).length - 1) i k)) ≤ 1 / (P : ℝ) := by
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hP' : (0 : ℝ) < P := Nat.cast_pos.2 hP
  have hη := sqrt_sum_normSq_sub_le_card_mul hδ hAg
  -- the powers of the numeric matrix are close to the powers of `g`
  have hpow : ∀ j : ℕ, j ≤ B →
      Real.sqrt (∑ i, ∑ k, Complex.normSq ((A.val ^ j - g ^ j) i k)) ≤ 1 / (4 * (P : ℝ)) := by
    intro j hj
    have hjB : (j : ℝ) ≤ B := Nat.cast_le.2 hj
    have h1 : 2 * (j : ℝ) * (Fintype.card ι * δ) ≤ 1 / (4 * (P : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 : 2 * (j : ℝ) * (Fintype.card ι * δ) * (4 * P) ≤
          8 * (B : ℝ) * Fintype.card ι * P * δ := by
        have h3 : (j : ℝ) * (Fintype.card ι * P * δ) ≤ (B : ℝ) * (Fintype.card ι * P * δ) :=
          mul_le_mul_of_nonneg_right hjB (by positivity)
        nlinarith
      linarith
    have h4 : 1 / (4 * (P : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ P := Nat.one_le_cast.2 hP
      linarith
    exact (sqrt_sum_normSq_pow_sub_pow_le hg (by positivity) hη j (h1.trans h4)).trans h1
  -- a good exponent exists
  obtain ⟨j, hj1, hj2, hj3⟩ := exists_pow_near_one hg (K := 3 * Fintype.card ι * P)
    (Nat.mul_pos (Nat.mul_pos (by norm_num) Fintype.card_pos) hP)
  have hjB : j ≤ B := by
    refine hj2.trans (le_trans (le_of_eq ?_) hB)
    congr 1
    ring
  have hgood : Real.sqrt (∑ i, ∑ k, Complex.normSq ((g ^ j - 1) i k)) ≤ 1 / (2 * (P : ℝ)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, hj3.trans ?_⟩
    push_cast
    rw [div_le_iff₀ (by positivity)]
    have : (1 / (2 * (P : ℝ))) ^ 2 * (3 * (Fintype.card ι : ℝ) * P) ^ 2 =
        9 / 4 * (Fintype.card ι : ℝ) ^ 2 := by
      field_simp
      ring
    rw [this]
    nlinarith [sq_nonneg (Fintype.card ι : ℝ)]
  have htest : powTest A P (List.replicate j ()) = true := by
    rw [powTest_eq_true_iff hA hP, List.length_replicate]
    have h := sqrt_sum_normSq_sub_le_add (A.val ^ j) (g ^ j) 1
    have h' := hpow j hjB
    have h'' : Real.sqrt (∑ i, ∑ k, Complex.normSq ((A.val ^ j - 1) i k)) ≤
        3 / (4 * (P : ℝ)) := by
      have e : 1 / (4 * (P : ℝ)) + 1 / (2 * (P : ℝ)) = 3 / (4 * (P : ℝ)) := by
        field_simp
        ring
      linarith
    exact (Real.sqrt_le_iff.1 h'').2
  obtain ⟨hr1, hr2⟩ := search_spec ⟨j, hj1, hjB, htest⟩
  refine ⟨hr1, ?_⟩
  rw [powTest_eq_true_iff hA hP] at hr2
  have hr3 : Real.sqrt (∑ i, ∑ k,
      Complex.normSq ((A.val ^ (search (powTest A P) B).length - 1) i k)) ≤
      3 / (4 * (P : ℝ)) :=
    Real.sqrt_le_iff.2 ⟨by positivity, hr2⟩
  have h := sqrt_sum_normSq_sub_le_add (g ^ (search (powTest A P) B).length)
    (A.val ^ (search (powTest A P) B).length) 1
  have h' := hpow _ (length_search_le (powTest A P) B)
  rw [sum_normSq_sub_comm] at h'
  have e : 1 / (4 * (P : ℝ)) + 3 / (4 * (P : ℝ)) = 1 / (P : ℝ) := by
    field_simp
    ring
  linarith

end Numeric

/-! ### The search is computed in polynomial time -/

section PolyTime

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The size of a list of units is its length. -/
theorem size_list_unit (l : List Unit) : size l = l.length := by
  rw [eq_replicate_length_unit l, size_replicate_unit, List.length_replicate]

/-- **The search is computed in polynomial time.** If the numeric matrices `F p` are computed in
polynomial time from `p` in unary, then the exponent found by the search among the powers of
`F (pp n)`, with the test for `P = pP n` and among the exponents `1, …, pB n`, is computed in
polynomial time from `n` in unary, for all polynomials `pp`, `pP` and `pB`. -/
theorem polyTime_search_powTest {F : ℕ → NumMat ι}
    (hF : PolyTime fun l : List Unit => F l.length) (pp pP pB : Polynomial ℕ) :
    PolyTime fun l : List Unit =>
      search (powTest (F (pp.eval l.length)) (pP.eval l.length)) (pB.eval l.length) := by
  have hnum : PolyTime fun p : List Unit × List Unit =>
      numWord (fun _ : Unit => F p.1.length) p.2 :=
    polyTime_numWord (gen := fun n (_ : Unit) => F n) fun _ => hF
  have hpow : PolyTime fun p : List Unit × List Unit × List Unit =>
      numWord (fun _ : Unit => F (pp.eval p.1.length)) (() :: p.2.1) := by
    have h2 : PolyTime fun p : List Unit × List Unit × List Unit =>
        List.replicate (pp.eval p.1.length) () :=
      (polyTime_unary_eval pp).comp PolyTime.fst'
    have h3 : PolyTime fun p : List Unit × List Unit × List Unit => () :: p.2.1 := by fun_prop
    exact (hnum.comp (h2.prodMk h3)).congr fun p => by simp
  have hthr : PolyTime fun p : List Unit × List Unit × List Unit =>
      ((9, 0, 4 * pP.eval p.1.length) : ℕ × ℕ × ℕ) := by
    have h1 : PolyTime fun p : List Unit × List Unit × List Unit => pP.eval p.1.length :=
      (PolyTime.of_unary (polyTime_unary_eval pP)).comp PolyTime.fst'
    fun_prop
  have hstep : PolyTime fun p : List Unit × List Unit × List Unit =>
      searchStep (powTest (F (pp.eval p.1.length)) (pP.eval p.1.length)) p.2 := by
    unfold searchStep powTest
    fun_prop
  have h := PolyTime.iterate
    (f := fun l : List Unit =>
      searchStep (powTest (F (pp.eval l.length)) (pP.eval l.length)))
    (init := fun _ => (([], []) : List Unit × List Unit)) (n := fun l => pB.eval l.length)
    hstep (polyTime_const _) (polyTime_unary_eval pB) (2 * pB) (fun l i hi => by
      obtain ⟨h1, h2⟩ :=
        searchStep_iterate (powTest (F (pp.eval l.length)) (pP.eval l.length)) i
      have h3 : ((searchStep (powTest (F (pp.eval l.length)) (pP.eval l.length)))^[i]
          ([], [])).2.length ≤ i := by
        rcases h2 with ⟨h, -⟩ | ⟨-, h, -⟩
        · rw [h]
          exact Nat.zero_le i
        · exact h
      rw [size_prod, size_list_unit, size_list_unit, h1, List.length_replicate, size_list_unit]
      simp only [Polynomial.eval_mul, Polynomial.eval_ofNat]
      omega)
  exact PolyTime.snd'.comp h

end PolyTime

end UnitaryApprox
