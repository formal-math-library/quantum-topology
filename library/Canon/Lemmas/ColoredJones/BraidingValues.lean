import Mathlib
import Canon.ColoredJones.Braid
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.ColoredJones.Closure
import Canon.Lemmas.QuantumGroup.Sl2RMatrix.Braiding

/-!
# Values of the building blocks of the braiding operators

Explicit values of the building blocks `ColoredJones.fPlus`, `ColoredJones.fMinus` of the
braiding operators for small colours, as Laurent polynomials in `T = v^{1/2}`, together with the
rewriting rules that turn a sum over the labellings of two or three strands into an iterated sum
over ranges.  They serve to evaluate state sums of short braid words by hand.

The last section is about the quantum trace of the matrix `ColoredJones.braidMatrix N m w` of a
braid word with all strands of one colour, closed on all strands.  The matrix commutes with the
action of quantum `sl₂` on the tensor power, so by Schur's lemma its partial quantum trace over
all strands but the first is a scalar: the trace with all strands closed is `[N]` times the trace
with the first strand cut open, which is the unnormalised coloured Jones polynomial up to the
factor of the framing.  For the same reason the closed trace does not change under conjugation.

## Main results

* `ColoredJones.sum_braidMatrix_diag_eq_unnormalized`: the closed quantum trace is the factor of
  the blackboard framing times `ColoredJones.unnormalized`.
* `ColoredJones.sum_braidMatrix_diag_append_comm`: invariance under conjugation.
* `ColoredJones.sum_bPlus_mul_T`, `ColoredJones.sum_bMinus_mul_T`: the partial quantum trace of
  `B₊(N, N)` and of `B₋(N, N)` over the second strand is the scalar `T^(∓(N² - 1))`.
* `ColoredJones.exists_mapDomain_eq_normalized`: for a braid word whose closure is a knot the
  polynomial `ColoredJones.normalized N m w` is a Laurent polynomial in `q = T⁴`.
-/

open LaurentPolynomial Finset

namespace ColoredJones

/-- The unit `v` is the monomial `T²`. -/
theorem val_v : ((v : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T 2 := rfl

/-- The inverse of the unit `v` is the monomial `T⁻²`. -/
theorem val_v_inv : ((v⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T (-2) := rfl

/-- The sum of the monomials `v^{-(n - 1 - 2a)}` over `a < n` is the quantum integer `[n]`. -/
theorem sum_T_eq_qInt (n : ℕ) :
    ∑ a ∈ range n, (T (-(2 * ((n : ℤ) - 1 - 2 * (a : ℤ)))) : LaurentPolynomial ℤ) =
      QuantumGroup.qInt v n := by
  have hz : ∀ e : ℤ, ((v ^ e : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T (2 * e) := by
    intro e
    induction e using Int.induction_on with
    | zero => simp
    | succ e ih => rw [zpow_add, Units.val_mul, ih, zpow_one, val_v, ← T_add, mul_add, mul_one]
    | pred e ih =>
      rw [sub_eq_add_neg, zpow_add, Units.val_mul, ih, zpow_neg_one, val_v_inv, ← T_add, mul_add]
      norm_num
  rw [QuantumGroup.qInt_natCast, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  rw [hz]
  congr 1
  have h : ((n - 1 - a : ℕ) : ℤ) = (n : ℤ) - 1 - a := by omega
  rw [h]
  ring

/-- A sum over the tuples `(a₀)` with `a₀ < n` is a sum over a range. -/
theorem sum_piFinset_range_one {M : Type*} [AddCommMonoid M] (n : ℕ) (f : (Fin 1 → ℕ) → M) :
    ∑ a ∈ Fintype.piFinset (fun i => range (![n] i)), f a = ∑ i ∈ range n, f ![i] := by
  refine Finset.sum_nbij' (fun a => a 0) (fun i => ![i]) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [Fintype.mem_piFinset] at ha
    simpa using ha 0
  · intro i hi
    rw [Fintype.mem_piFinset]
    intro j
    fin_cases j
    simpa using hi
  · intro a _
    funext i
    fin_cases i
    rfl
  · intro i _
    rfl
  · intro a _
    congr 1
    funext i
    fin_cases i
    rfl

/-- A sum over the tuples `(a₀, a₁)` with `a₀ < n₁` and `a₁ < n₂` is an iterated sum. -/
theorem sum_piFinset_range_two {M : Type*} [AddCommMonoid M] (n₁ n₂ : ℕ) (f : (Fin 2 → ℕ) → M) :
    ∑ a ∈ Fintype.piFinset (fun i => range (![n₁, n₂] i)), f a =
      ∑ i ∈ range n₁, ∑ j ∈ range n₂, f ![i, j] := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun a => (a 0, a 1)) (fun p => ![p.1, p.2]) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [Fintype.mem_piFinset] at ha
    have h0 : a 0 < n₁ := by simpa using ha 0
    have h1 : a 1 < n₂ := by simpa using ha 1
    simp [h0, h1]
  · intro p hp
    rw [Finset.mem_product] at hp
    rw [Fintype.mem_piFinset]
    intro i
    fin_cases i
    · simpa using hp.1
    · simpa using hp.2
  · intro a _
    funext i
    fin_cases i <;> rfl
  · intro p _
    rfl
  · intro a _
    congr 1
    funext i
    fin_cases i <;> rfl

/-- A sum over the tuples `(a₀, a₁, a₂)` with `a₀ < n₀`, `a₁ < n₁` and `a₂ < n₂` is an iterated
sum. -/
theorem sum_piFinset_range_three {M : Type*} [AddCommMonoid M] (n₀ n₁ n₂ : ℕ)
    (f : (Fin 3 → ℕ) → M) :
    ∑ a ∈ Fintype.piFinset (fun i => range (![n₀, n₁, n₂] i)), f a =
      ∑ i ∈ range n₀, ∑ j ∈ range n₁, ∑ k ∈ range n₂, f ![i, j, k] := by
  have h : ∑ p ∈ range n₀ ×ˢ range n₁ ×ˢ range n₂, f ![p.1, p.2.1, p.2.2] =
      ∑ i ∈ range n₀, ∑ j ∈ range n₁, ∑ k ∈ range n₂, f ![i, j, k] :=
    (Finset.sum_product' _ _ (fun (i : ℕ) (q : ℕ × ℕ) => f ![i, q.1, q.2])).trans
      (Finset.sum_congr rfl fun i _ => Finset.sum_product' _ _ (fun j k => f ![i, j, k]))
  rw [← h]
  refine Finset.sum_nbij' (fun a => (a 0, a 1, a 2)) (fun p => ![p.1, p.2.1, p.2.2]) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [Fintype.mem_piFinset] at ha
    have h0 : a 0 < n₀ := by simpa using ha 0
    have h1 : a 1 < n₁ := by simpa using ha 1
    have h2 : a 2 < n₂ := by simpa using ha 2
    simp [h0, h1, h2]
  · intro p hp
    rw [Finset.mem_product, Finset.mem_product] at hp
    rw [Fintype.mem_piFinset]
    intro i
    fin_cases i
    · simpa using hp.1
    · simpa using hp.2.1
    · simpa using hp.2.2
  · intro a _
    funext i
    fin_cases i <;> rfl
  · intro p _
    rfl
  · intro a _
    congr 1
    funext i
    fin_cases i <;> rfl

/-- The building block `f₊` at `k = 0` is a power of `T`. -/
theorem fPlus_at_zero (n₁ n₂ a b : ℕ) :
    fPlus n₁ n₂ a b 0 = T (-(((n₁ : ℤ) - 1 - 2 * a) * ((n₂ : ℤ) - 1 - 2 * b))) := by
  simp [fPlus, braceFactorial]

/-- The building block `f₋` at `k = 0` is a power of `T`. -/
theorem fMinus_at_zero (n₁ n₂ a b : ℕ) :
    fMinus n₁ n₂ a b 0 = T (((n₁ : ℤ) - 1 - 2 * a) * ((n₂ : ℤ) - 1 - 2 * b)) := by
  simp [fMinus, braceFactorial]

/-- The value `f₊(2, 2; 1, 0, 1) = T⁻¹ - T³`. -/
theorem fPlus_two_two_one : fPlus 2 2 1 0 1 = T (-1) - T 3 := by
  norm_num [-T_mul, fPlus, braceFactorial, brace, QuantumGroup.qBinomial, mul_sub, ← T_add]
  abel

/-- The value `f₋(2, 2; 0, 1, 1) = T - T⁻³`. -/
theorem fMinus_two_two_one : fMinus 2 2 0 1 1 = T 1 - T (-3) := by
  norm_num [-T_mul, fMinus, braceFactorial, brace, QuantumGroup.qBinomial, mul_sub, ← T_add]

/-- The value `f₊(2, 3; 1, 0, 1) = 1 - T⁴`. -/
theorem fPlus_two_three_one_zero : fPlus 2 3 1 0 1 = 1 - T 4 := by
  norm_num [-T_mul, fPlus, braceFactorial, brace, QuantumGroup.qBinomial, val_v, val_v_inv,
    mul_add, add_mul, sub_mul, mul_sub, ← T_add]
  abel

/-- The value `f₊(2, 3; 1, 1, 1) = T⁻⁴ - T⁴`. -/
theorem fPlus_two_three_one_one : fPlus 2 3 1 1 1 = T (-4) - T 4 := by
  norm_num [-T_mul, fPlus, braceFactorial, brace, QuantumGroup.qBinomial, val_v, val_v_inv,
    mul_add, add_mul, sub_mul, mul_sub, ← T_add]
  abel

/-- The value `f₊(3, 2; 1, 0, 1) = T⁻⁴ - T⁴`. -/
theorem fPlus_three_two_one : fPlus 3 2 1 0 1 = T (-4) - T 4 := by
  norm_num [-T_mul, fPlus, braceFactorial, brace, QuantumGroup.qBinomial, val_v, val_v_inv,
    mul_add, add_mul, sub_mul, mul_sub, ← T_add]
  abel

/-- The value `f₊(3, 2; 2, 0, 1) = 1 - T⁴`. -/
theorem fPlus_three_two_two : fPlus 3 2 2 0 1 = 1 - T 4 := by
  norm_num [-T_mul, fPlus, braceFactorial, brace, QuantumGroup.qBinomial, val_v, val_v_inv,
    mul_add, add_mul, sub_mul, mul_sub, ← T_add]
  abel

/-- The value `f₋(2, 3; 0, 1, 1) = T² - T⁻⁶`. -/
theorem fMinus_two_three_one : fMinus 2 3 0 1 1 = T 2 - T (-6) := by
  norm_num [-T_mul, fMinus, braceFactorial, brace, QuantumGroup.qBinomial, val_v, val_v_inv,
    mul_add, add_mul, sub_mul, mul_sub, ← T_add]

/-- The value `f₋(2, 3; 0, 2, 1) = T² - T⁻²`. -/
theorem fMinus_two_three_two : fMinus 2 3 0 2 1 = T 2 - T (-2) := by
  norm_num [-T_mul, fMinus, braceFactorial, brace, QuantumGroup.qBinomial, val_v, val_v_inv,
    mul_add, add_mul, sub_mul, mul_sub, ← T_add]

/-! ### The quantum trace with all strands closed -/

section FullTrace

open QuantumGroup QuantumGroup.Sl2RMatrix SiteMatrix

/-- The matrix of a braid word commutes with the action of `F` on the tensor power. -/
theorem braidMatrix_commute_fAll (n m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    Commute (braidMatrix (n + 1) m w) (fAll v n m) := by
  induction w with
  | nil =>
    rw [braidMatrix, YangBaxter.wordMatrix_nil]
    exact Commute.one_left _
  | cons x w ih =>
    unfold braidMatrix at ih ⊢
    rw [YangBaxter.wordMatrix_cons]
    refine Commute.mul_left ?_ ih
    obtain ⟨i, b⟩ := x
    have hne := strand_ne_strandSucc i
    have hij : ((strand i : Fin m) : ℕ) + 1 = ((strandSucc i : Fin m) : ℕ) := rfl
    cases b
    · rw [letterMatrix_false]
      exact (commute_of_mul_eq_one (braiding_mul_braidingInv v n hne)
        (braidingInv_mul_braiding v n hne) (braiding_commute_fAll v n m hij)).smul_left _
    · rw [letterMatrix_true]
      exact (braiding_commute_fAll v n m hij).smul_left _

/-- The matrix of a braid word commutes with `K` on all the tensor factors. -/
theorem braidMatrix_commute_kSet_univ (n m : ℕ) (u : (LaurentPolynomial ℤ)ˣ)
    (w : List (Fin (m - 1) × Bool)) :
    Commute (braidMatrix (n + 1) m w) (kSet u n Finset.univ) := by
  induction w with
  | nil =>
    rw [braidMatrix, YangBaxter.wordMatrix_nil]
    exact Commute.one_left _
  | cons x w ih =>
    unfold braidMatrix at ih ⊢
    rw [YangBaxter.wordMatrix_cons]
    refine Commute.mul_left ?_ ih
    obtain ⟨i, b⟩ := x
    have hne := strand_ne_strandSucc i
    cases b
    · rw [letterMatrix_false]
      exact (commute_of_mul_eq_one (braiding_mul_braidingInv v n hne)
        (braidingInv_mul_braiding v n hne) (braiding_commute_kSet_univ v n m u hne)).smul_left _
    · rw [letterMatrix_true]
      exact (braiding_commute_kSet_univ v n m u hne).smul_left _

/-- The quantum trace of the matrix of a braid word is the entry at `e₀` of its partial quantum
trace over all strands but the first, times the trace of `K⁻¹` on one strand. -/
theorem trace_braidMatrix_mul_kSet (n m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) :
    Matrix.trace (braidMatrix (n + 1) (m + 1) w * kSet v⁻¹ n Finset.univ) =
      ptrace (0 : Fin (m + 1))
        (braidMatrix (n + 1) (m + 1) w * kSet v⁻¹ n (Finset.Ioi (0 : Fin (m + 1)))) 0 0 *
        Matrix.trace (Sl2Weyl.K v⁻¹ n) := by
  have h0 : (0 : Fin (m + 1)) ∉ Finset.Ioi (0 : Fin (m + 1)) := by simp
  have hXK : Commute (braidMatrix (n + 1) (m + 1) w)
      (single 0 (Sl2Weyl.K v n) * kSet v n (Finset.Ioi (0 : Fin (m + 1)))) := by
    rw [← kSet_univ_succ]
    exact braidMatrix_commute_kSet_univ n (m + 1) v w
  have hXF : Commute (braidMatrix (n + 1) (m + 1) w)
      (single 0 (Sl2Weyl.F v n) * kSet v⁻¹ n (Finset.Ioi (0 : Fin (m + 1))) + fRest v n m) := by
    rw [← fAll_succ]
    exact braidMatrix_commute_fAll n (m + 1) w
  have h := trace_mul_kSet_mul_single v n (fun j _ => qInt_v_succ_ne_zero j) (v_zpow_ne n) h0
    (single_commute_fRest v n m) hXK hXF 0 (Sl2Weyl.K v⁻¹ n)
  rw [← h, kSet_univ_succ, (kSet_commute_single v⁻¹ n h0 (Sl2Weyl.K v⁻¹ n)).eq.symm, mul_assoc]

/-- **The quantum trace with all strands closed is `[N]` times the quantum trace with the first
strand cut open**: for a braid word `w` on `m ≥ 1` strands of colour `N ≥ 1`, the sum of the
diagonal entries of the matrix of `w` times `K⁻¹` is the unnormalised coloured Jones polynomial
of `w` times the factor `v^{-(N² - 1) e / 2}` of the blackboard framing, where `e` is the
exponent sum of `w`. -/
theorem sum_braidMatrix_diag_eq_unnormalized (N m : ℕ) (hN : 1 ≤ N) (hm : 0 < m)
    (w : List (Fin (m - 1) × Bool)) :
    ∑ a : Fin m → Fin N, braidMatrix N m w a a *
        T (-(2 * ∑ i, ((N : ℤ) - 1 - 2 * ((a i : ℕ) : ℤ)))) =
      T (-(((N : ℤ) ^ 2 - 1) * wordExponent w)) * unnormalized N m w := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h := trace_braidMatrix_mul_kSet n m w
  have hcast : ∀ x : ℤ, (((n + 1 : ℕ) : ℤ) - 1 - 2 * x) = (n : ℤ) - 2 * x := by
    intro x
    push_cast
    ring
  have huniv : (Finset.univ : Finset (Fin (m + 1))) = insert 0 (Finset.Ioi (0 : Fin (m + 1))) := by
    ext l
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Ioi, true_iff, Fin.lt_def,
      Fin.ext_iff, Fin.val_zero]
    omega
  have h0 : (0 : Fin (m + 1)) ∉ Finset.Ioi (0 : Fin (m + 1)) := by simp
  have hL : Matrix.trace (braidMatrix (n + 1) (m + 1) w * kSet v⁻¹ n Finset.univ) =
      ∑ a : Fin (m + 1) → Fin (n + 1), braidMatrix (n + 1) (m + 1) w a a *
        T (-(2 * ∑ i, (((n + 1 : ℕ) : ℤ) - 1 - 2 * ((a i : ℕ) : ℤ)))) := by
    simp only [Matrix.trace, Matrix.diag_apply, kSet, Matrix.mul_diagonal, val_v_inv_zpow, hcast]
  have hP : ptrace (0 : Fin (m + 1))
      (braidMatrix (n + 1) (m + 1) w * kSet v⁻¹ n (Finset.Ioi (0 : Fin (m + 1)))) 0 0 =
      ∑ a : Fin (m + 1) → Fin (n + 1),
        if ∀ j : Fin (m + 1), j.val = 0 → (a j).val = 0 then
          braidMatrix (n + 1) (m + 1) w a a *
            T (-(2 * ((((n + 1 : ℕ) : ℤ) - 1) * (((m + 1 : ℕ) : ℤ) - 1) -
              2 * ∑ j, ((a j : ℕ) : ℤ))))
        else 0 := by
    rw [ptrace_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a 0 = 0
    · have hc : ∀ j : Fin (m + 1), j.val = 0 → (a j).val = 0 := by
        intro j hj
        have hj0 : j = 0 := Fin.ext hj
        rw [hj0, ha]
        rfl
      have hupd : Function.update a 0 0 = a := by
        rw [← ha]
        exact Function.update_eq_self 0 a
      rw [if_pos ha, if_pos hc, hupd]
      simp only [kSet, Matrix.mul_diagonal, val_v_inv_zpow]
      congr 2
      have hsum : ∑ l : Fin (m + 1), ((n : ℤ) - 2 * ((a l : ℕ) : ℤ)) =
          ((n : ℤ) - 2 * ((a 0 : ℕ) : ℤ)) +
            ∑ l ∈ Finset.Ioi (0 : Fin (m + 1)), ((n : ℤ) - 2 * ((a l : ℕ) : ℤ)) := by
        conv_lhs => rw [huniv]
        rw [Finset.sum_insert h0]
      have hsum2 : ∑ l : Fin (m + 1), ((n : ℤ) - 2 * ((a l : ℕ) : ℤ)) =
          (n : ℤ) * ((m : ℤ) + 1) - 2 * ∑ l : Fin (m + 1), ((a l : ℕ) : ℤ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Finset.mul_sum]
        ring
      have ha0 : ((a 0 : ℕ) : ℤ) = 0 := by
        rw [ha]
        rfl
      rw [ha0] at hsum
      push_cast
      linarith
    · have hc : ¬ ∀ j : Fin (m + 1), j.val = 0 → (a j).val = 0 := by
        intro hc
        exact ha (Fin.ext (hc 0 rfl))
      rw [if_neg ha, if_neg hc]
  have hK : Matrix.trace (Sl2Weyl.K (v⁻¹ : (LaurentPolynomial ℤ)ˣ) n) =
      qInt v (((n + 1 : ℕ) : ℤ)) := by
    rw [← sum_T_eq_qInt (n + 1), ← Fin.sum_univ_eq_sum_range
      (fun a => (T (-(2 * (((n + 1 : ℕ) : ℤ) - 1 - 2 * (a : ℤ)))) : LaurentPolynomial ℤ))]
    simp only [Matrix.trace, Matrix.diag_apply, Sl2Weyl.K, Matrix.diagonal_apply_eq,
      val_v_inv_zpow, hcast]
  rw [← hL, h, hP, hK, unnormalized_succ, normalized_eq_brokenTrace _ (Nat.succ_ne_zero m),
    brokenTrace]
  have hT : (T (-((((n + 1 : ℕ) : ℤ) ^ 2 - 1) * wordExponent w)) : LaurentPolynomial ℤ) *
      T ((((n + 1 : ℕ) : ℤ) ^ 2 - 1) * wordExponent w) = 1 := by
    rw [← T_add, neg_add_cancel, T_zero]
  linear_combination (-(qInt v (((n + 1 : ℕ) : ℤ)) *
    ∑ a : Fin (m + 1) → Fin (n + 1),
        if ∀ j : Fin (m + 1), j.val = 0 → (a j).val = 0 then
          braidMatrix (n + 1) (m + 1) w a a *
            T (-(2 * ((((n + 1 : ℕ) : ℤ) - 1) * (((m + 1 : ℕ) : ℤ) - 1) -
              2 * ∑ j, ((a j : ℕ) : ℤ))))
        else 0)) * hT

/-- **The quantum trace is invariant under conjugation**: for two braid words `w`, `w'` on
strands of one colour `N`, the sums of the diagonal entries of the matrices of `w w'` and of
`w' w`, times `K⁻¹`, agree. -/
theorem sum_braidMatrix_diag_append_comm (N m : ℕ) (w w' : List (Fin (m - 1) × Bool)) :
    ∑ a : Fin m → Fin N, braidMatrix N m (w ++ w') a a *
        T (-(2 * ∑ i, ((N : ℤ) - 1 - 2 * ((a i : ℕ) : ℤ)))) =
      ∑ a : Fin m → Fin N, braidMatrix N m (w' ++ w) a a *
        T (-(2 * ∑ i, ((N : ℤ) - 1 - 2 * ((a i : ℕ) : ℤ)))) := by
  rcases N with _ | n
  · rcases m with _ | m
    · have : IsEmpty (Fin (0 - 1) × Bool) := ⟨fun x => Fin.elim0 x.1⟩
      rw [Subsingleton.elim w w']
    · have : IsEmpty (Fin (m + 1) → Fin 0) := ⟨fun a => Fin.elim0 (a 0)⟩
      rw [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_empty]
  · have hcast : ∀ x : ℤ, (((n + 1 : ℕ) : ℤ) - 1 - 2 * x) = (n : ℤ) - 2 * x := by
      intro x
      push_cast
      ring
    have hL : ∀ u : List (Fin (m - 1) × Bool),
        ∑ a : Fin m → Fin (n + 1), braidMatrix (n + 1) m u a a *
          T (-(2 * ∑ i, (((n + 1 : ℕ) : ℤ) - 1 - 2 * ((a i : ℕ) : ℤ)))) =
        Matrix.trace (braidMatrix (n + 1) m u * kSet v⁻¹ n Finset.univ) := by
      intro u
      simp only [Matrix.trace, Matrix.diag_apply, kSet, Matrix.mul_diagonal, val_v_inv_zpow,
        hcast]
    have hA : ∀ u u' : List (Fin (m - 1) × Bool),
        braidMatrix (n + 1) m (u ++ u') = braidMatrix (n + 1) m u * braidMatrix (n + 1) m u' :=
      fun u u' => YangBaxter.wordMatrix_append _ _ m u u'
    rw [hL, hL, hA, hA, mul_assoc, Matrix.trace_mul_comm, mul_assoc,
      ← (braidMatrix_commute_kSet_univ n m v⁻¹ w).eq, mul_assoc]

/-- A sum over the tuples of natural numbers below `N` is a sum over the tuples of elements of
`Fin N`. -/
theorem sum_piFinset_range_eq_sum_fin {M : Type*} [AddCommMonoid M] (N m : ℕ)
    (f : (Fin m → ℕ) → M) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin m => Finset.range N), f a =
      ∑ a : Fin m → Fin N, f fun i => (a i : ℕ) := by
  have himg : Fintype.piFinset (fun _ : Fin m => Finset.range N) =
      Finset.univ.image fun (a : Fin m → Fin N) (i : Fin m) => (a i : ℕ) := by
    ext b
    simp only [Fintype.mem_piFinset, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · intro hb
      exact ⟨fun i => ⟨b i, hb i⟩, rfl⟩
    · rintro ⟨a, rfl⟩ i
      exact (a i).isLt
  rw [himg, Finset.sum_image]
  intro a _ b _ h
  funext i
  exact Fin.ext (congrFun h i)

end FullTrace

/-! ### The partial quantum trace of the braiding operators of one colour -/

section PartialTrace

open QuantumGroup QuantumGroup.Sl2RMatrix

/-- **The partial quantum trace of `B₊(N, N)`** over the second strand is the scalar
`T^(-(N² - 1))`: for labels `a, c < N` the sum over `y < N` of the entry of `B₊(N, N)` from
`e_a ⊗ e_y` to `e_c ⊗ e_y` times the entry `T^(-2 (N - 1 - 2 y))` of `K⁻¹` is `T^(-(N² - 1))`
if `c = a` and `0` otherwise. -/
theorem sum_bPlus_mul_T (N a c : ℕ) (ha : a < N) (hc : c < N) :
    ∑ y ∈ range N, bPlus N N a y c y * T (-(2 * ((N : ℤ) - 1 - 2 * (y : ℤ)))) =
      if c = a then T (-((N : ℤ) ^ 2 - 1)) else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have h := sum_braidingPair v n (fun j _ => qInt_v_succ_ne_zero j) (v_zpow_ne n) ⟨c, hc⟩ ⟨a, ha⟩
  have hr : ∀ y : Fin (n + 1), bPlus (n + 1) (n + 1) a y c y =
      T (-(n : ℤ) ^ 2) * braidingPair v n (⟨c, hc⟩, y) (⟨a, ha⟩, y) := by
    intro y
    have h1 := congrFun (congrFun (rPlus_succ n) (⟨c, hc⟩, y)) (⟨a, ha⟩, y)
    rw [Matrix.smul_apply, smul_eq_mul] at h1
    exact h1
  rw [Finset.sum_range fun y => bPlus (n + 1) (n + 1) a y c y *
    T (-(2 * (((n + 1 : ℕ) : ℤ) - 1 - 2 * (y : ℤ))))]
  have hterm : ∀ y : Fin (n + 1), bPlus (n + 1) (n + 1) a y c y *
      T (-(2 * (((n + 1 : ℕ) : ℤ) - 1 - 2 * ((y : ℕ) : ℤ)))) =
      T (-(n : ℤ) ^ 2) * (braidingPair v n (⟨c, hc⟩, y) (⟨a, ha⟩, y) *
        ((v⁻¹ ^ ((n : ℤ) - 2 * ((y : ℕ) : ℤ)) : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) := by
    intro y
    rw [hr y, val_v_inv_zpow, mul_assoc]
    congr 3
    push_cast
    ring
  rw [Finset.sum_congr rfl fun y _ => hterm y, ← Finset.mul_sum, h]
  have hiff : ((⟨c, hc⟩ : Fin (n + 1)) = ⟨a, ha⟩) ↔ c = a := by
    rw [Fin.mk.injEq]
  rw [if_congr hiff rfl rfl, mul_ite, mul_zero, val_v_inv_zpow, ← T_add]
  congr 2
  push_cast
  ring

/-- **The partial quantum trace of `B₋(N, N)`** over the second strand is the scalar
`T^(N² - 1)`: for labels `a, c < N` the sum over `y < N` of the entry of `B₋(N, N)` from
`e_a ⊗ e_y` to `e_c ⊗ e_y` times the entry `T^(-2 (N - 1 - 2 y))` of `K⁻¹` is `T^(N² - 1)` if
`c = a` and `0` otherwise. -/
theorem sum_bMinus_mul_T (N a c : ℕ) (ha : a < N) (hc : c < N) :
    ∑ y ∈ range N, bMinus N N a y c y * T (-(2 * ((N : ℤ) - 1 - 2 * (y : ℤ)))) =
      if c = a then T ((N : ℤ) ^ 2 - 1) else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have h := sum_braidingPairInv v n (fun j _ => qInt_v_succ_ne_zero j) (v_zpow_ne n)
    ⟨c, hc⟩ ⟨a, ha⟩
  have hr : ∀ y : Fin (n + 1), bMinus (n + 1) (n + 1) a y c y =
      T ((n : ℤ) ^ 2) * braidingPairInv v n (⟨c, hc⟩, y) (⟨a, ha⟩, y) := by
    intro y
    have h1 := congrFun (congrFun (rMinus_succ n) (⟨c, hc⟩, y)) (⟨a, ha⟩, y)
    rw [Matrix.smul_apply, smul_eq_mul] at h1
    exact h1
  rw [Finset.sum_range fun y => bMinus (n + 1) (n + 1) a y c y *
    T (-(2 * (((n + 1 : ℕ) : ℤ) - 1 - 2 * (y : ℤ))))]
  have hterm : ∀ y : Fin (n + 1), bMinus (n + 1) (n + 1) a y c y *
      T (-(2 * (((n + 1 : ℕ) : ℤ) - 1 - 2 * ((y : ℕ) : ℤ)))) =
      T ((n : ℤ) ^ 2) * (braidingPairInv v n (⟨c, hc⟩, y) (⟨a, ha⟩, y) *
        ((v⁻¹ ^ ((n : ℤ) - 2 * ((y : ℕ) : ℤ)) : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) := by
    intro y
    rw [hr y, val_v_inv_zpow, mul_assoc]
    congr 3
    push_cast
    ring
  rw [Finset.sum_congr rfl fun y _ => hterm y, ← Finset.mul_sum, h]
  have hiff : ((⟨c, hc⟩ : Fin (n + 1)) = ⟨a, ha⟩) ↔ c = a := by
    rw [Fin.mk.injEq]
  rw [if_congr hiff rfl rfl, mul_ite, mul_zero, val_v_zpow, ← T_add]
  congr 2
  push_cast
  ring

end PartialTrace

section Integrality

/-- **Integrality of the polynomial of a knot.**  For a braid word on `m ≥ 1` strands whose
permutation of the strands is a single cycle, so that its closure is a knot, the polynomial
`ColoredJones.normalized N m w` of every colour `N ≥ 1` lies in `ℤ[q, q⁻¹]` with `q = T⁴`: it
is the image of a Laurent polynomial under `q ↦ T⁴`. -/
theorem exists_mapDomain_eq_normalized (N m : ℕ) (hN : 1 ≤ N) (hm : 0 < m)
    (w : List (Fin (m - 1) × Bool)) (hw : (Braid.strandPerm w).IsCycleOn Set.univ) :
    ∃ P : LaurentPolynomial ℤ,
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) P = normalized N m w := by
  have h4 : Units.map ((AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (4 : ℤ)) :
      LaurentPolynomial ℤ →+* LaurentPolynomial ℤ) : LaurentPolynomial ℤ →* LaurentPolynomial ℤ)
      (isUnit_T 1).unit = v ^ 2 := by
    apply Units.ext
    rw [val_Q]
    exact AddMonoidAlgebra.mapDomain_single
  refine ⟨MelvinMorton.normalisedStateSum ((isUnit_T 1).unit ^ N) (isUnit_T 1).unit
    (w.reverse.map toCrossing) (⟨0, hm⟩ : Fin m) (N - 1), ?_⟩
  rw [normalized_eq_normalisedStateSum N m hN hm w (even_of_isCycleOn hm w hw)]
  change (AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (4 : ℤ)) :
      LaurentPolynomial ℤ →+* LaurentPolynomial ℤ) _ = _
  rw [MelvinMorton.map_normalisedStateSum, map_pow, h4]

end Integrality

end ColoredJones
