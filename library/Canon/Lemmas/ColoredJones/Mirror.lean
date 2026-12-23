/-
The coloured Jones polynomial of the mirror image of a braid word.
-/
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.LaurentPolynomial.Units

/-!
# The coloured Jones polynomial of a mirror image

Exchanging every generator of a braid word with its inverse replaces the closure of the word by
its mirror image.  This file shows that the coloured Jones polynomial then changes by the
substitution `T ↦ T⁻¹`, that is `q ↦ q⁻¹`.

The proof is a symmetry of the two matrices of the state sum.  Write `c̄ = N - 1 - c` for a
label `c` of the basis `e₀, …, e_{N-1}`.  Then the entry of `B₋` at the reversed labels is the
image under `T ↦ T⁻¹` of the entry of `B₊` at the labels, times a power of `T` which is a
quotient of a function of the row by the same function of the column, and the same holds with
`B₊` and `B₋` exchanged (`ColoredJones.bMinus_rev`, `ColoredJones.bPlus_rev`).  In a product of
such matrices the powers of `T` telescope, so the diagonal entry of the matrix of the mirror
word at a reversed labelling is the image of the diagonal entry of the matrix of the word
(`ColoredJones.braidMatrix_mirror_apply`).  The entries of `K⁻¹` on all the strands are
exchanged in the same way, which gives the statement for the quantum trace over all the strands
(`ColoredJones.unnormalized_mirror`) and, after division by `[N]`, for the polynomial with the
first strand cut open (`ColoredJones.normalized_mirror`).

## Main results

* `ColoredJones.braidMatrix_mirror_apply`: the entries of the matrix of the mirror word.
* `ColoredJones.unnormalized_eq_sum`: the unnormalised polynomial as a trace over all strands.
* `ColoredJones.unnormalized_mirror`, `ColoredJones.normalized_mirror`: the coloured Jones
  polynomials of the mirror word are the images under `T ↦ T⁻¹`.
* `ColoredJones.eval₂_unnormalized_mirror`, `ColoredJones.eval₂_normalized_mirror`: their values
  at a unit `ζ` of `ℂ` are the values of the polynomials of the word at `ζ⁻¹`.
* `ColoredJones.norm_eval₂_normalized_mirror`: at a complex number of absolute value `1`, in
  particular at a root of unity, a word and its mirror image have values of the same absolute
  value.
-/

open LaurentPolynomial QuantumGroup QuantumGroup.Sl2RMatrix

namespace ColoredJones

/-! ### The substitution `T ↦ T⁻¹` on quantum numbers -/

/-- The ring homomorphism `T ↦ T⁻¹` of `ℤ[T;T⁻¹]` carries the unit `v = T²` to its inverse. -/
theorem units_map_invert_v :
    Units.map (((invert : LaurentPolynomial ℤ ≃ₐ[ℤ] LaurentPolynomial ℤ) :
      LaurentPolynomial ℤ →+* LaurentPolynomial ℤ) : LaurentPolynomial ℤ →* LaurentPolynomial ℤ)
      v = v⁻¹ := by
  ext : 1
  show invert (T 2 : LaurentPolynomial ℤ) = T (-2)
  rw [invert_T]

/-- The quantum integers are fixed by `T ↦ T⁻¹`. -/
theorem invert_qInt (j : ℤ) : invert (qInt v j) = qInt v j := by
  have h := map_qInt v ((invert : LaurentPolynomial ℤ ≃ₐ[ℤ] LaurentPolynomial ℤ) :
      LaurentPolynomial ℤ →+* LaurentPolynomial ℤ) j
  rw [units_map_invert_v, qInt_inv] at h
  exact h

/-- The quantum factorials are fixed by `T ↦ T⁻¹`. -/
theorem invert_qFactorial (k : ℕ) : invert (qFactorial v k) = qFactorial v k := by
  have h := map_qFactorial v ((invert : LaurentPolynomial ℤ ≃ₐ[ℤ] LaurentPolynomial ℤ) :
      LaurentPolynomial ℤ →+* LaurentPolynomial ℤ) k
  rw [units_map_invert_v, qFactorial_inv] at h
  exact h

/-- The Gaussian binomial coefficients are fixed by `T ↦ T⁻¹`. -/
theorem invert_qBinomial (n k : ℕ) : invert (qBinomial v n k) = qBinomial v n k := by
  have h := map_qBinomial v ((invert : LaurentPolynomial ℤ ≃ₐ[ℤ] LaurentPolynomial ℤ) :
      LaurentPolynomial ℤ →+* LaurentPolynomial ℤ) n k
  rw [units_map_invert_v, qBinomial_inv] at h
  exact h

/-- The product `{M}_k` of `k` factors `vʲ - v⁻ʲ` changes by the sign `(-1)^k` under
`T ↦ T⁻¹`. -/
theorem invert_braceFactorial_natCast (M k : ℕ) :
    invert (braceFactorial (M : ℤ) k) = (-1) ^ k * braceFactorial (M : ℤ) k := by
  rw [braceFactorial_natCast, map_mul, map_mul, map_pow, map_sub, invert_T, invert_T, neg_neg,
    invert_qFactorial, invert_qBinomial]
  have h : (T (-2) - T 2 : LaurentPolynomial ℤ) ^ k = (-1) ^ k * (T 2 - T (-2)) ^ k := by
    rw [← mul_pow]
    congr 1
    ring
  rw [h]
  ring

/-! ### The two braiding matrices at reversed labels -/

/-- The building block of `B₋` at the reversed labels is a power of `T` times the image under
`T ↦ T⁻¹` of the building block of `B₊`. -/
theorem fMinus_rev {N a b : ℕ} (k : ℕ) (ha : a < N) (hb : b < N) :
    fMinus N N (N - (a + 1)) (N - (b + 1)) k =
      T (2 * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2 - ((b : ℤ) + k) ^ 2 - ((a : ℤ) - k) ^ 2)) *
        invert (fPlus N N a b k) := by
  have hA : ((N - (a + 1) : ℕ) : ℤ) = (N : ℤ) - 1 - a := by omega
  have hB : ((N - (b + 1) : ℕ) : ℤ) = (N : ℤ) - 1 - b := by omega
  unfold fMinus fPlus
  have e1 : (N : ℤ) - 1 + (k : ℤ) - ((N - (b + 1) : ℕ) : ℤ) = ((b + k : ℕ) : ℤ) := by
    rw [hB]
    push_cast
    ring
  have e2 : (N : ℤ) - 1 + (k : ℤ) - (a : ℤ) = ((N - (a + 1) + k : ℕ) : ℤ) := by
    push_cast
    rw [hA]
    ring
  rw [e1, e2, map_mul, map_mul, map_mul, map_pow, map_neg, map_one, invert_T, invert_qBinomial,
    invert_braceFactorial_natCast, braceFactorial_natCast, braceFactorial_natCast, neg_neg]
  have hT : (T ((((N : ℤ) - 1 - 2 * ((N - (a + 1) : ℕ) : ℤ) - 2 * (k : ℤ)) *
        ((N : ℤ) - 1 - 2 * ((N - (b + 1) : ℕ) : ℤ) + 2 * (k : ℤ))) + (k : ℤ) * ((k : ℤ) - 1)) :
        LaurentPolynomial ℤ) =
      T (2 * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2 - ((b : ℤ) + k) ^ 2 - ((a : ℤ) - k) ^ 2)) *
        T (((N : ℤ) - 1 - 2 * (a : ℤ)) * ((N : ℤ) - 1 - 2 * (b : ℤ)) +
          (k : ℤ) * ((k : ℤ) - 1)) := by
    rw [← T_add, hA, hB]
    congr 1
    ring
  have hsign : ((-1 : LaurentPolynomial ℤ) ^ k) * (-1) ^ k = 1 := by
    rw [← mul_pow]
    simp
  rw [hT]
  linear_combination
    (-(T (2 * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2 - ((b : ℤ) + k) ^ 2 - ((a : ℤ) - k) ^ 2)) *
      T (((N : ℤ) - 1 - 2 * (a : ℤ)) * ((N : ℤ) - 1 - 2 * (b : ℤ)) + (k : ℤ) * ((k : ℤ) - 1)) *
      qBinomial v (N - (a + 1) + k) k * (T 2 - T (-2)) ^ k * qFactorial v k *
      qBinomial v (b + k) k)) * hsign

/-- The building block of `B₊` at the reversed labels is a power of `T` times the image under
`T ↦ T⁻¹` of the building block of `B₋`. -/
theorem fPlus_rev {N a b : ℕ} (k : ℕ) (ha : a < N) (hb : b < N) :
    fPlus N N (N - (a + 1)) (N - (b + 1)) k =
      T (2 * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2 - ((b : ℤ) - k) ^ 2 - ((a : ℤ) + k) ^ 2)) *
        invert (fMinus N N a b k) := by
  have hA : ((N - (a + 1) : ℕ) : ℤ) = (N : ℤ) - 1 - a := by omega
  have hB : ((N - (b + 1) : ℕ) : ℤ) = (N : ℤ) - 1 - b := by omega
  unfold fMinus fPlus
  have e1 : (N : ℤ) - 1 + (k : ℤ) - ((N - (a + 1) : ℕ) : ℤ) = ((a + k : ℕ) : ℤ) := by
    rw [hA]
    push_cast
    ring
  have e2 : (N : ℤ) - 1 + (k : ℤ) - (b : ℤ) = ((N - (b + 1) + k : ℕ) : ℤ) := by
    push_cast
    rw [hB]
    ring
  rw [e1, e2, map_mul, map_mul, invert_T, invert_qBinomial,
    invert_braceFactorial_natCast, braceFactorial_natCast, braceFactorial_natCast]
  have hT : (T (-((((N : ℤ) - 1 - 2 * ((N - (a + 1) : ℕ) : ℤ)) *
        ((N : ℤ) - 1 - 2 * ((N - (b + 1) : ℕ) : ℤ))) + (k : ℤ) * ((k : ℤ) - 1))) :
        LaurentPolynomial ℤ) =
      T (2 * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2 - ((b : ℤ) - k) ^ 2 - ((a : ℤ) + k) ^ 2)) *
        T (-((((N : ℤ) - 1 - 2 * (a : ℤ) - 2 * (k : ℤ)) *
          ((N : ℤ) - 1 - 2 * (b : ℤ) + 2 * (k : ℤ))) +
          (k : ℤ) * ((k : ℤ) - 1))) := by
    rw [← T_add, hA, hB]
    congr 1
    ring
  rw [hT]
  ring

/-- The entry of `B₋` at the reversed labels is a power of `T` times the image under
`T ↦ T⁻¹` of the entry of `B₊`. -/
theorem bMinus_rev {N : ℕ} (a b c d : Fin N) :
    bMinus N N (Fin.rev a) (Fin.rev b) (Fin.rev c) (Fin.rev d) =
      T (2 * (((a : ℕ) : ℤ) ^ 2 + ((b : ℕ) : ℤ) ^ 2 - ((c : ℕ) : ℤ) ^ 2 - ((d : ℕ) : ℤ) ^ 2)) *
        invert (bPlus N N a b c d) := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  unfold bMinus bPlus
  simp only [Fin.val_rev]
  by_cases h : (b : ℕ) ≤ c ∧ (c : ℕ) + d = a + b
  · have h' : N - ((c : ℕ) + 1) ≤ N - ((b : ℕ) + 1) ∧
        N - ((c : ℕ) + 1) + (N - ((d : ℕ) + 1)) = N - ((a : ℕ) + 1) + (N - ((b : ℕ) + 1)) := by
      omega
    have e1 : N - ((b : ℕ) + 1) - (N - ((c : ℕ) + 1)) = (c : ℕ) - b := by omega
    have hk1 : (((c : ℕ) - (b : ℕ) : ℕ) : ℤ) = ((c : ℕ) : ℤ) - ((b : ℕ) : ℤ) := by omega
    have hk2 : ((a : ℕ) : ℤ) - (((c : ℕ) : ℤ) - ((b : ℕ) : ℤ)) = ((d : ℕ) : ℤ) := by omega
    rw [if_pos h, if_pos h', e1, fMinus_rev _ ha hb, hk1,
      show ((b : ℕ) : ℤ) + (((c : ℕ) : ℤ) - ((b : ℕ) : ℤ)) = ((c : ℕ) : ℤ) by ring, hk2]
  · have h' : ¬ (N - ((c : ℕ) + 1) ≤ N - ((b : ℕ) + 1) ∧
        N - ((c : ℕ) + 1) + (N - ((d : ℕ) + 1)) = N - ((a : ℕ) + 1) + (N - ((b : ℕ) + 1))) := by
      omega
    rw [if_neg h, if_neg h', map_zero, mul_zero]

/-- The entry of `B₊` at the reversed labels is a power of `T` times the image under
`T ↦ T⁻¹` of the entry of `B₋`. -/
theorem bPlus_rev {N : ℕ} (a b c d : Fin N) :
    bPlus N N (Fin.rev a) (Fin.rev b) (Fin.rev c) (Fin.rev d) =
      T (2 * (((a : ℕ) : ℤ) ^ 2 + ((b : ℕ) : ℤ) ^ 2 - ((c : ℕ) : ℤ) ^ 2 - ((d : ℕ) : ℤ) ^ 2)) *
        invert (bMinus N N a b c d) := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  unfold bMinus bPlus
  simp only [Fin.val_rev]
  by_cases h : (c : ℕ) ≤ b ∧ (c : ℕ) + d = a + b
  · have h' : N - ((b : ℕ) + 1) ≤ N - ((c : ℕ) + 1) ∧
        N - ((c : ℕ) + 1) + (N - ((d : ℕ) + 1)) = N - ((a : ℕ) + 1) + (N - ((b : ℕ) + 1)) := by
      omega
    have e1 : N - ((c : ℕ) + 1) - (N - ((b : ℕ) + 1)) = (b : ℕ) - c := by omega
    have hk1 : (((b : ℕ) - (c : ℕ) : ℕ) : ℤ) = ((b : ℕ) : ℤ) - ((c : ℕ) : ℤ) := by omega
    have hk2 : ((a : ℕ) : ℤ) + (((b : ℕ) : ℤ) - ((c : ℕ) : ℤ)) = ((d : ℕ) : ℤ) := by omega
    rw [if_pos h, if_pos h', e1, fPlus_rev _ ha hb, hk1,
      show ((b : ℕ) : ℤ) - (((b : ℕ) : ℤ) - ((c : ℕ) : ℤ)) = ((c : ℕ) : ℤ) by ring, hk2]
  · have h' : ¬ (N - ((b : ℕ) + 1) ≤ N - ((c : ℕ) + 1) ∧
        N - ((c : ℕ) + 1) + (N - ((d : ℕ) + 1)) = N - ((a : ℕ) + 1) + (N - ((b : ℕ) + 1))) := by
      omega
    rw [if_neg h, if_neg h', map_zero, mul_zero]

/-! ### The matrix of the mirror word -/

/-- The sum of the squares of the labels of a labelling of the strands. -/
def squareSum {N m : ℕ} (a : Fin m → Fin N) : ℤ :=
  ∑ j, (((a j : Fin N) : ℕ) : ℤ) ^ 2

/-- The labelling with every label `c` replaced by `N - 1 - c`. -/
def revLabel {N m : ℕ} (a : Fin m → Fin N) : Fin m → Fin N := fun j => Fin.rev (a j)

/-- Reversing the labels is injective. -/
theorem revLabel_injective {N m : ℕ} : Function.Injective (revLabel : (Fin m → Fin N) → _) :=
  fun _ _ h => funext fun j => Fin.rev_injective (congrFun h j)

/-- The matrix of the inverse of a letter at the reversed labellings is a power of `T` times the
image under `T ↦ T⁻¹` of the matrix of the letter. -/
theorem letterMatrix_rev (N m : ℕ) (x : Fin (m - 1) × Bool) (b a : Fin m → Fin N) :
    YangBaxter.letterMatrix (rPlus N) (rMinus N) m (x.1, !x.2) (revLabel b) (revLabel a) =
      T (2 * (squareSum a - squareSum b)) *
        invert (YangBaxter.letterMatrix (rPlus N) (rMinus N) m x b a) := by
  obtain ⟨i, s⟩ := x
  unfold YangBaxter.letterMatrix
  dsimp only
  by_cases h : ∀ j : Fin m, j.val ≠ i.val → j.val ≠ i.val + 1 → b j = a j
  · have h' : ∀ j : Fin m, j.val ≠ i.val → j.val ≠ i.val + 1 → revLabel b j = revLabel a j :=
      fun j h1 h2 => congrArg Fin.rev (h j h1 h2)
    have hne : (⟨i.val, by omega⟩ : Fin m) ≠ ⟨i.val + 1, by omega⟩ := by
      intro hh
      have := congrArg Fin.val hh
      simp at this
    have hs : squareSum a - squareSum b =
        ((((a ⟨i.val, by omega⟩ : Fin N) : ℕ) : ℤ) ^ 2 -
            (((b ⟨i.val, by omega⟩ : Fin N) : ℕ) : ℤ) ^ 2) +
          ((((a ⟨i.val + 1, by omega⟩ : Fin N) : ℕ) : ℤ) ^ 2 -
            (((b ⟨i.val + 1, by omega⟩ : Fin N) : ℕ) : ℤ) ^ 2) := by
      unfold squareSum
      rw [← Finset.sum_sub_distrib]
      refine Fintype.sum_eq_add _ _ hne fun j hj => ?_
      have h1 : j.val ≠ i.val := fun hh => hj.1 (Fin.ext hh)
      have h2 : j.val ≠ i.val + 1 := fun hh => hj.2 (Fin.ext hh)
      rw [h j h1 h2, sub_self]
    rw [if_pos h, if_pos h', hs]
    cases s
    · refine (bPlus_rev (a ⟨i.val, by omega⟩) (a ⟨i.val + 1, by omega⟩) (b ⟨i.val, by omega⟩)
        (b ⟨i.val + 1, by omega⟩)).trans ?_
      congr 2
      ring
    · refine (bMinus_rev (a ⟨i.val, by omega⟩) (a ⟨i.val + 1, by omega⟩) (b ⟨i.val, by omega⟩)
        (b ⟨i.val + 1, by omega⟩)).trans ?_
      congr 2
      ring
  · have h' : ¬ ∀ j : Fin m, j.val ≠ i.val → j.val ≠ i.val + 1 → revLabel b j = revLabel a j :=
      fun hh => h fun j h1 h2 => Fin.rev_injective (hh j h1 h2)
    rw [if_neg h, if_neg h', map_zero, mul_zero]

/-- **The operator of the mirror image of a braid word.**  The entry of the matrix of the word
with every generator exchanged with its inverse, at the labellings with every label `c`
replaced by `N - 1 - c`, is the image under `T ↦ T⁻¹` of the entry of the matrix of the word,
times `T` to the power twice the difference of the sums of the squares of the labels. -/
theorem braidMatrix_mirror_apply (N m : ℕ) (w : List (Fin (m - 1) × Bool))
    (b a : Fin m → Fin N) :
    braidMatrix N m (w.map fun x => (x.1, !x.2)) (revLabel b) (revLabel a) =
      T (2 * (squareSum a - squareSum b)) * invert (braidMatrix N m w b a) := by
  unfold braidMatrix
  induction w generalizing b a with
  | nil =>
    rw [List.map_nil, YangBaxter.wordMatrix_nil]
    by_cases hba : b = a
    · rw [hba, Matrix.one_apply_eq, Matrix.one_apply_eq, sub_self, mul_zero, T_zero, map_one,
        mul_one]
    · rw [Matrix.one_apply_ne hba, Matrix.one_apply_ne fun hh => hba (revLabel_injective hh),
        map_zero, mul_zero]
  | cons x w ih =>
    rw [List.map_cons, YangBaxter.wordMatrix_cons, YangBaxter.wordMatrix_cons, Matrix.mul_apply,
      Matrix.mul_apply, map_sum, Finset.mul_sum,
      ← Equiv.sum_comp (Equiv.piCongrRight fun _ : Fin m => (Fin.revPerm : Equiv.Perm (Fin N)))]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h1 := letterMatrix_rev N m x b c
    have h2 := ih c a
    have hT : (T (2 * (squareSum c - squareSum b)) : LaurentPolynomial ℤ) *
        T (2 * (squareSum a - squareSum c)) = T (2 * (squareSum a - squareSum b)) := by
      rw [← T_add]
      congr 1
      ring
    change YangBaxter.letterMatrix (rPlus N) (rMinus N) m (x.1, !x.2) (revLabel b) (revLabel c) *
      YangBaxter.wordMatrix (rPlus N) (rMinus N) m (w.map fun x => (x.1, !x.2)) (revLabel c)
        (revLabel a) = _
    rw [h1, h2, map_mul]
    linear_combination (invert (YangBaxter.letterMatrix (rPlus N) (rMinus N) m x b c) *
      invert (YangBaxter.wordMatrix (rPlus N) (rMinus N) m w c a)) * hT

/-! ### The polynomials of the mirror word -/

/-- The exponent sum of the mirror image of a word is the opposite of its exponent sum. -/
theorem wordExponent_map_not {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    wordExponent (w.map fun x => (x.1, !x.2)) = -wordExponent w := by
  unfold wordExponent
  induction w with
  | nil => simp
  | cons x w ih =>
    obtain ⟨i, s⟩ := x
    rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
    cases s <;> simp <;> ring

/-- The unnormalised coloured Jones polynomial of a braid word on at least one strand, for a
positive colour, as a quantum trace over all the strands: the sum of the diagonal entries of the
matrix of the word, each with the entry of `K⁻¹` on all the strands, times the factor of the
framing. -/
theorem unnormalized_eq_sum (n m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) :
    unnormalized (n + 1) (m + 1) w =
      T (((n : ℤ) ^ 2 + 2 * (n : ℤ)) * wordExponent w) *
        ∑ a : Fin (m + 1) → Fin (n + 1), braidMatrix (n + 1) (m + 1) w a a *
          T (-(2 * ∑ j, ((n : ℤ) - 2 * (((a j : Fin (n + 1)) : ℕ) : ℤ)))) := by
  rw [unnormalized_succ_succ]
  unfold braidInvariant braidTrace
  rw [← braidMatrix_succ, ← wordExponent_eq_exponentSum]
  congr 1
  unfold kSet
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal, val_v_inv_zpow]

/-- **The coloured Jones polynomial of a mirror image.**  Exchanging every generator of a braid
word with its inverse, which replaces the closure of the word by its mirror image, changes the
unnormalised coloured Jones polynomial by the substitution `T ↦ T⁻¹`. -/
theorem unnormalized_mirror (N m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) :
    unnormalized N (m + 1) (w.map fun x => (x.1, !x.2)) = invert (unnormalized N (m + 1) w) := by
  rcases N with _ | n
  · rw [unnormalized_zero, unnormalized_zero, map_zero]
  rw [unnormalized_eq_sum, unnormalized_eq_sum, map_mul, invert_T, map_sum, wordExponent_map_not,
    mul_neg]
  congr 1
  rw [← Equiv.sum_comp (Equiv.piCongrRight fun _ : Fin (m + 1) =>
    (Fin.revPerm : Equiv.Perm (Fin (n + 1))))]
  refine Finset.sum_congr rfl fun a _ => ?_
  change braidMatrix (n + 1) (m + 1) (w.map fun x => (x.1, !x.2)) (revLabel a) (revLabel a) *
    T (-(2 * ∑ j, ((n : ℤ) - 2 * (((revLabel a j : Fin (n + 1)) : ℕ) : ℤ)))) = _
  rw [braidMatrix_mirror_apply, sub_self, mul_zero, T_zero, one_mul, map_mul, invert_T, neg_neg]
  congr 2
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := (a j).isLt
  unfold revLabel
  rw [Fin.val_rev]
  omega

/-- **The normalised coloured Jones polynomial of a mirror image**: exchanging every generator
of a braid word with its inverse changes the normalised coloured Jones polynomial by the
substitution `T ↦ T⁻¹`. -/
theorem normalized_mirror (N m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) :
    normalized N (m + 1) (w.map fun x => (x.1, !x.2)) = invert (normalized N (m + 1) w) := by
  rcases N with _ | n
  · rw [normalized_zero_succ, normalized_zero_succ, map_zero]
  have h := unnormalized_mirror (n + 1) m w
  rw [unnormalized_succ, unnormalized_succ, map_mul, invert_qInt] at h
  have hne : qInt v ((n + 1 : ℕ) : ℤ) ≠ 0 := by
    rw [Nat.cast_succ]
    exact qInt_v_succ_ne_zero n
  exact mul_left_cancel₀ hne h

/-- The value at a unit `ζ` of `ℂ` of the unnormalised coloured Jones polynomial of the mirror
image of a braid word is the value at `ζ⁻¹` of the polynomial of the word. -/
theorem eval₂_unnormalized_mirror (N m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) (ζ : ℂˣ) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ) ζ
        (unnormalized N (m + 1) (w.map fun x => (x.1, !x.2))) =
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) ζ⁻¹ (unnormalized N (m + 1) w) := by
  rw [unnormalized_mirror, eval₂_invert]

/-- The value at a unit `ζ` of `ℂ` of the normalised coloured Jones polynomial of the mirror
image of a braid word is the value at `ζ⁻¹` of the polynomial of the word. -/
theorem eval₂_normalized_mirror (N m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) (ζ : ℂˣ) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ) ζ
        (normalized N (m + 1) (w.map fun x => (x.1, !x.2))) =
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) ζ⁻¹ (normalized N (m + 1) w) := by
  rw [normalized_mirror, eval₂_invert]

/-- At a complex number of absolute value `1`, for instance a root of unity, the normalised
coloured Jones polynomials of a braid word and of its mirror image have values of the same
absolute value. -/
theorem norm_eval₂_normalized_mirror (N m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) (ζ : ℂˣ)
    (hζ : ‖(ζ : ℂ)‖ = 1) :
    ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) ζ
        (normalized N (m + 1) (w.map fun x => (x.1, !x.2)))‖ =
      ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) ζ (normalized N (m + 1) w)‖ := by
  have h : ζ⁻¹ = Units.map (starRingEnd ℂ : ℂ →* ℂ) ζ := by
    ext
    rw [Units.val_inv_eq_inv_val, Units.coe_map]
    exact Complex.inv_eq_conj hζ
  rw [eval₂_normalized_mirror, h, norm_eval₂_conj]

end ColoredJones
