/-
The operators of the coloured Jones state sum are the braidings of quantum `sl₂`.
-/
import Canon.Lemmas.ColoredJones.StateSum
import Canon.Lemmas.ColoredJones.BrokenTrace
import Canon.Lemmas.QuantumGroup.Sl2RMatrix.Braiding
import Canon.Lemmas.Braid.Stabilisation
import Canon.Lemmas.YangBaxter.OneTangle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The coloured Jones state sum and the braid group

The matrices `B₊` and `B₋` of the state sum for the coloured Jones polynomial are, up to a power
of `T`, the braiding of quantum `sl₂` on the tensor square of a Weyl module and its inverse.
Hence they satisfy the relations of the braid group, and the matrix of a braid word, its
exponent sum and its coloured Jones polynomial depend only on the braid that the word
represents.

The operators of braids commute with the action of quantum `sl₂` on the tensor power.  By
Schur's lemma the partial quantum trace of the braiding over the second tensor factor is a
scalar, and the quantum trace with all the strands closed is `[N]` times the quantum trace with
the first strand cut open.  It follows that the coloured Jones polynomial does not change under
the Markov moves: conjugation in a braid group and the two stabilisations.

## Main definitions

* `ColoredJones.braidRep n m`: the representation of the braid group on `m` strands on the
  `m`-th tensor power of the `(n + 1)`-dimensional space.
* `ColoredJones.braidTrace n m γ`: the quantum trace of the operator of the braid `γ`.
* `ColoredJones.braidInvariant n m γ`: the quantum trace with the factor of the framing.

## Main results

* `ColoredJones.rPlus_succ`, `ColoredJones.rMinus_succ`: `B₊` and `B₋` in terms of the braiding
  of quantum `sl₂`.
* `ColoredJones.braidMatrix_congr`: the matrix of a word depends only on its braid.
* `ColoredJones.normalized_congr`: so does the normalised coloured Jones polynomial.
* `ColoredJones.braidTrace_conj`, `ColoredJones.braidTrace_stab`,
  `ColoredJones.braidTrace_stab_inv`: the quantum trace under the Markov moves.
* `ColoredJones.unnormalized_succ_succ`: the unnormalised coloured Jones polynomial of a word is
  the invariant `ColoredJones.braidInvariant` of its braid.
* `ColoredJones.oneTangle_eq_smul_one`: the operator of a word with all the strands but the
  first closed up is a scalar, the normalised polynomial without the factor of the framing.
* `ColoredJones.normalized_eq_of_markovEquiv`, `ColoredJones.unnormalized_eq_of_markovEquiv`:
  words with Markov equivalent braids have the same coloured Jones polynomials.
* `ColoredJones.normalized_append_comm`, `ColoredJones.normalized_stabWord`: the two Markov
  moves on words.
* `ColoredJones.norm_eval₂_exp_neg`: a Laurent polynomial with integer coefficients has the same
  absolute value at `T = exp (2πi/(4N))` and at `T = exp (-2πi/(4N))`.
-/

open LaurentPolynomial QuantumGroup QuantumGroup.Sl2RMatrix

namespace ColoredJones

/-- The monomial of a finite sum of exponents is the product of the monomials. -/
theorem T_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (T (∑ i ∈ s, f i) : LaurentPolynomial ℤ) = ∏ i ∈ s, T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, T_add, ih]

/-- The element `{j}` is `v - v⁻¹` times the quantum integer `[j]`. -/
theorem brace_eq_qInt (j : ℤ) : brace j = (T 2 - T (-2)) * qInt v j := by
  have h := sub_inv_mul_qInt v j
  rw [val_v_zpow, val_v_zpow] at h
  rw [brace, ← mul_neg]
  exact h.symm

/-- The product `{M}_k` is `(v - v⁻¹) ^ k [k]! [M choose k]`. -/
theorem braceFactorial_natCast (M k : ℕ) :
    braceFactorial (M : ℤ) k = (T 2 - T (-2)) ^ k * (qFactorial v k * qBinomial v M k) := by
  induction k with
  | zero => simp [braceFactorial]
  | succ k ih =>
    have hstep : braceFactorial (M : ℤ) (k + 1) =
        braceFactorial (M : ℤ) k * brace ((M : ℤ) - k) := by
      unfold braceFactorial
      rw [Finset.prod_range_succ]
    rw [hstep, ih, brace_eq_qInt, qFactorial_succ]
    rcases le_or_gt k M with h | h
    · have h2 := Sl2Weyl.qBinomial_mul_qInt_sub v M k
      rw [Nat.cast_sub h] at h2
      rw [pow_succ]
      linear_combination (T 2 - T (-2)) ^ k * (T 2 - T (-2)) * qFactorial v k * h2
    · rw [qBinomial_eq_zero_of_lt v h, qBinomial_eq_zero_of_lt v (by omega)]
      ring

/-- The coefficient of the divided powers in the quasi-`R`-matrix, for `v = T²`. -/
theorem dcoeff_v (k : ℕ) :
    dcoeff v k =
      (-1) ^ k * T (-((k : ℤ) * ((k : ℤ) - 1))) * (T 2 - T (-2)) ^ k * qFactorial v k := by
  unfold dcoeff
  have h1 : ((v⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T (-2) := rfl
  have h2 : ((v : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T 2 := rfl
  rw [h1, h2, T_pow]
  have h3 : ((k.choose 2 : ℕ) : ℤ) * (-2) = -((k : ℤ) * ((k : ℤ) - 1)) := by
    have := two_mul_choose_two_add k
    have h4 : (2 * (k.choose 2 : ℤ) + k) = k * k := by exact_mod_cast this
    linarith
  rw [h3]

/-- The coefficient of the divided powers in the inverse quasi-`R`-matrix, for `v = T²`. -/
theorem dcoeff_v_inv (k : ℕ) :
    dcoeff v⁻¹ k = T ((k : ℤ) * ((k : ℤ) - 1)) * (T 2 - T (-2)) ^ k * qFactorial v k := by
  unfold dcoeff
  have h1 : ((v⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T (-2) := rfl
  have h2 : ((v : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T 2 := rfl
  rw [inv_inv, h1, h2, T_pow, qFactorial_inv]
  have h3 : ((k.choose 2 : ℕ) : ℤ) * 2 = (k : ℤ) * ((k : ℤ) - 1) := by
    have := two_mul_choose_two_add k
    have h4 : (2 * (k.choose 2 : ℤ) + k) = k * k := by exact_mod_cast this
    linarith
  rw [h3]
  have h5 : (T (-2) - T 2 : LaurentPolynomial ℤ) ^ k = (-1) ^ k * (T 2 - T (-2)) ^ k := by
    rw [← mul_pow]
    congr 1
    ring
  rw [h5]
  have h6 : ((-1 : LaurentPolynomial ℤ) ^ k) * (-1) ^ k = 1 := by
    rw [← mul_pow]
    simp
  linear_combination T ((k : ℤ) * ((k : ℤ) - 1)) * (T 2 - T (-2)) ^ k * qFactorial v k * h6

/-- The matrix `B₊` of the coloured Jones state sum is a power of `T` times the braiding of
quantum `sl₂` on the tensor square of the Weyl module. -/
theorem rPlus_succ (n : ℕ) :
    rPlus (n + 1) = (T (-(n : ℤ) ^ 2) : LaurentPolynomial ℤ) • braidingPair v n := by
  ext ⟨c, d⟩ ⟨a, b⟩ : 1
  rw [Matrix.smul_apply, smul_eq_mul]
  change bPlus (n + 1) (n + 1) a b c d = _
  unfold bPlus braidingPair
  rw [Matrix.of_apply]
  simp only
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    have hc := c.isLt
    have hd := d.isLt
    have ha := a.isLt
    rw [Finset.sum_eq_single ((c : ℕ) - (b : ℕ))]
    · rw [Sl2Weyl.EDiv_apply, Sl2Weyl.FDiv_apply, if_pos (by omega), if_pos (by omega)]
      unfold fPlus cartanFun
      rw [val_v_zpow, dcoeff_v]
      have e1 : (((n + 1 : ℕ) : ℤ) - 1 + ((c : ℕ) - (b : ℕ) : ℕ) - (a : ℕ)) =
          ((n - (d : ℕ) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub h1, Nat.cast_sub (show (d : ℕ) ≤ n by omega)]
        have : ((c : ℕ) : ℤ) + (d : ℕ) = (a : ℕ) + (b : ℕ) := by exact_mod_cast h2
        linarith
      have e2 : (b : ℕ) + ((c : ℕ) - (b : ℕ)) = (c : ℕ) := by omega
      rw [e1, e2, braceFactorial_natCast]
      have e3 : (T (-((((n + 1 : ℕ) : ℤ) - 1 - 2 * ((a : ℕ) : ℤ)) *
          (((n + 1 : ℕ) : ℤ) - 1 - 2 * ((b : ℕ) : ℤ)) +
          (((c : ℕ) - (b : ℕ) : ℕ) : ℤ) * ((((c : ℕ) - (b : ℕ) : ℕ) : ℤ) - 1))) :
          LaurentPolynomial ℤ) =
          T (-(n : ℤ) ^ 2) * (T (-((((c : ℕ) - (b : ℕ) : ℕ) : ℤ) *
            ((((c : ℕ) - (b : ℕ) : ℕ) : ℤ) - 1))) *
          T (2 * ((n : ℤ) * (((a : ℕ) : ℤ) + ((b : ℕ) : ℤ)) -
            2 * ((a : ℕ) : ℤ) * ((b : ℕ) : ℤ)))) := by
        rw [← T_add, ← T_add]
        congr 1
        push_cast
        ring
      rw [e3]
      ring
    · intro m _ hm
      rw [Sl2Weyl.FDiv_apply, if_neg (by omega), mul_zero, mul_zero]
    · intro hm
      exact absurd (Finset.mem_range.mpr (by omega)) hm
  · rw [Finset.sum_eq_zero, zero_mul, mul_zero]
    intro m _
    rw [Sl2Weyl.EDiv_apply, Sl2Weyl.FDiv_apply]
    by_cases h3 : (c : ℕ) = (b : ℕ) + m
    · rw [if_neg, zero_mul, mul_zero]
      intro h4
      exact h ⟨by omega, by omega⟩
    · rw [if_neg h3, mul_zero, mul_zero]

/-- The matrix `B₋` of the coloured Jones state sum is a power of `T` times the inverse of the
braiding of quantum `sl₂` on the tensor square of the Weyl module. -/
theorem rMinus_succ (n : ℕ) :
    rMinus (n + 1) = (T ((n : ℤ) ^ 2) : LaurentPolynomial ℤ) • braidingPairInv v n := by
  ext ⟨c, d⟩ ⟨a, b⟩ : 1
  rw [Matrix.smul_apply, smul_eq_mul]
  change bMinus (n + 1) (n + 1) a b c d = _
  unfold bMinus braidingPairInv
  rw [Matrix.of_apply]
  simp only
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    have hc := c.isLt
    have hd := d.isLt
    have hb := b.isLt
    rw [Finset.sum_eq_single ((b : ℕ) - (c : ℕ))]
    · rw [Sl2Weyl.EDiv_apply, Sl2Weyl.FDiv_apply, if_pos (by omega), if_pos (by omega)]
      unfold fMinus cartanFun
      rw [inv_zpow', val_v_zpow, dcoeff_v_inv, qBinomial_inv, qBinomial_inv]
      have e1 : (((n + 1 : ℕ) : ℤ) - 1 + ((b : ℕ) - (c : ℕ) : ℕ) - (b : ℕ)) =
          ((n - (c : ℕ) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub h1, Nat.cast_sub (show (c : ℕ) ≤ n by omega)]
        ring
      have e2 : (a : ℕ) + ((b : ℕ) - (c : ℕ)) = (d : ℕ) := by omega
      rw [e1, e2, braceFactorial_natCast]
      have e3 : (T ((((n + 1 : ℕ) : ℤ) - 1 - 2 * ((a : ℕ) : ℤ) -
            2 * (((b : ℕ) - (c : ℕ) : ℕ) : ℤ)) *
          (((n + 1 : ℕ) : ℤ) - 1 - 2 * ((b : ℕ) : ℤ) + 2 * (((b : ℕ) - (c : ℕ) : ℕ) : ℤ)) +
          (((b : ℕ) - (c : ℕ) : ℕ) : ℤ) * ((((b : ℕ) - (c : ℕ) : ℕ) : ℤ) - 1)) :
          LaurentPolynomial ℤ) =
          T ((n : ℤ) ^ 2) * (T (2 * -((n : ℤ) * (((c : ℕ) : ℤ) + ((d : ℕ) : ℤ)) -
            2 * ((c : ℕ) : ℤ) * ((d : ℕ) : ℤ))) *
          T ((((b : ℕ) - (c : ℕ) : ℕ) : ℤ) * ((((b : ℕ) - (c : ℕ) : ℕ) : ℤ) - 1))) := by
        rw [← T_add, ← T_add]
        congr 1
        have h3 : ((c : ℕ) : ℤ) + (d : ℕ) = (a : ℕ) + (b : ℕ) := by exact_mod_cast h2
        have h4 : ((d : ℕ) : ℤ) = (a : ℕ) + (b : ℕ) - (c : ℕ) := by linarith
        push_cast [Nat.cast_sub h1]
        rw [h4]
        ring
      rw [e3]
      ring
    · intro m _ hm
      rw [Sl2Weyl.EDiv_apply, if_neg (by omega), zero_mul, mul_zero]
    · intro hm
      exact absurd (Finset.mem_range.mpr (by omega)) hm
  · rw [Finset.sum_eq_zero, mul_zero, mul_zero]
    intro m _
    rw [Sl2Weyl.EDiv_apply, Sl2Weyl.FDiv_apply]
    by_cases h3 : (c : ℕ) + m = (b : ℕ)
    · have h4 : ¬ ((d : ℕ) = (a : ℕ) + m) := fun h4 => h ⟨by omega, by omega⟩
      rw [if_neg h4, mul_zero, mul_zero]
    · rw [if_neg h3, zero_mul, mul_zero]

/-- The first of the two strands that the letter `x` acts on. -/
def strand {m : ℕ} (x : Fin (m - 1)) : Fin m := ⟨x.val, by omega⟩

/-- The second of the two strands that the letter `x` acts on. -/
def strandSucc {m : ℕ} (x : Fin (m - 1)) : Fin m := ⟨x.val + 1, by omega⟩

/-- The two strands of a letter are different. -/
theorem strand_ne_strandSucc {m : ℕ} (x : Fin (m - 1)) : strand x ≠ strandSucc x := by
  intro h
  have := congrArg Fin.val h
  simp [strand, strandSucc] at this

/-- The matrix of a generator is a power of `T` times the braiding of quantum `sl₂` on the two
strands of the generator. -/
theorem letterMatrix_true (n m : ℕ) (x : Fin (m - 1)) :
    YangBaxter.letterMatrix (rPlus (n + 1)) (rMinus (n + 1)) m (x, true) =
      (T (-(n : ℤ) ^ 2) : LaurentPolynomial ℤ) • braiding v n (strand x) (strandSucc x) := by
  ext b a : 1
  rw [Matrix.smul_apply, braiding_apply v n (strand_ne_strandSucc x), smul_eq_mul]
  unfold YangBaxter.letterMatrix
  simp only [cond_true]
  by_cases h : ∀ l, l ≠ strand x → l ≠ strandSucc x → b l = a l
  · rw [if_pos h, if_pos fun l h1 h2 => h l (fun hh => h1 (congrArg Fin.val hh)) fun hh =>
      h2 (congrArg Fin.val hh), rPlus_succ, Matrix.smul_apply, smul_eq_mul]
    rfl
  · rw [if_neg h, if_neg fun h' => h fun l h1 h2 => h' l (fun hh => h1 (Fin.ext hh)) fun hh =>
      h2 (Fin.ext hh), mul_zero]

/-- The matrix of the inverse of a generator is a power of `T` times the inverse of the braiding
of quantum `sl₂` on the two strands of the generator. -/
theorem letterMatrix_false (n m : ℕ) (x : Fin (m - 1)) :
    YangBaxter.letterMatrix (rPlus (n + 1)) (rMinus (n + 1)) m (x, false) =
      (T ((n : ℤ) ^ 2) : LaurentPolynomial ℤ) • braidingInv v n (strand x) (strandSucc x) := by
  ext b a : 1
  rw [Matrix.smul_apply, braidingInv_apply v n (strand_ne_strandSucc x), smul_eq_mul]
  unfold YangBaxter.letterMatrix
  simp only [cond_false]
  by_cases h : ∀ l, l ≠ strand x → l ≠ strandSucc x → b l = a l
  · rw [if_pos h, if_pos fun l h1 h2 => h l (fun hh => h1 (congrArg Fin.val hh)) fun hh =>
      h2 (congrArg Fin.val hh), rMinus_succ, Matrix.smul_apply, smul_eq_mul]
    rfl
  · rw [if_neg h, if_neg fun h' => h fun l h1 h2 => h' l (fun hh => h1 (Fin.ext hh)) fun hh =>
      h2 (Fin.ext hh), mul_zero]

/-- The matrix of a generator of the braid group on `m` strands, as a unit of the ring of
matrices: its inverse is the matrix of the inverse letter. -/
noncomputable def letterUnit (n m : ℕ) (x : Fin (m - 1)) :
    (Matrix (Fin m → Fin (n + 1)) (Fin m → Fin (n + 1)) (LaurentPolynomial ℤ))ˣ where
  val := (T (-(n : ℤ) ^ 2) : LaurentPolynomial ℤ) • braiding v n (strand x) (strandSucc x)
  inv := (T ((n : ℤ) ^ 2) : LaurentPolynomial ℤ) • braidingInv v n (strand x) (strandSucc x)
  val_inv := by
    rw [smul_mul_smul_comm, braiding_mul_braidingInv v n (strand_ne_strandSucc x), ← T_add,
      neg_add_cancel, T_zero, one_smul]
  inv_val := by
    rw [smul_mul_smul_comm, braidingInv_mul_braiding v n (strand_ne_strandSucc x), ← T_add,
      add_neg_cancel, T_zero, one_smul]

/-- The representation of the braid group on `m` strands on the `m`-th tensor power of the
`(n + 1)`-dimensional space, by the matrices of the coloured Jones state sum. -/
noncomputable def braidRep (n m : ℕ) :
    Braid.BraidGroup m →*
      (Matrix (Fin m → Fin (n + 1)) (Fin m → Fin (n + 1)) (LaurentPolynomial ℤ))ˣ :=
  Braid.BraidGroup.lift (letterUnit n m)
    (fun i j h => by
      have h1 : strand i ≠ strand j := fun hh => by
        have := congrArg Fin.val hh; simp [strand] at this; omega
      have h2 : strand i ≠ strandSucc j := fun hh => by
        have := congrArg Fin.val hh; simp [strand, strandSucc] at this; omega
      have h3 : strandSucc i ≠ strand j := fun hh => by
        have := congrArg Fin.val hh; simp [strand, strandSucc] at this; omega
      have h4 : strandSucc i ≠ strandSucc j := fun hh => by
        have := congrArg Fin.val hh; simp [strandSucc] at this; omega
      refine Units.ext ?_
      change _ • braiding v n _ _ * _ • braiding v n _ _ =
        _ • braiding v n _ _ * _ • braiding v n _ _
      rw [smul_mul_smul_comm, smul_mul_smul_comm,
        (braiding_commute v n (strand_ne_strandSucc i) (strand_ne_strandSucc j) h1 h2 h3 h4).eq])
    (fun i j h => by
      have h0 : strandSucc i = strand j := Fin.ext (by simp [strand, strandSucc, h])
      have h1 : strand i ≠ strandSucc j := fun hh => by
        have := congrArg Fin.val hh; simp [strand, strandSucc] at this; omega
      refine Units.ext ?_
      change _ • braiding v n _ _ * _ • braiding v n _ _ * _ • braiding v n _ _ =
        _ • braiding v n _ _ * _ • braiding v n _ _ * _ • braiding v n _ _
      rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
        ← h0, braiding_braid v n (strand_ne_strandSucc i) h1 (h0 ▸ strand_ne_strandSucc j)])

/-- The matrix of a word, for the colour `n + 1`, is the value of the representation `braidRep`
on the braid of the word. -/
theorem braidMatrix_succ (n m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    braidMatrix (n + 1) m w = (braidRep n m (Braid.BraidGroup.mk m (FreeGroup.mk w))).val := by
  induction w with
  | nil =>
    have h1 : FreeGroup.mk ([] : List (Fin (m - 1) × Bool)) = 1 := rfl
    rw [braidMatrix, YangBaxter.wordMatrix_nil, h1, map_one, map_one, Units.val_one]
  | cons x w ih =>
    have hx : FreeGroup.mk (x :: w) = FreeGroup.mk [x] * FreeGroup.mk w := by
      rw [FreeGroup.mul_mk]
      rfl
    unfold braidMatrix at ih ⊢
    rw [YangBaxter.wordMatrix_cons, ih, hx, map_mul, map_mul, Units.val_mul]
    congr 1
    obtain ⟨i, b⟩ := x
    cases b
    · have h1 : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
      rw [h1, map_inv, map_inv, Braid.BraidGroup.mk_of, braidRep, Braid.BraidGroup.lift_σ,
        letterMatrix_false]
      rfl
    · have h1 : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
      rw [h1, Braid.BraidGroup.mk_of, braidRep, Braid.BraidGroup.lift_σ, letterMatrix_true]
      rfl

/-- **The matrix of a braid word depends only on the braid**: two words that represent the
same element of the braid group have the same matrix, for every colour. -/
theorem braidMatrix_congr (N m : ℕ) {w w' : List (Fin (m - 1) × Bool)}
    (h : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w')) :
    braidMatrix N m w = braidMatrix N m w' := by
  rcases N with _ | n
  · rcases m with _ | m
    · have : IsEmpty (Fin (0 - 1) × Bool) := ⟨fun x => Fin.elim0 x.1⟩
      rw [Subsingleton.elim w w']
    · exact Subsingleton.elim _ _
  · rw [braidMatrix_succ, braidMatrix_succ, h]

/-- For every colour the operator `B₋` is a right inverse of the braiding operator `B₊`. -/
theorem rPlus_mul_rMinus_eq_one (N : ℕ) : rPlus N * rMinus N = 1 := by
  have h : Braid.BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, false)]) =
      Braid.BraidGroup.mk 2 (FreeGroup.mk []) := by
    have e : (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, false)] : FreeGroup (Fin (2 - 1))) =
        FreeGroup.of 0 * (FreeGroup.of 0)⁻¹ := rfl
    rw [e, mul_inv_cancel]
    rfl
  have h1 := braidMatrix_congr N 2 h
  rw [braidMatrix, braidMatrix, YangBaxter.wordMatrix_nil, YangBaxter.wordMatrix_two] at h1
  have h3 := congrArg (fun M => M.submatrix (piFinTwoEquiv fun _ => Fin N).symm
    (piFinTwoEquiv fun _ => Fin N).symm) h1
  rw [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id,
    Matrix.submatrix_one_equiv] at h3
  simpa using h3

/-- The exponent sum of a word is the exponent sum of the braid that it represents. -/
theorem wordExponent_eq_exponentSum {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    wordExponent w = Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum m (Braid.BraidGroup.mk m (FreeGroup.mk w))) := by
  induction w with
  | nil =>
    have h1 : FreeGroup.mk ([] : List (Fin (m - 1) × Bool)) = 1 := rfl
    rw [h1, map_one, map_one]
    rfl
  | cons x w ih =>
    have hx : FreeGroup.mk (x :: w) = FreeGroup.mk [x] * FreeGroup.mk w := by
      rw [FreeGroup.mul_mk]
      rfl
    have hc : wordExponent (x :: w) = (bif x.2 then (1 : ℤ) else -1) + wordExponent w := by
      simp [wordExponent]
    rw [hc, ih, hx, map_mul, Braid.BraidGroup.toAdd_exponentSum_mul]
    congr 1
    obtain ⟨i, b⟩ := x
    cases b
    · have h1 : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
      rw [h1, map_inv, Braid.BraidGroup.mk_of, Braid.BraidGroup.toAdd_exponentSum_σ_inv]
      rfl
    · have h1 : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
      rw [h1, Braid.BraidGroup.mk_of, Braid.BraidGroup.toAdd_exponentSum_σ]
      rfl

/-- The exponent sum of a braid word depends only on the braid. -/
theorem wordExponent_congr {m : ℕ} {w w' : List (Fin (m - 1) × Bool)}
    (h : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w')) :
    wordExponent w = wordExponent w' := by
  rw [wordExponent_eq_exponentSum, wordExponent_eq_exponentSum, h]

/-- The unnormalised coloured Jones polynomial of a braid word depends only on the braid. -/
theorem unnormalized_congr (N m : ℕ) {w w' : List (Fin (m - 1) × Bool)}
    (h : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w')) :
    unnormalized N m w = unnormalized N m w' := by
  unfold unnormalized framed
  rw [braidMatrix_congr N m h, wordExponent_congr h]

/-- The framed coloured Jones polynomial is the unframed one times the factor of the framing:
`J^{fr,N} = v^{-(N² - 1) e / 2} J^N`, where `e` is the exponent sum of the word. -/
theorem framed_eq_T_mul_unnormalized (N m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    framed N m w = T (-(((N : ℤ) ^ 2 - 1) * wordExponent w)) * unnormalized N m w := by
  rw [unnormalized, ← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul]

/-- Two braid words, on any numbers of strands, with the same unnormalised coloured Jones
polynomial have the same normalised one: the quotient by `[N]` depends only on the polynomial
that is divided. -/
theorem normalized_eq_of_unnormalized_eq (N : ℕ) {m m' : ℕ} {w : List (Fin (m - 1) × Bool)}
    {w' : List (Fin (m' - 1) × Bool)} (h : unnormalized N m w = unnormalized N m' w') :
    normalized N m w = normalized N m' w' := by
  unfold normalized
  rw [h]

/-- **The normalised coloured Jones polynomial of a braid word depends only on the braid.** -/
theorem normalized_congr (N m : ℕ) {w w' : List (Fin (m - 1) × Bool)}
    (h : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w')) :
    normalized N m w = normalized N m w' :=
  normalized_eq_of_unnormalized_eq N (unnormalized_congr N m h)

/-! ### Markov invariance -/

section Markov

open SiteMatrix

/-- The quantum integers `[j + 1]` do not vanish in `ℤ[T;T⁻¹]` at `v = T²`. -/
theorem qInt_v_succ_ne_zero (j : ℕ) : qInt v ((j : ℤ) + 1) ≠ 0 := by
  intro h
  have h1 := congrArg (evalHom (1 : ℤˣ)) h
  have h2 : Units.map (evalHom (1 : ℤˣ) : LaurentPolynomial ℤ →* ℤ) v = 1 := by
    ext
    change LaurentPolynomial.eval₂ (Int.castRingHom ℤ) 1 (T 2) = 1
    rw [eval₂_T]
    simp
  rw [map_qInt, map_zero, h2, qInt_one_unit] at h1
  have h3 : (j : ℤ) + 1 = 0 := by simpa using h1
  omega

/-- The eigenvalues `v^{n - 2c}` of `K` on the Weyl module are pairwise different in
`ℤ[T;T⁻¹]`. -/
theorem v_zpow_ne (n : ℕ) (c d : Fin (n + 1)) (hcd : c ≠ d) :
    ((v ^ ((n : ℤ) - 2 * ((c : ℕ) : ℤ)) : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) ≠
      ((v ^ ((n : ℤ) - 2 * ((d : ℕ) : ℤ)) : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) := by
  intro h
  rw [val_v_zpow, val_v_zpow] at h
  have h1 := congrArg LaurentPolynomial.degree h
  rw [degree_T, degree_T] at h1
  have h2 : 2 * ((n : ℤ) - 2 * ((c : ℕ) : ℤ)) = 2 * ((n : ℤ) - 2 * ((d : ℕ) : ℤ)) := by
    exact_mod_cast h1
  exact hcd (Fin.ext (by omega))

/-- An operator that commutes with the braidings on all pairs of neighbouring strands commutes
with the operator of every braid. -/
theorem braidRep_commute {n m : ℕ}
    {D : Matrix (Fin m → Fin (n + 1)) (Fin m → Fin (n + 1)) (LaurentPolynomial ℤ)}
    (hD : ∀ x : Fin (m - 1), Commute (braiding v n (strand x) (strandSucc x)) D)
    (γ : Braid.BraidGroup m) : Commute (braidRep n m γ).val D := by
  have hmem : γ ∈ Subgroup.closure
      (Set.range (Braid.BraidGroup.σ : Fin (m - 1) → Braid.BraidGroup m)) := by
    rw [Braid.BraidGroup.closure_range_σ]
    trivial
  induction hmem using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [braidRep, Braid.BraidGroup.lift_σ]
    exact (hD i).smul_left _
  | one => rw [map_one]; exact Commute.one_left _
  | mul x y _ _ hx hy => rw [map_mul, Units.val_mul]; exact hx.mul_left hy
  | inv x _ hx => rw [map_inv]; exact Commute.units_inv_left hx

/-- The operator of every braid commutes with `K` on all the strands. -/
theorem braidRep_commute_kSet (n m : ℕ) (w : (LaurentPolynomial ℤ)ˣ) (γ : Braid.BraidGroup m) :
    Commute (braidRep n m γ).val (kSet w n Finset.univ) :=
  braidRep_commute (fun x => braiding_commute_kSet_univ v n m w (strand_ne_strandSucc x)) γ

/-- The operator of every braid commutes with the action of `F` on the tensor power. -/
theorem braidRep_commute_fAll (n m : ℕ) (γ : Braid.BraidGroup m) :
    Commute (braidRep n m γ).val (fAll v n m) :=
  braidRep_commute (fun x => braiding_commute_fAll v n m (i := strand x) (j := strandSucc x) rfl) γ

/-- The quantum trace of the operator of a braid on `m` strands coloured by the
`(n + 1)`-dimensional representation: the trace of the operator times `K⁻¹` on all the
strands. -/
noncomputable def braidTrace (n m : ℕ) (γ : Braid.BraidGroup m) : LaurentPolynomial ℤ :=
  Matrix.trace ((braidRep n m γ).val * kSet v⁻¹ n Finset.univ)

/-- The quantum trace is invariant under conjugation. -/
theorem braidTrace_conj (n m : ℕ) (α γ : Braid.BraidGroup m) :
    braidTrace n m (α⁻¹ * γ * α) = braidTrace n m γ := by
  unfold braidTrace
  have hc := braidRep_commute_kSet n m v⁻¹ α
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, mul_assoc, hc.eq, ← mul_assoc,
    Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc, ← Units.val_mul, map_inv, mul_inv_cancel,
    Units.val_one, one_mul]

/-- The operator of a generator of the braid group. -/
theorem braidRep_σ (n m : ℕ) (x : Fin (m - 1)) :
    braidRep n m (Braid.BraidGroup.σ x) = letterUnit n m x := by
  rw [braidRep, Braid.BraidGroup.lift_σ]

/-- The operator of a braid on `m` strands, seen as a braid on `m + 1` strands, acts by the
identity on the last tensor factor. -/
theorem braidRep_inclSucc (n m : ℕ) (γ : Braid.BraidGroup m) :
    (braidRep n (m + 1) (Braid.BraidGroup.inclSucc m γ)).val = extend (braidRep n m γ).val := by
  have h : (braidRep n (m + 1)).comp (Braid.BraidGroup.inclSucc m) =
      (Units.map (extendHom (k := LaurentPolynomial ℤ) (I := Fin (n + 1)) (m := m))).comp
        (braidRep n m) := by
    refine Braid.BraidGroup.hom_ext fun i => Units.ext ?_
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Braid.BraidGroup.inclSucc_σ, braidRep_σ,
      braidRep_σ]
    change _ • braiding v n _ _ = extend (_ • braiding v n _ _)
    rw [extend_smul, braiding_eq_pair v n (strand_ne_strandSucc i),
      braiding_eq_pair v n (strand_ne_strandSucc _), extend_pair]
    rfl
  exact congrArg Units.val (DFunLike.congr_fun h γ)

/-- The operator `K` on all the `m + 1` strands is diagonal, with entries the products of the
entry of `K` on the first `m` strands and the entry of `K` on the last strand. -/
theorem kSet_univ_castSucc (n m : ℕ) (w : (LaurentPolynomial ℤ)ˣ) :
    kSet w n (Finset.univ : Finset (Fin (m + 1))) =
      Matrix.diagonal fun a : Fin (m + 1) → Fin (n + 1) =>
        ((w ^ (∑ l : Fin m, ((n : ℤ) - 2 * (((Fin.init a l : Fin (n + 1)) : ℕ) : ℤ))) :
            (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) *
          ((w ^ ((n : ℤ) - 2 * (((a (Fin.last m) : Fin (n + 1)) : ℕ) : ℤ)) :
            (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) := by
  unfold kSet
  congr 1
  funext a
  rw [Fin.sum_univ_castSucc, zpow_add, Units.val_mul]
  rfl

/-- The power `(v⁻¹)ⁿ` is `T^{-2n}`. -/
theorem val_v_inv_zpow (a : ℤ) :
    ((v⁻¹ ^ a : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T (-(2 * a)) := by
  rw [inv_zpow', val_v_zpow, mul_neg]

/-- The quantum trace of a positive stabilisation `γ σ_m` of a braid `γ` on `m + 1` strands is
`T^{-n² - 2n}` times the quantum trace of `γ`. -/
theorem braidTrace_stab (n m : ℕ) (γ : Braid.BraidGroup (m + 1)) :
    braidTrace n (m + 2)
        (Braid.BraidGroup.inclSucc (m + 1) γ * Braid.BraidGroup.σ (n := m + 2) (Fin.last m)) =
      T (-(n : ℤ) ^ 2) * T (-(2 * (n : ℤ))) * braidTrace n (m + 1) γ := by
  unfold braidTrace
  have hne : (Fin.last m).castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last _).ne
  have hσ : (braidRep n (m + 2) (Braid.BraidGroup.σ (n := m + 2) (Fin.last m))).val =
      (T (-(n : ℤ) ^ 2) : LaurentPolynomial ℤ) •
        pair (Fin.last m).castSucc (Fin.last (m + 1)) (braidingPair v n) := by
    rw [braidRep_σ, ← braiding_eq_pair v n hne]
    rfl
  rw [map_mul, Units.val_mul, braidRep_inclSucc, hσ, mul_assoc, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, kSet_univ_castSucc, trace_extend_mul,
    ptraceLast_pair_mul_diagonal (Fin.last m) (braidingPair v n)
      (fun a' : Fin (m + 1) → Fin (n + 1) =>
        ((v⁻¹ ^ (∑ l : Fin (m + 1), ((n : ℤ) - 2 * (((a' l : Fin (n + 1)) : ℕ) : ℤ))) :
          (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ))
      (fun x : Fin (n + 1) => ((v⁻¹ ^ ((n : ℤ) - 2 * ((x : ℕ) : ℤ)) :
          (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ))
      ((v⁻¹ ^ (n : ℤ) : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)
      (fun x y => sum_braidingPair v n (fun j _ => qInt_v_succ_ne_zero j) (v_zpow_ne n) x y),
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, val_v_inv_zpow, mul_assoc]
  rfl

/-- The quantum trace of a negative stabilisation `γ σ_m⁻¹` of a braid `γ` on `m + 1` strands is
`T^{n² + 2n}` times the quantum trace of `γ`. -/
theorem braidTrace_stab_inv (n m : ℕ) (γ : Braid.BraidGroup (m + 1)) :
    braidTrace n (m + 2)
        (Braid.BraidGroup.inclSucc (m + 1) γ *
          (Braid.BraidGroup.σ (n := m + 2) (Fin.last m))⁻¹) =
      T ((n : ℤ) ^ 2) * T (2 * (n : ℤ)) * braidTrace n (m + 1) γ := by
  unfold braidTrace
  have hne : (Fin.last m).castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last _).ne
  have hσ : (braidRep n (m + 2) (Braid.BraidGroup.σ (n := m + 2) (Fin.last m))⁻¹).val =
      (T ((n : ℤ) ^ 2) : LaurentPolynomial ℤ) •
        pair (Fin.last m).castSucc (Fin.last (m + 1)) (braidingPairInv v n) := by
    rw [map_inv, braidRep_σ, ← braidingInv_eq_pair v n hne]
    rfl
  rw [map_mul, Units.val_mul, braidRep_inclSucc, hσ, mul_assoc, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, kSet_univ_castSucc, trace_extend_mul,
    ptraceLast_pair_mul_diagonal (Fin.last m) (braidingPairInv v n)
      (fun a' : Fin (m + 1) → Fin (n + 1) =>
        ((v⁻¹ ^ (∑ l : Fin (m + 1), ((n : ℤ) - 2 * (((a' l : Fin (n + 1)) : ℕ) : ℤ))) :
          (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ))
      (fun x : Fin (n + 1) => ((v⁻¹ ^ ((n : ℤ) - 2 * ((x : ℕ) : ℤ)) :
          (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ))
      ((v ^ (n : ℤ) : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)
      (fun x y => sum_braidingPairInv v n (fun j _ => qInt_v_succ_ne_zero j) (v_zpow_ne n) x y),
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, val_v_zpow, mul_assoc]
  rfl

/-- The coloured Jones invariant of a braid `γ` on `m` strands, for the
`(n + 1)`-dimensional representation: the quantum trace of the operator of `γ`, times the
power `v^{(n² + 2n) e / 2}` of the exponent sum `e` of `γ` that corrects the framing. -/
noncomputable def braidInvariant (n m : ℕ) (γ : Braid.BraidGroup m) : LaurentPolynomial ℤ :=
  T (((n : ℤ) ^ 2 + 2 * (n : ℤ)) * Multiplicative.toAdd (Braid.BraidGroup.exponentSum m γ)) *
    braidTrace n m γ

/-- **The coloured Jones invariant of braids is a Markov function**: Markov equivalent braids
have the same invariant. -/
theorem braidInvariant_eq_of_markovEquiv (n : ℕ) {x y : Σ m, Braid.BraidGroup m}
    (h : Braid.MarkovEquiv x y) : braidInvariant n x.1 x.2 = braidInvariant n y.1 y.2 := by
  refine Braid.MarkovEquiv.eq_of_invariant (fun m γ => braidInvariant n m γ) ?_ ?_ ?_ h
  · intro m α γ
    have h1 := Braid.BraidGroup.exponentSum_conj α⁻¹ γ
    rw [inv_inv] at h1
    unfold braidInvariant
    rw [h1, braidTrace_conj]
  · intro m γ
    unfold braidInvariant
    rw [Braid.BraidGroup.toAdd_exponentSum_inclSucc_mul_σ, braidTrace_stab, ← mul_assoc,
      ← T_add, ← T_add]
    congr 2
    ring
  · intro m γ
    unfold braidInvariant
    rw [Braid.BraidGroup.toAdd_exponentSum_inclSucc_mul_σ_inv, braidTrace_stab_inv, ← mul_assoc,
      ← T_add, ← T_add]
    congr 2
    ring

/-- The quantum trace of the operator of a braid on `m + 1` strands is the quantum integer
`[n + 1]` times the trace over the strands `1, …, m` with the first strand open and labelled
by any basis vector. -/
theorem braidTrace_succ (n m : ℕ) (γ : Braid.BraidGroup (m + 1)) (c : Fin (n + 1)) :
    braidTrace n (m + 1) γ =
      ptrace (0 : Fin (m + 1))
          ((braidRep n (m + 1) γ).val * kSet v⁻¹ n (Finset.Ioi (0 : Fin (m + 1)))) c c *
        qInt v ((n : ℤ) + 1) := by
  unfold braidTrace
  have h0 : (0 : Fin (m + 1)) ∉ Finset.Ioi (0 : Fin (m + 1)) := by simp
  rw [kSet_univ_succ, ← ((kSet_commute_single v⁻¹ n h0 _)).eq, ← mul_assoc,
    trace_mul_kSet_mul_single v n (fun j _ => qInt_v_succ_ne_zero j) (v_zpow_ne n) h0
      (single_commute_fRest v n m) ?_ ?_ c, Sl2Weyl.trace_K, qInt_inv]
  · rw [← kSet_univ_succ]
    exact braidRep_commute_kSet n (m + 1) v γ
  · rw [← fAll_succ]
    exact braidRep_commute_fAll n (m + 1) γ

/-- The trace over the strands `1, …, m` of an operator on `m + 1` strands, with the first
strand open and labelled by `e₀`, as the sum in the definition of `ColoredJones.normalized`. -/
theorem ptrace_zero_kSet (n m : ℕ)
    (X : Matrix (Fin (m + 1) → Fin (n + 1)) (Fin (m + 1) → Fin (n + 1)) (LaurentPolynomial ℤ)) :
    ptrace (0 : Fin (m + 1)) (X * kSet v⁻¹ n (Finset.Ioi (0 : Fin (m + 1)))) 0 0 =
      ∑ a : Fin (m + 1) → Fin (n + 1),
        if ∀ j : Fin (m + 1), j.val = 0 → (a j).val = 0 then
          X a a * T (-(2 * ((((n + 1 : ℕ) : ℤ) - 1) * (((m + 1 : ℕ) : ℤ) - 1) -
            2 * ∑ j, ((a j : ℕ) : ℤ))))
        else 0 := by
  rw [ptrace_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : a 0 = 0
  · have h' : ∀ j : Fin (m + 1), j.val = 0 → (a j).val = 0 := fun j hj => by
      have hj0 : j = 0 := Fin.ext hj
      rw [hj0, h]
      rfl
    have hu : Function.update a 0 0 = a := by
      conv_lhs => rw [← h]
      exact Function.update_eq_self 0 a
    rw [if_pos h, if_pos h', hu]
    unfold kSet
    rw [Matrix.mul_diagonal, val_v_inv_zpow]
    congr 3
    rw [Fin.sum_univ_succ, Fin.Ioi_zero_eq_map, Finset.sum_map, h]
    simp only [Fin.val_zero, Nat.cast_zero, zero_add, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Fin.coe_succEmb]
    push_cast
    ring
  · have h' : ¬ ∀ j : Fin (m + 1), j.val = 0 → (a j).val = 0 := fun hh => h (Fin.ext (hh 0 rfl))
    rw [if_neg h, if_neg h']

/-- The quantum integer `[n + 1]` times the broken quantum trace of a braid word on at least
one strand, for the colour `n + 1`, is the invariant `braidInvariant` of its braid: the quantum
trace with all the strands closed is `[n + 1]` times the one with the first strand cut open. -/
theorem qInt_mul_brokenTrace_succ_succ (n m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) :
    qInt v ((n + 1 : ℕ) : ℤ) * brokenTrace (n + 1) (m + 1) w =
      braidInvariant n (m + 1) (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)) := by
  unfold brokenTrace braidInvariant
  rw [braidMatrix_succ, wordExponent_eq_exponentSum, braidTrace_succ n m _ 0, ptrace_zero_kSet]
  have h1 : ((n + 1 : ℕ) : ℤ) ^ 2 - 1 = (n : ℤ) ^ 2 + 2 * (n : ℤ) := by
    push_cast
    ring
  have h2 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
  rw [h1, h2]
  ring

/-- The unnormalised coloured Jones polynomial of a braid word on at least one strand, for a
positive colour, is the invariant `braidInvariant` of its braid. -/
theorem unnormalized_succ_succ (n m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) :
    unnormalized (n + 1) (m + 1) w =
      braidInvariant n (m + 1) (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)) := by
  symm
  unfold unnormalized framed
  rw [braidInvariant, braidTrace, ← braidMatrix_succ, ← wordExponent_eq_exponentSum]
  congr 1
  · congr 1
    push_cast
    ring
  · rw [Matrix.trace]
    simp only [Matrix.diag_apply, kSet, Matrix.mul_diagonal]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [val_v_inv_zpow]
    congr 3
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    ring

/-- The normalised polynomial is an exact quotient: for a positive colour, a Laurent
polynomial whose product with `[N]` is the unnormalised polynomial of a word is the normalised
polynomial of the word. -/
theorem normalized_eq_of_qInt_mul_eq {N : ℕ} (hN : N ≠ 0) {m : ℕ}
    {w : List (Fin (m - 1) × Bool)} {P : LaurentPolynomial ℤ}
    (hP : qInt v N * P = unnormalized N m w) : normalized N m w = P := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  have hq : qInt v ((n + 1 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast qInt_v_succ_ne_zero n
  have h : ∃! Q : LaurentPolynomial ℤ,
      qInt v ((n + 1 : ℕ) : ℤ) * Q = unnormalized (n + 1) m w :=
    ⟨P, hP, fun Q hQ => mul_left_cancel₀ hq (hQ.trans hP.symm)⟩
  unfold normalized
  rw [dif_pos h]
  exact h.unique h.choose_spec.1 hP

/-- For a positive colour and a word on at least one strand, the broken quantum trace is the
one Laurent polynomial whose product with the quantum integer of the colour is the
unnormalised coloured Jones polynomial. -/
theorem qInt_mul_brokenTrace_eq_unnormalized (n m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) :
    qInt v ((n + 1 : ℕ) : ℤ) * brokenTrace (n + 1) (m + 1) w = unnormalized (n + 1) (m + 1) w :=
  (qInt_mul_brokenTrace_succ_succ n m w).trans (unnormalized_succ_succ n m w).symm

/-- For a positive colour and a word on at least one strand the exact quotient of the
unnormalised coloured Jones polynomial by the quantum integer of the colour exists and is
unique. -/
theorem existsUnique_qInt_mul_eq_unnormalized (n m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) :
    ∃! P : LaurentPolynomial ℤ,
      qInt v ((n + 1 : ℕ) : ℤ) * P = unnormalized (n + 1) (m + 1) w :=
  ⟨brokenTrace (n + 1) (m + 1) w, qInt_mul_brokenTrace_eq_unnormalized n m w, fun P hP =>
    mul_left_cancel₀ (by exact_mod_cast qInt_v_succ_ne_zero n)
      (hP.trans (qInt_mul_brokenTrace_eq_unnormalized n m w).symm)⟩

/-- For a positive colour and a word on at least one strand the normalised coloured Jones
polynomial is the broken quantum trace. -/
theorem normalized_succ_succ (n m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) :
    normalized (n + 1) (m + 1) w = brokenTrace (n + 1) (m + 1) w := by
  have h := existsUnique_qInt_mul_eq_unnormalized n m w
  unfold normalized
  rw [dif_pos h]
  exact h.unique h.choose_spec.1 (qInt_mul_brokenTrace_eq_unnormalized n m w)

/-- For the colour `0` the unnormalised polynomial of a word on at least one strand is an empty
sum. -/
theorem unnormalized_zero (m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) :
    unnormalized 0 (m + 1) w = 0 := by
  unfold unnormalized framed
  rw [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]

/-- For the colour `0` the broken quantum trace of a word on at least one strand is an empty
sum. -/
theorem brokenTrace_zero_succ (m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) :
    brokenTrace 0 (m + 1) w = 0 := by
  unfold brokenTrace
  rw [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]

/-- For the colour `0` the normalised polynomial of a word on at least one strand is `0`: every
Laurent polynomial is a quotient of `0` by `[0] = 0`, so there is no unique one. -/
theorem normalized_zero_succ (m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) :
    normalized 0 (m + 1) w = 0 := by
  unfold normalized
  rw [dif_neg]
  rintro ⟨P, -, hP⟩
  have h0 : ∀ Q : LaurentPolynomial ℤ,
      qInt v ((0 : ℕ) : ℤ) * Q = unnormalized 0 (m + 1) w := fun Q => by
    rw [unnormalized_zero, Nat.cast_zero, qInt_zero, zero_mul]
  exact zero_ne_one ((hP 0 (h0 0)).trans (hP 1 (h0 1)).symm)

/-- **The normalised coloured Jones polynomial is the broken quantum trace**: for a word on at
least one strand, the exact quotient of the unnormalised polynomial by `[N]` is the state sum
with the first strand cut open and `K⁻¹` on the closed strands. -/
theorem normalized_eq_brokenTrace (N : ℕ) {m : ℕ} (hm : m ≠ 0) (w : List (Fin (m - 1) × Bool)) :
    normalized N m w = brokenTrace N m w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rcases N with _ | n
  · rw [normalized_zero_succ, brokenTrace_zero_succ]
  · exact normalized_succ_succ n m w

/-- On `m + 1` strands the unframed coloured Jones polynomial of a word is the quantum integer
`[N]` times the polynomial of the word with its first strand cut open. -/
theorem unnormalized_succ (N m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) :
    unnormalized N (m + 1) w = qInt v N * normalized N (m + 1) w := by
  rcases N with _ | n
  · rw [unnormalized_zero, normalized_zero_succ, mul_zero]
  · rw [normalized_succ_succ, qInt_mul_brokenTrace_eq_unnormalized]

/-- On at least one strand the unframed coloured Jones polynomial of a word is the quantum
integer `[N]` times the polynomial of the word with its first strand cut open. -/
theorem unnormalized_of_ne_zero (N : ℕ) {m : ℕ} (hm : m ≠ 0) (w : List (Fin (m - 1) × Bool)) :
    unnormalized N m w = qInt v N * normalized N m w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  exact unnormalized_succ N m w

/-- The empty braid on no strand, whose closure is the empty link, has the unframed coloured
Jones polynomial `1` for every colour: the quantum trace on the tensor power with no factor. -/
theorem unnormalized_zero_strands (N : ℕ) (w : List (Fin (0 - 1) × Bool)) :
    unnormalized N 0 w = 1 := by
  have hw : w = [] := by
    cases w with
    | nil => rfl
    | cons x _ => exact x.1.elim0
  subst hw
  simp [unnormalized, framed, braidMatrix, YangBaxter.wordMatrix, wordExponent]

/-- The constant `1` is a multiple of the quantum integer `[N]` in `ℤ[T;T⁻¹]` only for `N = 1`:
at `T = 1` the quantum integer has the value `N`. -/
theorem not_exists_qInt_mul_eq_one {N : ℕ} (hN : N ≠ 1) :
    ¬ ∃ P : LaurentPolynomial ℤ, qInt v N * P = 1 := by
  rintro ⟨P, hP⟩
  have h1 := congrArg (eval₂ (RingHom.id ℤ) (1 : ℤˣ)) hP
  have hv : Units.map ((eval₂ (RingHom.id ℤ) (1 : ℤˣ) : LaurentPolynomial ℤ →+* ℤ) :
      LaurentPolynomial ℤ →* ℤ) v = 1 := by
    refine Units.ext ?_
    simp [v]
  rw [map_mul, map_one, map_qInt, hv, qInt_one_unit] at h1
  exact hN (by exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg N) h1)

/-- On no strand the unnormalised polynomial `1` is a multiple of `[N]` for `N = 1` only: the
normalised polynomial is `1` for the colour `1` and, no quotient existing, `0` for every other
colour. -/
theorem normalized_no_strand (N : ℕ) (w : List (Fin (0 - 1) × Bool)) :
    normalized N 0 w = if N = 1 then 1 else 0 := by
  have hu := unnormalized_zero_strands N w
  split_ifs with hN
  · subst hN
    exact normalized_eq_of_qInt_mul_eq one_ne_zero (by rw [hu, Nat.cast_one, qInt_one, one_mul])
  · unfold normalized
    rw [dif_neg]
    rintro ⟨P, hP, -⟩
    rw [hu] at hP
    exact not_exists_qInt_mul_eq_one hN ⟨P, hP⟩

/-- The operator on one strand left when the strands `1, …, m` of a braid word are closed up
through `K⁻¹` is the partial quantum trace of the operator of the word over these strands. -/
theorem oneTangle_eq_ptrace (n m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) :
    YangBaxter.oneTangle (rPlus (n + 1)) (rMinus (n + 1))
        (Matrix.diagonal fun a : Fin (n + 1) =>
          (T (-(2 * (((n + 1 : ℕ) : ℤ) - 1 - 2 * ((a : ℕ) : ℤ)))) : LaurentPolynomial ℤ))
        (m + 1) w =
      ptrace (0 : Fin (m + 1))
        (braidMatrix (n + 1) (m + 1) w * kSet v⁻¹ n (Finset.Ioi (0 : Fin (m + 1)))) := by
  ext i l : 1
  rw [ptrace_apply]
  dsimp only [YangBaxter.oneTangle]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b 0 = i
  · rw [if_pos hb, Finset.sum_eq_single (Function.update b 0 l)]
    · have hc : ∀ j : Fin (m + 1), j.val = 0 → b j = i ∧ Function.update b 0 l j = l := by
        intro j hj
        have hj0 : j = 0 := Fin.ext hj
        rw [hj0, hb, Function.update_self]
        exact ⟨rfl, rfl⟩
      rw [if_pos hc]
      unfold kSet
      rw [Matrix.mul_diagonal, val_v_inv_zpow, braidMatrix]
      congr 1
      have hsum : -(2 * ∑ j ∈ Finset.Ioi (0 : Fin (m + 1)),
          ((n : ℤ) - 2 * (((Function.update b 0 l j : Fin (n + 1)) : ℕ) : ℤ))) =
          ∑ j ∈ Finset.Ioi (0 : Fin (m + 1)),
            -(2 * ((n : ℤ) - 2 * (((b j : Fin (n + 1)) : ℕ) : ℤ))) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (Finset.mem_Ioi.1 hj).ne']
      rw [hsum, T_sum, Fin.Ioi_zero_eq_map, Finset.prod_map, Fin.prod_univ_succ]
      rw [if_pos (by simp), one_mul]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [if_neg (by simp), Function.update_of_ne (Fin.succ_ne_zero j), Matrix.diagonal_apply_eq]
      congr 2
      push_cast
      simp
    · intro a _ ha
      by_cases hc : ∀ j : Fin (m + 1), j.val = 0 → b j = i ∧ a j = l
      · rw [if_pos hc]
        have hex : ∃ j : Fin (m + 1), j ≠ 0 ∧ a j ≠ b j := by
          by_contra hne
          refine ha (funext fun j => ?_)
          by_cases hj : j = 0
          · rw [hj, Function.update_self]
            exact (hc 0 rfl).2
          · rw [Function.update_of_ne hj]
            by_contra hab
            exact hne ⟨j, hj, hab⟩
        obtain ⟨j, hj0, hj⟩ := hex
        have hj0' : ¬ (j.val = 0) := fun h => hj0 (Fin.ext h)
        rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
        rw [if_neg hj0', Matrix.diagonal_apply_ne _ hj]
      · rw [if_neg hc]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hb]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [if_neg fun h => hb (h 0 rfl).1]

/-- **The open closure of a braid word is a scalar operator**: for a word `w` on `m ≥ 1`
strands of colour `N ≥ 1`, the operator on the first strand left when the other strands are
closed up through `K⁻¹` is the normalised coloured Jones polynomial of `w`, without the factor
of the framing, times the identity. -/
theorem oneTangle_eq_smul_one (N m : ℕ) (hN : 1 ≤ N) (hm : 1 ≤ m)
    (w : List (Fin (m - 1) × Bool)) :
    YangBaxter.oneTangle (rPlus N) (rMinus N)
        (Matrix.diagonal fun a : Fin N =>
          (T (-(2 * ((N : ℤ) - 1 - 2 * ((a : ℕ) : ℤ)))) : LaurentPolynomial ℤ)) m w =
      (T (-(((N : ℤ) ^ 2 - 1) * wordExponent w)) * normalized N m w) •
        (1 : Matrix (Fin N) (Fin N) (LaurentPolynomial ℤ)) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h0 : (0 : Fin (m + 1)) ∉ Finset.Ioi (0 : Fin (m + 1)) := by simp
  have hXK : Commute (braidMatrix (n + 1) (m + 1) w)
      (single 0 (Sl2Weyl.K v n) * kSet v n (Finset.Ioi (0 : Fin (m + 1)))) := by
    rw [← kSet_univ_succ, braidMatrix_succ]
    exact braidRep_commute_kSet n (m + 1) v _
  have hXF : Commute (braidMatrix (n + 1) (m + 1) w)
      (single 0 (Sl2Weyl.F v n) * kSet v⁻¹ n (Finset.Ioi (0 : Fin (m + 1))) + fRest v n m) := by
    rw [← fAll_succ, braidMatrix_succ]
    exact braidRep_commute_fAll n (m + 1) _
  rw [oneTangle_eq_ptrace, ptrace_eq_smul_one v n (fun j _ => qInt_v_succ_ne_zero j) (v_zpow_ne n)
    h0 (single_commute_fRest v n m) hXK hXF 0, ptrace_zero_kSet]
  congr 1
  rw [normalized_succ_succ]
  unfold brokenTrace
  rw [← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul]

/-- Markov equivalent braids both have no strand or both have at least one strand. -/
theorem fst_eq_zero_iff_of_markovEquiv {x y : Σ m, Braid.BraidGroup m}
    (h : Braid.MarkovEquiv x y) : x.1 = 0 ↔ y.1 = 0 :=
  Iff.of_eq (Braid.MarkovEquiv.eq_of_invariant (fun m _ => m = 0) (fun _ _ _ => rfl)
    (fun _ _ => by simp) (fun _ _ => by simp) h)

/-- **Markov invariance of the unnormalised coloured Jones polynomial**: two braid words whose
braids are Markov equivalent have the same unnormalised coloured Jones polynomial, for every
colour. -/
theorem unnormalized_eq_of_markovEquiv (N : ℕ) {m m' : ℕ} (w : List (Fin (m - 1) × Bool))
    (w' : List (Fin (m' - 1) × Bool))
    (h : Braid.MarkovEquiv ⟨m, Braid.BraidGroup.mk m (FreeGroup.mk w)⟩
      ⟨m', Braid.BraidGroup.mk m' (FreeGroup.mk w')⟩) :
    unnormalized N m w = unnormalized N m' w' := by
  have h0 := fst_eq_zero_iff_of_markovEquiv h
  rcases m with _ | m
  · have hm' : m' = 0 := h0.mp rfl
    subst hm'
    have : IsEmpty (Fin (0 - 1) × Bool) := ⟨fun x => Fin.elim0 x.1⟩
    rw [Subsingleton.elim w w']
  · rcases m' with _ | m'
    · exact absurd (h0.mpr rfl) (Nat.succ_ne_zero m)
    · rcases N with _ | n
      · rw [unnormalized_zero, unnormalized_zero]
      · have hb := braidInvariant_eq_of_markovEquiv n h
        rw [unnormalized_succ_succ, unnormalized_succ_succ]
        exact hb

/-- **Markov invariance of the normalised coloured Jones polynomial**: two braid words whose
braids are Markov equivalent have the same normalised coloured Jones polynomial, for every
colour. -/
theorem normalized_eq_of_markovEquiv (N : ℕ) {m m' : ℕ} (w : List (Fin (m - 1) × Bool))
    (w' : List (Fin (m' - 1) × Bool))
    (h : Braid.MarkovEquiv ⟨m, Braid.BraidGroup.mk m (FreeGroup.mk w)⟩
      ⟨m', Braid.BraidGroup.mk m' (FreeGroup.mk w')⟩) :
    normalized N m w = normalized N m' w' := by
  have h0 := fst_eq_zero_iff_of_markovEquiv h
  rcases m with _ | m
  · have hm' : m' = 0 := h0.mp rfl
    subst hm'
    have : IsEmpty (Fin (0 - 1) × Bool) := ⟨fun x => Fin.elim0 x.1⟩
    rw [Subsingleton.elim w w']
  · rcases m' with _ | m'
    · exact absurd (h0.mpr rfl) (Nat.succ_ne_zero m)
    · rcases N with _ | n
      · rw [normalized_zero_succ, normalized_zero_succ]
      · have hu := unnormalized_eq_of_markovEquiv (n + 1) w w' h
        rw [unnormalized_succ, unnormalized_succ] at hu
        refine mul_left_cancel₀ ?_ hu
        exact_mod_cast qInt_v_succ_ne_zero n


/-- The braid of a concatenation of words is the product of the braids of the words. -/
theorem mk_append {m : ℕ} (w w' : List (Fin (m - 1) × Bool)) :
    Braid.BraidGroup.mk m (FreeGroup.mk (w ++ w')) =
      Braid.BraidGroup.mk m (FreeGroup.mk w) * Braid.BraidGroup.mk m (FreeGroup.mk w') := by
  rw [← map_mul, FreeGroup.mul_mk]

/-- **The coloured Jones polynomial is invariant under conjugation**: the words `w w'` and
`w' w` have the same normalised coloured Jones polynomial. -/
theorem normalized_append_comm (N m : ℕ) (w w' : List (Fin (m - 1) × Bool)) :
    normalized N m (w ++ w') = normalized N m (w' ++ w) := by
  refine normalized_eq_of_markovEquiv N _ _ ?_
  rw [mk_append, mk_append]
  exact Braid.MarkovEquiv.of_move (Braid.MarkovMove.mul_comm _ _)

/-- A braid word on `m` strands read as a word on `m + 1` strands: every letter keeps its
index, and a last strand is added. -/
def inclWord {m : ℕ} (w : List (Fin (m - 1) × Bool)) : List (Fin (m + 1 - 1) × Bool) :=
  w.map fun x => (⟨x.1.val, by omega⟩, x.2)

/-- The braid of the word `inclWord w` is the image of the braid of `w` under the inclusion
of the braid group on `m` strands into the braid group on `m + 1` strands. -/
theorem mk_inclWord {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    Braid.BraidGroup.mk (m + 1) (FreeGroup.mk (inclWord w)) =
      Braid.BraidGroup.inclSucc m (Braid.BraidGroup.mk m (FreeGroup.mk w)) := by
  induction w with
  | nil =>
    have h1 : FreeGroup.mk ([] : List (Fin (m - 1) × Bool)) = 1 := rfl
    have h2 : FreeGroup.mk (inclWord ([] : List (Fin (m - 1) × Bool))) = 1 := rfl
    rw [h1, h2, map_one, map_one, map_one]
  | cons x w ih =>
    have hx : FreeGroup.mk (x :: w) = FreeGroup.mk [x] * FreeGroup.mk w := by
      rw [FreeGroup.mul_mk]
      rfl
    have hx' : FreeGroup.mk (inclWord (x :: w)) =
        FreeGroup.mk (inclWord [x]) * FreeGroup.mk (inclWord w) := by
      rw [FreeGroup.mul_mk]
      rfl
    rw [hx, hx', map_mul, map_mul, map_mul, ih]
    congr 1
    obtain ⟨i, b⟩ := x
    cases b
    · have h1 : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
      have h2 : FreeGroup.mk (inclWord [(i, false)]) =
          (FreeGroup.of (⟨i.val, by omega⟩ : Fin (m + 1 - 1)))⁻¹ := rfl
      rw [h1, h2, map_inv, map_inv, map_inv, Braid.BraidGroup.mk_of, Braid.BraidGroup.mk_of,
        Braid.BraidGroup.inclSucc_σ]
    · have h1 : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
      have h2 : FreeGroup.mk (inclWord [(i, true)]) =
          FreeGroup.of (⟨i.val, by omega⟩ : Fin (m + 1 - 1)) := rfl
      rw [h1, h2, Braid.BraidGroup.mk_of, Braid.BraidGroup.mk_of, Braid.BraidGroup.inclSucc_σ]

/-- The stabilisation of a braid word on `m + 1` strands: the word on `m + 2` strands with the
same letters followed by the letter of the last generator, with the sign `s`. -/
def stabWord {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool)) (s : Bool) :
    List (Fin (m + 2 - 1) × Bool) :=
  (w.map fun x => (⟨x.1.val, by omega⟩, x.2)) ++
    ([(Fin.last m, s)] : List (Fin (m + 2 - 1) × Bool))

/-- The braid of the stabilisation of a word is the stabilisation of the braid of the word. -/
theorem mk_stabWord {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool)) (s : Bool) :
    Braid.BraidGroup.mk (m + 2) (FreeGroup.mk (stabWord w s)) =
      Braid.BraidGroup.inclSucc (m + 1) (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w)) *
        bif s then Braid.BraidGroup.σ (n := m + 2) (Fin.last m)
        else (Braid.BraidGroup.σ (n := m + 2) (Fin.last m))⁻¹ := by
  unfold stabWord
  rw [mk_append, ← mk_inclWord]
  congr 1
  cases s <;> rfl

/-- **The coloured Jones polynomial is invariant under stabilisation**: adding a strand and
one crossing of the two last strands, of either sign `s`, to a braid word on `m + 1` strands
does not change the normalised coloured Jones polynomial. -/
theorem normalized_stabWord (N m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) (s : Bool) :
    normalized N (m + 2) (stabWord w s) = normalized N (m + 1) w := by
  refine normalized_eq_of_markovEquiv N _ _ (Braid.MarkovEquiv.symm ?_)
  rw [mk_stabWord]
  cases s
  · exact Braid.MarkovEquiv.stab_inv _
  · exact Braid.MarkovEquiv.stab _

/-- The unnormalised coloured Jones polynomial is invariant under conjugation. -/
theorem unnormalized_append_comm (N m : ℕ) (w w' : List (Fin (m - 1) × Bool)) :
    unnormalized N m (w ++ w') = unnormalized N m (w' ++ w) := by
  refine unnormalized_eq_of_markovEquiv N _ _ ?_
  rw [mk_append, mk_append]
  exact Braid.MarkovEquiv.of_move (Braid.MarkovMove.mul_comm _ _)

/-- The unnormalised coloured Jones polynomial is invariant under stabilisation. -/
theorem unnormalized_stabWord (N m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) (s : Bool) :
    unnormalized N (m + 2) (stabWord w s) = unnormalized N (m + 1) w := by
  rw [unnormalized_succ, unnormalized_succ, normalized_stabWord]

/-- The coloured Jones polynomial of a braid word is the normalised Verma-type state sum of the
reversed word at `Q = T⁴`, `t = Q ^ N`, summed over the labels below `N`, when the number of
strands minus one has the parity of the exponent sum. -/
theorem normalized_eq_normalisedStateSum (N m : ℕ) (hN : 1 ≤ N) (hm : 0 < m)
    (w : List (Fin (m - 1) × Bool)) (he : Even ((m : ℤ) - 1 - wordExponent w)) :
    normalized N m w =
      MelvinMorton.normalisedStateSum ((v ^ 2) ^ N) (v ^ 2) (w.reverse.map toCrossing)
        (⟨0, hm⟩ : Fin m) (N - 1) := by
  rw [normalized_eq_brokenTrace N hm.ne']
  exact brokenTrace_eq_normalisedStateSum N m hN hm w he

end Markov

/-! ### Values at complex conjugate units -/

/-- Evaluating a Laurent polynomial with integer coefficients at the complex conjugate of a
unit gives the complex conjugate of its value at the unit. -/
theorem eval₂_conj (ζ : ℂˣ) (P : LaurentPolynomial ℤ) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.map (starRingEnd ℂ : ℂ →* ℂ) ζ) P =
      starRingEnd ℂ (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) ζ P) := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [eval₂_C_mul_T, eval₂_C_mul_T, map_mul, ← map_zpow, Units.coe_map]
    simp

/-- The values of a Laurent polynomial with integer coefficients at a unit and at its complex
conjugate have the same absolute value. -/
theorem norm_eval₂_conj (ζ : ℂˣ) (P : LaurentPolynomial ℤ) :
    ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Units.map (starRingEnd ℂ : ℂ →* ℂ) ζ) P‖ =
      ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) ζ P‖ := by
  rw [eval₂_conj, RCLike.norm_conj]

/-- The values of a Laurent polynomial with integer coefficients at `T = exp (2πi/(4N))` and at
`T = exp (-2πi/(4N))` have the same absolute value. -/
theorem norm_eval₂_exp_neg (N : ℕ) (P : LaurentPolynomial ℤ) :
    ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (-(2 * Real.pi * Complex.I / N / 4))) (Complex.exp_ne_zero _))
        P‖ =
      ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
        P‖ := by
  rw [← norm_eval₂_conj
    (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _)) P]
  congr 3
  ext
  rw [Units.coe_map, Units.val_mk0, Units.val_mk0]
  change _ = starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I / N / 4))
  rw [← Complex.exp_conj]
  congr 1
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
  have h4 : (starRingEnd ℂ) (4 : ℂ) = 4 := map_ofNat _ 4
  rw [map_div₀, map_div₀, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast,
    h2, h4]
  ring

end ColoredJones
