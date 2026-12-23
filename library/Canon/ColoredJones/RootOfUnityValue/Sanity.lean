import Canon.ColoredJones.RootOfUnityValue
import Canon.ColoredJones.BrokenQuantumTrace
import Canon.ColoredJones.KashaevConjecture
import Canon.ColoredJones.Braid.Sanity
import Canon.Kashaev.Invariant.Sanity
import Canon.Topology.Knot.ColoredJones.Murakami.Sanity
import Canon.Lemmas.ColoredJones.FigureEightSum
import Canon.Lemmas.ColoredJones.Mirror
import Canon.Lemmas.ColoredJones.MurakamiPolynomial
import Canon.Lemmas.ColoredJones.OfLink
import Canon.Lemmas.ColoredJones.OneColour

/-!
# Tests for the coloured Jones invariant at the root of unity

* Values: the unknot and the two kinks for every colour; for `N = 2` the Hopf link and its mirror
  image (`-2i` and `2i`), the two unlinked circles (`0`), the trefoil (`-3`) and the figure-eight
  knot (`5`); for `N = 3` the two trefoils (`-2 ± 3√3 i`) and the figure-eight knot (`13`); the
  figure-eight knot for every `N`, the sum of the products of the numbers `4 sin² (πj/N)`.
* The unnormalised polynomial of every closed braid vanishes at the point, for `N ≥ 2`.
* Markov equivalent braids have the same number; the mirror image has the complex conjugate
  number, which is the number that the point `T = s^{1/2}` would give.
* The number is the value of the broken quantum trace with the framing and the open strand taken
  off; it is the value at `q = exp (2πi/N)` of the coloured Jones polynomial of the closure as a
  link of the 3-sphere and of the polynomial of the R-matrix of Murakami, it gives the terms of
  the sequence of Kashaev's conjecture, and it is Kashaev's invariant.
* The colours `0` and `1` and the word on no strand.
-/

namespace ColoredJones.RootOfUnityValueSanity

open LaurentPolynomial Complex

open scoped Real Manifold

/-! ### The point -/

/-- The value at `T = exp (-πi/(2N))` of a power of the Laurent variable. -/
theorem eval₂_T_mk0_exp (N : ℕ) (n : ℤ) :
    eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (exp (-(π * I) / (2 * N))) (exp_ne_zero _)) (T n) =
      exp (n * (-(π * I) / (2 * N))) := by
  rw [eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0, exp_int_mul]

/-- For `N = 2` the square of the point is `-i`: the value of `T ^ (2 j)` is `(-i) ^ j`. -/
theorem eval₂_T_two_mul (n j : ℤ) (h : n = 2 * j) :
    eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (exp (-(π * I) / (2 * (2 : ℕ)))) (exp_ne_zero _)) (T n) = (-I) ^ j := by
  have h' : exp (-(π / 2 * I)) = -I := by
    rw [exp_neg, exp_pi_div_two_mul_I, inv_I]
  rw [eval₂_T_mk0_exp, ← h', ← exp_int_mul, h]
  congr 1
  push_cast
  ring

/-- The third root of unity `exp (-2πi/3)` is `-1/2 - (√3/2) i`. -/
theorem exp_neg_two_pi_div_three :
    exp (-(2 * π / 3 * I)) = -1 / 2 - ((√3 : ℝ) : ℂ) / 2 * I := by
  have hc : Real.cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hs : Real.sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have h : -(2 * (π : ℂ) / 3 * I) = ((-(2 * π / 3) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [h, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, hc, hs]
  push_cast
  ring

/-- For `N = 3` the fourth power of the point is the third root of unity `-1/2 - (√3/2) i`: the
value of `T ^ (4 j)` is its `j`-th power. -/
theorem eval₂_T_four_mul (n j : ℤ) (h : n = 4 * j) :
    eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (exp (-(π * I) / (2 * (3 : ℕ)))) (exp_ne_zero _)) (T n) =
      (-1 / 2 - ((√3 : ℝ) : ℂ) / 2 * I) ^ j := by
  rw [eval₂_T_mk0_exp, ← exp_neg_two_pi_div_three, ← exp_int_mul, h]
  congr 1
  push_cast
  ring

/-- The point `exp (-πi/(2N))` has absolute value `1`: its inverse is its complex conjugate. -/
theorem mk0_exp_inv_eq_conj (N : ℕ) :
    (Units.mk0 (exp (-(π * I) / (2 * N))) (exp_ne_zero _))⁻¹ =
      Units.map (starRingEnd ℂ : ℂ →* ℂ)
        (Units.mk0 (exp (-(π * I) / (2 * N))) (exp_ne_zero _)) := by
  have h : -((π : ℂ) * I) / (2 * N) = ((-(π / (2 * N)) : ℝ) : ℂ) * I := by
    push_cast
    ring
  ext
  rw [Units.val_inv_eq_inv_val, Units.coe_map, Units.val_mk0]
  refine inv_eq_conj ?_
  rw [h, norm_exp_ofReal_mul_I]

/-! ### The polynomials for the colour `2` -/

/-- The polynomial of the positive Hopf link, the closure of `σ₀²`, for the colour `2`. -/
theorem normalized_hopf : normalized 2 2 [(0, true), (0, true)] = T 2 + T 10 := by
  first
  | have hc : Braid.JonesEval.coeffs (1 + 1) (Braid.JonesEval.letters
        ([(0, true), (0, true)] : List (Fin (1 + 1 - 1) × Bool))) = [1, 0, 0, 0, 1] := by
      decide +kernel
    have hs : Braid.JonesEval.degShift 1 (Braid.JonesEval.letters
        ([(0, true), (0, true)] : List (Fin (1 + 1 - 1) × Bool))) = 1 := by
      decide +kernel
    refine (Braid.normalized_two_eq 1 _).trans ?_
    rw [hc, hs]
    simp only [Braid.JonesEval.T_mul_interp_cons, Braid.JonesEval.T_mul_interp_nil, map_zero,
      zero_mul, zero_add, add_zero, map_one, one_mul]
    norm_num <;> ring1
  | have hP : ∀ c d a b : Fin 2, rPlus 2 (c, d) (a, b) =
        ![![![![T (-1), 0], ![0, 0]], ![![0, 0], ![T 1, 0]]],
          ![![![0, T 1], ![T (-1) - T 3, 0]], ![![0, 0], ![0, T (-1)]]]] c d a b := by
      intro c d a b
      fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;>
        simp [rPlus, bPlus, fPlus, braceFactorial, brace, QuantumGroup.qBinomial_self]
      all_goals
        simp only [sub_mul, ← T_add]
        norm_num
    simp [normalized_eq_brokenTrace _ two_ne_zero, brokenTrace, braidMatrix,
      YangBaxter.wordMatrix, YangBaxter.letterMatrix, wordExponent,
      Matrix.mul_apply, sum_fin_two_arrow]
    simp only [hP, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add,
      add_mul, ← T_add]
    norm_num

/-- The polynomial of the right-handed trefoil, the closure of `σ₀³`, for the colour `2`. -/
theorem normalized_trefoil :
    normalized 2 2 [(0, true), (0, true), (0, true)] = T 4 + T 12 - T 16 := by
  first
  | have hc : Braid.JonesEval.coeffs (1 + 1) (Braid.JonesEval.letters
        ([(0, true), (0, true), (0, true)] : List (Fin (1 + 1 - 1) × Bool))) =
          [1, 0, 0, 0, 1, 0, -1] := by
      decide +kernel
    have hs : Braid.JonesEval.degShift 1 (Braid.JonesEval.letters
        ([(0, true), (0, true), (0, true)] : List (Fin (1 + 1 - 1) × Bool))) = 2 := by
      decide +kernel
    refine (Braid.normalized_two_eq 1 _).trans ?_
    rw [hc, hs]
    simp only [Braid.JonesEval.T_mul_interp_cons, Braid.JonesEval.T_mul_interp_nil, map_zero,
      zero_mul, zero_add, add_zero, map_neg, map_one, neg_mul, one_mul]
    norm_num <;> ring1
  | have hP : ∀ c d a b : Fin 2, rPlus 2 (c, d) (a, b) =
        ![![![![T (-1), 0], ![0, 0]], ![![0, 0], ![T 1, 0]]],
          ![![![0, T 1], ![T (-1) - T 3, 0]], ![![0, 0], ![0, T (-1)]]]] c d a b := by
      intro c d a b
      fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;>
        simp [rPlus, bPlus, fPlus, braceFactorial, brace, QuantumGroup.qBinomial_self]
      all_goals
        simp only [sub_mul, ← T_add]
        norm_num
    simp [normalized_eq_brokenTrace _ two_ne_zero, brokenTrace, braidMatrix,
      YangBaxter.wordMatrix, YangBaxter.letterMatrix, wordExponent,
      Matrix.mul_apply, sum_fin_two_arrow]
    simp only [hP, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add,
      add_mul, mul_sub, sub_mul, ← T_add]
    norm_num
    ring

/-- A sum over the states of three strands, for the colour `2`. -/
theorem sum_three_strand_states (f : (Fin 3 → Fin 2) → LaurentPolynomial ℤ) :
    ∑ x, f x = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, f ![a, b, c] := by
  let e : Fin 2 × Fin 2 × Fin 2 ≃ (Fin 3 → Fin 2) :=
    { toFun := fun p => ![p.1, p.2.1, p.2.2]
      invFun := fun x => (x 0, x 1, x 2)
      left_inv := fun _ => rfl
      right_inv := fun x => by
        funext i
        fin_cases i <;> rfl }
  have h : ∑ p : Fin 2 × Fin 2 × Fin 2, f ![p.1, p.2.1, p.2.2] = ∑ x, f x :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  rw [← h]
  simp only [Fintype.sum_prod_type]

/-- The entries of the braiding operator for the colour `2`. -/
theorem rPlus_two_table (c d a b : Fin 2) : rPlus 2 (c, d) (a, b) =
    ![![![![T (-1), 0], ![0, 0]], ![![0, 0], ![T 1, 0]]],
      ![![![0, T 1], ![T (-1) - T 3, 0]], ![![0, 0], ![0, T (-1)]]]] c d a b := by
  fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;>
    simp [rPlus, bPlus, fPlus, braceFactorial, brace, QuantumGroup.qBinomial_self]
  all_goals
    simp only [sub_mul, ← T_add]
    norm_num

/-- The entries of the inverse braiding operator for the colour `2`. -/
theorem rMinus_two_table (c d a b : Fin 2) : rMinus 2 (c, d) (a, b) =
    ![![![![T 1, 0], ![0, 0]], ![![0, T 1 - T (-3)], ![T (-1), 0]]],
      ![![![0, T (-1)], ![0, 0]], ![![0, 0], ![0, T 1]]]] c d a b := by
  fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;>
    simp [rMinus, bMinus, fMinus, braceFactorial, brace, QuantumGroup.qBinomial_self]
  all_goals
    simp only [sub_mul, ← T_add]
    norm_num

/-- The operator of `σ₀` on three strands. -/
theorem braidMatrix_three_first (y x : Fin 3 → Fin 2) :
    braidMatrix 2 3 [(0, true)] y x =
      if y 2 = x 2 then rPlus 2 (y 0, y 1) (x 0, x 1) else 0 := by
  first
  | (simp only [braidMatrix, YangBaxter.wordMatrix, YangBaxter.letterMatrix, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.of_apply, ↓reduceIte]
     refine if_congr ?_ rfl rfl
     revert y x
     decide +kernel)
  | (simp [braidMatrix, YangBaxter.wordMatrix, YangBaxter.letterMatrix]
     refine if_congr ?_ rfl rfl
     revert y x
     decide +kernel)
  | simp [braidMatrix, YangBaxter.wordMatrix, YangBaxter.letterMatrix, Fin.forall_fin_succ]

/-- The operator of `σ₁⁻¹` on three strands. -/
theorem braidMatrix_three_second (y x : Fin 3 → Fin 2) :
    braidMatrix 2 3 [(1, false)] y x =
      if y 0 = x 0 then rMinus 2 (y 1, y 2) (x 1, x 2) else 0 := by
  first
  | (simp only [braidMatrix, YangBaxter.wordMatrix, YangBaxter.letterMatrix, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.of_apply,
      Bool.false_eq_true, ↓reduceIte]
     refine if_congr ?_ rfl rfl
     revert y x
     decide +kernel)
  | (simp [braidMatrix, YangBaxter.wordMatrix, YangBaxter.letterMatrix]
     refine if_congr ?_ rfl rfl
     revert y x
     decide +kernel)
  | simp [braidMatrix, YangBaxter.wordMatrix, YangBaxter.letterMatrix, Fin.forall_fin_succ]

/-- The operator of `σ₀ σ₁⁻¹` on three strands. -/
theorem braidMatrix_three_mul (y x : Fin 3 → Fin 2) :
    (braidMatrix 2 3 [(0, true)] * braidMatrix 2 3 [(1, false)]) y x =
      ∑ t : Fin 2, rPlus 2 (y 0, y 1) (x 0, t) * rMinus 2 (t, y 2) (x 1, x 2) := by
  have key : ∀ (f g : Fin 2 → Fin 2 → LaurentPolynomial ℤ) (u v : Fin 2),
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
        (if u = c then f a b else 0) * (if a = v then g b c else 0) =
          ∑ t : Fin 2, f v t * g t u := by
    intro f g u v
    fin_cases u <;> fin_cases v <;> simp [Fin.sum_univ_two]
  rw [Matrix.mul_apply, sum_three_strand_states]
  simp only [braidMatrix_three_first, braidMatrix_three_second]
  exact key (fun a b => rPlus 2 (y 0, y 1) (a, b)) (fun b c => rMinus 2 (b, c) (x 1, x 2))
    (y 2) (x 0)

/-- The operator of the word of the figure-eight knot is a square. -/
theorem braidMatrix_figure_eight :
    braidMatrix 2 3 [(0, true), (1, false), (0, true), (1, false)] =
      (braidMatrix 2 3 [(0, true)] * braidMatrix 2 3 [(1, false)]) *
        (braidMatrix 2 3 [(0, true)] * braidMatrix 2 3 [(1, false)]) := by
  first
  | (simp only [braidMatrix, YangBaxter.wordMatrix, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, mul_assoc]
     done)
  | (simp [braidMatrix, YangBaxter.wordMatrix, mul_assoc]
     done)
  | simp [braidMatrix, YangBaxter.wordMatrix, Matrix.mul_assoc]

/-- The diagonal entries of the operator of the figure-eight knot, as sums. -/
theorem braidMatrix_figure_eight_apply (p q r : Fin 2) :
    braidMatrix 2 3 [(0, true), (1, false), (0, true), (1, false)] ![p, q, r] ![p, q, r] =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
        (∑ t : Fin 2, rPlus 2 (p, q) (a, t) * rMinus 2 (t, r) (b, c)) *
          (∑ t : Fin 2, rPlus 2 (a, b) (p, t) * rMinus 2 (t, c) (q, r)) := by
  rw [braidMatrix_figure_eight, Matrix.mul_apply, sum_three_strand_states]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  exact congrArg₂ (· * ·) (braidMatrix_three_mul ![p, q, r] ![a, b, c])
    (braidMatrix_three_mul ![a, b, c] ![p, q, r])

set_option maxHeartbeats 2000000 in
/-- The values of the diagonal entries of the operator of the figure-eight knot. -/
theorem figure_eight_diagonal (w : List (Fin (3 - 1) × Bool))
    (hw : w = [(0, true), (1, false), (0, true), (1, false)]) :
    braidMatrix 2 3 w ![0, 0, 0] ![0, 0, 0] = 1 ∧
    braidMatrix 2 3 w ![0, 0, 1] ![0, 0, 1] = 1 - T (-4) - T (-4) + T (-8) ∧
    braidMatrix 2 3 w ![0, 1, 0] ![0, 1, 0] = 0 ∧
    braidMatrix 2 3 w ![0, 1, 1] ![0, 1, 1] = T 4 - 1 ∧
    braidMatrix 2 3 w ![1, 0, 0] ![1, 0, 0] = 1 - T 4 - T 4 + T 8 ∧
    braidMatrix 2 3 w ![1, 0, 1] ![1, 0, 1] =
      T 8 + T (-8) - T 4 - T 4 - T 4 - T (-4) - T (-4) - T (-4) + 4 ∧
    braidMatrix 2 3 w ![1, 1, 0] ![1, 1, 0] = T (-4) - 1 ∧
    braidMatrix 2 3 w ![1, 1, 1] ![1, 1, 1] = 1 := by
  subst hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [braidMatrix_figure_eight_apply] <;>
    simp only [Fin.sum_univ_two] <;>
    simp only [rPlus_two_table, rMinus_two_table, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add, mul_add, add_mul,
      mul_sub, sub_mul, sub_zero, ← T_add, Int.reduceAdd, Int.reduceNeg, T_zero, one_mul,
      mul_one] <;>
    ring1

set_option maxHeartbeats 2000000 in
/-- The polynomial of the figure-eight knot, the closure of `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`, for the
colour `2`. -/
theorem normalized_figure_eight :
    normalized 2 3 [(0, true), (1, false), (0, true), (1, false)] =
      T 8 - T 4 + 1 - T (-4) + T (-8) := by
  first
  | have h := Braid.normalized_two_eq 2
      ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (2 + 1 - 1) × Bool))
    -- the list of coefficients may have zeros at both ends
    have hz : ∀ (j : ℕ) (n : ℤ), (T n : LaurentPolynomial ℤ) *
        Braid.JonesEval.interp (List.replicate j (0 : ℤ)) = 0 := by
      intro j
      induction j with
      | zero =>
        intro n
        rw [List.replicate_zero, Braid.JonesEval.T_mul_interp_nil]
      | succ j ih =>
        intro n
        simp only [List.replicate_succ, Braid.JonesEval.T_mul_interp_cons, ih, map_zero,
          zero_mul, mul_zero, add_zero]
    have hk : ∀ (k : ℕ) (n m : ℤ) (l : List ℤ), m = n + 2 * (k : ℤ) →
        (T n : LaurentPolynomial ℤ) *
          Braid.JonesEval.interp (List.replicate k (0 : ℤ) ++ l) =
        (T m : LaurentPolynomial ℤ) * Braid.JonesEval.interp l := by
      intro k
      induction k with
      | zero =>
        intro n m l hm
        rw [hm]
        simp
      | succ k ih =>
        intro n m l hm
        simp only [List.replicate_succ, List.cons_append, Braid.JonesEval.T_mul_interp_cons,
          map_zero, zero_mul, mul_zero, zero_add]
        exact ih _ _ _ (by rw [hm]; push_cast; ring)
    have hc : Braid.JonesEval.coeffs (2 + 1) (Braid.JonesEval.letters
          ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (2 + 1 - 1) × Bool))) =
        List.replicate ((Braid.JonesEval.coeffs (2 + 1) (Braid.JonesEval.letters
          ([(0, true), (1, false), (0, true), (1, false)] :
            List (Fin (2 + 1 - 1) × Bool)))).takeWhile (fun a => a == 0)).length (0 : ℤ) ++
          (([1, 0, -1, 0, 1, 0, -1, 0, 1] : List ℤ) ++
            List.replicate ((Braid.JonesEval.coeffs (2 + 1) (Braid.JonesEval.letters
              ([(0, true), (1, false), (0, true), (1, false)] :
                List (Fin (2 + 1 - 1) × Bool)))).reverse.takeWhile
                  (fun a => a == 0)).length (0 : ℤ)) := by
      decide +kernel
    have hg : ∀ j : ℕ, (T (-8) : LaurentPolynomial ℤ) * Braid.JonesEval.interp
        (([1, 0, -1, 0, 1, 0, -1, 0, 1] : List ℤ) ++ List.replicate j (0 : ℤ)) =
          T 8 - T 4 + 1 - T (-4) + T (-8) := by
      intro j
      simp only [List.cons_append, List.nil_append, Braid.JonesEval.T_mul_interp_cons, hz,
        map_zero, zero_mul, zero_add, add_zero, map_neg, map_one, neg_mul, one_mul]
      first
        | (norm_num [T_zero] <;> ring1)
        | (simp only [Int.reduceNeg, Int.reduceAdd, T_zero]; ring1)
        | (simp only [T_zero]; ring1)
        | ring1
    rw [hc] at h
    refine h.trans ?_
    refine (hk _ _ (-8) _ ?_).trans ?_
    · decide +kernel
    · refine (hg _).trans ?_
      first
        | ring1
        | (simp only [T_zero]; ring1)
  | obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := figure_eight_diagonal _ rfl
    rw [normalized_eq_brokenTrace 2 (by decide : (3 : ℕ) ≠ 0), brokenTrace]
    simp only [Finset.sum_filter, sum_three_strand_states, Fin.sum_univ_two,
      h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]
    simp [wordExponent, Finset.prod_filter, Fin.sum_univ_three, Fin.prod_univ_three,
      Fin.forall_fin_succ, T_zero] <;>
      (try simp only [T_pow, mul_add, add_mul, mul_sub, sub_mul, ← T_add, Nat.cast_ofNat,
        Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceNeg, T_zero, one_mul,
        mul_one]) <;>
      ring

/-! ### The unknot, the kinks and the links of two components -/

/-- Value. The trivial knot, the closure of the braid on one strand, has the number `1` for every
colour `N ≥ 1`. -/
theorem jonesValueAtRoot_unknot (N : ℕ) (hN : 1 ≤ N) : jonesValueAtRoot N 1 [] = 1 := by
  rw [jonesValueAtRoot, normalized_unknot N hN, map_one]

/-- Value. A kink of either sign does not change the number of the trivial knot: the number
does not depend on the framing. -/
theorem jonesValueAtRoot_kink (N : ℕ) (hN : 1 ≤ N) (s : Bool) :
    jonesValueAtRoot N 2 [(0, s)] = 1 := by
  cases s
  · rw [jonesValueAtRoot, normalized_neg_kink N hN, map_one]
  · rw [jonesValueAtRoot, normalized_pos_kink N hN, map_one]

/-- Value. The positive Hopf link, the closure of `σ₀²`, has for `N = 2` the number `-2i`: its
polynomial `q^{1/2} + q^{5/2}` at `q^{1/2} = -i`. -/
theorem jonesValueAtRoot_hopf_two :
    jonesValueAtRoot 2 2 [(0, true), (0, true)] = -2 * I := by
  rw [jonesValueAtRoot, normalized_hopf, map_add, eval₂_T_two_mul 2 1 (by norm_num),
    eval₂_T_two_mul 10 5 (by norm_num)]
  norm_num [zpow_ofNat]
  linear_combination (-I) * I_pow_four

/-- Value. Two unlinked circles, the closure of the trivial braid on two strands, have for
`N = 2` the number `0`: their polynomial is the quantum integer `[2]`. -/
theorem jonesValueAtRoot_unlink_two : jonesValueAtRoot 2 2 [] = 0 := by
  rw [jonesValueAtRoot, normalized_unlink_two, map_add, eval₂_T_two_mul 2 1 (by norm_num),
    eval₂_T_two_mul (-2) (-1) (by norm_num)]
  norm_num [zpow_neg]

/-! ### The trefoil and the figure-eight knot -/

/-- Value. The right-handed trefoil, the closure of `σ₀³`, has for `N = 2` the number `-3`: its
Jones polynomial at `-1`. -/
theorem jonesValueAtRoot_trefoil_two :
    jonesValueAtRoot 2 2 [(0, true), (0, true), (0, true)] = -3 := by
  rw [jonesValueAtRoot, normalized_trefoil, map_sub, map_add, eval₂_T_two_mul 4 2 (by norm_num),
    eval₂_T_two_mul 12 6 (by norm_num), eval₂_T_two_mul 16 8 (by norm_num)]
  norm_num [zpow_ofNat]
  linear_combination (I ^ 4 - I ^ 2 + 1) * I_sq - (I ^ 4 + 1) * I_pow_four

/-- Value. The figure-eight knot, the closure of `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands, has for
`N = 2` the number `5`, its determinant. -/
theorem jonesValueAtRoot_figureEight_two :
    jonesValueAtRoot 2 3 [(0, true), (1, false), (0, true), (1, false)] = 5 := by
  rw [jonesValueAtRoot, normalized_figure_eight]
  simp only [map_add, map_sub, map_one]
  rw [eval₂_T_two_mul 8 4 (by norm_num), eval₂_T_two_mul 4 2 (by norm_num),
    eval₂_T_two_mul (-4) (-2) (by norm_num), eval₂_T_two_mul (-8) (-4) (by norm_num)]
  norm_num [zpow_ofNat, zpow_neg]

/-- Value. The right-handed trefoil has for `N = 3` the number `-2 + 3√3 i`, of absolute value
`√31`. -/
theorem jonesValueAtRoot_trefoil_three :
    jonesValueAtRoot 3 2 [(0, true), (0, true), (0, true)] = -2 + 3 * ((√3 : ℝ) : ℂ) * I := by
  have hs : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [jonesValueAtRoot, normalized_trefoil_three]
  simp only [map_add, map_sub]
  rw [eval₂_T_four_mul 8 2 (by norm_num), eval₂_T_four_mul 20 5 (by norm_num),
    eval₂_T_four_mul 28 7 (by norm_num), eval₂_T_four_mul 32 8 (by norm_num),
    eval₂_T_four_mul 36 9 (by norm_num), eval₂_T_four_mul 40 10 (by norm_num),
    eval₂_T_four_mul 44 11 (by norm_num)]
  generalize hz : (-1 / 2 - ((√3 : ℝ) : ℂ) / 2 * I) = z
  have hz2 : z ^ 2 = -1 / 2 + ((√3 : ℝ) : ℂ) / 2 * I := by
    rw [← hz]
    linear_combination (I ^ 2 / 4) * hs + (3 / 4 : ℂ) * I_sq
  have hz3 : z ^ 3 = 1 := by
    rw [pow_succ, hz2, ← hz]
    linear_combination (-(I ^ 2) / 4) * hs + (-3 / 4 : ℂ) * I_sq
  have hP : z ^ (2 : ℤ) + z ^ (5 : ℤ) - z ^ (7 : ℤ) + z ^ (8 : ℤ) - z ^ (9 : ℤ) - z ^ (10 : ℤ) +
      z ^ (11 : ℤ) = 4 * z ^ 2 - 2 * z - 1 := by
    simp only [zpow_ofNat]
    linear_combination (z ^ 2 - z * (z ^ 3 + 1) + z ^ 2 * (z ^ 3 + 1) - (z ^ 6 + z ^ 3 + 1) -
      z * (z ^ 6 + z ^ 3 + 1) + z ^ 2 * (z ^ 6 + z ^ 3 + 1)) * hz3
  rw [hP, hz2, ← hz]
  ring

/-- Value (Kashaev's formula). The figure-eight knot has for every `N` the number
`∑_{k < N} ∏_{j = 1}^{k} 4 sin² (πj/N)`, a real number. -/
theorem jonesValueAtRoot_figureEight (N : ℕ) :
    jonesValueAtRoot N 3 [(0, true), (1, false), (0, true), (1, false)] =
      ((∑ k ∈ Finset.range N, ∏ i ∈ Finset.range k,
        4 * Real.sin (π * ((i : ℝ) + 1) / N) ^ 2 : ℝ) : ℂ) := by
  rw [jonesValueAtRoot, normalized_figureEight_eq_sum, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  have hN : (N : ℂ) ≠ 0 := by
    have := Finset.mem_range.1 hk
    exact_mod_cast (show N ≠ 0 by omega)
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [map_sub, map_add, eval₂_T_mk0_exp]
  have h1 : exp (((4 * (N : ℤ) : ℤ) : ℂ) * (-(π * I) / (2 * N))) = 1 := by
    have : ((4 * (N : ℤ) : ℤ) : ℂ) * (-(π * I) / (2 * N)) = -(2 * π * I) := by
      push_cast
      field_simp
      ring
    rw [this, exp_neg, exp_two_pi_mul_I, inv_one]
  have h2 : exp (((-(4 * (N : ℤ)) : ℤ) : ℂ) * (-(π * I) / (2 * N))) = 1 := by
    have : ((-(4 * (N : ℤ)) : ℤ) : ℂ) * (-(π * I) / (2 * N)) = 2 * π * I := by
      push_cast
      field_simp
      ring
    rw [this, exp_two_pi_mul_I]
  have h3 : exp (((4 * ((i : ℤ) + 1) : ℤ) : ℂ) * (-(π * I) / (2 * N))) +
      exp (((-(4 * ((i : ℤ) + 1)) : ℤ) : ℂ) * (-(π * I) / (2 * N))) =
      2 * cos (2 * (π * ((i : ℂ) + 1) / N)) := by
    rw [two_cos, add_comm]
    congr 2
    · push_cast
      field_simp
      ring
    · push_cast
      field_simp
      ring
  rw [h1, h2]
  have h4 := cos_two_mul ((π : ℂ) * ((i : ℂ) + 1) / N)
  have h5 := sin_sq ((π : ℂ) * ((i : ℂ) + 1) / N)
  linear_combination -h3 - 2 * h4 - 4 * h5

/-- Value. The figure-eight knot has for `N = 3` the number `13 = 1 + 3 + 3 · 3`. -/
theorem jonesValueAtRoot_figureEight_three :
    jonesValueAtRoot 3 3 [(0, true), (1, false), (0, true), (1, false)] = 13 := by
  have hs : Real.sin (π * 2 / 3) = √3 / 2 := by
    rw [show π * 2 / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [jonesValueAtRoot_figureEight]
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ, hs, Real.sin_pi_div_three, div_pow, h3]

/-! ### Normalising before evaluating -/

/-- The quantum integer `[N]`, the polynomial of the unknot before it is normalised, vanishes at
the point for `N ≥ 2`. -/
theorem eval₂_mk0_exp_qInt (N : ℕ) (hN : 2 ≤ N) :
    eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp (-(π * I) / (2 * N))) (exp_ne_zero _))
      (QuantumGroup.qInt v (N : ℤ)) = 0 := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  set u : ℂˣ := Units.map ((eval₂ (Int.castRingHom ℂ)
    (Units.mk0 (exp (-(π * I) / (2 * N))) (exp_ne_zero _)) : ℤ[T;T⁻¹] →+* ℂ) : ℤ[T;T⁻¹] →* ℂ) v
    with hu
  have huv : (u : ℂ) = exp (-((π / N : ℝ) : ℂ) * I) := by
    rw [hu, Units.coe_map]
    change eval₂ (Int.castRingHom ℂ) _ (T 2) = _
    rw [eval₂_T_mk0_exp]
    congr 1
    push_cast
    ring
  have hpow : ((u ^ (N : ℤ) : ℂˣ) : ℂ) = -1 := by
    rw [Units.val_zpow_eq_zpow_val, huv, ← exp_int_mul]
    have : ((N : ℤ) : ℂ) * (-((π / N : ℝ) : ℂ) * I) = -(π * I) := by
      push_cast
      field_simp
    rw [this, exp_neg, exp_pi_mul_I]
    norm_num
  have hpow' : ((u ^ (-(N : ℤ)) : ℂˣ) : ℂ) = -1 := by
    rw [zpow_neg, Units.val_inv_eq_inv_val, hpow]
    norm_num
  have hsin : Real.sin (π / N) ≠ 0 := by
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hne : (u : ℂ) - ((u⁻¹ : ℂˣ) : ℂ) ≠ 0 := by
    rw [Units.val_inv_eq_inv_val, huv, ← exp_neg]
    intro h0
    have h2 := two_sin (((π / N : ℝ) : ℂ))
    rw [neg_mul, neg_neg] at h0
    rw [neg_mul, h0, zero_mul, ← ofReal_sin] at h2
    have : ((Real.sin (π / N) : ℝ) : ℂ) = 0 :=
      (mul_eq_zero.1 h2).resolve_left two_ne_zero
    exact hsin (by exact_mod_cast this)
  have h := QuantumGroup.sub_inv_mul_qInt u (N : ℤ)
  rw [hpow, hpow', sub_self] at h
  rw [QuantumGroup.map_qInt]
  exact (mul_eq_zero.1 h).resolve_left hne

/-- Property. For `N ≥ 2` the polynomial of every closed braid before it is normalised vanishes
at the point: evaluating without normalising first gives the invariant that is identically `0`,
which the number `1` of the unknot excludes. -/
theorem eval₂_mk0_exp_unnormalized (N m : ℕ) (hN : 2 ≤ N) (hm : m ≠ 0)
    (w : List (Fin (m - 1) × Bool)) :
    eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp (-(π * I) / (2 * N))) (exp_ne_zero _))
      (unnormalized N m w) = 0 := by
  rw [unnormalized_of_ne_zero N hm, map_mul, eval₂_mk0_exp_qInt N hN, zero_mul]

/-! ### Markov's moves and the mirror image -/

/-- Property. Braid words whose braids are Markov equivalent, on any numbers of strands, have the
same number: it is an invariant of the link that is the closure of the braid. -/
theorem jonesValueAtRoot_eq_of_markovEquiv (N : ℕ) {m m' : ℕ} (w : List (Fin (m - 1) × Bool))
    (w' : List (Fin (m' - 1) × Bool))
    (h : Braid.MarkovEquiv ⟨m, Braid.BraidGroup.mk m (FreeGroup.mk w)⟩
      ⟨m', Braid.BraidGroup.mk m' (FreeGroup.mk w')⟩) :
    jonesValueAtRoot N m w = jonesValueAtRoot N m' w' := by
  rw [jonesValueAtRoot, jonesValueAtRoot, normalized_eq_of_markovEquiv N w w' h]

/-- Value. Conjugation and stabilisation: the words `w w'` and `w' w` have the same number, and
so have `σ₀ σ₁^{±1}` on three strands and `σ₀` on two, for every colour. -/
theorem jonesValueAtRoot_markov_moves (N m : ℕ) (w w' : List (Fin (m - 1) × Bool)) (s : Bool) :
    jonesValueAtRoot N m (w ++ w') = jonesValueAtRoot N m (w' ++ w) ∧
      jonesValueAtRoot N 3 [(0, true), (1, s)] = jonesValueAtRoot N 2 [(0, true)] := by
  constructor
  · rw [jonesValueAtRoot, jonesValueAtRoot, (normalized_append_comm_test N m w w').1]
  · rw [jonesValueAtRoot, jonesValueAtRoot, normalized_stab_test]

/-- Property. Exchanging every generator of a word with its inverse, which replaces the closure
by its mirror image, replaces the number by its complex conjugate. -/
theorem jonesValueAtRoot_mirror (N m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) :
    jonesValueAtRoot N (m + 1) (w.map fun x => (x.1, !x.2)) =
      starRingEnd ℂ (jonesValueAtRoot N (m + 1) w) := by
  rw [jonesValueAtRoot, eval₂_normalized_mirror, mk0_exp_inv_eq_conj, eval₂_conj,
    jonesValueAtRoot]

/-- Property. The other square root: the value of the normalised polynomial of a word at
`T = s^{1/2} = exp (πi/(2N))` is the number of the mirror image of the word. -/
theorem eval₂_mk0_exp_pos_normalized (N m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) :
    eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp (π * I / (2 * N))) (exp_ne_zero _))
        (normalized N (m + 1) w) =
      jonesValueAtRoot N (m + 1) (w.map fun x => (x.1, !x.2)) := by
  rw [jonesValueAtRoot, eval₂_normalized_mirror]
  congr 2
  ext
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0, ← exp_neg]
  congr 1
  ring

/-- Value. The negative Hopf link, the closure of `σ₀⁻²`, has for `N = 2` the number `2i`, which
is not the number `-2i` of the positive Hopf link: the choice of the point `T = s^{-1/2}`, and
not `s^{1/2}`, can be read off the number. -/
theorem jonesValueAtRoot_hopf_mirror_two :
    jonesValueAtRoot 2 2 [(0, false), (0, false)] = 2 * I ∧
      jonesValueAtRoot 2 2 [(0, false), (0, false)] ≠
        jonesValueAtRoot 2 2 [(0, true), (0, true)] := by
  have h := jonesValueAtRoot_mirror 2 1 [(0, true), (0, true)]
  rw [jonesValueAtRoot_hopf_two] at h
  have h' : jonesValueAtRoot 2 2 [(0, false), (0, false)] = 2 * I := by
    rw [show ([(0, false), (0, false)] : List (Fin (1 + 1 - 1) × Bool)) =
      ([(0, true), (0, true)] : List (Fin (1 + 1 - 1) × Bool)).map fun x => (x.1, !x.2) from rfl,
      h]
    simp [map_ofNat]
  refine ⟨h', ?_⟩
  rw [h', jonesValueAtRoot_hopf_two]
  intro h0
  have h1 := congrArg Complex.im h0
  norm_num at h1

/-- Value. The left-handed trefoil, the closure of `σ₀⁻³`, has for `N = 3` the number
`-2 - 3√3 i`, which is not the number of the right-handed trefoil; for `N = 2` the two trefoils
have the same number `-3`. -/
theorem jonesValueAtRoot_trefoil_mirror :
    jonesValueAtRoot 3 2 [(0, false), (0, false), (0, false)] = -2 - 3 * ((√3 : ℝ) : ℂ) * I ∧
      jonesValueAtRoot 3 2 [(0, false), (0, false), (0, false)] ≠
        jonesValueAtRoot 3 2 [(0, true), (0, true), (0, true)] ∧
      jonesValueAtRoot 2 2 [(0, false), (0, false), (0, false)] = -3 := by
  have hw : ([(0, false), (0, false), (0, false)] : List (Fin (1 + 1 - 1) × Bool)) =
      ([(0, true), (0, true), (0, true)] : List (Fin (1 + 1 - 1) × Bool)).map
        fun x => (x.1, !x.2) := rfl
  have h3 := jonesValueAtRoot_mirror 3 1 [(0, true), (0, true), (0, true)]
  have h2 := jonesValueAtRoot_mirror 2 1 [(0, true), (0, true), (0, true)]
  rw [jonesValueAtRoot_trefoil_three] at h3
  rw [jonesValueAtRoot_trefoil_two] at h2
  have h3' : jonesValueAtRoot 3 2 [(0, false), (0, false), (0, false)] =
      -2 - 3 * ((√3 : ℝ) : ℂ) * I := by
    rw [hw, h3]
    simp [map_ofNat, sub_eq_add_neg]
  refine ⟨h3', ?_, ?_⟩
  · rw [h3', jonesValueAtRoot_trefoil_three]
    intro h0
    have h1 := congrArg Complex.im h0
    have hpos : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
    simp at h1
    linarith
  · rw [hw, h2]
    simp [map_ofNat]

/-! ### The broken quantum trace -/

/-- When all strands carry the colour `N`, the normalised polynomial of a word on `m + 1` strands
is the broken quantum trace times the power `T ^ ((N² - 1) e)` of the framing, where `e` is the
exponent sum of the word, and times `T ^ (2 (N - 1))`, the inverse of the entry of `K⁻¹` that
the broken quantum trace has on the open strand. -/
theorem normalized_eq_T_mul_brokenQuantumTrace (N m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) :
    normalized N (m + 1) w =
      T (2 * ((N : ℤ) - 1)) * (T (((N : ℤ) ^ 2 - 1) * wordExponent w) *
        brokenQuantumTrace w fun _ => N) := by
  have hsum : brokenQuantumTrace w (fun _ : Fin (m + 1) => N) =
      ∑ a : Fin (m + 1) → Fin N,
        if ∀ j : Fin (m + 1), j.val = 0 → (a j).val = 0 then
          braidMatrix N (m + 1) w a a * T (-(2 * ∑ i, ((N : ℤ) - 1 - 2 * ((a i : ℕ) : ℤ))))
        else 0 := by
    rw [brokenQuantumTrace, Finset.sum_filter, colourAfter_const, states,
      sum_piFinset_range_eq_sum_fin]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hmem : (fun i => ((a i : Fin N) : ℕ)) ∈
        Fintype.piFinset (fun _ : Fin (m + 1) => Finset.range N) := by
      rw [Fintype.mem_piFinset]
      intro i
      exact Finset.mem_range.2 (a i).isLt
    simp only [hmem, and_true]
    rw [tau_const_eq_braidMatrix]
  rw [normalized_eq_brokenTrace N (by omega : m + 1 ≠ 0), brokenTrace, hsum, ← mul_assoc,
    mul_comm (T (2 * ((N : ℤ) - 1))), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · rw [mul_left_comm, ← T_add]
    congr 2
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    ring
  · rw [mul_zero]

/-- Property. The number of a word on `m + 1` strands is the value at `T = s^{-1/2}` of its
broken quantum trace with all colours equal to `N`, times the value `s^{-(N² - 1) e / 2}` of the
power `T ^ ((N² - 1) e)` that takes the framing off, where `e` is the exponent sum of the word,
and times the value `s^{1 - N}` of `T ^ (2 (N - 1))`: the broken quantum trace of the trivial
braid on one strand is `T ^ (-2 (N - 1))` and not `1`. -/
theorem jonesValueAtRoot_eq_eval₂_brokenQuantumTrace (N m : ℕ)
    (w : List (Fin (m + 1 - 1) × Bool)) :
    jonesValueAtRoot N (m + 1) w =
      exp ((2 * ((N : ℤ) - 1) + ((N : ℤ) ^ 2 - 1) * wordExponent w : ℤ) *
          (-(π * I) / (2 * N))) *
        eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp (-(π * I) / (2 * N))) (exp_ne_zero _))
          (brokenQuantumTrace w fun _ => N) := by
  rw [jonesValueAtRoot, normalized_eq_T_mul_brokenQuantumTrace, ← mul_assoc, ← T_add, map_mul,
    eval₂_T_mk0_exp]

/-! ### The link of the 3-sphere, the R-matrix of Murakami and Kashaev's invariant -/

/-- Property. The number of a braid word is the value at `q = exp (2πi/N)`, that is at
`T = exp (2πi/(4N))`, of the coloured Jones polynomial `ColoredJones.ofLink` of every link of the
3-sphere that is isotopic to the closure of the braid. -/
theorem jonesValueAtRoot_eq_eval₂_ofLink {k : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + 1)}
    {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L₀)
    (hL : L₀.toSphere.IsotopicB L) (N : ℕ) :
    jonesValueAtRoot N m w =
      eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp (2 * π * I / N / 4)) (exp_ne_zero _))
        (ofLink L N) := by
  rw [eval₂_ofLink h hL, jonesValueAtRoot]
  congr 2
  ext
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0, ← exp_neg]
  congr 1
  ring

/-- Property. The terms of the sequence of Kashaev's volume conjecture for a knot are the numbers
`2π log |J_N| / N` of every braid word whose closure is the knot. -/
theorem kashaevTerm_eq_jonesValueAtRoot
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K₀)
    (hK : K₀.toSphere.IsotopicB K) (N : ℕ) :
    kashaevTerm K N = 2 * π * Real.log ‖jonesValueAtRoot N m w‖ / N := by
  rw [kashaevTerm, jonesValueAtRoot_eq_eval₂_ofLink h hK]

/-- A polynomial with integer coefficients, taken at the indeterminate of `ℚ(r)`, is the
polynomial itself, with its coefficients in `ℚ`. -/
theorem eval₂_ratFunc_X (g : Polynomial ℤ) :
    Polynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) RatFunc.X g =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (g.map (Int.castRingHom ℚ)) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, Polynomial.map_add, map_add, hp, hq]
  | monomial k a =>
    rw [Polynomial.eval₂_monomial, Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    simp

/-- The value at `r = z ≠ 0` of the element of `ℚ(r)` that a Laurent polynomial with integer
coefficients gives at `T = r⁻¹` is the value of the Laurent polynomial at `T = z⁻¹`. -/
theorem ratFunc_eval_eval₂_inv (P : ℤ[T;T⁻¹]) (z : ℂ) (hz : z ≠ 0) :
    RatFunc.eval (algebraMap ℚ ℂ) z
        (eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ P) =
      eval₂ (Int.castRingHom ℂ) (Units.mk0 z hz)⁻¹ P := by
  obtain ⟨n, g, hg⟩ := exists_T_pow (invert P)
  have hP : P = invert (Polynomial.toLaurent g) * T n := by
    have h1 : invert P = Polynomial.toLaurent g * T (-(n : ℤ)) := by
      rw [hg, mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]
    have h2 := congrArg invert h1
    rw [map_mul, invert_T, neg_neg, involutive_invert P] at h2
    exact h2
  have hT : ∀ {S : Type} [CommRing S] (u : Sˣ), eval₂ (Int.castRingHom S) u⁻¹ P =
      Polynomial.eval₂ (Int.castRingHom S) (u : S) g * ((u⁻¹ : Sˣ) : S) ^ n := by
    intro S _ u
    rw [hP, map_mul, ← eval₂_invert, involutive_invert, eval₂_toLaurent, eval₂_T, zpow_natCast,
      Units.val_pow_eq_pow_val]
  rw [hT, hT]
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
  rw [eval₂_ratFunc_X, inv_pow, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv,
    ← RatFunc.algebraMap_X, ← map_pow, Murakami.eval_div_X_pow _ _ _ hz, Polynomial.eval₂_map]
  congr 2

/-- Property. For `N ≥ 1` and a word on at least one strand the number is the value at
`r = exp (πi/(2N))`, that is at `q = r⁴ = exp (2πi/N)`, of the coloured Jones polynomial
`ColoredJones.coloredJonesPolynomial` of the R-matrix of Murakami. -/
theorem jonesValueAtRoot_eq_coloredJonesPolynomialAt (N m : ℕ) (hN : N ≠ 0) (hm : m ≠ 0)
    (w : List (Fin (m - 1) × Bool)) :
    jonesValueAtRoot N m w = coloredJonesPolynomialAt N m w (exp (π * I / (2 * N))) := by
  rw [coloredJonesPolynomialAt, coloredJonesPolynomial_eq_eval₂_normalized N m hN hm,
    ratFunc_eval_eval₂_inv _ _ (exp_ne_zero _), jonesValueAtRoot]
  congr 2
  ext
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0, ← exp_neg]
  congr 1
  ring

/-- Property (Murakami and Murakami). For `N ≥ 1` and a word on at least one strand the number is
Kashaev's invariant `Kashaev.invariant` of the word, which is computed from Kashaev's
R-matrix. -/
theorem jonesValueAtRoot_eq_kashaev_invariant {N : ℕ} (hN : N ≠ 0) {m : ℕ} (hm : 0 < m)
    (w : List (Fin (m - 1) × Bool)) :
    jonesValueAtRoot N m w = Kashaev.invariant N m w := by
  rw [Kashaev.invariant_eq_coloredJones hN hm, jonesValueAtRoot]
  congr 2
  ext
  rw [Units.val_mk0, Units.val_mk0]
  congr 1
  ring

/-! ### Outside the domain of the source -/

/-- The colour `0`: the number is `0` for every word on at least one strand. -/
theorem jonesValueAtRoot_zero (m : ℕ) (hm : 0 < m) (w : List (Fin (m - 1) × Bool)) :
    jonesValueAtRoot 0 m w = 0 := by
  rw [jonesValueAtRoot, (normalized_zero_colour m hm w).1, map_zero]

/-- The colour `1`, the trivial representation: the number is `1` for every word. -/
theorem jonesValueAtRoot_one (m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    jonesValueAtRoot 1 m w = 1 := by
  rw [jonesValueAtRoot, normalized_one, map_one]

/-- The word on no strand, where no strand can be cut open: the number is `1` for the colour `1`
and `0` for every other colour. -/
theorem jonesValueAtRoot_zero_strands (N : ℕ) :
    jonesValueAtRoot N 0 [] = if N = 1 then 1 else 0 := by
  rw [jonesValueAtRoot, (normalized_zero_strands N).1]
  split_ifs <;> simp

end ColoredJones.RootOfUnityValueSanity
