import Canon.ColoredJones.KnotFunction
import Canon.ColoredJones.Braid.Sanity
import Canon.ColoredJones.LinkFunction.Sanity
import Canon.ColoredJones.StateSum.Sanity
import Canon.Knot.Standard
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.ColoredJones.FigureEightSum
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.ColoredJones.JonesPolynomial
import Canon.Lemmas.ColoredJones.Mirror
import Canon.Lemmas.ColoredJones.TrefoilCyclotomic
import Canon.Lemmas.ColoredJones.TrefoilSum
import Canon.Lemmas.ColoredJones.TrefoilThree
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.Framed
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.PLMarkov.Assembly

/-!
# Tests for the coloured Jones function of a knot

* The function of a braid word: the values `0` at the colour `0` and `1` at the colour `1`, the
  rule `J (-n) = -J n`, the quantum integers on the unknot, the values of the two trefoils at
  the colour `2` and of the right-handed trefoil at the colour `3`, which satisfy Lê's
  recurrence for the right-handed trefoil; Markov equivalent words give the same function.
* The function of a knot: the unknot and the two trefoils of the 3-sphere have coloured Jones
  functions with these values; every knot of the 3-sphere has one; the zero function, the
  constant function `1` and the function of the unknot without its sign are none; the relation
  is kept by isotopies; it is the same when closures of braids are taken up to isotopy; by
  Markov's theorem every knot has exactly one coloured Jones function, so that the values above
  are those of every coloured Jones function of the unknot and of the trefoils, and the function
  tells the two trefoils apart and the right-handed trefoil from the unknot.
* All colours of knots with crossings: the trefoils and the figure-eight knot have Habiro's
  formulas, with the explicit values at the colour `3`; the trefoil satisfies Lê's recurrence at
  every colour; a kink changes no colour, and mirror images exchange `t` and `t⁻¹`.
* The integral function gives the function over every commutative ring, and for a closed braid
  with its blackboard framing it is the framed function of `ColoredJones.IsColoredJonesFunction`
  without its framing factor.
* The value at the colour `2` is the ordinary Jones polynomial: for every knot `K` and every
  oriented diagram `P` of `K`, it is `t ^ 2 + t ^ (-2)` times the Jones polynomial
  `LinkPoly.jones P` at `t ^ (-4)`.
-/

namespace ColoredJones.KnotFunctionSanity

open scoped Manifold

open LaurentPolynomial ColoredJones

section Word

variable (R : Type*) [CommRing R] (m : ℕ) (w : List (Fin (m - 1) × Bool))

/-- The powers of the unit `T a` of `R[T;T⁻¹]`. -/
theorem unit_T_zpow (a k : ℤ) :
    (((isUnit_T a).unit : R[T;T⁻¹]ˣ) ^ k : R[T;T⁻¹]ˣ) = (isUnit_T (a * k)).unit := by
  have hmul : ∀ x y : ℤ, ((isUnit_T x).unit : R[T;T⁻¹]ˣ) * (isUnit_T y).unit =
      (isUnit_T (x + y)).unit := by
    intro x y
    ext1
    rw [Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec, IsUnit.unit_spec, T_add]
  have hinv : ((isUnit_T a).unit : R[T;T⁻¹]ˣ)⁻¹ = (isUnit_T (-a)).unit := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [hmul]
    ext1
    rw [IsUnit.unit_spec, Units.val_one, add_neg_cancel]
    exact T_zero
  induction k using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    ext1
    rw [IsUnit.unit_spec, Units.val_one, mul_zero]
    exact T_zero.symm
  | succ i ih =>
    rw [zpow_add_one, ih, hmul]
    ext1
    rw [IsUnit.unit_spec, IsUnit.unit_spec, mul_add, mul_one]
  | pred i ih =>
    rw [zpow_sub_one, ih, hinv, hmul]
    ext1
    rw [IsUnit.unit_spec, IsUnit.unit_spec, mul_sub, mul_one, sub_eq_add_neg]

/-- The power `T k` is sent to `T (-k)` by the change of variable `t = T⁻¹`. -/
theorem eval₂_inv_T (k : ℤ) :
    eval₂ (Int.castRingHom R[T;T⁻¹]) (isUnit_T (-1)).unit (T k) = T (-k) := by
  rw [eval₂_T, unit_T_zpow, IsUnit.unit_spec, neg_one_mul]

/-- The power `T k` is kept by the substitution of `T` for `T`. -/
theorem eval₂_id_T (k : ℤ) :
    eval₂ (Int.castRingHom R[T;T⁻¹]) (isUnit_T 1).unit (T k) = T k := by
  rw [eval₂_T, unit_T_zpow, IsUnit.unit_spec, one_mul]

variable {R}

/-- The colour `0` has the value `0`. -/
theorem wordFunction_zero : wordFunction R m w 0 = 0 := by
  rw [wordFunction, Int.sign_zero, zero_smul]

/-- The colour `-n` has minus the value of the colour `n`. -/
theorem wordFunction_neg (n : ℤ) : wordFunction R m w (-n) = -wordFunction R m w n := by
  rw [wordFunction, wordFunction, Int.sign_neg, Int.natAbs_neg, neg_smul]

/-- The colour `1`, the trivial representation, has the value `1`. -/
theorem wordFunction_one : wordFunction R m w 1 = 1 := by
  rw [wordFunction, Int.sign_one, one_smul]
  have h : unnormalized (Int.natAbs 1) m w = 1 := by
    rw [Int.natAbs_one]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact unnormalized_zero_strands 1 w
    rw [unnormalized_of_ne_zero 1 hm.ne', normalized_one, mul_one]
    have h1 := QuantumGroup.qInt_one (v := v)
    exact_mod_cast h1
  rw [h, map_one]

/-- The colour `2`, for a word on at least one strand: the value is a multiple of the value
`t ^ 2 + t ^ (-2)` of the unknot; the quotient is the Jones polynomial. -/
theorem wordFunction_two_dvd (hm : m ≠ 0) : (T 2 + T (-2) : R[T;T⁻¹]) ∣ wordFunction R m w 2 := by
  have h : (2 : ℤ).natAbs = 2 := rfl
  have hs : Int.sign 2 = 1 := rfl
  have hq : (QuantumGroup.qInt v ((2 : ℕ) : ℤ) : ℤ[T;T⁻¹]) = T 2 + T (-2) := by
    have h2 := unnormalized_unknot.1
    rwa [unnormalized_of_ne_zero 2 one_ne_zero, normalized_unknot 2 (by norm_num), mul_one] at h2
  rw [wordFunction, h, hs, one_smul, unnormalized_of_ne_zero 2 hm, hq, map_mul, map_add,
    eval₂_inv_T, eval₂_inv_T, neg_neg, add_comm]
  exact dvd_mul_right _ _

/-- The unknot, the closed braid of the empty word on one strand: a colour `n ≥ 0` has the value
`(t ^ (2 * n) - t ^ (-2 * n)) / (t ^ 2 - t ^ (-2))`. -/
theorem wordFunction_unknot_natCast (N : ℕ) :
    (T 2 - T (-2)) * wordFunction R 1 [] (N : ℤ) = T (2 * (N : ℤ)) - T (-(2 * (N : ℤ))) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [wordFunction_zero]
  have hsign : Int.sign (N : ℤ) = 1 := Int.sign_eq_one_of_pos (by exact_mod_cast hN)
  rw [wordFunction, hsign, one_smul, Int.natAbs_natCast, unnormalized_of_ne_zero N one_ne_zero,
    normalized_unknot N hN, mul_one]
  have h := congrArg (eval₂ (Int.castRingHom R[T;T⁻¹]) (isUnit_T (-1)).unit)
    (brace_eq_qInt (N : ℤ))
  rw [brace, map_mul, map_sub, map_sub, eval₂_inv_T, eval₂_inv_T, eval₂_inv_T, eval₂_inv_T] at h
  have h2 : (T 2 - T (-2) : R[T;T⁻¹]) = -(T (-2) - T (- -2)) := by
    rw [neg_neg, neg_sub]
  rw [h2, neg_mul, ← h, neg_neg, neg_sub]

/-- The unknot: for every integer `n` the value is
`(t ^ (2 * n) - t ^ (-2 * n)) / (t ^ 2 - t ^ (-2))`. -/
theorem wordFunction_unknot (n : ℤ) :
    (T 2 - T (-2)) * wordFunction R 1 [] n = T (2 * n) - T (-(2 * n)) := by
  obtain ⟨N, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact wordFunction_unknot_natCast N
  · rw [wordFunction_neg, mul_neg, wordFunction_unknot_natCast, neg_sub, mul_neg, neg_neg]

/-- The unknot over the integers: the colours `2`, `3` and `-1` have the values
`t ^ 2 + t ^ (-2)`, `t ^ 4 + 1 + t ^ (-4)` and `-1`. -/
theorem wordFunction_unknot_values :
    wordFunction ℤ 1 [] 2 = T 2 + T (-2) ∧ wordFunction ℤ 1 [] 3 = T 4 + 1 + T (-4) ∧
      wordFunction ℤ 1 [] (-1) = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [wordFunction]
    have h : (2 : ℤ).natAbs = 2 := rfl
    have hs : Int.sign 2 = 1 := rfl
    rw [h, hs, one_smul, unnormalized_unknot.1, map_add, eval₂_inv_T, eval₂_inv_T, neg_neg,
      add_comm]
  · rw [wordFunction]
    have h : (3 : ℤ).natAbs = 3 := rfl
    have hs : Int.sign 3 = 1 := rfl
    rw [h, hs, one_smul, unnormalized_unknot.2, map_add, map_add, map_one, eval₂_inv_T,
      eval₂_inv_T, neg_neg, add_comm (T (-4)) 1, add_comm (1 + T (-4)), ← add_assoc,
      add_comm (T 4) 1, add_comm (1 + T 4), ← add_assoc, add_comm (T (-4)) 1]
  · rw [wordFunction_neg, wordFunction_one]

/-- The sixteen entries of the braiding operator `B₊` for `N = 2`: the entry with indices
`c d a b` of the table is the coefficient of `e_c ⊗ e_d` in the image of `e_a ⊗ e_b`. -/
theorem rPlus_two_apply (c d a b : Fin 2) :
    rPlus 2 (c, d) (a, b) =
      ![![![![T (-1), 0], ![0, 0]], ![![0, 0], ![T 1, 0]]],
        ![![![0, T 1], ![T (-1) - T 3, 0]], ![![0, 0], ![0, T (-1)]]]] c d a b := by
  fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;>
    simp [rPlus, bPlus, fPlus, braceFactorial, brace, QuantumGroup.qBinomial_self]
  all_goals
    simp only [sub_mul, ← T_add]
    norm_num

/-- The sixteen entries of the inverse braiding operator `B₋` for `N = 2`, in the same
arrangement. -/
theorem rMinus_two_apply (c d a b : Fin 2) :
    rMinus 2 (c, d) (a, b) =
      ![![![![T 1, 0], ![0, 0]], ![![0, T 1 - T (-3)], ![T (-1), 0]]],
        ![![![0, T (-1)], ![0, 0]], ![![0, 0], ![0, T 1]]]] c d a b := by
  fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;>
    simp [rMinus, bMinus, fMinus, braceFactorial, brace, QuantumGroup.qBinomial_self]
  all_goals
    simp only [sub_mul, ← T_add]
    norm_num

/-- The normalised polynomial of the right-handed trefoil for `N = 2`. -/
theorem normalized_trefoil :
    normalized 2 2 [(0, true), (0, true), (0, true)] = T 4 + T 12 - T 16 := by
  simp [normalized_eq_brokenTrace _ two_ne_zero, brokenTrace, braidMatrix, YangBaxter.wordMatrix,
    YangBaxter.letterMatrix, wordExponent,
    Matrix.mul_apply, sum_fin_two_arrow]
  simp only [rPlus_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add,
    mul_add, add_mul, mul_sub, sub_mul, ← T_add]
  norm_num <;> ring

/-- The normalised polynomial of the left-handed trefoil for `N = 2`. -/
theorem normalized_trefoil_mirror :
    normalized 2 2 [(0, false), (0, false), (0, false)] = T (-4) + T (-12) - T (-16) := by
  simp [normalized_eq_brokenTrace _ two_ne_zero, brokenTrace, braidMatrix, YangBaxter.wordMatrix,
    YangBaxter.letterMatrix, wordExponent,
    Matrix.mul_apply, sum_fin_two_arrow]
  simp only [rMinus_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add,
    mul_add, add_mul, mul_sub, sub_mul, ← T_add]
  norm_num <;> ring

/-- The unnormalised polynomial of the right-handed trefoil for `N = 2`. -/
theorem unnormalized_trefoil :
    unnormalized 2 2 [(0, true), (0, true), (0, true)] = T 2 + T 6 + T 10 - T 18 := by
  rw [unnormalized_of_ne_zero 2 two_ne_zero, normalized_trefoil, QuantumGroup.qInt_natCast]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, val_v_zpow, zero_add]
  norm_num
  simp only [mul_add, add_mul, mul_sub, ← T_add]
  norm_num
  ring

/-- The right-handed trefoil, the closed braid of `σ₀³`: the colour `2` has the value
`(t ^ 2 + t ^ (-2)) * (t ^ (-4) + t ^ (-12) - t ^ (-16))`, that is
`t ^ (-2) + t ^ (-6) + t ^ (-10) - t ^ (-18)`. -/
theorem wordFunction_rightTrefoil_two :
    wordFunction ℤ 2 [(0, true), (0, true), (0, true)] 2 =
      T (-2) + T (-6) + T (-10) - T (-18) := by
  rw [wordFunction]
  have h : (2 : ℤ).natAbs = 2 := rfl
  have hs : Int.sign 2 = 1 := rfl
  rw [h, hs, one_smul, unnormalized_trefoil, map_sub, map_add, map_add, eval₂_inv_T,
    eval₂_inv_T, eval₂_inv_T, eval₂_inv_T]

/-- The right-handed trefoil: the colour `3` has the value
`(t ^ 4 + 1 + t ^ (-4)) * (t ^ (-8) + t ^ (-20) - t ^ (-28) + t ^ (-32) - t ^ (-36) - t ^ (-40)
+ t ^ (-44))`. -/
theorem wordFunction_rightTrefoil_three :
    wordFunction ℤ 2 [(0, true), (0, true), (0, true)] 3 =
      (T 4 + 1 + T (-4)) *
        (T (-8) + T (-20) - T (-28) + T (-32) - T (-36) - T (-40) + T (-44)) := by
  have h : (3 : ℤ).natAbs = 3 := rfl
  have hs : Int.sign 3 = 1 := rfl
  have hq : (QuantumGroup.qInt v ((3 : ℕ) : ℤ) : ℤ[T;T⁻¹]) = T 4 + 1 + T (-4) := by
    have h3 := unnormalized_unknot.2
    rwa [unnormalized_of_ne_zero 3 one_ne_zero, normalized_unknot 3 (by norm_num), mul_one] at h3
  rw [wordFunction, h, hs, one_smul, unnormalized_of_ne_zero 3 two_ne_zero, hq,
    normalized_three_trefoil, map_mul]
  simp only [map_add, map_sub, map_one, eval₂_inv_T, neg_neg]
  ring

/-- The values of the right-handed trefoil at the colours `0`, `1` and `2` satisfy the
recurrence relation that Lê gives for the right-handed trefoil,
`(t ^ 4 * M ^ 10 - M ^ 6) * J (n + 2) - (t ^ 2 * M ^ 10 + t ^ (-18) - t ^ (-10) * M ^ 6 -
t ^ (-14) * M ^ 4) * J (n + 1) + (t ^ (-16) - t ^ (-4) * M ^ 4) * J n = 0` with `M = t ^ (2 * n)`,
for `n = 0`. -/
theorem wordFunction_rightTrefoil_recurrence_zero :
    (T 4 - 1) * wordFunction ℤ 2 [(0, true), (0, true), (0, true)] 2 -
        (T 2 + T (-18) - T (-10) - T (-14)) * wordFunction ℤ 2 [(0, true), (0, true), (0, true)] 1 +
        (T (-16) - T (-4)) * wordFunction ℤ 2 [(0, true), (0, true), (0, true)] 0 = 0 := by
  rw [wordFunction_rightTrefoil_two, wordFunction_one, wordFunction_zero]
  simp only [mul_add, mul_sub, sub_mul, mul_one, one_mul, mul_zero, ← T_add]
  norm_num
  ring

/-- The values of the right-handed trefoil at the colours `1`, `2` and `3` satisfy the same
recurrence relation for `n = 1`, where `M = t ^ 2`. -/
theorem wordFunction_rightTrefoil_recurrence_one :
    (T 24 - T 12) * wordFunction ℤ 2 [(0, true), (0, true), (0, true)] 3 -
        (T 22 + T (-18) - T 2 - T (-6)) * wordFunction ℤ 2 [(0, true), (0, true), (0, true)] 2 +
        (T (-16) - T 4) * wordFunction ℤ 2 [(0, true), (0, true), (0, true)] 1 = 0 := by
  rw [wordFunction_rightTrefoil_three, wordFunction_rightTrefoil_two, wordFunction_one]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, ← T_add]
  norm_num
  ring

/-- The left-handed trefoil, the closed braid of `σ₀⁻³`: the colour `2` has the value
`t ^ 2 + t ^ 6 + t ^ 10 - t ^ 18`, the value of the right-handed trefoil with `t` inverted. -/
theorem wordFunction_leftTrefoil_two :
    wordFunction ℤ 2 [(0, false), (0, false), (0, false)] 2 = T 2 + T 6 + T 10 - T 18 := by
  rw [wordFunction]
  have h : (2 : ℤ).natAbs = 2 := rfl
  have h2 : unnormalized 2 2 [(0, false), (0, false), (0, false)] =
      T (-2) + T (-6) + T (-10) - T (-18) := by
    rw [unnormalized_of_ne_zero 2 two_ne_zero, normalized_trefoil_mirror,
      QuantumGroup.qInt_natCast]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, val_v_zpow, zero_add]
    norm_num
    simp only [mul_add, add_mul, mul_sub, ← T_add]
    norm_num
    ring
  have hs : Int.sign 2 = 1 := rfl
  rw [h, hs, one_smul, h2, map_sub, map_add, map_add, eval₂_inv_T, eval₂_inv_T, eval₂_inv_T,
    eval₂_inv_T, neg_neg, neg_neg, neg_neg, neg_neg]

/-- Braid words that represent the same braid give the same function. -/
theorem wordFunction_congr {w w' : List (Fin (m - 1) × Bool)}
    (h : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w')) :
    wordFunction R m w = wordFunction R m w' := by
  funext n
  rw [wordFunction, wordFunction, unnormalized_congr n.natAbs m h]

/-- Braid words whose braids are Markov equivalent give the same function. -/
theorem wordFunction_eq_of_markovEquiv {m' : ℕ} (w' : List (Fin (m' - 1) × Bool))
    (h : Braid.MarkovEquiv ⟨m, Braid.BraidGroup.mk m (FreeGroup.mk w)⟩
      ⟨m', Braid.BraidGroup.mk m' (FreeGroup.mk w')⟩) :
    wordFunction R m w = wordFunction R m' w' := by
  funext n
  rw [wordFunction, wordFunction, unnormalized_eq_of_markovEquiv n.natAbs w w' h]

/-- The function with coefficients in `R` is the image of the function with integer
coefficients, the function of the source, under the ring homomorphism `ℤ[t, t⁻¹] → R[t, t⁻¹]`
that sends `t` to `t`. -/
theorem wordFunction_eq_eval₂_int (n : ℤ) :
    wordFunction R m w n =
      eval₂ (Int.castRingHom R[T;T⁻¹]) (isUnit_T 1).unit (wordFunction ℤ m w n) := by
  have hcomp : ∀ p : ℤ[T;T⁻¹],
      eval₂ (Int.castRingHom R[T;T⁻¹]) (isUnit_T 1).unit
        (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-1)).unit p) =
      eval₂ (Int.castRingHom R[T;T⁻¹]) (isUnit_T (-1)).unit p := by
    intro p
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | C_mul_T k a =>
      simp only [map_mul, eval₂_inv_T, eval₂_id_T, eq_intCast, map_intCast]
  rw [wordFunction, wordFunction, map_zsmul, hcomp]

end Word

section Knot

variable {R : Type*} [CommRing R]

/-- Every knot of `ℝ³` that is a closure of the braid of a word, a closed braid up to isotopy,
has in the 3-sphere the coloured Jones function computed from the word. -/
theorem isJonesFunction_of_isClosure
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (hK : K.IsotopicB K₀.toSphere)
    (hw : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K₀) :
    IsJonesFunction K (wordFunction R m w) := by
  obtain ⟨w', L', hw', hL', hiso⟩ := hw
  exact ⟨L', m, w', hK.trans hiso.symm.toSphere, hL', wordFunction_congr m hw'.symm⟩

/-- The same functions arise when the knot of `ℝ³` is only asked to be a closure of the braid of
the word in the sense of `Braid.IsClosure`, isotopic to a closed braid of a word of the braid. -/
theorem isJonesFunction_iff_exists_isClosure
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {J : ℤ → R[T;T⁻¹]} :
    IsJonesFunction K J ↔
      ∃ (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (m : ℕ)
        (w : List (Fin (m - 1) × Bool)),
        K.IsotopicB K₀.toSphere ∧ Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K₀ ∧
          J = wordFunction R m w := by
  constructor
  · rintro ⟨K₀, m, w, hK, hw, rfl⟩
    exact ⟨K₀, m, w, hK, Braid.ClosedBraid.isClosure_of_isClosedBraid hw, rfl⟩
  · rintro ⟨K₀, m, w, hK, hw, rfl⟩
    exact isJonesFunction_of_isClosure hK hw

/-- Example, with the value of the source: the unknot of the 3-sphere has a coloured Jones
function with `J n = (t ^ (2 * n) - t ^ (-2 * n)) / (t ^ 2 - t ^ (-2))` for every integer `n`. -/
theorem exists_isJonesFunction_unknot :
    ∃ J : ℤ → R[T;T⁻¹], IsJonesFunction Knot.unknot.toSphere J ∧
      ∀ n : ℤ, (T 2 - T (-2)) * J n = T (2 * n) - T (-(2 * n)) :=
  ⟨wordFunction R 1 [], ⟨Knot.unknot, 1, [], Knot.Link.IsotopicB.refl _,
    Braid.ClosedBraid.isClosedBraid_nil_unknot, rfl⟩, wordFunction_unknot⟩

/-- Example. The right-handed trefoil of the 3-sphere, a closure of `σ₀³`, has a coloured Jones
function with `J 0 = 0`, `J 1 = 1` and
`J 2 = (t ^ 2 + t ^ (-2)) * (t ^ (-4) + t ^ (-12) - t ^ (-16))`. -/
theorem exists_isJonesFunction_rightTrefoil :
    ∃ J : ℤ → ℤ[T;T⁻¹], IsJonesFunction Knot.rightTrefoil.toSphere J ∧ J 0 = 0 ∧ J 1 = 1 ∧
      J 2 = T (-2) + T (-6) + T (-10) - T (-18) := by
  refine ⟨wordFunction ℤ 2 [(0, true), (0, true), (0, true)],
    isJonesFunction_of_isClosure (Knot.Link.IsotopicB.refl _) ?_, wordFunction_zero _ _,
    wordFunction_one _ _, wordFunction_rightTrefoil_two⟩
  have h : Braid.BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)]) =
      Braid.BraidGroup.σ 0 ^ 3 := by
    have h1 : (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)] :
        FreeGroup (Fin (2 - 1))) = FreeGroup.of 0 ^ 3 := rfl
    rw [h1, map_pow, Braid.BraidGroup.mk_of]
  rw [h]
  exact Braid.ClosedBraid.isClosure_rightTrefoil

/-- Example. The left-handed trefoil of the 3-sphere, a closure of `σ₀⁻³`, has a coloured Jones
function with `J 0 = 0`, `J 1 = 1` and `J 2 = t ^ 2 + t ^ 6 + t ^ 10 - t ^ 18`. -/
theorem exists_isJonesFunction_leftTrefoil :
    ∃ J : ℤ → ℤ[T;T⁻¹], IsJonesFunction Knot.leftTrefoil.toSphere J ∧ J 0 = 0 ∧ J 1 = 1 ∧
      J 2 = T 2 + T 6 + T 10 - T 18 := by
  refine ⟨wordFunction ℤ 2 [(0, false), (0, false), (0, false)],
    isJonesFunction_of_isClosure (Knot.Link.IsotopicB.refl _) ?_, wordFunction_zero _ _,
    wordFunction_one _ _, wordFunction_leftTrefoil_two⟩
  have h : Braid.BraidGroup.mk 2
      (FreeGroup.mk [((0 : Fin (2 - 1)), false), (0, false), (0, false)]) =
      (Braid.BraidGroup.σ 0)⁻¹ ^ 3 := by
    have h1 : (FreeGroup.mk [((0 : Fin (2 - 1)), false), (0, false), (0, false)] :
        FreeGroup (Fin (2 - 1))) = (FreeGroup.of 0)⁻¹ ^ 3 := rfl
    rw [h1, map_pow, map_inv, Braid.BraidGroup.mk_of]
  rw [h]
  exact Braid.ClosedBraid.isClosure_leftTrefoil

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {J : ℤ → R[T;T⁻¹]}

/-- A coloured Jones function vanishes at the colour `0`. -/
theorem isJonesFunction_apply_zero (h : IsJonesFunction K J) : J 0 = 0 := by
  obtain ⟨K₀, m, w, -, -, rfl⟩ := h
  exact wordFunction_zero m w

/-- A coloured Jones function is odd: `J (-n) = -J n`. -/
theorem isJonesFunction_apply_neg (h : IsJonesFunction K J) (n : ℤ) : J (-n) = -J n := by
  obtain ⟨K₀, m, w, -, -, rfl⟩ := h
  exact wordFunction_neg m w n

/-- A coloured Jones function has the value `1` at the colour `1`. -/
theorem isJonesFunction_apply_one (h : IsJonesFunction K J) : J 1 = 1 := by
  obtain ⟨K₀, m, w, -, -, rfl⟩ := h
  exact wordFunction_one m w

/-- The value of a coloured Jones function at the colour `2` is a multiple of the value
`t ^ 2 + t ^ (-2)` of the unknot. -/
theorem isJonesFunction_two_dvd (h : IsJonesFunction K J) : (T 2 + T (-2) : R[T;T⁻¹]) ∣ J 2 := by
  obtain ⟨K₀, m, w, -, hK, rfl⟩ := h
  -- a knot is the closed braid of a word on at least one strand
  have hm : m ≠ 0 := by
    obtain ⟨f, -⟩ := hK
    exact fun h0 => (h0 ▸ f 0).elim0
  exact wordFunction_two_dvd m w hm

/-- The zero function is not the coloured Jones function of a knot. -/
theorem not_isJonesFunction_zero [Nontrivial R] : ¬ IsJonesFunction K (0 : ℤ → R[T;T⁻¹]) := by
  intro h
  have h1 := isJonesFunction_apply_one h
  rw [Pi.zero_apply] at h1
  exact zero_ne_one h1

/-- The constant function `1` is not the coloured Jones function of a knot. -/
theorem not_isJonesFunction_one [Nontrivial R] :
    ¬ IsJonesFunction K (fun _ => (1 : R[T;T⁻¹])) := by
  intro h
  exact one_ne_zero (isJonesFunction_apply_zero h)

/-- The function of the unknot without the sign, `n ↦ [|n|]`, which has the values of the
coloured Jones function of the unknot at all colours `n ≥ 0`, is not the coloured Jones function
of a knot: it is even. -/
theorem not_isJonesFunction_abs
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    ¬ IsJonesFunction K (fun n => wordFunction ℤ 1 [] |n|) := by
  intro h
  have h1 := isJonesFunction_apply_neg h 1
  simp only [abs_neg, abs_one, wordFunction_one] at h1
  have h2 := congrArg (eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h1
  simp only [map_neg, map_one] at h2
  norm_num at h2

/-- The coloured Jones function is an invariant of the isotopy class of the knot. -/
theorem isJonesFunction_of_isotopic
    {K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsJonesFunction K J) (hK : K'.IsotopicB K) : IsJonesFunction K' J := by
  obtain ⟨K₀, m, w, h₀, hw, rfl⟩ := h
  exact ⟨K₀, m, w, hK.trans h₀, hw, rfl⟩

/-- Every knot of the 3-sphere has a coloured Jones function: it comes from a knot of `ℝ³`,
which by Alexander's theorem is isotopic to a closed braid. -/
theorem exists_isJonesFunction
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ J : ℤ → R[T;T⁻¹], IsJonesFunction K J := by
  obtain ⟨K₀, hK⟩ := Knot.Link.exists_isotopic_toSphere K
  obtain ⟨L₁, h01, hbr⟩ := K₀.exists_isotopic_braided
  obtain ⟨n, β, hβ⟩ := Braid.IsBraided.exists_isClosure (K := L₁) hbr
  obtain ⟨w, L', -, hL', hiso⟩ := hβ
  exact ⟨wordFunction R n w, L', n, w, hK.trans (h01.trans hiso.symm).toSphere, hL', rfl⟩

/-- A knot has at most one coloured Jones function: by Markov's theorem braids with isotopic
closures are Markov equivalent, and Markov equivalent words give the same function. -/
theorem isJonesFunction_unique {J' : ℤ → R[T;T⁻¹]}
    (h : IsJonesFunction K J) (h' : IsJonesFunction K J') : J = J' := by
  obtain ⟨K₀, m, w, hK, hw, rfl⟩ := h
  obtain ⟨K₀', m', w', hK', hw', rfl⟩ := h'
  have hm : 1 ≤ m := by
    obtain ⟨f, -⟩ := hw
    exact (f 0).pos
  have hm' : 1 ≤ m' := by
    obtain ⟨f, -⟩ := hw'
    exact (f 0).pos
  exact wordFunction_eq_of_markovEquiv m w w'
    (Braid.markovEquiv_of_equivalent_closures hm hm'
      (Braid.ClosedBraid.isClosure_of_isClosedBraid hw)
      (Braid.ClosedBraid.isClosure_of_isClosedBraid hw')
      (Knot.Link.isotopic_of_isotopic_toSphere_both hK hK').equivalent)

/-- Every knot of the 3-sphere has exactly one coloured Jones function. -/
theorem existsUnique_isJonesFunction
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃! J : ℤ → R[T;T⁻¹], IsJonesFunction K J := by
  obtain ⟨J, hJ⟩ := exists_isJonesFunction (R := R) K
  exact ⟨J, hJ, fun J' hJ' => isJonesFunction_unique hJ' hJ⟩

/-- Value. The coloured Jones function of the unknot of the 3-sphere, whichever braid is used
to compute it, is `J n = (t ^ (2 * n) - t ^ (-2 * n)) / (t ^ 2 - t ^ (-2))`. -/
theorem isJonesFunction_unknot_apply {J : ℤ → R[T;T⁻¹]}
    (h : IsJonesFunction Knot.unknot.toSphere J) (n : ℤ) :
    (T 2 - T (-2)) * J n = T (2 * n) - T (-(2 * n)) := by
  obtain ⟨J₀, h₀, hval⟩ := exists_isJonesFunction_unknot (R := R)
  rw [isJonesFunction_unique h h₀]
  exact hval n

/-- Value. The coloured Jones function of the unknot has the values `t ^ 2 + t ^ (-2)` and
`t ^ 4 + 1 + t ^ (-4)` at the colours `2` and `3`. -/
theorem isJonesFunction_unknot_values {J : ℤ → ℤ[T;T⁻¹]}
    (h : IsJonesFunction Knot.unknot.toSphere J) :
    J 2 = T 2 + T (-2) ∧ J 3 = T 4 + 1 + T (-4) := by
  have h₀ : IsJonesFunction Knot.unknot.toSphere (wordFunction ℤ 1 []) :=
    ⟨Knot.unknot, 1, [], Knot.Link.IsotopicB.refl _,
      Braid.ClosedBraid.isClosedBraid_nil_unknot, rfl⟩
  rw [isJonesFunction_unique h h₀]
  exact ⟨wordFunction_unknot_values.1, wordFunction_unknot_values.2.1⟩

/-- Value. The coloured Jones function of the right-handed trefoil has the value
`t ^ (-2) + t ^ (-6) + t ^ (-10) - t ^ (-18)` at the colour `2`. -/
theorem isJonesFunction_rightTrefoil_two {J : ℤ → ℤ[T;T⁻¹]}
    (h : IsJonesFunction Knot.rightTrefoil.toSphere J) :
    J 2 = T (-2) + T (-6) + T (-10) - T (-18) := by
  obtain ⟨J₀, h₀, -, -, hval⟩ := exists_isJonesFunction_rightTrefoil
  rw [isJonesFunction_unique h h₀]
  exact hval

/-- Value. The coloured Jones function of the left-handed trefoil has the value
`t ^ 2 + t ^ 6 + t ^ 10 - t ^ 18` at the colour `2`. -/
theorem isJonesFunction_leftTrefoil_two {J : ℤ → ℤ[T;T⁻¹]}
    (h : IsJonesFunction Knot.leftTrefoil.toSphere J) : J 2 = T 2 + T 6 + T 10 - T 18 := by
  obtain ⟨J₀, h₀, -, -, hval⟩ := exists_isJonesFunction_leftTrefoil
  rw [isJonesFunction_unique h h₀]
  exact hval

/-- The coloured Jones function tells the right-handed trefoil from the unknot: no function is
the coloured Jones function of both, and the two knots are not isotopic. -/
theorem not_isJonesFunction_unknot_and_rightTrefoil {J : ℤ → ℤ[T;T⁻¹]} :
    ¬ (IsJonesFunction Knot.unknot.toSphere J ∧ IsJonesFunction Knot.rightTrefoil.toSphere J) := by
  rintro ⟨h, h'⟩
  have h2 := (isJonesFunction_unknot_values h).1
  rw [isJonesFunction_rightTrefoil_two h'] at h2
  have h3 := congrArg (eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero)) h2
  simp only [map_add, map_sub, eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0] at h3
  norm_num at h3

/-- The coloured Jones function tells the two trefoils apart: no function is the coloured Jones
function of both. -/
theorem not_isJonesFunction_leftTrefoil_and_rightTrefoil {J : ℤ → ℤ[T;T⁻¹]} :
    ¬ (IsJonesFunction Knot.leftTrefoil.toSphere J ∧
      IsJonesFunction Knot.rightTrefoil.toSphere J) := by
  rintro ⟨h, h'⟩
  have h2 := isJonesFunction_leftTrefoil_two h
  rw [isJonesFunction_rightTrefoil_two h'] at h2
  have h3 := congrArg (eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero)) h2
  simp only [map_add, map_sub, eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0] at h3
  norm_num at h3

/-- The two trefoils of the 3-sphere are not isotopic, and the right-handed trefoil is not
isotopic to the unknot: isotopic knots have the same coloured Jones function. -/
theorem not_isotopic_trefoils :
    ¬ Knot.leftTrefoil.toSphere.IsotopicB Knot.rightTrefoil.toSphere ∧
      ¬ Knot.unknot.toSphere.IsotopicB Knot.rightTrefoil.toSphere := by
  obtain ⟨J, hJ⟩ := exists_isJonesFunction (R := ℤ) Knot.rightTrefoil.toSphere
  exact ⟨fun hiso => not_isJonesFunction_leftTrefoil_and_rightTrefoil
      ⟨isJonesFunction_of_isotopic hJ hiso, hJ⟩,
    fun hiso => not_isJonesFunction_unknot_and_rightTrefoil
      ⟨isJonesFunction_of_isotopic hJ hiso, hJ⟩⟩

/-- The coloured Jones function with coefficients in `R` is the image of the one with integer
coefficients, the function of the source. -/
theorem isJonesFunction_eval₂_int {J : ℤ → ℤ[T;T⁻¹]} (h : IsJonesFunction K J) :
    IsJonesFunction K
      (fun n => eval₂ (Int.castRingHom R[T;T⁻¹]) (isUnit_T 1).unit (J n)) := by
  obtain ⟨K₀, m, w, hK, hw, rfl⟩ := h
  exact ⟨K₀, m, w, hK, hw, funext fun n => (wordFunction_eq_eval₂_int m w n).symm⟩

/-- The link with the coloured Jones function of framed links in `ℝ³`: a closed braid `K` of a
word `w` that is a knot, with its blackboard framing, has a function `J'` in the sense of
`ColoredJones.IsColoredJonesFunction` and, as a knot of the 3-sphere, a function `J` in the
sense of `ColoredJones.IsJonesFunction` such that `J' n` at `T = t⁻¹` is `J n` times the factor
`t ^ ((n ^ 2 - 1) * e)` of the framing, `e` being the exponent sum of `w`. -/
theorem exists_isColoredJonesFunction_isJonesFunction {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hK : Braid.IsClosedBraid w K.toLink)
    (hb : K.IsBlackboard) :
    ∃ (J' : (Fin 1 → ℕ) → ℤ[T;T⁻¹]) (J : ℤ → ℤ[T;T⁻¹]),
      IsColoredJonesFunction K J' ∧ IsJonesFunction K.toLink.toSphere J ∧
        ∀ N : ℕ, 1 ≤ N →
          eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-1)).unit (J' fun _ => N) =
            T (((N : ℤ) ^ 2 - 1) * wordExponent w) * J N := by
  obtain ⟨f, hf, hcurve⟩ := hK
  have hm : 0 < m := Fin.pos (f 0)
  have hcyc : ∀ k, (Braid.strandPerm w).SameCycle (f 0) k := by
    intro k
    obtain ⟨c, hc, -⟩ := hf k
    rwa [Subsingleton.elim c 0] at hc
  refine ⟨fun n => quantumTraceB w fun k => n ((fun _ => 0) k), wordFunction ℤ m w,
    ⟨m, w, K, fun _ => 0, ⟨f, hf, hcurve⟩, hb, Knot.FramedLink.IsotopicB.refl K,
      fun k k' => iff_of_true rfl ((hcyc k).symm.trans (hcyc k')),
      fun k => exists_apply_eq_of_isClosedBraidFrom ⟨hf, hcurve⟩ (hcyc k), fun _ => rfl⟩,
    ⟨K.toLink, m, w, Knot.Link.IsotopicB.refl _, ⟨f, hf, hcurve⟩, rfl⟩, fun N hN => ?_⟩
  have hsign : Int.sign (N : ℤ) = 1 := Int.sign_eq_one_of_pos (by exact_mod_cast hN)
  have hq := quantumTrace_eq_unnormalized N m hN hm w
  rw [wordFunction, hsign, one_smul, Int.natAbs_natCast]
  change eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-1)).unit (quantumTraceB w fun _ => N) = _
  rw [hq, map_mul, eval₂_inv_T, neg_neg]

/-- The value of the source at the colour `2`: the coloured Jones function `J` of a knot `K` of
the 3-sphere gives the ordinary Jones polynomial.  For every oriented diagram `P` of `K`, with
Jones polynomial `V = LinkPoly.jones P o`, a Laurent polynomial in the square root of Jones's
variable, `J 2` is `t ^ 2 + t ^ (-2)`, the value of the unknot, times `V` with `t ^ (-2)` put for
that square root, that is with `t ^ (-4)` put for Jones's variable. -/
theorem isJonesFunction_apply_two
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {J : ℤ → R[T;T⁻¹]}
    (hJ : IsJonesFunction K J) {P : Diagram.PD} {o : P.Orientation}
    (hP : P.IsDiagramOfSphere o K) (u : R[T;T⁻¹]ˣ) (hu : (u : R[T;T⁻¹]) = T (-2)) :
    J 2 = (T 2 + T (-2)) * eval₂ (Int.castRingHom R[T;T⁻¹]) u (LinkPoly.jones P o) := by
  have h : u = (isUnit_T (R := R) (-2)).unit := Units.ext (hu.trans (IsUnit.unit_spec _).symm)
  rw [h]
  exact hJ.apply_two hP

end Knot


section HigherColours

variable (R : Type*) [CommRing R]

/-- Read in `t = T⁻¹`, a product `{a + b} {a - b}` of brackets is
`t ^ (4 a) + t ^ (-4 a) - t ^ (4 b) - t ^ (-4 b)`. -/
theorem eval₂_inv_brace_mul_brace (a b : ℤ) :
    eval₂ (Int.castRingHom R[T;T⁻¹]) (isUnit_T (-1)).unit (brace (a + b) * brace (a - b)) =
      T (4 * a) + T (-(4 * a)) - T (4 * b) - T (-(4 * b)) := by
  have e1 : 4 * a = 2 * (a + b) + 2 * (a - b) := by ring
  have e2 : -(4 * a) = -(2 * (a + b)) + -(2 * (a - b)) := by ring
  have e3 : 4 * b = 2 * (a + b) + -(2 * (a - b)) := by ring
  have e4 : -(4 * b) = -(2 * (a + b)) + 2 * (a - b) := by ring
  simp only [brace, map_mul, map_sub, eval₂_inv_T, neg_neg]
  rw [e2, e4, e1, e3]
  simp only [T_add]
  ring

/-- A colour `N` of a word on at least one strand is the value `[N]` of the unknot times the
polynomial of the word cut open, read in `t = T⁻¹`. -/
theorem mul_wordFunction_natCast {m : ℕ} (hm : m ≠ 0) (w : List (Fin (m - 1) × Bool)) (N : ℕ) :
    (T 2 - T (-2)) * wordFunction R m w (N : ℤ) =
      (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) *
        eval₂ (Int.castRingHom R[T;T⁻¹]) (isUnit_T (-1)).unit (normalized N m w) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [wordFunction_zero]
  have hs : Int.sign (N : ℤ) = 1 := Int.sign_eq_one_of_pos (by exact_mod_cast hN)
  rw [← wordFunction_unknot_natCast (R := R) N]
  simp only [wordFunction, hs, one_smul, Int.natAbs_natCast, unnormalized_of_ne_zero N hm,
    unnormalized_of_ne_zero N one_ne_zero, normalized_unknot N hN, map_mul, mul_one]
  ring

/-- Value at every colour. The right-handed trefoil has Habiro's formula
`J N = [N] ∑_{k < N} (-1)^k t ^ (-2 k (k + 3)) ∏_{i = 1}^{k} (t ^ (4 N) + t ^ (-4 N) - t ^ (4 i) -
t ^ (-4 i))`, whichever braid is used to compute it. -/
theorem isJonesFunction_rightTrefoil_apply {J : ℤ → R[T;T⁻¹]}
    (h : IsJonesFunction Knot.rightTrefoil.toSphere J) (N : ℕ) :
    (T 2 - T (-2)) * J N = (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) *
      ∑ k ∈ Finset.range N, (-1) ^ k * T (-(2 * ((k : ℤ) * ((k : ℤ) + 3)))) *
        ∏ i ∈ Finset.range k, (T (4 * (N : ℤ)) + T (-(4 * (N : ℤ))) - T (4 * ((i : ℤ) + 1)) -
          T (-(4 * ((i : ℤ) + 1)))) := by
  have hc : Braid.IsClosure (Braid.BraidGroup.mk 2
      (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)])) Knot.rightTrefoil := by
    have h1 : (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)] :
        FreeGroup (Fin (2 - 1))) = FreeGroup.of 0 ^ 3 := rfl
    rw [h1, map_pow, Braid.BraidGroup.mk_of]
    exact Braid.ClosedBraid.isClosure_rightTrefoil
  rw [isJonesFunction_unique h (isJonesFunction_of_isClosure (Knot.Link.IsotopicB.refl _) hc),
    mul_wordFunction_natCast R two_ne_zero, normalized_rightTrefoil_eq_sum_brace, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul, map_pow, map_neg, map_one, eval₂_inv_T, map_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ => eval₂_inv_brace_mul_brace R _ _

/-- Value at every colour. The figure-eight knot has Habiro's formula
`J N = [N] ∑_{k < N} ∏_{i = 1}^{k} (t ^ (4 N) + t ^ (-4 N) - t ^ (4 i) - t ^ (-4 i))`. -/
theorem isJonesFunction_figureEight_apply {J : ℤ → R[T;T⁻¹]}
    (h : IsJonesFunction Knot.figureEight.toSphere J) (N : ℕ) :
    (T 2 - T (-2)) * J N = (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) *
      ∑ k ∈ Finset.range N, ∏ i ∈ Finset.range k,
        (T (4 * (N : ℤ)) + T (-(4 * (N : ℤ))) - T (4 * ((i : ℤ) + 1)) -
          T (-(4 * ((i : ℤ) + 1)))) := by
  have hc : Braid.IsClosure (Braid.BraidGroup.mk 3 (FreeGroup.mk
      [((0 : Fin (3 - 1)), true), (1, false), (0, true), (1, false)])) Knot.figureEight := by
    rw [Braid.ClosedBraid.mk_figureEightWord]
    exact Braid.ClosedBraid.isClosure_figureEight
  rw [isJonesFunction_unique h (isJonesFunction_of_isClosure (Knot.Link.IsotopicB.refl _) hc),
    mul_wordFunction_natCast R three_ne_zero, normalized_figureEight_eq_sum_brace, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => eval₂_inv_brace_mul_brace R _ _

/-- Value. The right-handed trefoil has at the colour `3` the value `t ^ 4 + 1 + t ^ (-4)` times
`t ^ (-8) + t ^ (-20) - t ^ (-28) + t ^ (-32) - t ^ (-36) - t ^ (-40) + t ^ (-44)`. -/
theorem isJonesFunction_rightTrefoil_three {J : ℤ → ℤ[T;T⁻¹]}
    (h : IsJonesFunction Knot.rightTrefoil.toSphere J) :
    J 3 = (T 4 + 1 + T (-4)) *
      (T (-8) + T (-20) - T (-28) + T (-32) - T (-36) - T (-40) + T (-44)) := by
  have hc : Braid.IsClosure (Braid.BraidGroup.mk 2
      (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)])) Knot.rightTrefoil := by
    have h1 : (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)] :
        FreeGroup (Fin (2 - 1))) = FreeGroup.of 0 ^ 3 := rfl
    rw [h1, map_pow, Braid.BraidGroup.mk_of]
    exact Braid.ClosedBraid.isClosure_rightTrefoil
  rw [isJonesFunction_unique h (isJonesFunction_of_isClosure (Knot.Link.IsotopicB.refl _) hc)]
  exact wordFunction_rightTrefoil_three

/-- The right-handed trefoil satisfies Lê's recurrence at every colour: with `M = t ^ (2 n)`,
`(t ^ 4 M ^ 10 - M ^ 6) J (n + 2) - (t ^ 2 M ^ 10 + t ^ (-18) - t ^ (-10) M ^ 6 -
t ^ (-14) M ^ 4) J (n + 1) + (t ^ (-16) - t ^ (-4) M ^ 4) J n = 0`. -/
theorem isJonesFunction_rightTrefoil_recurrence {J : ℤ → ℤ[T;T⁻¹]}
    (h : IsJonesFunction Knot.rightTrefoil.toSphere J) (n : ℤ) :
    (T 4 * T (2 * n) ^ 10 - T (2 * n) ^ 6) * J (n + 2) -
        (T 2 * T (2 * n) ^ 10 + T (-18) - T (-10) * T (2 * n) ^ 6 -
          T (-14) * T (2 * n) ^ 4) * J (n + 1) +
        (T (-16) - T (-4) * T (2 * n) ^ 4) * J n = 0 := by
  have hc : Braid.IsClosure (Braid.BraidGroup.mk 2
      (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)])) Knot.rightTrefoil := by
    have h1 : (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)] :
        FreeGroup (Fin (2 - 1))) = FreeGroup.of 0 ^ 3 := rfl
    rw [h1, map_pow, Braid.BraidGroup.mk_of]
    exact Braid.ClosedBraid.isClosure_rightTrefoil
  have hrec := QHolonomic.trefoilSeq_recurrence (isUnit_T (R := ℤ) 1).unit n
  simp only [unit_T_zpow, IsUnit.unit_spec, one_mul] at hrec
  rw [isJonesFunction_unique h (isJonesFunction_of_isClosure (Knot.Link.IsotopicB.refl _) hc),
    wordFunction_rightTrefoil (isUnit_T (R := ℤ) 1).unit (IsUnit.unit_spec _)]
  exact hrec

/-- The framing is taken off at every colour: the unknot with a positive or a negative kink has
the function of the unknot. -/
theorem wordFunction_kink :
    wordFunction R 2 [(0, true)] = wordFunction R 1 [] ∧
      wordFunction R 2 [(0, false)] = wordFunction R 1 [] := by
  constructor <;> funext n <;> rcases Nat.eq_zero_or_pos n.natAbs with hn | hn
  · simp [Int.natAbs_eq_zero.1 hn, wordFunction_zero]
  · rw [wordFunction, wordFunction, unnormalized_of_ne_zero _ two_ne_zero,
      unnormalized_of_ne_zero _ one_ne_zero, normalized_pos_kink _ hn, normalized_unknot _ hn]
  · simp [Int.natAbs_eq_zero.1 hn, wordFunction_zero]
  · rw [wordFunction, wordFunction, unnormalized_of_ne_zero _ two_ne_zero,
      unnormalized_of_ne_zero _ one_ne_zero, normalized_neg_kink _ hn, normalized_unknot _ hn]

/-- The mirror image of a word, every letter inverted, has the value with `t` and `t⁻¹`
exchanged, at every colour. -/
theorem wordFunction_mirror (m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) (n : ℤ) :
    wordFunction ℤ (m + 1) (w.map fun x => (x.1, !x.2)) n =
      invert (wordFunction ℤ (m + 1) w n) := by
  have hinv : ∀ p : ℤ[T;T⁻¹],
      eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-1)).unit p = invert p := by
    intro p
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | C_mul_T k a =>
      simp only [map_mul, eval₂_inv_T, invert_T, eq_intCast, map_intCast]
  rw [wordFunction, wordFunction, unnormalized_mirror, map_zsmul, hinv, hinv]

end HigherColours

end ColoredJones.KnotFunctionSanity
