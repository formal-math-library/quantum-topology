/-
Tests for the coefficients of the HOMFLY polynomial after the substitution `a = e ^ h`.
-/
import Canon.Homfly.Coefficients
import Canon.Homfly.Polynomial.Sanity
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Homfly.ConwayCoefficient
import Canon.Lemmas.Homfly.PolynomialOrder
import Canon.Lemmas.Homfly.PolynomialParity
import Canon.Lemmas.Homfly.PolynomialValues
import Canon.Lemmas.LinkPoly.ConwayParity
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the coefficients `p_{k,l}` of the HOMFLY polynomial

The first test is the substitution itself: for every real number `h` the series
`∑ k, p_{k,l}(L) h ^ k` converges to the value at `a = e ^ h` of the coefficient of `z ^ l` of the
HOMFLY polynomial of `L`.  Then come the numbers `p_{0,l}`, which are the coefficients at `a = 1`;
the invariance; all the coefficients of the unknot, of the trivial link with two components and
of the left-handed trefoil, whose polynomial is `(2 a² - a⁴) + a² z²`; and coefficients that
tell the trefoil from the unknot.

The numbers `p_{0,l}` are the coefficients of the Conway polynomial: for every oriented diagram
of the link, `p_{0,l}` is the coefficient of `z ^ l` of the Conway polynomial `LinkPoly.conway`
of the diagram.  Hence `p_{0,l} = 0` for negative `l`, and `p_{0,0} = 1` for a knot.  The
numbers `p_{k,l}` of a link with `n + 1` components vanish when `l + n` is odd; for a knot they
vanish for odd `l`.

The non-zero numbers `p_{k,l}` have `k + l ≥ 0`, for every link: the coefficient of `z ^ (-j)` of
the polynomial is divisible by `(a - a⁻¹) ^ j`, whose series in `h` begins with `h ^ j`.  The
trivial link with two components has `p_{1,-1} = 2`.  Moreover `p_{k,l} = 0` for `l < -n`; for a
knot the numbers with negative `l` vanish.
-/

namespace Homfly.CoefficientsSanity

open scoped Manifold Nat

open Knot LaurentPolynomial

/-! ### The substitution `a = e ^ h` -/

/-- For every real number `h` the power series `∑ k, p_{k,l}(L) h ^ k` converges, and its sum is
the value at `l = e ^ (-h)`, that is at `a = e ^ h`, of the coefficient of `m ^ l` of the HOMFLY
polynomial of `L`. -/
theorem hasSum_taylorCoeff {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ) (l : ℤ)
    (h : ℝ) :
    HasSum (fun k : ℕ => (taylorCoeff L k l : ℝ) * h ^ k)
      (eval₂ (Int.castRingHom ℝ) (Units.mk0 (Real.exp (-h)) (Real.exp_pos (-h)).ne')
        ((polynomial L).coeff l)) := by
  unfold taylorCoeff
  induction (polynomial L).coeff l using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    refine (hp.add hq).congr_fun fun k => ?_
    rw [sum_coeff_add]
    push_cast
    ring
  | C_mul_T j c =>
    rw [eval₂_C_mul_T]
    have hs := NormedSpace.expSeries_div_hasSum_exp (-(j : ℝ) * h)
    rw [← Real.exp_eq_exp_ℝ] at hs
    have he : ((Units.mk0 (Real.exp (-h)) (Real.exp_pos (-h)).ne' ^ j : ℝˣ) : ℝ) =
        Real.exp (-(j : ℝ) * h) := by
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← Real.rpow_intCast, ← Real.exp_mul]
      congr 1
      ring
    rw [he, show (Int.castRingHom ℝ) c = (c : ℝ) from rfl]
    refine (hs.mul_left (c : ℝ)).congr_fun fun k => ?_
    rw [sum_coeff_C_mul_T]
    push_cast
    rw [mul_pow]
    ring

/-! ### General properties -/

/-- The numbers `p_{0,l}(L)` are the coefficients of the HOMFLY polynomial at `a = 1`. -/
theorem taylorCoeff_zero {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ) (l : ℤ) :
    taylorCoeff L 0 l = eval₂ (Int.castRingHom ℚ) 1 ((polynomial L).coeff l) := by
  unfold taylorCoeff
  induction (polynomial L).coeff l using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, sum_coeff_add, hp, hq]
  | C_mul_T j c => rw [eval₂_C_mul_T, sum_coeff_C_mul_T]; simp

/-- Equivalent oriented links have the same coefficients. -/
theorem taylorCoeff_eq_of_equivalent {n : ℕ}
    {L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ}
    (h : L.Equivalent L') (k : ℕ) (l : ℤ) : taylorCoeff L k l = taylorCoeff L' k l := by
  unfold taylorCoeff
  rw [PolynomialSanity.polynomial_eq_of_equivalent h]

/-! ### Values -/

/-- The unknot, whose polynomial is `1`: `p_{0,0} = 1`, and all other coefficients vanish. -/
theorem taylorCoeff_unknot (k : ℕ) (l : ℤ) :
    taylorCoeff unknot.toSphere k l = if k = 0 ∧ l = 0 then 1 else 0 := by
  have h1 : polynomial unknot.toSphere = C (C 1 * T 0) * T 0 := by
    rw [polynomial_unknot, T_zero, T_zero, mul_one, mul_one, map_one, map_one]
  unfold taylorCoeff
  rw [h1, coeff_C_mul_T]
  by_cases hl : l = 0
  · rw [if_pos hl.symm, sum_coeff_C_mul_T]
    cases k with
    | zero => simp [hl]
    | succ k => simp
  · rw [if_neg (Ne.symm hl), AddMonoidAlgebra.coeff_zero, Finsupp.sum_zero_index,
      if_neg fun h => hl h.2]

/-- The trivial link with two components, whose polynomial is `(a - a⁻¹) z⁻¹`:
`p_{k,-1} = (1 - (-1) ^ k) / k !`. -/
theorem taylorCoeff_unlink_two (k : ℕ) :
    taylorCoeff (unlink 2).toSphere k (-1) = (1 - (-1) ^ k) / (k ! : ℚ) := by
  have h1 : (T (-1) - T 1 : LaurentPolynomial ℤ) = C 1 * T (-1) - C 1 * T 1 := by
    rw [map_one, one_mul, one_mul]
  unfold taylorCoeff
  rw [polynomial_unlink_two, coeff_C_mul_T, if_pos rfl, h1, sum_coeff_sub, sum_coeff_C_mul_T,
    sum_coeff_C_mul_T]
  push_cast
  ring

/-- The left-handed trefoil, whose polynomial is `(2 a² - a⁴) + a² z²`:
`p_{k,0} = (2 * 2 ^ k - 4 ^ k) / k !`. -/
theorem taylorCoeff_leftTrefoil_zero (k : ℕ) :
    taylorCoeff leftTrefoil.toSphere k 0 = (2 * 2 ^ k - 4 ^ k) / (k ! : ℚ) := by
  have h1 : (C (2 * T (-2) - T (-4)) + C (T (-2)) * T 2 :
      LaurentPolynomial (LaurentPolynomial ℤ)) =
      C (C 2 * T (-2) - C 1 * T (-4)) * T 0 + C (C 1 * T (-2)) * T 2 := by
    rw [map_one, one_mul, one_mul, T_zero, mul_one, map_ofNat]
  unfold taylorCoeff
  rw [PolynomialSanity.polynomial_leftTrefoil, h1, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, coeff_C_mul_T, coeff_C_mul_T, if_pos rfl, if_neg (by decide), add_zero,
    sum_coeff_sub, sum_coeff_C_mul_T, sum_coeff_C_mul_T]
  push_cast
  ring

/-- The left-handed trefoil: `p_{k,2} = 2 ^ k / k !`. -/
theorem taylorCoeff_leftTrefoil_two (k : ℕ) :
    taylorCoeff leftTrefoil.toSphere k 2 = 2 ^ k / (k ! : ℚ) := by
  have h1 : (C (2 * T (-2) - T (-4)) + C (T (-2)) * T 2 :
      LaurentPolynomial (LaurentPolynomial ℤ)) =
      C (C 2 * T (-2) - C 1 * T (-4)) * T 0 + C (C 1 * T (-2)) * T 2 := by
    rw [map_one, one_mul, one_mul, T_zero, mul_one, map_ofNat]
  unfold taylorCoeff
  rw [PolynomialSanity.polynomial_leftTrefoil, h1, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, coeff_C_mul_T, coeff_C_mul_T, if_neg (by decide), if_pos rfl, zero_add,
    sum_coeff_C_mul_T]
  push_cast
  ring

/-- The left-handed trefoil: the coefficients `p_{k,l}` with `l` other than `0` and `2` vanish. -/
theorem taylorCoeff_leftTrefoil_of_ne (k : ℕ) {l : ℤ} (h0 : l ≠ 0) (h2 : l ≠ 2) :
    taylorCoeff leftTrefoil.toSphere k l = 0 := by
  have h1 : (C (2 * T (-2) - T (-4)) + C (T (-2)) * T 2 :
      LaurentPolynomial (LaurentPolynomial ℤ)) =
      C (C 2 * T (-2) - C 1 * T (-4)) * T 0 + C (C 1 * T (-2)) * T 2 := by
    rw [map_one, one_mul, one_mul, T_zero, mul_one, map_ofNat]
  unfold taylorCoeff
  rw [PolynomialSanity.polynomial_leftTrefoil, h1, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, coeff_C_mul_T, coeff_C_mul_T, if_neg (Ne.symm h0), if_neg (Ne.symm h2),
    add_zero, AddMonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]

/-! ### The Conway polynomial -/

/-- **The numbers `p_{0,l}` are the coefficients of the Conway polynomial.**  For every oriented
diagram of the link `L`, the number `p_{0,l}(L)` is the coefficient of `z ^ l` of the Conway
polynomial of the diagram. -/
theorem taylorCoeff_zero_eq_coeff_conway {n : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ}
    {D : Σ D : Diagram.PD, D.Orientation} (hD : D.1.IsDiagramOfSphere D.2 L) (l : ℕ) :
    taylorCoeff L 0 l = (LinkPoly.conway D.1 D.2).coeff l := by
  rw [taylorCoeff_zero, eval₂_one_coeff_polynomial hD]

/-- The numbers `p_{0,l}(L)` vanish for negative `l`: at `a = 1` the HOMFLY polynomial has no
negative power of `z`. -/
theorem taylorCoeff_zero_of_neg {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ) {l : ℤ}
    (hl : l < 0) : taylorCoeff L 0 l = 0 := by
  rw [taylorCoeff_zero, eval₂_one_coeff_polynomial_of_neg L hl]

/-- For every knot `K` the number `p_{0,0}(K)` is `1`, the constant term of the Conway
polynomial of a knot. -/
theorem taylorCoeff_zero_zero_knot
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    taylorCoeff K 0 0 = 1 := by
  obtain ⟨P, o, hD⟩ := Diagram.PD.exists_isDiagramOfSphere_link K
  have h := taylorCoeff_zero_eq_coeff_conway (D := ⟨P, o⟩) hD 0
  rw [LinkPoly.coeff_zero_conway_of_numComponents_eq_one P o hD.numComponents_eq] at h
  exact_mod_cast h

/-! ### The parity of the powers of `z` -/

/-- **Parity.**  For a link `L` with `n + 1` components the number `p_{k,l}(L)` vanishes when
`l + n` is odd: the substitution `z ↦ -z` multiplies the HOMFLY polynomial of `L` by
`(-1) ^ n`. -/
theorem taylorCoeff_eq_zero_of_odd_add {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ) (k : ℕ)
    {l : ℤ} (h : Odd (l + n)) : taylorCoeff L k l = 0 := by
  unfold taylorCoeff
  rw [coeff_polynomial_eq_zero L h, AddMonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]

/-- For every knot `K` the numbers `p_{k,l}(K)` vanish for odd `l`: the HOMFLY polynomial of a
knot has only even powers of `z`. -/
theorem taylorCoeff_knot_of_odd
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (k : ℕ) {l : ℤ}
    (hl : Odd l) : taylorCoeff K k l = 0 :=
  taylorCoeff_eq_zero_of_odd_add K k (by simpa using hl)

/-! ### The lowest powers of `h` and of `z` -/

/-- For every link the non-zero numbers `p_{k,l}` have `k + l ≥ 0`: `p_{k,l}(L) = 0` when `k + l`
is negative.  The coefficient of `z ^ (-j)` of the HOMFLY polynomial is divisible by
`(a - a⁻¹) ^ j`, and the series of `a - a⁻¹` at `a = e ^ h` has no constant term. -/
theorem taylorCoeff_eq_zero_of_add_neg {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ) {k : ℕ}
    {l : ℤ} (h : (k : ℤ) + l < 0) : taylorCoeff L k l = 0 :=
  sum_coeff_polynomial_eq_zero L h

/-- The bound `k + l ≥ 0` is attained: the trivial link with two components has `p_{1,-1} = 2`,
and `p_{0,-1} = 0`. -/
theorem taylorCoeff_unlink_two_one :
    taylorCoeff (unlink 2).toSphere 1 (-1) = 2 ∧ taylorCoeff (unlink 2).toSphere 0 (-1) = 0 := by
  rw [taylorCoeff_unlink_two, taylorCoeff_unlink_two]
  norm_num [Nat.factorial]

/-- The numbers `p_{k,l}(L)` of a link with `n + 1` components vanish for `l < -n`: the HOMFLY
polynomial has no power of `z` below `z ^ (-n)`. -/
theorem taylorCoeff_eq_zero_of_lt {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ) (k : ℕ)
    {l : ℤ} (h : l < -(n : ℤ)) : taylorCoeff L k l = 0 := by
  unfold taylorCoeff
  rw [coeff_polynomial_eq_zero_of_lt L h, AddMonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]

/-- For every knot `K` the numbers `p_{k,l}(K)` vanish for negative `l`: the HOMFLY polynomial of
a knot has no negative power of `z`. -/
theorem taylorCoeff_knot_of_neg
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (k : ℕ) {l : ℤ}
    (hl : l < 0) : taylorCoeff K k l = 0 :=
  taylorCoeff_eq_zero_of_lt K k (by simpa using hl)

/-! ### What the coefficients tell apart -/

/-- The coefficient `p_{2,0}` tells the left-handed trefoil from the unknot: its values are `-4`
and `0`. -/
theorem taylorCoeff_leftTrefoil_ne_unknot :
    taylorCoeff leftTrefoil.toSphere 2 0 ≠ taylorCoeff unknot.toSphere 2 0 := by
  rw [taylorCoeff_leftTrefoil_zero, taylorCoeff_unknot]
  norm_num [Nat.factorial]

/-- The coefficient `p_{0,2}` of the left-handed trefoil is `1`, the coefficient of `z²` of its
Conway polynomial `1 + z²`, and that of the unknot is `0`. -/
theorem taylorCoeff_leftTrefoil_zero_two :
    taylorCoeff leftTrefoil.toSphere 0 2 = 1 ∧ taylorCoeff unknot.toSphere 0 2 = 0 := by
  rw [taylorCoeff_leftTrefoil_two, taylorCoeff_unknot]
  norm_num [Nat.factorial]

end Homfly.CoefficientsSanity
