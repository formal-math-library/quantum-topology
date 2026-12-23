/-
Tests for the HOMFLY invariant expanded as a series in `q`.
-/
import Canon.Homfly.Polynomial.Sanity
import Canon.Homfly.SeriesExpansion
import Canon.Knot.Standard

/-!
# Tests for the HOMFLY series

* The skein relations of the reduced and of the unreduced series, and invariance.
* The unreduced unknot: `(a⁻¹ - a) q^j` in every odd positive degree and nothing else.
* The unlink of two circles, the left-handed trefoil and the positive Hopf link in the variables
  `a` and `q`.
-/

namespace Homfly.SeriesSanity

open scoped Manifold
open LaurentPolynomial (T)

/-- The power `q^j`. -/
noncomputable def qPow (j : ℤ) : LaurentSeries (LaurentPolynomial ℤ) := HahnSeries.single j 1

/-- A Laurent polynomial in `a` as a constant series. -/
noncomputable def ofA (c : LaurentPolynomial ℤ) : LaurentSeries (LaurentPolynomial ℤ) :=
  HahnSeries.C c

theorem qInvSubQ_val : (qInvSubQ : LaurentSeries (LaurentPolynomial ℤ)) = qPow (-1) - qPow 1 :=
  rfl

/-- The reduced series is invariant. -/
theorem reducedSeries_eq_of_equivalent {n : ℕ}
    {L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ}
    (h : L.Equivalent L') : reducedSeries L = reducedSeries L' := by
  rw [reducedSeries, reducedSeries, PolynomialSanity.polynomial_eq_of_equivalent h]

/-- The skein relation `a⁻¹ P̄(L₊) - a P̄(L₋) = (q⁻¹ - q) P̄(L₀)`. -/
theorem reducedSeries_skein {n m : ℕ}
    {Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ}
    {K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m.succ}
    (h : Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0) :
    ofA (T (-1)) * reducedSeries Kp - ofA (T 1) * reducedSeries Km =
      (qPow (-1) - qPow 1) * reducedSeries K0 := by
  have e := congrArg (LaurentPolynomial.eval₂ (S := LaurentSeries (LaurentPolynomial ℤ))
    HahnSeries.C qInvSubQ) (PolynomialSanity.polynomial_skein h)
  simp only [map_sub, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, zpow_one]
    at e
  exact e

/-- The skein relation `a P(L₋) - a⁻¹ P(L₊) = (q - q⁻¹) P(L₀)` of the unreduced series. -/
theorem unreducedSeries_skein {n m : ℕ}
    {Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ}
    {K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m.succ}
    (h : Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0) :
    ofA (T 1) * unreducedSeries Km - ofA (T (-1)) * unreducedSeries Kp =
      (qPow 1 - qPow (-1)) * unreducedSeries K0 := by
  have e := reducedSeries_skein h
  rw [unreducedSeries, unreducedSeries, unreducedSeries]
  linear_combination (-(HahnSeries.C (T (-1) - T 1) * (qInvSubQ⁻¹).val)) * e

/-- The unreduced unknot, coefficient by coefficient: `(a⁻¹ - a) (q + q³ + q⁵ + ⋯)`. -/
theorem coeff_unreducedSeries_unknot (j : ℤ) :
    (unreducedSeries Knot.unknot.toSphere).coeff j =
      if 0 < j ∧ Odd j then T (-1) - T 1 else 0 := by
  rw [unreducedSeries, reducedSeries, PolynomialSanity.polynomial_unknot, map_one, mul_one]
  show (HahnSeries.C (T (-1) - T 1) * (HahnSeries.single 1 1 *
    HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℤ) evenGeometric)).coeff j = _
  rw [← mul_assoc, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one,
    show j = (j - 1) + 1 by ring, HahnSeries.coeff_single_mul_add]
  by_cases h : 0 ≤ j - 1
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h
    rw [hk, HahnSeries.ofPowerSeries_apply_coeff]
    have : (0 < (k : ℤ) + 1 ∧ Odd ((k : ℤ) + 1)) ↔ Even k := by
      simp only [Int.odd_add, Int.not_even_one, iff_false, Int.not_odd_iff_even, Int.even_coe_nat]
      exact ⟨And.right, fun h' => ⟨by omega, h'⟩⟩
    simp [evenGeometric, this]
  · rw [if_neg (fun hj => h (by omega)), HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_notin_range, mul_zero]
    rintro ⟨k, hk⟩
    exact h (hk ▸ Int.natCast_nonneg k)

/-- The unlink of two circles: `P̄ = (a⁻¹ - a) (q + q³ + ⋯)`. -/
theorem reducedSeries_unlink_two :
    reducedSeries (Knot.unlink 2).toSphere = unreducedSeries Knot.unknot.toSphere := by
  rw [unreducedSeries, reducedSeries, reducedSeries, PolynomialSanity.polynomial_unlink_two,
    PolynomialSanity.polynomial_unknot, map_one, mul_one, map_mul, LaurentPolynomial.eval₂_C,
    LaurentPolynomial.eval₂_T, zpow_neg_one]

/-- The left-handed trefoil: `2a⁻² - a⁻⁴ + a⁻² (q⁻¹ - q)²`, that is
`a⁻² q⁻² + a⁻² q² - a⁻⁴`. -/
theorem reducedSeries_leftTrefoil :
    reducedSeries Knot.leftTrefoil.toSphere =
      ofA (T (-2)) * qPow (-2) + ofA (T (-2)) * qPow 2 - ofA (T (-4)) := by
  rw [reducedSeries, PolynomialSanity.polynomial_leftTrefoil]
  simp only [map_add, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]
  rw [zpow_two, Units.val_mul, qInvSubQ_val]
  simp only [qPow, ofA, map_sub, map_mul, map_ofNat, sub_mul, mul_sub,
    HahnSeries.single_mul_single]
  norm_num
  ring

/-- The positive Hopf link: `P̄ = a (q⁻¹ - q) + (a - a³) (q + q³ + ⋯)`. -/
theorem reducedSeries_hopfLink_mirror :
    reducedSeries Knot.hopfLink.mirror.toSphere =
      ofA (T 1) * (qPow (-1) - qPow 1) + ofA (T 1 - T 3) * (qInvSubQ⁻¹).val := by
  rw [reducedSeries, PolynomialSanity.polynomial_hopfLink_mirror]
  simp only [map_add, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, zpow_one,
    zpow_neg_one]
  rfl

end Homfly.SeriesSanity
