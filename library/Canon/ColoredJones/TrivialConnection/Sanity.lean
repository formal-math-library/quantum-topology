/-
Tests for the trivial connection contribution to the coloured Jones polynomial.
-/
import Canon.ColoredJones.TrivialConnection
import Canon.Lemmas.MelvinMorton.ReducedExpansionValues

/-!
# Tests for the trivial connection contribution

The expansion sends `q = T⁴` to `1 + h`, and agrees with the integral expansion in powers of
`q - 1` on polynomials in `q`.  For every knot the series is the expansion of `[N]` times the
series `∑ₙ ∑ₘ D_{m,n}(K) N^{2m} hⁿ`; it starts with `N + 0 h`.  The unknot gives
`N + (N (N² - 1) / 24) h² + ⋯`, and in the colour `2` the right-handed trefoil, the left-handed
trefoil and the unknot are told apart.
-/

noncomputable section

namespace ColoredJones

open scoped Manifold

open LaurentPolynomial PowerSeries

/-- The powers of the fourth root are binomial series. -/
theorem val_fourthRootOneAddX_zpow (n : ℤ) :
    ((fourthRootOneAddX ^ n : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = PowerSeries.binomialSeries ℚ ((n : ℚ) / 4) := by
  refine Int.induction_on n (by simp) (fun i ih => ?_) fun i ih => ?_
  · rw [zpow_add_one, Units.val_mul, ih,
      show (fourthRootOneAddX : ℚ⟦X⟧) = PowerSeries.binomialSeries ℚ (1 / 4 : ℚ) from rfl,
      ← binomialSeries_add]
    congr 1
    push_cast
    ring
  · rw [zpow_sub_one, Units.val_mul, ih,
      show ((fourthRootOneAddX⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = PowerSeries.binomialSeries ℚ (-1 / 4 : ℚ) from rfl,
      ← binomialSeries_add]
    congr 1
    push_cast
    ring

/-- The power `T^n = q^{n/4}` becomes the binomial series of exponent `n / 4`. -/
theorem expandFourthRoot_T (n : ℤ) :
    expandFourthRoot (T n) = PowerSeries.binomialSeries ℚ ((n : ℚ) / 4) := by
  rw [expandFourthRoot, eval₂_T, val_fourthRootOneAddX_zpow]

/-- The variable `q = T⁴` becomes `1 + h`. -/
theorem expandFourthRoot_T_four : expandFourthRoot (T 4) = 1 + X := by
  rw [expandFourthRoot_T, show ((4 : ℤ) : ℚ) / 4 = ((1 : ℕ) : ℚ) by norm_num, binomialSeries_nat,
    pow_one]

/-- On a Laurent polynomial in `q` the expansion is the integral expansion at `q = 1`. -/
theorem expandFourthRoot_mapDomain (V : ℤ[T;T⁻¹]) :
    expandFourthRoot (AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) V) =
      PowerSeries.map (Int.castRingHom ℚ) (MelvinMorton.expandAtOne V) := by
  have h : expandFourthRoot.comp
      (AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (4 : ℤ))) =
      (PowerSeries.map (Int.castRingHom ℚ)).comp MelvinMorton.expandAtOne := by
    have e : fourthRootOneAddX ^ (4 : ℤ) =
        Units.map (PowerSeries.map (Int.castRingHom ℚ)).toMonoidHom MelvinMorton.onePlusX := by
      apply Units.ext
      rw [val_fourthRootOneAddX_zpow, show ((4 : ℤ) : ℚ) / 4 = ((1 : ℕ) : ℚ) by norm_num,
        binomialSeries_nat, pow_one]
      change (1 + X : ℚ⟦X⟧) = PowerSeries.map (Int.castRingHom ℚ) (1 + X)
      simp
    refine RingHom.ext fun p => ?_
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | C_mul_T n a =>
      rw [RingHom.comp_apply, RingHom.comp_apply, map_mul, map_mul, map_mul, map_mul]
      congr 1
      · simp only [eq_intCast (LaurentPolynomial.C) a, map_intCast]
      · rw [← MelvinMorton.mapDomain_four_mul_eq_mapDomainRingHom,
          MelvinMorton.mapDomain_four_mul_T, expandFourthRoot, eval₂_T, MelvinMorton.expandAtOne,
          eval₂_T, zpow_mul, e, ← map_zpow]
        rfl
  rw [MelvinMorton.mapDomain_four_mul_eq_mapDomainRingHom]
  exact congrArg (fun f : ℤ[T;T⁻¹] →+* ℚ⟦X⟧ => f V) h

/-- Property. `J_N^{(tr)}` is the expansion of `[N]` times that of the reduced polynomial `V_N`, a
Laurent polynomial in `q`. -/
theorem trivialConnectionExpansion_eq_mul
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (N : ℕ)
    {V : ℤ[T;T⁻¹]} (hV : AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) V = ofLink K N) :
    trivialConnectionExpansion K N = expandFourthRoot (unknotPolynomial N) *
      PowerSeries.map (Int.castRingHom ℚ) (MelvinMorton.expandAtOne V) := by
  rw [trivialConnectionExpansion, map_mul, ← hV, expandFourthRoot_mapDomain]

/-- Property. The coefficients are those of `[N]` convolved with the Melvin–Morton sums
`∑ₘ D_{m,n}(K) N^{2m}`. -/
theorem coeff_trivialConnectionExpansion
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (N : ℕ) (hN : 1 ≤ N)
    (n : ℕ) :
    coeff n (trivialConnectionExpansion K N) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      coeff p.1 (expandFourthRoot (unknotPolynomial N)) * ∑ m ∈ Finset.range (p.2 / 2 + 1),
        MelvinMorton.reducedExpansionCoeff K m p.2 * (N : ℚ) ^ (2 * m) := by
  obtain ⟨J, F, hJ, -⟩ := MelvinMorton.exists_isFamilyExpansion_ofLink K
  rw [trivialConnectionExpansion_eq_mul K N (hJ N hN), PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨P, hP, hPN⟩ := MelvinMorton.exists_polynomial_coeff_expandAtOne_ofLink K p.2
  obtain ⟨V, hV, hc⟩ := hPN N hN
  rw [MelvinMorton.mapDomain_four_mul_injective ((hJ N hN).trans hV.symm), PowerSeries.coeff_map,
    eq_intCast, hc, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  congr 1
  exact Finset.sum_congr rfl fun m _ => by
    rw [MelvinMorton.reducedExpansionCoeff_eq_coeff K p.2 P hPN, pow_mul]

/-- The coefficients of `1`, `h`, `h²` in the expansion of `[N]`. -/
theorem coeff_expandFourthRoot_unknotPolynomial (N : ℕ) :
    coeff 0 (expandFourthRoot (unknotPolynomial N)) = N ∧
      coeff 1 (expandFourthRoot (unknotPolynomial N)) = 0 ∧
      coeff 2 (expandFourthRoot (unknotPolynomial N)) = (N : ℚ) * ((N : ℚ) ^ 2 - 1) / 24 := by
  have hk : ∀ k : ℕ, coeff k (expandFourthRoot (unknotPolynomial N)) =
      ∑ j ∈ Finset.range N, Ring.choose ((((N : ℚ) - 1) - 2 * j) / 2) k := fun k => by
    rw [unknotPolynomial, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [expandFourthRoot_T, binomialSeries_coeff, smul_eq_mul, mul_one]
    congr 1
    push_cast
    ring
  have h2 : ∀ x : ℚ, Ring.choose x 2 = x * (x - 1) / 2 := fun x => by
    have h := Ring.descPochhammer_eq_factorial_smul_choose x 2
    simp [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X] at h
    linarith
  have hs : ∀ (a : ℚ) (n : ℕ), ∑ j ∈ Finset.range n, (a - 2 * j) = n * a - n * (n - 1) ∧
      ∑ j ∈ Finset.range n, (a - 2 * j) ^ 2 =
        n * a ^ 2 - 2 * a * n * (n - 1) + 2 * n * (n - 1) * (2 * n - 1) / 3 := by
    intro a n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih.1, ih.2]
      push_cast
      constructor <;> ring
  obtain ⟨s1, s2⟩ := hs ((N : ℚ) - 1) N
  refine ⟨by simp [hk], ?_, ?_⟩
  · rw [hk]
    simp only [Ring.choose_one_right, div_eq_mul_inv]
    rw [← Finset.sum_mul, s1]
    ring
  · rw [hk]
    have e : ∀ j : ℕ, Ring.choose ((((N : ℚ) - 1) - 2 * j) / 2) 2 =
        (((N : ℚ) - 1) - 2 * j) ^ 2 * 8⁻¹ - (((N : ℚ) - 1) - 2 * j) * 4⁻¹ := fun j => by
      rw [h2]; ring
    simp only [e]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, s1, s2]
    ring

/-- Value. The colour `1` gives `1` for every knot. -/
theorem trivialConnectionExpansion_one
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    trivialConnectionExpansion K 1 = 1 := by
  simp [trivialConnectionExpansion, unknotPolynomial, MelvinMorton.ofLink_colour_one]

/-- Value. The unknot gives the expansion of `[N]`: `N + 0 h + (N (N² - 1) / 24) h² + ⋯`. -/
theorem coeff_trivialConnectionExpansion_unknot (N : ℕ) (hN : 1 ≤ N) :
    coeff 0 (trivialConnectionExpansion Knot.unknot.toSphere N) = N ∧
      coeff 1 (trivialConnectionExpansion Knot.unknot.toSphere N) = 0 ∧
      coeff 2 (trivialConnectionExpansion Knot.unknot.toSphere N) =
        (N : ℚ) * ((N : ℚ) ^ 2 - 1) / 24 := by
  obtain ⟨u0, u1, u2⟩ := coeff_expandFourthRoot_unknotPolynomial N
  simp [coeff_trivialConnectionExpansion _ N hN, Finset.Nat.sum_antidiagonal_succ,
    Finset.sum_range_succ, MelvinMorton.reducedExpansionCoeff_unknot, u0, u1, u2,
    -coeff_zero_eq_constantCoeff]

/-- Property. Every knot has the Melvin–Morton coefficients `D_{0,0} = 1` and `D_{0,1} = 0`. -/
theorem reducedExpansionCoeff_zero_zero_and_zero_one
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    MelvinMorton.reducedExpansionCoeff K 0 0 = 1 ∧
      MelvinMorton.reducedExpansionCoeff K 0 1 = 0 := by
  have h0 := coeff_trivialConnectionExpansion K 1 le_rfl 0
  have h1 := coeff_trivialConnectionExpansion K 1 le_rfl 1
  obtain ⟨v0, v1, -⟩ := coeff_expandFourthRoot_unknotPolynomial 1
  simp [trivialConnectionExpansion_one, Finset.Nat.sum_antidiagonal_succ, v0, v1,
    -coeff_zero_eq_constantCoeff] at h0 h1
  exact ⟨h0.symm, h1.symm⟩

/-- Property. For every knot the series starts with `N + 0 h`. -/
theorem coeff_trivialConnectionExpansion_zero_one
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (N : ℕ) (hN : 1 ≤ N) :
    coeff 0 (trivialConnectionExpansion K N) = N ∧
      coeff 1 (trivialConnectionExpansion K N) = 0 := by
  have hD := reducedExpansionCoeff_zero_zero_and_zero_one K
  obtain ⟨u0, u1, -⟩ := coeff_expandFourthRoot_unknotPolynomial N
  simp [coeff_trivialConnectionExpansion _ N hN, Finset.Nat.sum_antidiagonal_succ, hD.1, hD.2,
    u0, u1, -coeff_zero_eq_constantCoeff]

/-- Value. In the colour `2` the two trefoils have the coefficient `-23/4` of `h²` and the
coefficients `71/4` and `-25/4` of `h³`. -/
theorem coeff_trivialConnectionExpansion_trefoils :
    coeff 2 (trivialConnectionExpansion Knot.rightTrefoil.toSphere 2) = -23 / 4 ∧
      coeff 3 (trivialConnectionExpansion Knot.rightTrefoil.toSphere 2) = 71 / 4 ∧
      coeff 2 (trivialConnectionExpansion Knot.leftTrefoil.toSphere 2) = -23 / 4 ∧
      coeff 3 (trivialConnectionExpansion Knot.leftTrefoil.toSphere 2) = -25 / 4 := by
  obtain ⟨u0, u1, u2⟩ := coeff_expandFourthRoot_unknotPolynomial 2
  have u3 : coeff 3 (expandFourthRoot (unknotPolynomial 2)) = -1 / 4 := by
    have hc : ∀ x : ℚ, Ring.choose x 3 = x * (x - 1) * (x - 2) / 6 := fun x => by
      have h := Ring.descPochhammer_eq_factorial_smul_choose x 3
      simp [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Nat.factorial, show (2 : Polynomial ℤ) = 1 + 1 by norm_num,
        Polynomial.smeval_add, Polynomial.smeval_one] at h
      linarith
    rw [unknotPolynomial, Finset.sum_range_succ, Finset.sum_range_one, map_add, map_add,
      expandFourthRoot_T, expandFourthRoot_T, binomialSeries_coeff, binomialSeries_coeff, hc, hc]
    norm_num
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := MelvinMorton.reducedExpansionCoeff_rightTrefoil
  obtain ⟨⟨c0, c1⟩, d0, d1⟩ := MelvinMorton.reducedExpansionCoeff_leftTrefoil
  have hD := reducedExpansionCoeff_zero_zero_and_zero_one
  simp [coeff_trivialConnectionExpansion _ 2 one_le_two, Finset.Nat.sum_antidiagonal_succ,
    Finset.sum_range_succ, a0, a1, b0, b1, c0, c1, d0, d1, u0, u1, u2, u3,
    (hD Knot.rightTrefoil.toSphere).1, (hD Knot.rightTrefoil.toSphere).2,
    (hD Knot.leftTrefoil.toSphere).1, (hD Knot.leftTrefoil.toSphere).2,
    -coeff_zero_eq_constantCoeff]
  norm_num

/-- Example and non-example. The right-handed trefoil, the left-handed trefoil and the unknot
have three different series in the colour `2`, and none of them is the reduced series, whose
constant term is `1`. -/
theorem trivialConnectionExpansion_ne :
    trivialConnectionExpansion Knot.rightTrefoil.toSphere 2 ≠
        trivialConnectionExpansion Knot.leftTrefoil.toSphere 2 ∧
      trivialConnectionExpansion Knot.rightTrefoil.toSphere 2 ≠
        trivialConnectionExpansion Knot.unknot.toSphere 2 ∧
      trivialConnectionExpansion Knot.unknot.toSphere 2 ≠ 1 := by
  obtain ⟨r2, r3, -, l3⟩ := coeff_trivialConnectionExpansion_trefoils
  obtain ⟨o0, -, o2⟩ := coeff_trivialConnectionExpansion_unknot 2 one_le_two
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h, l3] at r3; norm_num at r3
  · rw [h, o2] at r2; norm_num at r2
  · rw [h, PowerSeries.coeff_one] at o0; norm_num at o0

end ColoredJones

end
