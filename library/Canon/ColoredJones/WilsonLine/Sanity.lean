/-
Tests of the expectation value of a Wilson line.
-/
import Canon.ColoredJones.WilsonLine
import Canon.ColoredJones.OfLink.Sanity
import Canon.Lemmas.ColoredJones.ExpValue
import Canon.Lemmas.ColoredJones.Invariance
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tests of the expectation value of a Wilson line

The number `ColoredJones.wilsonLineExpectation K N k` is the quantum integer `[N]`, the sum of
the powers `q^{(N-1-2i)/2}` for `0 ≤ i < N`, at `q^{1/2} = exp (πi/k)`, times the value of the
coloured Jones polynomial that is `1` on the unknot.  The unknot has the value `[N]`, which is
`(q^{N/2} - q^{-N/2}) / (q^{1/2} - q^{-1/2})` for `|k| ≥ 2` and tends to the dimension `N` as
the level grows; the trivial representation gives `1`; the value vanishes when the level
divides the dimension.  The right-handed trefoil has the value `-3i` for `N = 2` and `k = 6`,
and its mirror image has the value `3i`: the value of a mirror image is the complex conjugate,
and so is the value at the level `-k`.  The polynomial that is evaluated lies in `ℤ[q, q⁻¹]`
up to the factor `[N]`, so that the value is determined by `q^{1/2}`: the fourth root of `q` at
which the definition evaluates does not matter.  It is the value of the coloured Jones function
`ColoredJones.IsJonesFunction` of the knot.  The value is not the value `1` of the polynomial
divided by the unknot.
-/

namespace ColoredJones

namespace WilsonLineSanity

open scoped Manifold Real Topology

open LaurentPolynomial Complex

/-- Property. The expectation value is the quantum integer `[N]`, the sum of the powers
`q^{(N-1-2i)/2}` of `q^{1/2} = exp (πi/k)` for `0 ≤ i < N`, times the value at
`T = exp (2πi/(4k))` of the polynomial of the knot that is `1` on the unknot. -/
theorem wilsonLineExpectation_eq_sum_mul
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (N : ℕ) (k : ℤ) :
    wilsonLineExpectation K N k =
      (∑ i ∈ Finset.range N, exp (π * I / k) ^ ((N : ℤ) - 1 - 2 * (i : ℤ))) *
        eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp (2 * π * I / k / 4)) (exp_ne_zero _))
          (ofLink K N) := by
  have h : 2 * (2 * π * I / k / 4) = π * I / k := by ring
  rw [wilsonLineExpectation, eval₂_mk0_exp_qInt_v_mul, h]

/-- Value. The unknot has the value `[N]`: the sum of the powers `q^{(N-1-2i)/2}` of
`q^{1/2} = exp (πi/k)` for `0 ≤ i < N`. -/
theorem wilsonLineExpectation_unknot (N : ℕ) (k : ℤ) :
    wilsonLineExpectation Knot.unknot.toSphere N k =
      ∑ i ∈ Finset.range N, exp (π * I / k) ^ ((N : ℤ) - 1 - 2 * (i : ℤ)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [wilsonLineExpectation_eq_sum_mul, Finset.sum_range_zero, zero_mul]
  · rw [wilsonLineExpectation_eq_sum_mul, MelvinMorton.ofLink_unknot N hN, map_one, mul_one]

/-- Value. For a level with `|k| ≥ 2` the value of the unknot is the quotient
`(q^{N/2} - q^{-N/2}) / (q^{1/2} - q^{-1/2})` with `q^{1/2} = exp (πi/k)`. -/
theorem wilsonLineExpectation_unknot_eq_div (N : ℕ) (k : ℤ) (hk : 2 ≤ |k|) :
    wilsonLineExpectation Knot.unknot.toSphere N k =
      (exp (π * I / k) ^ (N : ℤ) - exp (π * I / k) ^ (-(N : ℤ))) /
        (exp (π * I / k) - (exp (π * I / k))⁻¹) := by
  rw [wilsonLineExpectation_unknot, ← qInt_mk0_exp,
    QuantumGroup.qInt_eq_div _ (exp_sub_inv_ne_zero hk), Units.val_mk0]

/-- Value. For the colour `1`, the trivial representation, every knot has the value `1`. -/
theorem wilsonLineExpectation_one
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (k : ℤ) :
    wilsonLineExpectation K 1 k = 1 := by
  rw [wilsonLineExpectation, MelvinMorton.ofLink_colour_one, Nat.cast_one, QuantumGroup.qInt_one,
    mul_one, map_one]

/-- Value. For the colour `0`, outside the range `N ≥ 1` of the source, the value is `0`. -/
theorem wilsonLineExpectation_zero
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (k : ℤ) :
    wilsonLineExpectation K 0 k = 0 := by
  rw [wilsonLineExpectation, Nat.cast_zero, QuantumGroup.qInt_zero, zero_mul, map_zero]

/-- Property. When a level `k` with `|k| ≥ 2` divides the dimension `N`, the expectation value
of every knot vanishes, because `[N] = 0` there: for `k = N` this is the root of unity
`q = exp (2πi/N)`, at which the polynomial with the value `[N]` on the unknot is `0`. -/
theorem wilsonLineExpectation_eq_zero_of_dvd
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (N : ℕ) (k : ℤ)
    (hk : 2 ≤ |k|) (h : k ∣ (N : ℤ)) : wilsonLineExpectation K N k = 0 := by
  have hk0 : (k : ℂ) ≠ 0 := by
    have : k ≠ 0 := by
      rintro rfl
      norm_num at hk
    exact_mod_cast this
  have h0 : QuantumGroup.qInt (Units.mk0 (exp (π * I / k)) (exp_ne_zero _)) (N : ℤ) = 0 := by
    rw [QuantumGroup.qInt_eq_zero_iff _ (exp_sub_inv_ne_zero hk), mk0_exp_zpow]
    apply Units.ext
    rw [Units.val_mk0, Units.val_one, exp_eq_one_iff]
    obtain ⟨m, hm⟩ := h
    refine ⟨m, ?_⟩
    rw [hm]
    push_cast
    field_simp
  rw [wilsonLineExpectation_eq_sum_mul, ← qInt_mk0_exp, h0, zero_mul]

/-- The expectation value is the value of the polynomial at `T = exp x` for every way `x` of
writing the exponent `2πi/(4k)`. -/
theorem wilsonLineExpectation_eq_eval₂
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (N : ℕ) (k : ℤ)
    {x : ℂ} (hx : 2 * π * I / k / 4 = x) :
    wilsonLineExpectation K N k =
      eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp x) (exp_ne_zero x))
        (QuantumGroup.qInt v N * ofLink K N) := by
  subst hx
  rfl

/-- Value. The unknot with the representation of dimension `2` has at the level `6`, where
`q^{1/2} = exp (πi/6)`, the value `[2] = 2 cos (π/6) = √3`. -/
theorem wilsonLineExpectation_unknot_two_six :
    wilsonLineExpectation Knot.unknot.toSphere 2 6 = (Real.sqrt 3 : ℂ) := by
  have h : 2 * (π : ℂ) * I / ((6 : ℤ) : ℂ) / 4 = π / 12 * I := by
    push_cast
    ring
  rw [wilsonLineExpectation_eq_eval₂ _ _ _ h, Nat.cast_ofNat, eval₂_mk0_exp_qInt_v_two_mul,
    MelvinMorton.ofLink_unknot 2 one_le_two, map_one, mul_one, exp_pi_div_six_add_exp_neg]

/-- Value. The right-handed trefoil with the representation of dimension `2` has at the level
`6` the value `-3i`: there `q = exp (πi/3)`, `[2] = √3` and `q⁻¹ + q⁻³ - q⁻⁴ = -√3 i`. -/
theorem wilsonLineExpectation_rightTrefoil_two_six :
    wilsonLineExpectation Knot.rightTrefoil.toSphere 2 6 = -3 * I := by
  have h : 2 * (π : ℂ) * I / ((6 : ℤ) : ℂ) / 4 = π / 12 * I := by
    push_cast
    ring
  rw [wilsonLineExpectation_eq_eval₂ _ _ _ h, Nat.cast_ofNat,
    eval₂_qInt_two_mul_ofLink_rightTrefoil_two]

/-- Value. The left-handed trefoil with the representation of dimension `2` has at the level
`6` the value `3i`. -/
theorem wilsonLineExpectation_leftTrefoil_two_six :
    wilsonLineExpectation Knot.leftTrefoil.toSphere 2 6 = 3 * I := by
  have h : 2 * (π : ℂ) * I / ((6 : ℤ) : ℂ) / 4 = π / 12 * I := by
    push_cast
    ring
  rw [wilsonLineExpectation_eq_eval₂ _ _ _ h, Nat.cast_ofNat,
    eval₂_qInt_two_mul_ofLink_leftTrefoil_two]

/-- The number `2πi/(4k)` is purely imaginary. -/
theorem re_two_pi_I_div (k : ℤ) : (2 * (π : ℂ) * I / k / 4).re = 0 := by
  have h : 2 * (π : ℂ) * I / k / 4 = ((2 * π / k / 4 : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [h, mul_I_re, ofReal_im, neg_zero]

/-- Property. The mirror image of a knot of `ℝ³`, seen in the 3-sphere, has the complex conjugate
expectation value. -/
theorem wilsonLineExpectation_mirror (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (N : ℕ)
    (k : ℤ) :
    wilsonLineExpectation K.mirror.toSphere N k =
      starRingEnd ℂ (wilsonLineExpectation K.toSphere N k) := by
  have h1 : QuantumGroup.qInt v (N : ℤ) * invert (ofLink K.toSphere N) =
      invert (QuantumGroup.qInt v (N : ℤ) * ofLink K.toSphere N) := by
    rw [map_mul, invert_qInt]
  rw [wilsonLineExpectation, wilsonLineExpectation, OfLinkSanity.ofLink_mirror, h1, eval₂_invert,
    inv_mk0_exp_of_re_eq_zero (re_two_pi_I_div k), eval₂_conj]

/-- Property. Reversing the sign of the level replaces the expectation value by its complex
conjugate. -/
theorem wilsonLineExpectation_neg
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (N : ℕ) (k : ℤ) :
    wilsonLineExpectation K N (-k) = starRingEnd ℂ (wilsonLineExpectation K N k) := by
  have h : Units.mk0 (exp (2 * π * I / ((-k : ℤ) : ℂ) / 4)) (exp_ne_zero _) =
      (Units.mk0 (exp (2 * π * I / k / 4)) (exp_ne_zero _))⁻¹ := by
    apply Units.ext
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0, ← Complex.exp_neg]
    congr 1
    push_cast
    ring
  rw [wilsonLineExpectation, wilsonLineExpectation, h,
    inv_mk0_exp_of_re_eq_zero (re_two_pi_I_div k), eval₂_conj]

/-- Property. Isotopic knots of the 3-sphere have the same expectation values. -/
theorem wilsonLineExpectation_eq_of_isotopic
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : K.IsotopicB K') (N : ℕ) (k : ℤ) :
    wilsonLineExpectation K N k = wilsonLineExpectation K' N k := by
  rw [wilsonLineExpectation, wilsonLineExpectation, MelvinMorton.ofLink_eq_of_isotopic h]

/-- Property. No fourth root of `q` enters: for a colour `N ≥ 1` the polynomial of the knot
that is `1` on the unknot is a Laurent polynomial `P` in `q = T⁴` with integer coefficients, and
at every level the expectation value is the quantum integer `[N]` at `q^{1/2} = exp (πi/k)`
times the value of `P` at `q = exp (2πi/k)`. -/
theorem exists_wilsonLineExpectation_eq
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (N : ℕ)
    (hN : 1 ≤ N) :
    ∃ P : ℤ[T;T⁻¹], AddMonoidAlgebra.mapDomain (fun n : ℤ => 4 * n) P = ofLink K N ∧
      ∀ k : ℤ, wilsonLineExpectation K N k =
        QuantumGroup.qInt (Units.mk0 (exp (π * I / k)) (exp_ne_zero _)) N *
          eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp (2 * π * I / k)) (exp_ne_zero _)) P := by
  obtain ⟨J, F, hJ, -⟩ := MelvinMorton.exists_isFamilyExpansion_ofLink K
  refine ⟨J N, hJ N hN, fun k => ?_⟩
  have h : ((4 : ℕ) : ℂ) * (2 * π * I / k / 4) = 2 * π * I / k := by
    push_cast
    ring
  rw [wilsonLineExpectation_eq_sum_mul, ← qInt_mk0_exp, ← hJ N hN, eval₂_mapDomain_four_mul,
    mk0_exp_pow, h]

/-- Property. The choice of the fourth root of `q` is harmless: the polynomial with the value
`[N]` on the unknot has the same value at every `T` whose square is `q^{1/2} = exp (πi/k)`. -/
theorem wilsonLineExpectation_eq_of_sq_eq
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (N : ℕ) (k : ℤ)
    (t : ℂˣ) (ht : (t : ℂ) ^ 2 = exp (π * I / k)) :
    wilsonLineExpectation K N k =
      eval₂ (Int.castRingHom ℂ) t (QuantumGroup.qInt v N * ofLink K N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [wilsonLineExpectation_zero, Nat.cast_zero, QuantumGroup.qInt_zero, zero_mul, map_zero]
  · obtain ⟨J, F, hJ, -⟩ := MelvinMorton.exists_isFamilyExpansion_ofLink K
    have h2 : Units.mk0 (exp (2 * π * I / k / 4)) (exp_ne_zero _) ^ 2 = t ^ 2 := by
      apply Units.ext
      rw [mk0_exp_pow, Units.val_mk0, Units.val_pow_eq_pow_val, ht]
      congr 1
      push_cast
      ring
    have h4 : Units.mk0 (exp (2 * π * I / k / 4)) (exp_ne_zero _) ^ 4 = t ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, h2]
    rw [wilsonLineExpectation, ← hJ N hN, map_mul, map_mul, eval₂_qInt_v, eval₂_qInt_v,
      eval₂_mapDomain_four_mul, eval₂_mapDomain_four_mul, h2, h4]

/-- Property. The expectation value is the value at `T = exp (2πi/(4k))` of the coloured Jones
function of the knot (`ColoredJones.IsJonesFunction`, which is `[n]` on the unknot) at the
colour `N`. -/
theorem wilsonLineExpectation_eq_of_isJonesFunction
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {J : ℤ → ℤ[T;T⁻¹]} (hJ : IsJonesFunction K J) (N : ℕ) (hN : 1 ≤ N) (k : ℤ) :
    wilsonLineExpectation K N k =
      eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp (2 * π * I / k / 4)) (exp_ne_zero _))
        (J N) := by
  rw [OfLinkSanity.isJonesFunction_apply_eq K hJ N hN, eval₂_castRingHom_isUnit_T_unit,
    wilsonLineExpectation]

/-- Value. As the level grows, the value of the unknot tends to the dimension `N` of the
representation. -/
theorem tendsto_wilsonLineExpectation_unknot (N : ℕ) :
    Filter.Tendsto (fun k : ℕ => wilsonLineExpectation Knot.unknot.toSphere N (k : ℤ))
      Filter.atTop (𝓝 (N : ℂ)) := by
  have hterm : ∀ m : ℤ, Filter.Tendsto (fun k : ℕ => exp (π * I / ((k : ℤ) : ℂ)) ^ m)
      Filter.atTop (𝓝 1) := by
    intro m
    have h0 : Filter.Tendsto (fun k : ℕ => (m : ℂ) * (π * I) * ((k : ℂ))⁻¹) Filter.atTop
        (𝓝 ((m : ℂ) * (π * I) * 0)) :=
      tendsto_inv_atTop_nhds_zero_nat.const_mul _
    rw [mul_zero] at h0
    have h1 := (continuous_exp.tendsto 0).comp h0
    rw [exp_zero] at h1
    refine h1.congr fun k => ?_
    rw [Function.comp_apply, ← exp_int_mul, Int.cast_natCast]
    congr 1
    ring
  have hsum := tendsto_finsetSum (Finset.range N) fun i _ =>
    hterm ((N : ℤ) - 1 - 2 * (i : ℤ))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  exact hsum.congr fun k => (wilsonLineExpectation_unknot N k).symm

/-- Value. For the level `k = 0`, outside the domain of the source, the unknot has the value
`N`. -/
theorem wilsonLineExpectation_unknot_zero_level (N : ℕ) :
    wilsonLineExpectation Knot.unknot.toSphere N 0 = N := by
  rw [wilsonLineExpectation_unknot]
  simp

/-- Non-example. The value is not that of the polynomial divided by its value on the unknot:
the unknot with the representation of dimension `2` has at the level `6` a value other than
`1`. -/
theorem wilsonLineExpectation_unknot_two_six_ne :
    wilsonLineExpectation Knot.unknot.toSphere 2 6 ≠ 1 := by
  rw [wilsonLineExpectation_unknot_two_six]
  intro h
  have h1 : Real.sqrt 3 = 1 := by exact_mod_cast h
  have h2 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [h1] at h2
  norm_num at h2

/-- Non-example. The expectation value for the dimension `2` at the level `6` tells the
right-handed trefoil from the left-handed trefoil and from the unknot. -/
theorem wilsonLineExpectation_rightTrefoil_two_six_ne :
    wilsonLineExpectation Knot.rightTrefoil.toSphere 2 6 ≠
        wilsonLineExpectation Knot.leftTrefoil.toSphere 2 6 ∧
      wilsonLineExpectation Knot.rightTrefoil.toSphere 2 6 ≠
        wilsonLineExpectation Knot.unknot.toSphere 2 6 := by
  rw [wilsonLineExpectation_rightTrefoil_two_six, wilsonLineExpectation_leftTrefoil_two_six,
    wilsonLineExpectation_unknot_two_six]
  constructor
  · intro h
    have h1 := congrArg Complex.im h
    norm_num at h1
  · intro h
    have h1 := congrArg Complex.im h
    norm_num at h1

end WilsonLineSanity

end ColoredJones
