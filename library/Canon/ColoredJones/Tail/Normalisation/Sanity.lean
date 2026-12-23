/-
Tests of the decorated bracket and of the normalisations by an extreme monomial.
-/
import Canon.ColoredJones.Tail.Normalisation
import Canon.LinkPoly.ColoredJonesRatio
import Canon.LinkPoly.ColoredJones.Sanity
import Canon.LinkPoly.MultiBracket.Sanity
import Canon.LinkPoly.Witnesses.Cables
import Canon.Lemmas.LinkPoly.CableJonesWenzl
import Canon.Lemmas.LinkPoly.CableParity
import Canon.Lemmas.LinkPoly.ChebyshevCable
import Canon.Lemmas.LinkPoly.CurlFactor
import Canon.Lemmas.LinkPoly.MultiBracket
import Canon.Lemmas.TemperleyLieb.AnnularClosure
import Canon.LinkPoly.KauffmanBracket.Sanity
import Mathlib.RingTheory.LaurentSeries

/-!
# Tests of the decorated bracket and the normalisations

* The decorated bracket is the multi-bracket in which the closure of the Jones–Wenzl idempotent
  in an annulus is put on every component; it is `1` for `N = 0` and on the empty diagram, the
  Kauffman bracket for `N = 1`, `(-1) ^ N * [N + 1]` on the round circle, and a unit times the
  coloured Jones polynomial of colour `N + 1`.
* The normalisation at the highest term does not see a sign and a power of `A`, has the absolute
  value of the leading coefficient in front, and has the expected values.
* Where both exist the two normalisations agree, with `q ^ i` at `A ^ (-4 * i)`; for a knot diagram
  the normalisation of the decorated bracket has no other terms.
* The normalisation is that of Laurent series in `A⁻¹` restricted to polynomials: the circle has
  `1 + q + ⋯ + q ^ N`, the quotient of two circles agrees with `1` in the source's `4 m` first
  coefficients, and the printed first row of `6_2` is met.
* The normalisation at the lowest power of `q` is unique, exists for the unknot and the Hopf
  link and for `2 + A ^ (-4)` does not exist; it runs in the direction `q = A ^ (-4)`.
-/

namespace LinkPoly

namespace NormalisationSanity

open Diagram LaurentPolynomial Polynomial TemperleyLiebB

/-- With no strand the decorated bracket is `1`. -/
theorem decoratedBracket_zero (D : PD) : decoratedBracket D 0 = 1 := by
  unfold decoratedBracket
  rw [Nat.cast_zero, Chebyshev.S_zero]
  exact MultiBracketSanity.multiBracket_one D

/-- With one strand the decorated bracket is the Kauffman bracket. -/
theorem decoratedBracket_one (D : PD) : decoratedBracket D 1 = kauffmanBracket D := by
  unfold decoratedBracket
  rw [Nat.cast_one, Chebyshev.S_one]
  exact MultiBracketSanity.multiBracket_X D

/-- The empty diagram has the decorated bracket `1`. -/
theorem decoratedBracket_empty (N : ℕ) : decoratedBracket Example.empty N = 1 :=
  MultiBracketSanity.multiBracket_empty _

/-- The round circle has the decorated bracket `(-1) ^ N * [N + 1]`. -/
theorem decoratedBracket_unknot (N : ℕ) :
    decoratedBracket roundCircle N =
      (-1) ^ N * ∑ j ∈ Finset.range (N + 1), T (2 * (N : ℤ) - 4 * (j : ℤ)) :=
  MultiBracketSanity.multiBracket_unknot_chebyshev N

/-- The decorated bracket is obtained by putting on every component the closure in an annulus of
the Jones–Wenzl idempotent, over the rational functions of `A`. -/
theorem toRatFunc_decoratedBracket (D : PD) (N : ℕ) :
    toRatFunc (decoratedBracket D N) =
      multiBracketAt (Units.map (toRatFunc : ℤ[T;T⁻¹] →* RatFunc ℚ) (isUnit_T 1).unit) D
        fun _ => annularClosure (toRatFunc (-T 2 - T (-2))) N
          (jonesWenzl (RatFunc ℚ) (toRatFunc (-T 2 - T (-2))) N) := by
  unfold decoratedBracket multiBracket
  rw [map_multiBracketAt, annularClosure_jonesWenzl _ N fun j _ => ?_]
  · simp only [Chebyshev.map_S]
  · rw [← Chebyshev.map_S toRatFunc, eval_map_apply, isUnit_iff_ne_zero]
    intro h
    rw [← map_zero toRatFunc] at h
    exact eval_chebyshevS_loop_ne_zero j (toRatFunc_inj.1 h)

/-- The coloured Jones polynomial of colour `N + 1` is a unit times the decorated bracket. -/
theorem exists_coloredJones_eq (D : PD) (o : D.Orientation) (N : ℕ) :
    ∃ u : ℤ[T;T⁻¹], IsUnit u ∧ coloredJones D o (N + 1) = u * decoratedBracket D N := by
  refine ⟨_, ?_, by
    rw [ColoredJonesSanity.coloredJones_eq_mul_multiBracket]
    unfold decoratedBracket
    congr 3
    push_cast
    simp⟩
  exact (Units.isUnit _).mul ((IsUnit.neg isUnit_one).pow _)

/-- The greatest exponent, from a nonzero coefficient with only zeros above it. -/
theorem topExponent_eq {f : ℤ[T;T⁻¹]} {M : ℤ} (h : f.coeff M ≠ 0)
    (h' : ∀ k, M < k → f.coeff k = 0) : topExponent f = M := by
  unfold topExponent
  have hm : f.coeff.support.max = (M : WithBot ℤ) := by
    refine le_antisymm (Finset.max_le fun k hk => ?_) (Finset.le_max (Finsupp.mem_support_iff.2 h))
    rw [WithBot.coe_le_coe]
    by_contra hlt
    exact Finsupp.mem_support_iff.1 hk (h' k (not_le.1 hlt))
  rw [hm]
  rfl

/-- The normalisation from the greatest exponent. -/
theorem coeff_topNormalised {f : ℤ[T;T⁻¹]} {M : ℤ} (h : f.coeff M ≠ 0)
    (h' : ∀ k, M < k → f.coeff k = 0) (j : ℕ) :
    PowerSeries.coeff j (topNormalised f) = Int.sign (f.coeff M) * f.coeff (M - j) := by
  rw [topNormalised, PowerSeries.coeff_mk, topExponent_eq h h']

/-- A nonzero polynomial has a highest term. -/
theorem exists_top {f : ℤ[T;T⁻¹]} (hf : f ≠ 0) :
    ∃ M, f.coeff M ≠ 0 ∧ ∀ k, M < k → f.coeff k = 0 := by
  have hs : f.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.2 fun h => hf (LaurentPolynomial.ext fun k => by simp [h])
  refine ⟨f.coeff.support.max' hs, Finsupp.mem_support_iff.1 (Finset.max'_mem _ hs), ?_⟩
  intro k hk
  by_contra h
  exact absurd (Finset.le_max' _ k (Finsupp.mem_support_iff.2 h)) (not_le.2 hk)

/-- The zero polynomial has the normalisation `0`. -/
theorem topNormalised_zero : topNormalised 0 = 0 := by
  ext j
  simp [topNormalised]

/-- The leading coefficient of the normalisation of a nonzero polynomial is positive. -/
theorem coeff_zero_topNormalised_pos {f : ℤ[T;T⁻¹]} (hf : f ≠ 0) :
    0 < PowerSeries.coeff 0 (topNormalised f) := by
  obtain ⟨M, hM, hM'⟩ := exists_top hf
  rw [coeff_topNormalised hM hM', Nat.cast_zero, sub_zero, Int.sign_mul_self_eq_natAbs]
  exact_mod_cast Int.natAbs_pos.2 hM

/-- A power of `A` does not change the normalisation. -/
theorem topNormalised_T_mul (f : ℤ[T;T⁻¹]) (m : ℤ) :
    topNormalised (T m * f) = topNormalised f := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [mul_zero]
  obtain ⟨M, hM, hM'⟩ := exists_top hf
  have hc : ∀ k, (T m * f).coeff k = f.coeff (k - m) := fun k => StateSum.coeff_T_mul _ _ _
  ext j
  rw [coeff_topNormalised hM hM', coeff_topNormalised (M := M + m) (by rwa [hc, add_sub_cancel_right])
    fun k hk => by rw [hc]; exact hM' _ (by omega), hc, hc, add_sub_cancel_right]
  congr 2
  omega

/-- A sign does not change the normalisation. -/
theorem topNormalised_neg (f : ℤ[T;T⁻¹]) : topNormalised (-f) = topNormalised f := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [neg_zero]
  obtain ⟨M, hM, hM'⟩ := exists_top hf
  ext j
  rw [coeff_topNormalised hM hM', coeff_topNormalised (M := M) (by simpa using hM)
    fun k hk => by simpa using hM' k hk]
  simp

/-- The polynomial `-2 A ^ 5 + 3 A` has the normalisation `2 - 3 A ^ (-4)`. -/
theorem topNormalised_value :
    topNormalised (-2 * T 5 + 3 * T 1) =
      PowerSeries.mk fun j => if j = 0 then 2 else if j = 4 then -3 else 0 := by
  have hc : ∀ k, (-2 * T 5 + 3 * T 1 : ℤ[T;T⁻¹]).coeff k =
      (if k = 5 then -2 else 0) + (if k = 1 then 3 else 0) := by
    intro k
    have e : (-2 * T 5 + 3 * T 1 : ℤ[T;T⁻¹]) =
        LaurentPolynomial.C (-2 : ℤ) * T 5 * 1 + LaurentPolynomial.C (3 : ℤ) * T 1 * 1 := by
      simp [map_ofNat]
    rw [e, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul_T_mul, coeff_C_mul_T_mul,
      ← T_zero, T_apply, T_apply]
    split_ifs <;> omega
  ext j
  rw [coeff_topNormalised (M := 5) (by rw [hc]; simp) fun k hk => by
    rw [hc, if_neg (by omega), if_neg (by omega), add_zero], hc, hc, PowerSeries.coeff_mk,
    show Int.sign ((if (5 : ℤ) = 5 then -2 else 0) + if (5 : ℤ) = 1 then 3 else 0) = -1 by decide]
  split_ifs <;> omega

/-- In the source's example the two series have, read downwards, the normalisations
`1 - 2 A⁻¹ + 3 A⁻⁴ + ⋯` with the same first five coefficients. -/
theorem topNormalised_example (j : ℕ) (hj : j < 5) :
    PowerSeries.coeff j (topNormalised (-T 4 + 2 * T 3 - 3 + 11 * T (-1))) =
      PowerSeries.coeff j (topNormalised (1 - 2 * T (-1) + 3 * T (-4))) := by
  have h1 : ∀ k, (-T 4 + 2 * T 3 - 3 + 11 * T (-1) : ℤ[T;T⁻¹]).coeff k =
      (if k = 4 then -1 else 0) + (if k = 3 then 2 else 0) + (if k = 0 then -3 else 0) +
        (if k = -1 then 11 else 0) := by
    intro k
    have e : (-T 4 + 2 * T 3 - 3 + 11 * T (-1) : ℤ[T;T⁻¹]) =
        LaurentPolynomial.C (-1 : ℤ) * T 4 * 1 + LaurentPolynomial.C (2 : ℤ) * T 3 * 1 +
          LaurentPolynomial.C (-3 : ℤ) * T 0 * 1 + LaurentPolynomial.C (11 : ℤ) * T (-1) * 1 := by
      simp [map_ofNat, sub_eq_add_neg]
    rw [e]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul_T_mul, ← T_zero, T_apply]
    split_ifs <;> omega
  have h2 : ∀ k, (1 - 2 * T (-1) + 3 * T (-4) : ℤ[T;T⁻¹]).coeff k =
      (if k = 0 then 1 else 0) + (if k = -1 then -2 else 0) + (if k = -4 then 3 else 0) := by
    intro k
    have e : (1 - 2 * T (-1) + 3 * T (-4) : ℤ[T;T⁻¹]) =
        LaurentPolynomial.C (1 : ℤ) * T 0 * 1 + LaurentPolynomial.C (-2 : ℤ) * T (-1) * 1 +
          LaurentPolynomial.C (3 : ℤ) * T (-4) * 1 := by
      simp [map_ofNat, sub_eq_add_neg]
    rw [e]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul_T_mul, ← T_zero, T_apply]
    split_ifs <;> omega
  rw [coeff_topNormalised (M := 4) (by rw [h1]; norm_num) (fun k hk => by
      rw [h1]; split_ifs <;> omega),
    coeff_topNormalised (M := 0) (by rw [h2]; norm_num) (fun k hk => by
      rw [h2]; split_ifs <;> omega)]
  simp only [h1, h2]
  interval_cases j <;> norm_num

/-- `J(A ^ (-4))` as a Laurent polynomial has the coefficients of `J`. -/
theorem coeff_aeval_T (J : Polynomial ℤ) (k : ℤ) :
    (Polynomial.aeval (T (-4) : ℤ[T;T⁻¹]) J).coeff k =
      if k ≤ 0 ∧ 4 ∣ k then J.coeff (-k / 4).toNat else 0 := by
  induction J using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial n a =>
    rw [Polynomial.aeval_monomial, T_pow,
      show algebraMap ℤ ℤ[T;T⁻¹] a = LaurentPolynomial.C a by simp, ← single_eq_C_mul_T]
    simp only [Polynomial.coeff_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h1 h2 h3 <;> omega

/-- The lowest normalisation read in the Laurent polynomials. -/
theorem toRatFunc_mul_aeval (ε : ℤˣ) (m : ℤ) (J : Polynomial ℤ) :
    toRatFunc (LaurentPolynomial.C (ε : ℤ) * T m * Polynomial.aeval (T (-4)) J) =
      ((ε : ℤ) : RatFunc ℚ) * RatFunc.X ^ m *
        J.eval₂ (Int.castRingHom (RatFunc ℚ)) (RatFunc.X ^ (-4 : ℤ)) := by
  rw [map_mul, map_mul, toRatFunc_T, Polynomial.aeval_def, Polynomial.hom_eval₂, toRatFunc_T,
    show LaurentPolynomial.C (ε : ℤ) = ((ε : ℤ) : ℤ[T;T⁻¹]) by simp, map_intCast,
    RingHom.ext_int (toRatFunc.comp (algebraMap ℤ ℤ[T;T⁻¹])) (Int.castRingHom (RatFunc ℚ))]

/-- A normalisation at the lowest power of `q`, from a Laurent identity. -/
theorem isLowestNormalisation_of_eq {f : ℤ[T;T⁻¹]} {J : Polynomial ℤ} (ε : ℤˣ) (m : ℤ)
    (h0 : J.coeff 0 = 1)
    (h : f = LaurentPolynomial.C (ε : ℤ) * T m * Polynomial.aeval (T (-4)) J) :
    IsLowestNormalisation (toRatFunc f) J :=
  ⟨h0, ε, m, by rw [h, toRatFunc_mul_aeval]⟩

/-- The coefficients of `± A ^ m * J(A ^ (-4))`. -/
theorem coeff_mul_aeval (ε : ℤˣ) (m k : ℤ) (J : Polynomial ℤ) :
    (LaurentPolynomial.C (ε : ℤ) * T m * Polynomial.aeval (T (-4)) J).coeff k =
      if k ≤ m ∧ 4 ∣ k - m then (ε : ℤ) * J.coeff ((m - k) / 4).toNat else 0 := by
  rw [coeff_C_mul_T_mul, coeff_aeval_T, neg_sub]
  split_ifs <;> first | rfl | omega | simp

/-- The normalisation at the lowest power of `q` is unique. -/
theorem isLowestNormalisation_unique {f : RatFunc ℚ} {J J' : Polynomial ℤ}
    (h : IsLowestNormalisation f J) (h' : IsLowestNormalisation f J') : J = J' := by
  obtain ⟨h0, ε, m, hJ⟩ := h
  obtain ⟨h0', ε', m', hJ'⟩ := h'
  rw [← toRatFunc_mul_aeval] at hJ hJ'
  have e : ∀ k, (LaurentPolynomial.C (ε : ℤ) * T m * Polynomial.aeval (T (-4)) J).coeff k =
      (LaurentPolynomial.C (ε' : ℤ) * T m' * Polynomial.aeval (T (-4)) J').coeff k :=
    coeff_eq_of_toRatFunc_eq (hJ.symm.trans hJ')
  simp only [coeff_mul_aeval] at e
  have hm : m = m' := by
    have e1 := e m
    have e2 := e m'
    rcases lt_trichotomy m m' with hlt | heq | hlt
    · rw [if_neg (by omega), if_pos (by simp)] at e2
      simp [h0'] at e2
      exact absurd e2.symm (Units.ne_zero ε')
    · exact heq
    · rw [if_pos (by simp), if_neg (by omega)] at e1
      simp [h0] at e1
  subst hm
  have he : ε = ε' := by
    have e1 := e m
    simp [h0, h0'] at e1
    exact Units.ext e1
  subst he
  ext i
  have e1 := e (m - 4 * i)
  rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩,
    show ((m - (m - 4 * (i : ℤ))) / 4).toNat = i by omega] at e1
  exact mul_left_cancel₀ (Units.ne_zero ε) e1

/-- The round circle, normalised to the value `1`, has the normalisation `1` in every colour. -/
theorem isLowestNormalisation_roundCircle (n : ℕ) :
    IsLowestNormalisation
      (coloredJonesRatio roundCircle roundCircleOrientation (n + 1)) 1 := by
  refine ⟨Polynomial.coeff_one_zero, 1, 0, ?_⟩
  have hne : coloredJones roundCircle roundCircleOrientation (n + 1) ≠ 0 := by
    rw [ColoredJonesSanity.coloredJones_of_numCrossings_eq_zero _ _ rfl,
      show roundCircle.loops = 1 from rfl, pow_one]
    intro h
    have h1 := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff (2 * (((n + 1 : ℕ) : ℤ) - 1))) h
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, T_apply,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
    rw [Finset.sum_eq_single 0 (fun b _ hb => if_neg (by omega)) (fun h => absurd (by simp) h),
      if_pos (by simp)] at h1
    exact one_ne_zero h1
  unfold coloredJonesRatio
  rw [div_self fun h => hne (toRatFunc_inj.1 (h.trans (map_zero toRatFunc).symm))]
  simp

/-- The coloured Jones polynomial `1 + A ^ (-4) + A ^ (-8) + A ^ (-12)` of the Hopf link in the
colour `2` has the normalisation `1 + q + q ^ 2 + q ^ 3`. -/
theorem isLowestNormalisation_hopf :
    IsLowestNormalisation (toRatFunc (coloredJones Example.hopf Example.hopfOrientation 2))
      (1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3) := by
  refine isLowestNormalisation_of_eq 1 0 (by simp) ?_
  rw [ColoredJonesSanity.coloredJones_hopf_two]
  simp [T_pow]

/-- The direction is `q = A ^ (-4)`: `1 + 2 A ^ (-4)` has the normalisation `1 + 2 q`, while
`A ^ 4` and `A ^ (-4)` exchanged it has none. -/
theorem isLowestNormalisation_direction :
    IsLowestNormalisation (toRatFunc (1 + 2 * T (-4))) (1 + 2 * Polynomial.X) ∧
      ∀ J, ¬ IsLowestNormalisation (toRatFunc (1 + 2 * T 4)) J := by
  refine ⟨isLowestNormalisation_of_eq 1 0 (by simp) (by simp [map_ofNat]), ?_⟩
  rintro J ⟨h0, ε, m, hJ⟩
  rw [← toRatFunc_mul_aeval] at hJ
  have e := coeff_eq_of_toRatFunc_eq hJ
  simp only [coeff_mul_aeval] at e
  have hc : ∀ k, (1 + 2 * T 4 : ℤ[T;T⁻¹]).coeff k =
      (if k = 0 then 1 else 0) + (if k = 4 then 2 else 0) := by
    intro k
    have e : (1 + 2 * T 4 : ℤ[T;T⁻¹]) =
        LaurentPolynomial.C (1 : ℤ) * T 0 * 1 + LaurentPolynomial.C (2 : ℤ) * T 4 * 1 := by
      simp [map_ofNat]
    rw [e, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul_T_mul, coeff_C_mul_T_mul,
      ← T_zero, T_apply, T_apply]
    split_ifs <;> omega
  have e4 := e 4
  have em := e m
  rw [hc] at e4 em
  rw [if_pos (show m ≤ m ∧ 4 ∣ m - m by simp), show ((m - m) / 4).toNat = 0 by simp, h0] at em
  rcases eq_or_ne m 4 with rfl | h4
  · rcases Int.units_eq_one_or ε with rfl | rfl <;> simp at em
  · rcases eq_or_ne m 0 with rfl | h0'
    · simp at e4
    · rw [if_neg h0', if_neg h4, add_zero, mul_one] at em
      exact Units.ne_zero ε em.symm

/-- A lowest coefficient other than `±1` admits no normalisation: `2 + A ^ (-4)` has none. -/
theorem not_isLowestNormalisation_two_add (J : Polynomial ℤ) :
    ¬ IsLowestNormalisation (toRatFunc (2 + T (-4))) J := by
  rintro ⟨h0, ε, m, hJ⟩
  rw [← toRatFunc_mul_aeval] at hJ
  have e := coeff_eq_of_toRatFunc_eq hJ
  simp only [coeff_mul_aeval] at e
  have hc : ∀ k, (2 + T (-4) : ℤ[T;T⁻¹]).coeff k =
      (if k = 0 then 2 else 0) + (if k = -4 then 1 else 0) := by
    intro k
    have e : (2 + T (-4) : ℤ[T;T⁻¹]) =
        LaurentPolynomial.C (2 : ℤ) * T 0 * 1 + LaurentPolynomial.C (1 : ℤ) * T (-4) * 1 := by
      simp [map_ofNat]
    rw [e, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul_T_mul, coeff_C_mul_T_mul,
      ← T_zero, T_apply, T_apply]
    split_ifs <;> omega
  have e0 := e 0
  have e4 := e (-4)
  have em := e m
  rw [hc] at e0 e4 em
  rw [if_pos (show m ≤ m ∧ 4 ∣ m - m by simp), show ((m - m) / 4).toNat = 0 by simp, h0] at em
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    simp only [Units.val_one, Units.val_neg] at e0 e4 em <;>
    split_ifs at em <;> split_ifs at e0 e4 <;> omega

/-- The two normalisations agree: when `f = ± A ^ m * J(A ^ (-4))` with `J(0) = 1`, the
normalisation of `f` at the highest term has the coefficient of `q ^ i` in `J` at `A ^ (-4 * i)`
and `0` at the other places. -/
theorem coeff_topNormalised_of_isLowestNormalisation {f : ℤ[T;T⁻¹]} {J : Polynomial ℤ}
    (h : IsLowestNormalisation (toRatFunc f) J) (j : ℕ) :
    PowerSeries.coeff j (topNormalised f) = if 4 ∣ j then J.coeff (j / 4) else 0 := by
  obtain ⟨h0, ε, m, hJ⟩ := h
  rw [← toRatFunc_mul_aeval] at hJ
  have hc : ∀ k, f.coeff k =
      if k ≤ m ∧ 4 ∣ k - m then (ε : ℤ) * J.coeff ((m - k) / 4).toNat else 0 := fun k => by
    rw [coeff_eq_of_toRatFunc_eq hJ, coeff_mul_aeval]
  have hM : f.coeff m = ε := by simp [hc, h0]
  rw [coeff_topNormalised (M := m) (by rw [hM]; exact Units.ne_zero ε)
    (fun k hk => by rw [hc, if_neg (by omega)]), hM, hc]
  by_cases h4 : 4 ∣ j
  · rw [if_pos h4, if_pos ⟨by omega, by omega⟩,
      show ((m - (m - (j : ℤ))) / 4).toNat = j / 4 by omega]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  · rw [if_neg h4, if_neg (by omega), mul_zero]

/-- The sign and a power of `A` that is no power of `q` are divided out: the bracket
`-A ^ 2 - A ^ (-2)` of the round circle has the normalisation `1 + q`. -/
theorem isLowestNormalisation_loop :
    IsLowestNormalisation (toRatFunc (decoratedBracket roundCircle 1)) (1 + Polynomial.X) := by
  refine isLowestNormalisation_of_eq (-1) 2 (by simp) ?_
  rw [decoratedBracket_unknot]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one, Units.val_neg,
    Units.val_one, map_neg, map_one, map_add, Polynomial.aeval_X, Nat.cast_zero, Nat.cast_one,
    mul_zero, sub_zero, mul_one]
  simp only [mul_assoc, mul_add, mul_one, ← T_add]
  norm_num

/-- Multiplying by a sign and a power of `A` does not change the normalisation. -/
theorem topNormalised_unit_mul (ε : ℤˣ) (s : ℤ) (f : ℤ[T;T⁻¹]) :
    topNormalised (LaurentPolynomial.C (ε : ℤ) * T s * f) = topNormalised f := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [Units.val_one, map_one, one_mul, topNormalised_T_mul]
  · rw [Units.val_neg, Units.val_one, map_neg, map_one, neg_one_mul, neg_mul, topNormalised_neg,
      topNormalised_T_mul]

/-- The source's agreement `≐_n`, in the variable `A⁻¹`: the normalisations of two nonzero
polynomials agree below `n` exactly when, after multiplying each by some `± A ^ s` to get series
in `A⁻¹` with positive constant term, the two agree below `n`. -/
theorem coeff_topNormalised_eq_iff {f g : ℤ[T;T⁻¹]} (hf : f ≠ 0) (hg : g ≠ 0) (n : ℕ) :
    (∀ j < n, PowerSeries.coeff j (topNormalised f) = PowerSeries.coeff j (topNormalised g)) ↔
      ∃ (ε ε' : ℤˣ) (s s' : ℤ),
        ((∀ k, 0 < k → (LaurentPolynomial.C (ε : ℤ) * T s * f).coeff k = 0) ∧
          0 < (LaurentPolynomial.C (ε : ℤ) * T s * f).coeff 0) ∧
        ((∀ k, 0 < k → (LaurentPolynomial.C (ε' : ℤ) * T s' * g).coeff k = 0) ∧
          0 < (LaurentPolynomial.C (ε' : ℤ) * T s' * g).coeff 0) ∧
        ∀ j < n, (LaurentPolynomial.C (ε : ℤ) * T s * f).coeff (-(j : ℤ)) =
          (LaurentPolynomial.C (ε' : ℤ) * T s' * g).coeff (-(j : ℤ)) := by
  have key : ∀ {h : ℤ[T;T⁻¹]}, (∀ k, 0 < k → h.coeff k = 0) → 0 < h.coeff 0 → ∀ j : ℕ,
      PowerSeries.coeff j (topNormalised h) = h.coeff (-(j : ℤ)) := fun hk h0 j => by
    rw [coeff_topNormalised h0.ne' hk, Int.sign_eq_one_of_pos h0, one_mul, zero_sub]
  have shift : ∀ {h : ℤ[T;T⁻¹]}, h ≠ 0 → ∃ (ε : ℤˣ) (s : ℤ),
      (∀ k, 0 < k → (LaurentPolynomial.C (ε : ℤ) * T s * h).coeff k = 0) ∧
        0 < (LaurentPolynomial.C (ε : ℤ) * T s * h).coeff 0 := fun {h} hh => by
    obtain ⟨M, hM, hM'⟩ := exists_top hh
    rcases lt_or_gt_of_ne hM with hneg | hpos
    · refine ⟨-1, -M, fun k hk => ?_, ?_⟩
      · rw [coeff_C_mul_T_mul, hM' _ (by omega), mul_zero]
      · rw [coeff_C_mul_T_mul, sub_neg_eq_add, zero_add, Units.val_neg, Units.val_one]
        omega
    · refine ⟨1, -M, fun k hk => ?_, ?_⟩
      · rw [coeff_C_mul_T_mul, hM' _ (by omega), mul_zero]
      · rw [coeff_C_mul_T_mul, sub_neg_eq_add, zero_add, Units.val_one, one_mul]
        omega
  constructor
  · intro H
    obtain ⟨ε, s, h1, h2⟩ := shift hf
    obtain ⟨ε', s', h1', h2'⟩ := shift hg
    refine ⟨ε, ε', s, s', ⟨h1, h2⟩, ⟨h1', h2'⟩, fun j hj => ?_⟩
    rw [← key h1 h2, ← key h1' h2', topNormalised_unit_mul, topNormalised_unit_mul]
    exact H j hj
  · rintro ⟨ε, ε', s, s', ⟨h1, h2⟩, ⟨h1', h2'⟩, H⟩ j hj
    rw [← topNormalised_unit_mul ε s f, ← topNormalised_unit_mul ε' s' g, key h1 h2, key h1' h2']
    exact H j hj

/-- In `q = A ^ (-4)`: the normalisations agree below `4 n` exactly when the polynomials in `q`
with constant term `1` agree in the first `n` coefficients. -/
theorem coeff_topNormalised_eq_iff_coeff_eq {f g : ℤ[T;T⁻¹]} {J J' : Polynomial ℤ}
    (hf : IsLowestNormalisation (toRatFunc f) J) (hg : IsLowestNormalisation (toRatFunc g) J')
    (n : ℕ) :
    (∀ j < 4 * n, PowerSeries.coeff j (topNormalised f) = PowerSeries.coeff j (topNormalised g)) ↔
      ∀ i < n, J.coeff i = J'.coeff i := by
  simp only [coeff_topNormalised_of_isLowestNormalisation hf,
    coeff_topNormalised_of_isLowestNormalisation hg]
  constructor
  · intro H i hi
    simpa using H (4 * i) (by omega)
  · intro H j hj
    split_ifs
    · exact H _ (by omega)
    · rfl

/-- For a knot diagram only powers of `q = A ^ (-4)` occur: the normalisation of the decorated
bracket is a series in `A ^ (-4)`, the coefficient of `q ^ i` standing at `A ^ (-4 * i)`. -/
theorem coeff_topNormalised_decoratedBracket_of_not_dvd {D : PD} (hD : D.IsPlanar)
    (h1 : D.numComponentsB = 1) (N j : ℕ) (hj : ¬ 4 ∣ j) :
    PowerSeries.coeff j (topNormalised (decoratedBracket D N)) = 0 := by
  have hg := (AddMonoidAlgebra.mem_gradeBy_iff _ _ _ _).1
    (multiBracket_chebyshevS_mem_gradeBy hD h1 N)
  by_cases h0 : decoratedBracket D N = 0
  · rw [h0, topNormalised_zero, map_zero]
  obtain ⟨M, hM, hM'⟩ := exists_top h0
  rw [coeff_topNormalised hM hM']
  by_contra h
  have e1 := hg (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 hM))
  have e2 := hg (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 (right_ne_zero_of_mul h)))
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Int.coe_castAddHom] at e1 e2
  have e3 : ((j : ℤ) : ZMod 4) = 0 := by
    push_cast at e1 e2 ⊢
    linear_combination e1 - e2
  exact hj (Int.natCast_dvd_natCast.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd (j : ℤ) 4).1 e3))

section Series

open scoped LaurentSeries

/-- A Laurent polynomial in `A`, read as a Laurent series in `A⁻¹`. -/
noncomputable def inInv (f : ℤ[T;T⁻¹]) : ℤ⸨X⸩ :=
  ∑ k ∈ f.coeff.support, HahnSeries.single (-k) (f.coeff k)

/-- The normalisation of a Laurent series in `A⁻¹`: the sign of its first coefficient and its
monomial are divided out. -/
noncomputable def seriesNormalised (φ : ℤ⸨X⸩) : PowerSeries ℤ :=
  PowerSeries.C (Int.sign (φ.coeff φ.order)) * φ.powerSeriesPart

/-- The coefficient at `A⁻ⁱ`. -/
theorem coeff_inInv (f : ℤ[T;T⁻¹]) (i : ℤ) : (inInv f).coeff i = f.coeff (-i) := by
  rw [inInv, HahnSeries.coeff_sum]
  rw [Finset.sum_eq_single (-i)]
  · simp
  · intro k _ hk
    rw [HahnSeries.coeff_single_of_ne]
    omega
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

/-- On polynomials the normalisation is that of Laurent series in `A⁻¹`. -/
theorem topNormalised_eq_seriesNormalised (f : ℤ[T;T⁻¹]) :
    topNormalised f = seriesNormalised (inInv f) := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [topNormalised_zero]
    simp [seriesNormalised, inInv]
  obtain ⟨M, hM, hM'⟩ := exists_top hf
  have hne : inInv f ≠ 0 := fun h => hM (by
    have := coeff_inInv f (-M)
    rw [h, neg_neg] at this
    simpa using this.symm)
  have ho : (inInv f).order = -M := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero ?_) ?_
    · rwa [coeff_inInv, neg_neg]
    · rw [HahnSeries.le_order_iff_forall hne]
      intro j hj
      rw [coeff_inInv]
      exact hM' _ (by omega)
  ext j
  rw [coeff_topNormalised hM hM', seriesNormalised, PowerSeries.coeff_C_mul,
    LaurentSeries.powerSeriesPart_coeff, ho, coeff_inInv, coeff_inInv, neg_neg, neg_add, neg_neg,
    ← sub_eq_add_neg]

/-- A power series with non-zero constant term, times a monomial, loses the sign and the
monomial: a series tail with positive constant term is its own normalisation. -/
theorem seriesNormalised_single_mul (a : ℤ) (Q : PowerSeries ℤ)
    (hQ : PowerSeries.coeff 0 Q ≠ 0) :
    seriesNormalised (HahnSeries.single a (1 : ℤ) * (Q : ℤ⸨X⸩)) =
      PowerSeries.C (Int.sign (PowerSeries.coeff 0 Q)) * Q := by
  have hc : ∀ n : ℕ, (HahnSeries.single a (1 : ℤ) * (Q : ℤ⸨X⸩)).coeff (a + n) =
      PowerSeries.coeff n Q := fun n => by
    rw [add_comm a, HahnSeries.coeff_single_mul_add, one_mul, LaurentSeries.coeff_coe_powerSeries]
  have hlt : ∀ j, j < a → (HahnSeries.single a (1 : ℤ) * (Q : ℤ⸨X⸩)).coeff j = 0 := fun j hj => by
    rw [← sub_add_cancel j a, HahnSeries.coeff_single_mul_add, one_mul,
      HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    simp only [Set.mem_range, Nat.castOrderEmbedding_apply, not_exists]
    exact fun n => by omega
  have h0 : (HahnSeries.single a (1 : ℤ) * (Q : ℤ⸨X⸩)).coeff a ≠ 0 := by
    have := hc 0
    rw [Nat.cast_zero, add_zero] at this
    rwa [this]
  have ho : (HahnSeries.single a (1 : ℤ) * (Q : ℤ⸨X⸩)).order = a := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ?_
    rw [HahnSeries.le_order_iff_forall fun h => h0 (by rw [h]; simp)]
    exact hlt
  have hc0 := hc 0
  rw [Nat.cast_zero, add_zero] at hc0
  ext n
  rw [seriesNormalised, ho, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    LaurentSeries.powerSeriesPart_coeff, ho, hc, hc0]

/-- The quotient of the values of the circle with `m` and with `m - 1` strands, written
`-A⁻² (A ^ (4 (m + 1)) - 1) / (A ^ (4 m) - 1)`, is a Laurent series in `A⁻¹` that agrees with `1`
in the first `4 m` coefficients after normalisation. -/
theorem coeff_seriesNormalised_circle_ratio (m : ℕ) (hm : 0 < m) :
    ∃ ψ : ℤ⸨X⸩, inInv (T (4 * (m : ℤ)) - 1) * ψ = 1 ∧ ∀ j < 4 * m,
      PowerSeries.coeff j
          (seriesNormalised (inInv (-T (4 * (m : ℤ) + 2) + T (-2)) * ψ)) =
        if j = 0 then 1 else 0 := by
  set P : PowerSeries ℤ := PowerSeries.mk fun j => if 4 * m ∣ j then 1 else 0 with hP
  have hP1 : (1 - PowerSeries.X ^ (4 * m)) * P = 1 := by
    ext j
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one, hP,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    by_cases h : 4 * m ≤ j
    · have : 4 * m ∣ j - 4 * m ↔ 4 * m ∣ j := Nat.dvd_sub_iff_left h dvd_rfl
      rw [if_pos h, if_neg (show ¬ j = 0 by omega)]
      simp [this]
    · rw [if_neg h, sub_zero]
      rcases eq_or_ne j 0 with rfl | hj
      · simp
      · rw [if_neg hj, if_neg fun hd => h (Nat.le_of_dvd (Nat.pos_of_ne_zero hj) hd)]
  have hden : inInv (T (4 * (m : ℤ)) - 1) =
      HahnSeries.single (-(4 * (m : ℤ))) 1 *
        ((1 - PowerSeries.X ^ (4 * m) : PowerSeries ℤ) : ℤ⸨X⸩) := by
    rw [map_sub, map_one (HahnSeries.ofPowerSeries ℤ ℤ), map_pow, HahnSeries.ofPowerSeries_X,
      HahnSeries.single_pow, one_pow,
      mul_sub, mul_one, HahnSeries.single_mul_single, one_mul]
    ext i
    rw [coeff_inInv, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, ← T_zero, T_apply, T_apply,
      HahnSeries.coeff_sub, HahnSeries.coeff_single, HahnSeries.coeff_single]
    simp only [nsmul_eq_mul, mul_one]
    push_cast
    split_ifs <;> omega
  refine ⟨HahnSeries.single (4 * (m : ℤ)) 1 * (P : ℤ⸨X⸩), ?_, fun j hj => ?_⟩
  · rw [hden, mul_mul_mul_comm, HahnSeries.single_mul_single, neg_add_cancel, one_mul,
      ← map_mul, hP1, map_one (HahnSeries.ofPowerSeries ℤ ℤ), mul_one]
    rfl
  have hnum : inInv (-T (4 * (m : ℤ) + 2) + T (-2)) =
      HahnSeries.single (-(4 * (m : ℤ) + 2)) 1 *
        ((PowerSeries.X ^ (4 * m + 4) - 1 : PowerSeries ℤ) : ℤ⸨X⸩) := by
    rw [map_sub, map_one (HahnSeries.ofPowerSeries ℤ ℤ), map_pow, HahnSeries.ofPowerSeries_X,
      HahnSeries.single_pow, one_pow,
      mul_sub, mul_one, HahnSeries.single_mul_single, one_mul]
    ext i
    rw [coeff_inInv, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_neg,
      Finsupp.neg_apply, T_apply, T_apply, HahnSeries.coeff_sub, HahnSeries.coeff_single,
      HahnSeries.coeff_single]
    simp only [nsmul_eq_mul, mul_one]
    push_cast
    split_ifs <;> omega
  have hQ : ∀ i < 4 * m, PowerSeries.coeff i ((PowerSeries.X ^ (4 * m + 4) - 1) * P) =
      if i = 0 then -1 else 0 := fun i hi => by
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', if_neg (by omega), hP,
      PowerSeries.coeff_mk]
    rcases eq_or_ne i 0 with rfl | h
    · simp
    · rw [if_neg fun hd => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd) (by omega)]
      simp [h]
  rw [hnum, mul_mul_mul_comm, HahnSeries.single_mul_single, one_mul, ← map_mul,
    seriesNormalised_single_mul _ _ (by rw [hQ 0 (by omega)]; simp),
    PowerSeries.coeff_C_mul, hQ 0 (by omega), hQ j hj, if_pos rfl]
  split_ifs <;> rfl

end Series

/-- The round circle: `± A ^ (2 N) (1 + q + ⋯ + q ^ N)` has the normalisation
`1 + q + ⋯ + q ^ N`, `q ^ i` being `A ^ (-4 i)`. -/
theorem coeff_topNormalised_decoratedBracket_roundCircle (N j : ℕ) :
    PowerSeries.coeff j (topNormalised (decoratedBracket roundCircle N)) =
      if 4 ∣ j ∧ j ≤ 4 * N then 1 else 0 := by
  have hc : ∀ k : ℤ, (∑ i ∈ Finset.range (N + 1), (T (2 * (N : ℤ) - 4 * (i : ℤ)) :
      ℤ[T;T⁻¹])).coeff k = ∑ i ∈ Finset.range (N + 1),
        if k = 2 * (N : ℤ) - 4 * i then 1 else 0 := fun k => by
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [T_apply]
    exact if_congr eq_comm rfl rfl
  have hone : topNormalised (decoratedBracket roundCircle N) =
      topNormalised (∑ i ∈ Finset.range (N + 1), T (2 * (N : ℤ) - 4 * (i : ℤ))) := by
    rw [decoratedBracket_unknot]
    rcases neg_one_pow_eq_or (ℤ[T;T⁻¹]) N with h | h <;> rw [h]
    · rw [one_mul]
    · rw [neg_one_mul, topNormalised_neg]
  have htop : (∑ i ∈ Finset.range (N + 1), (T (2 * (N : ℤ) - 4 * (i : ℤ)) :
      ℤ[T;T⁻¹])).coeff (2 * (N : ℤ)) = 1 := by
    rw [hc, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      rw [if_neg (by omega)]
    · simp
  rw [hone, coeff_topNormalised (M := 2 * (N : ℤ)) (by rw [htop]; exact one_ne_zero) fun k hk => by
    rw [hc]
    exact Finset.sum_eq_zero fun i _ => if_neg (by omega), htop, hc, Int.sign_one, one_mul]
  split_ifs with h
  · obtain ⟨⟨i, rfl⟩, hi⟩ := h
    rw [Finset.sum_eq_single i]
    · rw [if_pos (by push_cast; ring)]
    · intro b _ hb
      rw [if_neg (by push_cast; omega)]
    · intro hn
      exact absurd (Finset.mem_range.2 (by omega)) hn
  · refine Finset.sum_eq_zero fun i hi => if_neg fun he => h ?_
    have := Finset.mem_range.1 hi
    exact ⟨⟨i, by omega⟩, by omega⟩

end NormalisationSanity

end LinkPoly
