/-
Tests for monic Laurent polynomials and the degree of a Laurent polynomial.
-/
import Canon.Algebra.Polynomial.LaurentMonicAndDegree
import Canon.Algebra.LaurentBreadth.Sanity
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Tests for `LaurentPolynomial.monicAndDegree`

The first part is about the helpers `highestExponent` and `lowestExponent`: for a nonzero
polynomial they are the greatest and the least exponent with a nonzero coefficient, the highest
exponent is Mathlib's `LaurentPolynomial.degree`, and `T ↦ T⁻¹` exchanges them up to sign.

The second part reads the two components of `monicAndDegree` off the coefficients, proves that
they agree with `LaurentPolynomial.IsMonic` and `LaurentPolynomial.breadth`, and treats the zero
polynomial.

The third part computes values: monomials; the Alexander polynomials of the trefoil (monic,
degree `2`) and of the knot `5_2` (degree `2`, not monic); `2 + T`, which is monic while
`2 + T⁻¹` is not; a polynomial with a negative exponent; examples over the semiring `ℕ`; the
zero ring, over which nothing is monic; fields, over which every nonzero polynomial is monic.

The last part proves first properties: invariance under the units `u Tᵏ` and, over a domain,
under all units; symmetry of the degree under `T ↦ T⁻¹`; products of monic polynomials are
monic; over a domain the degree of a product is the sum of the degrees; the comparison with
polynomials in `R[X]`.
-/

namespace LaurentPolynomial.MonicAndDegreeSanity

open LaurentPolynomial

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-! ### The highest and the lowest exponent -/

/-- Property.  If the coefficient at `s` is not zero and no higher exponent occurs, then `s` is
the highest exponent. -/
theorem highestExponent_eq_of_coeff {f : R[T;T⁻¹]} {s : ℤ} (hs : f.coeff s ≠ 0)
    (h : ∀ n, f.coeff n ≠ 0 → n ≤ s) : highestExponent f = s :=
  IsGreatest.csSup_eq ⟨hs, fun n hn => h n hn⟩

/-- Property.  If the coefficient at `r` is not zero and no lower exponent occurs, then `r` is
the lowest exponent. -/
theorem lowestExponent_eq_of_coeff {f : R[T;T⁻¹]} {r : ℤ} (hr : f.coeff r ≠ 0)
    (h : ∀ n, f.coeff n ≠ 0 → r ≤ n) : lowestExponent f = r :=
  IsLeast.csInf_eq ⟨hr, fun n hn => h n hn⟩

/-- Property.  The highest exponent of a nonzero polynomial is the largest integer whose
coefficient is not zero. -/
theorem isGreatest_highestExponent {f : R[T;T⁻¹]} (hf : f ≠ 0) :
    IsGreatest {i : ℤ | f.coeff i ≠ 0} (highestExponent f) := by
  obtain ⟨r, s, -, -, hs, h, -⟩ := exists_breadth_eq hf
  rw [highestExponent_eq_of_coeff hs fun n hn => (h n hn).2]
  exact ⟨hs, fun n hn => (h n hn).2⟩

/-- Property.  The lowest exponent of a nonzero polynomial is the smallest integer whose
coefficient is not zero. -/
theorem isLeast_lowestExponent {f : R[T;T⁻¹]} (hf : f ≠ 0) :
    IsLeast {i : ℤ | f.coeff i ≠ 0} (lowestExponent f) := by
  obtain ⟨r, s, -, hr, -, h, -⟩ := exists_breadth_eq hf
  rw [lowestExponent_eq_of_coeff hr fun n hn => (h n hn).1]
  exact ⟨hr, fun n hn => (h n hn).1⟩

/-- Value.  The zero polynomial has no exponents; its highest and lowest exponent are `0`. -/
theorem highestExponent_zero :
    highestExponent (0 : R[T;T⁻¹]) = 0 ∧ lowestExponent (0 : R[T;T⁻¹]) = 0 := by
  have hset : {i : ℤ | (0 : R[T;T⁻¹]).coeff i ≠ 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun i hi => hi rfl
  unfold highestExponent lowestExponent
  rw [hset]
  exact ⟨Int.csSup_empty, Int.csInf_empty⟩

/-- Link with Mathlib's `LaurentPolynomial.degree`.  For a nonzero polynomial it is the highest
exponent. -/
theorem degree_eq_highestExponent {f : R[T;T⁻¹]} (hf : f ≠ 0) :
    f.degree = (highestExponent f : WithBot ℤ) := by
  obtain ⟨hs, hmax⟩ := isGreatest_highestExponent hf
  have hne : f.coeff.support.Nonempty := ⟨_, Finsupp.mem_support_iff.mpr hs⟩
  rw [degree, ← Finset.coe_max' hne]
  congr 1
  exact (Finset.max'_eq_iff _ _ _).mpr
    ⟨Finsupp.mem_support_iff.mpr hs, fun b hb => hmax (Finsupp.mem_support_iff.mp hb)⟩

/-- Property.  The substitution `T ↦ T⁻¹` turns the lowest exponent into minus the highest. -/
theorem highestExponent_invert (f : R[T;T⁻¹]) :
    highestExponent (invert f) = -lowestExponent f := by
  by_cases hf : f = 0
  · rw [hf, map_zero, highestExponent_zero.1, highestExponent_zero.2, neg_zero]
  obtain ⟨hr, hmin⟩ := isLeast_lowestExponent hf
  refine highestExponent_eq_of_coeff ?_ fun n hn => ?_
  · rw [invert_apply, neg_neg]
    exact hr
  · rw [invert_apply] at hn
    have := hmin hn
    omega

/-- Property.  The lowest exponent is at most the highest. -/
theorem lowestExponent_le_highestExponent (f : R[T;T⁻¹]) :
    lowestExponent f ≤ highestExponent f := by
  by_cases hf : f = 0
  · rw [hf, highestExponent_zero.1, highestExponent_zero.2]
  · exact (isLeast_lowestExponent hf).2 (isGreatest_highestExponent hf).1

/-! ### The two components -/

/-- Property.  The pair from the extreme exponents: if the coefficients at `r` and at `s` are
not zero and every exponent lies between `r` and `s`, then `f` is monic exactly when its
coefficient at `s` is a unit, and its degree is `s - r`. -/
theorem monicAndDegree_of_coeff {f : R[T;T⁻¹]} {r s : ℤ} (hr : f.coeff r ≠ 0)
    (hs : f.coeff s ≠ 0) (h : ∀ n, f.coeff n ≠ 0 → r ≤ n ∧ n ≤ s) :
    ((monicAndDegree f).1 ↔ IsUnit (f.coeff s)) ∧
      (monicAndDegree f).2 = (((s - r).toNat : ℕ) : WithBot ℕ) := by
  have hf : f ≠ 0 := fun h0 => hr (by rw [h0]; rfl)
  have hS := highestExponent_eq_of_coeff hs fun n hn => (h n hn).2
  have hR := lowestExponent_eq_of_coeff hr fun n hn => (h n hn).1
  unfold monicAndDegree
  simp only [hS, hR, if_neg hf]
  exact ⟨⟨fun hu => hu.2, fun hu => ⟨hf, hu⟩⟩, trivial⟩

/-- Link with `LaurentPolynomial.IsMonic`.  The first component says that the polynomial is
monic in the sense of that notion. -/
theorem monicAndDegree_fst_iff_isMonic (f : R[T;T⁻¹]) : (monicAndDegree f).1 ↔ IsMonic f := by
  by_cases hf : f = 0
  · rw [hf]
    exact ⟨fun h => absurd rfl h.1, fun h => absurd h not_isMonic_zero⟩
  · obtain ⟨r, s, -, hr, hs, h, -⟩ := exists_breadth_eq hf
    rw [(monicAndDegree_of_coeff hr hs h).1, isMonic_iff_of_coeff hs fun n hn => (h n hn).2]

/-- Link with `LaurentPolynomial.breadth`.  The second component is the breadth. -/
theorem monicAndDegree_snd_eq_breadth (f : R[T;T⁻¹]) : (monicAndDegree f).2 = breadth f := by
  by_cases hf : f = 0
  · rw [hf, breadth_zero]
    simp [monicAndDegree]
  · obtain ⟨r, s, -, hr, hs, h, hb⟩ := exists_breadth_eq hf
    rw [(monicAndDegree_of_coeff hr hs h).2, hb]

/-- Property.  A polynomial is monic exactly when some integer `s` is its largest exponent and
the coefficient at `s` is a unit. -/
theorem monicAndDegree_fst_iff_exists_isGreatest (f : R[T;T⁻¹]) :
    (monicAndDegree f).1 ↔
      ∃ s : ℤ, IsGreatest {i : ℤ | f.coeff i ≠ 0} s ∧ IsUnit (f.coeff s) := by
  constructor
  · rintro ⟨hf, hu⟩
    exact ⟨_, isGreatest_highestExponent hf, hu⟩
  · rintro ⟨s, hs, hu⟩
    have hS := highestExponent_eq_of_coeff hs.1 fun n hn => hs.2 hn
    exact ⟨fun h0 => hs.1 (by rw [h0]; rfl), hS ▸ hu⟩

/-- Property.  The degree of a nonzero polynomial is `d` exactly when its largest exponent
exceeds its smallest exponent by `d`. -/
theorem monicAndDegree_snd_eq_natCast_iff {f : R[T;T⁻¹]} (hf : f ≠ 0) (d : ℕ) :
    (monicAndDegree f).2 = d ↔
      ∃ r s : ℤ, IsLeast {i : ℤ | f.coeff i ≠ 0} r ∧ IsGreatest {i : ℤ | f.coeff i ≠ 0} s ∧
        s - r = d := by
  have hL := isLeast_lowestExponent hf
  have hG := isGreatest_highestExponent hf
  have hle := hL.2 hG.1
  rw [(monicAndDegree_of_coeff hL.1 hG.1 fun n hn => ⟨hL.2 hn, hG.2 hn⟩).2]
  constructor
  · intro h
    have h' : (highestExponent f - lowestExponent f).toNat = d := by exact_mod_cast h
    exact ⟨_, _, hL, hG, by omega⟩
  · rintro ⟨r, s, hr, hs, hrs⟩
    rw [hL.unique hr, hG.unique hs]
    have h' : (s - r).toNat = d := by omega
    exact_mod_cast h'

/-- Value.  The zero polynomial has degree `⊥`, that is `-∞`, and is not monic. -/
theorem monicAndDegree_zero :
    ¬ (monicAndDegree (0 : R[T;T⁻¹])).1 ∧ (monicAndDegree (0 : R[T;T⁻¹])).2 = ⊥ := by
  rw [monicAndDegree_fst_iff_isMonic, monicAndDegree_snd_eq_breadth]
  exact ⟨not_isMonic_zero, breadth_zero⟩

/-- Property.  Only the zero polynomial has degree `⊥`; every other degree is a natural
number. -/
theorem monicAndDegree_snd_eq_bot_iff {f : R[T;T⁻¹]} : (monicAndDegree f).2 = ⊥ ↔ f = 0 := by
  rw [monicAndDegree_snd_eq_breadth, breadth_eq_bot_iff]

/-- Property.  A monic polynomial is not zero, so its degree is a natural number. -/
theorem exists_monicAndDegree_snd_eq {f : R[T;T⁻¹]} (hf : (monicAndDegree f).1) :
    ∃ d : ℕ, (monicAndDegree f).2 = d := by
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp (mt monicAndDegree_snd_eq_bot_iff.mp hf.1)
  exact ⟨d, hd.symm⟩

/-! ### Values -/

/-- Value.  A monomial `a Tⁿ` with `a ≠ 0` has degree `0`, and it is monic exactly when `a` is
a unit. -/
theorem monicAndDegree_C_mul_T {a : R} (ha : a ≠ 0) (n : ℤ) :
    ((monicAndDegree (C a * T n)).1 ↔ IsUnit a) ∧ (monicAndDegree (C a * T n)).2 = 0 := by
  rw [monicAndDegree_fst_iff_isMonic, monicAndDegree_snd_eq_breadth]
  exact ⟨isMonic_C_mul_T_iff ha n, breadth_C_mul_T ha n⟩

/-- Value.  Over a nontrivial semiring the monomial `Tⁿ` is monic of degree `0`: the degree is
the span of the exponents, not the top exponent. -/
theorem monicAndDegree_T [Nontrivial R] (n : ℤ) :
    (monicAndDegree (T n : R[T;T⁻¹])).1 ∧ (monicAndDegree (T n : R[T;T⁻¹])).2 = 0 := by
  rw [monicAndDegree_fst_iff_isMonic, monicAndDegree_snd_eq_breadth]
  exact ⟨isMonic_T n, breadth_T n⟩

/-- Degenerate case.  Over the zero ring every Laurent polynomial is zero: none is monic and
every degree is `⊥`. -/
theorem monicAndDegree_of_subsingleton [Subsingleton R] (f : R[T;T⁻¹]) :
    ¬ (monicAndDegree f).1 ∧ (monicAndDegree f).2 = ⊥ := by
  have hf : f = 0 := LaurentPolynomial.ext fun a => Subsingleton.elim _ _
  rw [hf]
  exact monicAndDegree_zero

end CommSemiring

section Examples

/-- Value.  Over `ℤ` a polynomial is monic exactly when it is not zero and its top coefficient
is `1` or `-1`. -/
theorem monicAndDegree_fst_int_iff (f : ℤ[T;T⁻¹]) :
    (monicAndDegree f).1 ↔
      f ≠ 0 ∧ (f.coeff (highestExponent f) = 1 ∨ f.coeff (highestExponent f) = -1) := by
  unfold monicAndDegree
  simp only [Int.isUnit_iff]

/-- Value.  Over the semiring `ℕ` a polynomial is monic exactly when it is not zero and its top
coefficient is `1`. -/
theorem monicAndDegree_fst_nat_iff (f : ℕ[T;T⁻¹]) :
    (monicAndDegree f).1 ↔ f ≠ 0 ∧ f.coeff (highestExponent f) = 1 := by
  unfold monicAndDegree
  simp only [Nat.isUnit_iff]

/-- Value.  Over a field every nonzero Laurent polynomial is monic. -/
theorem monicAndDegree_fst_iff_of_field {K : Type*} [Field K] (f : K[T;T⁻¹]) :
    (monicAndDegree f).1 ↔ f ≠ 0 :=
  ⟨fun h => h.1, fun hf => ⟨hf,
    (show f.coeff (highestExponent f) ≠ 0 from (isGreatest_highestExponent hf).1).isUnit⟩⟩

/-- Example.  The Alexander polynomial `T² - T + 1` of the trefoil, a fibred knot of genus one,
is monic of degree `2`. -/
theorem monicAndDegree_trefoil :
    (monicAndDegree (T 2 - T 1 + 1 : ℤ[T;T⁻¹])).1 ∧
      (monicAndDegree (T 2 - T 1 + 1 : ℤ[T;T⁻¹])).2 = 2 := by
  rw [monicAndDegree_fst_iff_isMonic, monicAndDegree_snd_eq_breadth]
  exact ⟨isMonic_trefoil, breadth_trefoil⟩

/-- Non-example.  The Alexander polynomial `2 T² - 3 T + 2` of the knot `5_2`, which is not
fibred, has degree `2` and is not monic: its top coefficient is `2`. -/
theorem monicAndDegree_fiveTwo :
    ¬ (monicAndDegree (C 2 * T 2 - C 3 * T 1 + C 2 : ℤ[T;T⁻¹])).1 ∧
      (monicAndDegree (C 2 * T 2 - C 3 * T 1 + C 2 : ℤ[T;T⁻¹])).2 = 2 := by
  rw [monicAndDegree_fst_iff_isMonic, monicAndDegree_snd_eq_breadth]
  exact ⟨not_isMonic_fiveTwo, breadth_fiveTwo⟩

/-- Example and non-example.  `2 + T` is monic, and `2 + T⁻¹` is not: the top coefficient
decides, not the bottom one. -/
theorem monicAndDegree_two_add_T :
    (monicAndDegree (C 2 + T 1 : ℤ[T;T⁻¹])).1 ∧
      ¬ (monicAndDegree (invert (C 2 + T 1 : ℤ[T;T⁻¹]))).1 := by
  rw [monicAndDegree_fst_iff_isMonic, monicAndDegree_fst_iff_isMonic]
  exact ⟨isMonic_two_add_T, not_isMonic_invert_two_add_T⟩

/-- Value.  A polynomial with a negative exponent: `T³ - T⁻²` has degree `5`. -/
theorem monicAndDegree_snd_T_three_sub_T_neg_two :
    (monicAndDegree (T 3 - T (-2) : ℤ[T;T⁻¹])).2 = 5 := by
  rw [monicAndDegree_snd_eq_breadth]
  exact breadth_T_three_sub_T_neg_two

/-- Value.  The constant `-1` is monic of degree `0`: the top coefficient has to be a unit, not
necessarily `1`. -/
theorem monicAndDegree_C_neg_one :
    (monicAndDegree (C (-1) : ℤ[T;T⁻¹])).1 ∧ (monicAndDegree (C (-1) : ℤ[T;T⁻¹])).2 = 0 := by
  have h := monicAndDegree_C_mul_T (R := ℤ) (a := -1) (by norm_num) 0
  rw [T_zero, mul_one] at h
  exact ⟨h.1.mpr (by norm_num), h.2⟩

/-- The coefficients of `T³ + 2` over `ℕ`. -/
theorem coeff_T_three_add_two (n : ℤ) : (T 3 + C 2 : ℕ[T;T⁻¹]).coeff n =
    if n = 3 then 1 else if n = 0 then 2 else 0 := by
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, T_apply, C_apply]
  split_ifs <;> omega

/-- Example over a semiring that is not a ring.  Over `ℕ` the polynomial `T³ + 2` is monic of
degree `3`. -/
theorem monicAndDegree_T_three_add_two :
    (monicAndDegree (T 3 + C 2 : ℕ[T;T⁻¹])).1 ∧
      (monicAndDegree (T 3 + C 2 : ℕ[T;T⁻¹])).2 = 3 := by
  have h := monicAndDegree_of_coeff (f := (T 3 + C 2 : ℕ[T;T⁻¹])) (r := 0) (s := 3)
    (by rw [coeff_T_three_add_two]; norm_num) (by rw [coeff_T_three_add_two]; norm_num)
    (fun n hn => by rw [coeff_T_three_add_two] at hn; split_ifs at hn <;> omega)
  refine ⟨h.1.mpr ?_, by simpa using h.2⟩
  rw [coeff_T_three_add_two]
  norm_num

/-- The coefficients of `2 T³ + 1` over `ℕ`. -/
theorem coeff_two_T_three_add_one (n : ℤ) : (C 2 * T 3 + 1 : ℕ[T;T⁻¹]).coeff n =
    if n = 3 then 2 else if n = 0 then 1 else 0 := by
  rw [← T_zero]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, T_apply]
  split_ifs <;> omega

/-- Non-example over `ℕ`.  The polynomial `2 T³ + 1` has degree `3` and is not monic: its top
coefficient `2` is not a unit of `ℕ`, although its bottom coefficient is `1`. -/
theorem monicAndDegree_two_T_three_add_one :
    ¬ (monicAndDegree (C 2 * T 3 + 1 : ℕ[T;T⁻¹])).1 ∧
      (monicAndDegree (C 2 * T 3 + 1 : ℕ[T;T⁻¹])).2 = 3 := by
  have h := monicAndDegree_of_coeff (f := (C 2 * T 3 + 1 : ℕ[T;T⁻¹])) (r := 0) (s := 3)
    (by rw [coeff_two_T_three_add_one]; norm_num) (by rw [coeff_two_T_three_add_one]; norm_num)
    (fun n hn => by rw [coeff_two_T_three_add_one] at hn; split_ifs at hn <;> omega)
  refine ⟨fun hm => ?_, by simpa using h.2⟩
  have hu := h.1.mp hm
  rw [coeff_two_T_three_add_one, Nat.isUnit_iff] at hu
  norm_num at hu

end Examples

section Properties

variable {R : Type*} [CommSemiring R]

/-! ### First properties -/

/-- Property.  Multiplying by the unit `Tᵏ` changes neither component. -/
theorem monicAndDegree_mul_T (f : R[T;T⁻¹]) (k : ℤ) :
    ((monicAndDegree (f * T k)).1 ↔ (monicAndDegree f).1) ∧
      (monicAndDegree (f * T k)).2 = (monicAndDegree f).2 := by
  simp only [monicAndDegree_fst_iff_isMonic, monicAndDegree_snd_eq_breadth]
  exact ⟨isMonic_mul_T_iff f k, breadth_mul_T f k⟩

/-- Property.  Multiplying by a unit constant changes neither component. -/
theorem monicAndDegree_C_mul_of_isUnit {u : R} (hu : IsUnit u) (f : R[T;T⁻¹]) :
    ((monicAndDegree (C u * f)).1 ↔ (monicAndDegree f).1) ∧
      (monicAndDegree (C u * f)).2 = (monicAndDegree f).2 := by
  simp only [monicAndDegree_fst_iff_isMonic, monicAndDegree_snd_eq_breadth]
  exact ⟨isMonic_C_mul_iff_of_isUnit hu f, breadth_C_mul_of_isUnit hu f⟩

/-- Property.  The degree is symmetric under `T ↦ T⁻¹`; being monic is not, by
`monicAndDegree_two_add_T`. -/
theorem monicAndDegree_snd_invert (f : R[T;T⁻¹]) :
    (monicAndDegree (invert f)).2 = (monicAndDegree f).2 := by
  simp only [monicAndDegree_snd_eq_breadth]
  exact breadth_invert f

open Polynomial in
/-- Link with Mathlib's polynomials.  A nonzero polynomial of `R[X]`, read as a Laurent
polynomial, is monic exactly when its leading coefficient is a unit, and its degree is its
degree as a polynomial minus the order to which `X` divides it. -/
theorem monicAndDegree_toLaurent {p : R[X]} (hp : p ≠ 0) :
    ((monicAndDegree (toLaurent p)).1 ↔ IsUnit p.leadingCoeff) ∧
      (monicAndDegree (toLaurent p)).2 = ((p.natDegree - p.natTrailingDegree : ℕ) : WithBot ℕ) := by
  simp only [monicAndDegree_fst_iff_isMonic, monicAndDegree_snd_eq_breadth]
  exact ⟨isMonic_toLaurent_iff hp, breadth_toLaurent hp⟩

open Polynomial in
/-- Property.  The product of two monic Laurent polynomials is monic. -/
theorem monicAndDegree_fst_mul {f g : R[T;T⁻¹]} (hf : (monicAndDegree f).1)
    (hg : (monicAndDegree g).1) : (monicAndDegree (f * g)).1 := by
  rw [monicAndDegree_fst_iff_isMonic] at hf hg ⊢
  have hR : Nontrivial R := by
    by_contra hR
    rw [not_nontrivial_iff_subsingleton] at hR
    exact (monicAndDegree_of_subsingleton f).1 ((monicAndDegree_fst_iff_isMonic f).2 hf)
  obtain ⟨n, p, hp⟩ := exists_T_pow f
  obtain ⟨m, q, hq⟩ := exists_T_pow g
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [← isMonic_mul_T_iff f n, ← hp, map_zero] at hf
    exact not_isMonic_zero hf
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [← isMonic_mul_T_iff g m, ← hq, map_zero] at hg
    exact not_isMonic_zero hg
  rw [← isMonic_mul_T_iff f n, ← hp, isMonic_toLaurent_iff hp0] at hf
  rw [← isMonic_mul_T_iff g m, ← hq, isMonic_toLaurent_iff hq0] at hg
  have hlc : p.leadingCoeff * q.leadingCoeff ≠ 0 := (hf.mul hg).ne_zero
  have hpq : toLaurent (p * q) = f * g * T ((n : ℤ) + m) := by
    rw [map_mul, hp, hq, T_add]
    ring
  rw [← isMonic_mul_T_iff (f * g) ((n : ℤ) + m), ← hpq,
    isMonic_toLaurent_iff (fun h0 => hlc (by rw [← leadingCoeff_mul' hlc, h0, leadingCoeff_zero])),
    leadingCoeff_mul' hlc]
  exact hf.mul hg

end Properties

section Domain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Property.  Over a domain, Laurent polynomials that differ by a unit of `R[T;T⁻¹]` are monic
together and have the same degree, so both notions are defined for polynomials known only up to
units, such as Alexander polynomials. -/
theorem monicAndDegree_of_associated {f g : R[T;T⁻¹]} (h : Associated f g) :
    ((monicAndDegree f).1 ↔ (monicAndDegree g).1) ∧
      (monicAndDegree f).2 = (monicAndDegree g).2 := by
  simp only [monicAndDegree_fst_iff_isMonic, monicAndDegree_snd_eq_breadth]
  exact ⟨isMonic_iff_of_associated h, breadth_eq_of_associated h⟩

open Polynomial in
/-- Property.  Over a domain the degree of a product is the sum of the degrees; with the zero
polynomial both sides are `⊥`. -/
theorem monicAndDegree_snd_mul (f g : R[T;T⁻¹]) :
    (monicAndDegree (f * g)).2 = (monicAndDegree f).2 + (monicAndDegree g).2 := by
  simp only [monicAndDegree_snd_eq_breadth]
  by_cases hf : f = 0
  · rw [hf, zero_mul, breadth_zero, WithBot.bot_add]
  by_cases hg : g = 0
  · rw [hg, mul_zero, breadth_zero, WithBot.add_bot]
  obtain ⟨n, p, hp⟩ := exists_T_pow f
  obtain ⟨m, q, hq⟩ := exists_T_pow g
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at hp
    exact hf ((mul_eq_zero.mp hp.symm).resolve_right (isUnit_T n).ne_zero)
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [map_zero] at hq
    exact hg ((mul_eq_zero.mp hq.symm).resolve_right (isUnit_T m).ne_zero)
  have hpq : toLaurent (p * q) = f * g * T ((n : ℤ) + m) := by
    rw [map_mul, hp, hq, T_add]
    ring
  rw [← breadth_mul_T (f * g) ((n : ℤ) + m), ← hpq, ← breadth_mul_T f n, ← hp,
    ← breadth_mul_T g m, ← hq, breadth_toLaurent (mul_ne_zero hp0 hq0), breadth_toLaurent hp0,
    breadth_toLaurent hq0, natDegree_mul hp0 hq0, natTrailingDegree_mul hp0 hq0, ← Nat.cast_add]
  have h1 := natTrailingDegree_le_natDegree (p := p)
  have h2 := natTrailingDegree_le_natDegree (p := q)
  congr 1
  omega

end Domain

end LaurentPolynomial.MonicAndDegreeSanity
