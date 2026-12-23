import Canon.Algebra.Polynomial.Gcd
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

noncomputable section

open Polynomial

namespace PolynomialGcdSanity

variable {F : Type*} [Field F] [DecidableEq F]

private lemma monic_X_add_one {K : Type*} [Field K] : (X + 1 : K[X]).Monic := by
  simpa using monic_X_add_C (1 : K)

private lemma monic_X_sub_one {K : Type*} [Field K] : (X - 1 : K[X]).Monic := by
  simpa using monic_X_sub_C (1 : K)

/-- The monic associate of `2X + 2` over `ℚ` is `X + 1`.
Catalogue: nt-def-monic-associate. -/
theorem normalize_two_X_add_two : normalize (2 * X + 2 : ℚ[X]) = X + 1 := by
  have e : (2 * X + 2 : ℚ[X]) = C 2 * (X + 1) := by rw [map_ofNat]; ring
  rw [e]
  exact (normalize_eq_normalize ((C_mul_dvd two_ne_zero).mpr dvd_rfl) (dvd_mul_left _ _)).trans
    monic_X_add_one.normalize_eq_self

/-- `gcd(g, 0)` is the monic associate of `g`, and `lc(g) · gcd(g, 0) = g`.
Catalogue: nt-not-gcd-notation. -/
theorem gcd_zero_right_eq (g : F[X]) :
    gcd g 0 = normalize g ∧ C g.leadingCoeff * gcd g 0 = g := by
  refine ⟨gcd_zero_right g, ?_⟩
  rw [gcd_zero_right]
  by_cases hg : g = 0
  · simp [hg]
  rw [normalize_apply, coe_normUnit_of_ne_zero hg, mul_left_comm, ← C_mul,
    mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hg), C_1, mul_one]

omit [DecidableEq F] in
/-- `X` and `X − 1` are relatively prime over any field: `1 · X + (−1)(X − 1) = 1`, and their
only common divisors are units.
Catalogue: nt-def-coprime-polynomials. -/
theorem isCoprime_X_X_sub_one : IsCoprime (X : F[X]) (X - 1) ∧ IsRelPrime (X : F[X]) (X - 1) := by
  have h : IsCoprime (X : F[X]) (X - 1) := ⟨1, -1, by ring⟩
  exact ⟨h, h.isRelPrime⟩

/-- The content of `2X + 4 ∈ ℤ[X]` is `2`.
Catalogue: nt-def-content-of-a-polynomial. -/
theorem content_two_X_add_four : (2 * X + 4 : ℤ[X]).content = 2 := by
  have e : (2 * X + 4 : ℤ[X]) = C 2 * (X + C 2) := by rw [map_ofNat]; ring
  rw [e, content_C_mul, (monic_X_add_C (2 : ℤ)).isPrimitive.content_eq_one, mul_one,
    Int.normalize_of_nonneg (by norm_num)]

/-- `X + 1 ∈ ℤ[X]` is primitive; `2X + 2` is not, and its content is `2`.
Catalogue: nt-def-primitive-polynomial. -/
theorem isPrimitive_test :
    (X + 1 : ℤ[X]).IsPrimitive ∧ ¬ (2 * X + 2 : ℤ[X]).IsPrimitive ∧
      (2 * X + 2 : ℤ[X]).content = 2 := by
  have e : (2 * X + 2 : ℤ[X]) = C 2 * (X + C 1) := by rw [map_ofNat, map_one]; ring
  refine ⟨by simpa using (monic_X_add_C (1 : ℤ)).isPrimitive, fun hp => ?_, ?_⟩
  · have h2 := hp 2 ⟨X + C 1, e⟩
    rcases Int.isUnit_iff.mp h2 with h | h <;> norm_num at h
  · rw [e, content_C_mul, (monic_X_add_C (1 : ℤ)).isPrimitive.content_eq_one, mul_one,
      Int.normalize_of_nonneg (by norm_num)]

/-- `X² + 1` is irreducible, and not reducible, over `ℝ`.
Catalogue: nt-def-irreducible-polynomial. -/
theorem irreducible_X_sq_add_one_real :
    Irreducible (X ^ 2 + 1 : ℝ[X]) ∧ ¬ IsReducible (X ^ 2 + 1 : ℝ[X]) := by
  have hirr : Irreducible (X ^ 2 + 1 : ℝ[X]) := by
    refine irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx => ?_
    · have : (X ^ 2 + 1 : ℝ[X]).natDegree = 2 := by compute_degree!
      rw [this]; decide
    · simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_one] at hx
      nlinarith [sq_nonneg x]
  exact ⟨hirr, fun h => h.2 hirr⟩

/-- `X² + 1` is reducible over `ℂ` (it has the root `i`, so it is not irreducible).
Catalogue: nt-def-irreducible-polynomial. -/
theorem isReducible_X_sq_add_one_complex : IsReducible (X ^ 2 + 1 : ℂ[X]) := by
  have hd : (X ^ 2 + 1 : ℂ[X]).natDegree = 2 := by compute_degree!
  refine ⟨natDegree_pos_iff_degree_pos.mp (by omega), fun hirr => ?_⟩
  have hroot : (X ^ 2 + 1 : ℂ[X]).IsRoot Complex.I := by simp [Complex.I_sq]
  have h1 : (X ^ 2 + 1 : ℂ[X]).natDegree = 1 :=
    natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root hirr hroot)
  omega

omit [DecidableEq F] in
/-- No constant polynomial (in particular neither `0` nor a unit) is reducible.
Catalogue: nt-def-irreducible-polynomial. -/
theorem not_isReducible_C (a : F) : ¬ IsReducible (C a) :=
  fun h => absurd h.1 (not_lt.mpr degree_C_le)

/-- `X² + Y²` over `ℚ` is not absolutely irreducible: over `ℂ` it is `(X + iY)(X − iY)`.
Catalogue: nt-def-absolutely-irreducible-polynomial. -/
theorem not_isAbsolutelyIrreducible_X_sq_add_Y_sq :
    ¬ (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 :
        MvPolynomial (Fin 2) ℚ).IsAbsolutelyIrreducible := by
  intro h
  have hC := h ℂ
  simp only [map_add, map_pow, MvPolynomial.map_X] at hC
  have hI : (MvPolynomial.C Complex.I : MvPolynomial (Fin 2) ℂ) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have e : (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) =
      (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1) *
        (MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1) := by
    linear_combination (MvPolynomial.X 1) ^ 2 * hI
  rcases hC.isUnit_or_isUnit e with hu | hu <;>
  · have := hu.map (MvPolynomial.eval (0 : Fin 2 → ℂ))
    simp at this

/-- Every variable `Xᵢ` is absolutely irreducible.
Catalogue: nt-def-absolutely-irreducible-polynomial. -/
theorem isAbsolutelyIrreducible_X {σ : Type*} {k : Type*} [Field k] (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ k).IsAbsolutelyIrreducible := fun K _ _ => by
  rw [MvPolynomial.map_X]
  exact MvPolynomial.X_prime.irreducible

/-- An absolutely irreducible polynomial is irreducible over its field of definition.
Catalogue: nt-def-absolutely-irreducible-polynomial. -/
theorem IsAbsolutelyIrreducible.irreducible {σ : Type*} {k : Type*} [Field k]
    {f : MvPolynomial σ k} (hf : f.IsAbsolutelyIrreducible) : Irreducible f := by
  simpa [Algebra.algebraMap_self, MvPolynomial.map_id] using hf k

/-- Shoup's gcd predicate holds exactly of Mathlib's normalised `gcd g h`.
Catalogue: nt-def-greatest-common-divisor-of-polynomials. -/
theorem isMonicGcd_iff_eq_gcd {d g h : F[X]} : IsMonicGcd d g h ↔ d = gcd g h := by
  simp only [IsMonicGcd, IsGreatestCommonDivisor, IsCommonDivisor]
  constructor
  · rintro ⟨hd, ⟨hdg, hdh⟩, hmax⟩
    have hn : normalize d = d := by
      rcases hd with hd | rfl
      · exact hd.normalize_eq_self
      · exact normalize_zero
    rw [← hn, ← normalize_gcd g h]
    exact normalize_eq_normalize (dvd_gcd hdg hdh) (hmax _ ⟨gcd_dvd_left g h, gcd_dvd_right g h⟩)
  · rintro rfl
    refine ⟨?_, ⟨gcd_dvd_left g h, gcd_dvd_right g h⟩, fun e he => dvd_gcd he.1 he.2⟩
    by_cases h0 : gcd g h = 0
    · exact Or.inr h0
    · exact Or.inl (normalize_gcd g h ▸ monic_normalize h0)

/-- `2X` is a common divisor of `X` and `0` in `ℚ[X]` divisible by every common divisor, but it
is not monic, so it is not *the* greatest common divisor; `0` is the gcd of `0` and `0`.
Catalogue: nt-def-greatest-common-divisor-of-polynomials. -/
theorem isMonicGcd_non_instance :
    ¬ IsMonicGcd (C 2 * X : ℚ[X]) X 0 ∧ IsMonicGcd (0 : ℚ[X]) 0 0 := by
  refine ⟨fun h => ?_, isMonicGcd_iff_eq_gcd.mpr (by rw [gcd_zero_left, normalize_zero])⟩
  rw [isMonicGcd_iff_eq_gcd, gcd_zero_right, monic_X.normalize_eq_self] at h
  have := congrArg (coeff · 1) h
  norm_num [coeff_C_mul] at this

/-- Euclid's algorithm returns the (monic or zero) greatest common divisor `gcd g h`.
Catalogue: nt-con-euclidean-algorithm-polynomial-version. -/
theorem euclidGcd_eq_gcd (g h : F[X]) : euclidGcd g h = gcd g h := by
  have h1 : EuclideanDomain.gcd h g ∣ gcd g h :=
    dvd_gcd (EuclideanDomain.gcd_dvd_right h g) (EuclideanDomain.gcd_dvd_left h g)
  have h2 : gcd g h ∣ EuclideanDomain.gcd h g :=
    EuclideanDomain.dvd_gcd (gcd_dvd_right g h) (gcd_dvd_left g h)
  have e : euclidGcd g h = normalize (EuclideanDomain.gcd h g) := by
    by_cases hr : EuclideanDomain.gcd h g = 0
    · simp [euclidGcd, hr]
    · rw [normalize_apply, coe_normUnit_of_ne_zero hr, mul_comm]; rfl
  rw [e, ← normalize_gcd g h]
  exact normalize_eq_normalize h1 h2

/-- On `g = X² − 1`, `h = X − 1` over `ℚ`, Euclid's algorithm outputs `X − 1`.
Catalogue: nt-con-euclidean-algorithm-polynomial-version. -/
theorem euclidGcd_test : euclidGcd (X ^ 2 - 1 : ℚ[X]) (X - 1) = X - 1 := by
  have hmod : (X ^ 2 - 1 : ℚ[X]) % (X - 1) = 0 :=
    EuclideanDomain.mod_eq_zero.mpr ⟨X + 1, by ring⟩
  rw [euclidGcd, EuclideanDomain.gcd_val, hmod, EuclideanDomain.gcd_zero_left,
    monic_X_sub_one.leadingCoeff, inv_one, C_1, one_mul]

/-- On the non-monic input `g = 2X`, `h = 0`, Euclid's algorithm outputs the monic `X`.
Catalogue: nt-con-euclidean-algorithm-polynomial-version. -/
theorem euclidGcd_two_X_zero : euclidGcd (C 2 * X : ℚ[X]) 0 = X := by
  rw [euclidGcd, EuclideanDomain.gcd_zero_left, leadingCoeff_C_mul_X, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ two_ne_zero, C_1, one_mul]

/-- The extended algorithm's output `(d, s, t)` satisfies `g s + h t = d`.
Catalogue: nt-con-extended-euclidean-algorithm-polynomial-version. -/
theorem extendedEuclid_bezout (g h : F[X]) :
    g * (extendedEuclid g h).2.1 + h * (extendedEuclid g h).2.2 = (extendedEuclid g h).1 := by
  simp only [extendedEuclid, EuclideanDomain.xgcdAux_val, EuclideanDomain.xgcd_val]
  rw [EuclideanDomain.gcd_eq_gcd_ab h g]
  ring

/-- The first output of the extended algorithm is the output `gcd(g, h)` of Euclid's algorithm.
Catalogue: nt-con-extended-euclidean-algorithm-polynomial-version. -/
theorem extendedEuclid_fst (g h : F[X]) : (extendedEuclid g h).1 = gcd g h := by
  rw [← euclidGcd_eq_gcd]
  simp only [extendedEuclid, euclidGcd, EuclideanDomain.xgcdAux_fst]

/-- On `g = X² − 1`, `h = X − 1` over `ℚ`, the extended algorithm outputs
`(d, s, t) = (X − 1, 0, 1)`.
Catalogue: nt-con-extended-euclidean-algorithm-polynomial-version. -/
theorem extendedEuclid_test :
    extendedEuclid (X ^ 2 - 1 : ℚ[X]) (X - 1) = (X - 1, 0, 1) := by
  have hmod : (X ^ 2 - 1 : ℚ[X]) % (X - 1) = 0 :=
    EuclideanDomain.mod_eq_zero.mpr ⟨X + 1, by ring⟩
  simp only [extendedEuclid]
  rw [EuclideanDomain.xgcdAux_rec monic_X_sub_one.ne_zero, hmod, EuclideanDomain.xgcd_zero_left]
  simp [monic_X_sub_one.leadingCoeff]

end PolynomialGcdSanity
