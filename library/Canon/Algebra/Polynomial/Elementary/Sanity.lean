import Canon.Algebra.Polynomial.Elementary
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Tactic.ComputeDegree
import Canon.Aliases.RingB

noncomputable section

open Polynomial

namespace PolynomialElementarySanity

/-- In `ℤ[X]`, `3 + X²` and `1 + 2X − X³` are distinct and their sum is `4 + 2X + X² − X³`.
Catalogue: nt-def-polynomial-ring. -/
theorem polynomial_example_7_28 :
    (3 + X ^ 2 : ℤ[X]) ≠ 1 + 2 * X - X ^ 3 ∧
      (3 + X ^ 2 : ℤ[X]) + (1 + 2 * X - X ^ 3) = 4 + 2 * X + X ^ 2 - X ^ 3 := by
  refine ⟨fun h => ?_, by ring⟩
  have := congrArg (eval 0) h
  norm_num at this

/-- `g = 3 + X² ∈ ℤ[X]` has degree `2`, leading coefficient `1`, is monic, has constant term `3`;
the zero polynomial has degree `⊥` (Shoup's `−∞`) and leading coefficient `0`.
Catalogue: nt-def-degree-of-a-polynomial. -/
theorem degree_example :
    (3 + X ^ 2 : ℤ[X]).degree = 2 ∧ (3 + X ^ 2 : ℤ[X]).leadingCoeff = 1 ∧
      (3 + X ^ 2 : ℤ[X]).Monic ∧ (3 + X ^ 2 : ℤ[X]).coeff 0 = 3 ∧
      (0 : ℤ[X]).degree = ⊥ ∧ (0 : ℤ[X]).leadingCoeff = 0 := by
  have e : (3 + X ^ 2 : ℤ[X]) = X ^ 2 + C 3 := by rw [add_comm, map_ofNat C 3]
  have hm : (3 + X ^ 2 : ℤ[X]).Monic := e ▸ monic_X_pow_add_C 3 two_ne_zero
  exact ⟨by compute_degree!, hm.leadingCoeff, hm, by simp, degree_zero, leadingCoeff_zero⟩

/-- `1` is a root of `2X³ − 2X² + X − 1 ∈ ℤ[X]` (Shoup, Example 7.30).
Catalogue: nt-def-root-of-a-polynomial. -/
theorem isRoot_example_7_30 : (2 * X ^ 3 - 2 * X ^ 2 + X - 1 : ℤ[X]).IsRoot 1 := by
  norm_num [IsRoot.def]

/-- `R[α₁, …, αₙ₊₁]` contains every `αᵢ`, equals `R[α₁, …, αₙ][αₙ₊₁]`, and is the image of
evaluation `R[X₁, …, Xₙ₊₁] → E` at `(α₁, …, αₙ₊₁)`.
Catalogue: nt-def-subalgebra-generated-by-a-finite-set-of-elements. -/
theorem adjoin_fin_succ {R E : Type*} [CommRing R] [CommRing E] [Algebra R E] {n : ℕ}
    (α : Fin (n + 1) → E) :
    (∀ i, α i ∈ Algebra.adjoin R (Set.range α)) ∧
      Algebra.adjoin R (Set.range α) =
        (Algebra.adjoin (Algebra.adjoin R (Set.range (Fin.init α))) {α (Fin.last n)}).restrictScalars
          R ∧
      Algebra.adjoin R (Set.range α) = (MvPolynomial.aeval α).range := by
  refine ⟨fun i => Algebra.subset_adjoin ⟨i, rfl⟩, ?_, Algebra.adjoin_range_eq_range_aeval R α⟩
  conv_lhs => rw [← Fin.snoc_init_self α, Fin.range_snoc, ← Set.union_singleton]
  exact Algebra.adjoin_union_eq_adjoin_adjoin R _ _

/-- In `E = R[X]/(f)`, `ξ = [X]_f` is a root of `f`: `f(ξ) = 0`.
Catalogue: nt-con-quotient-ring-construction-of-a-root-adjunction. -/
theorem aeval_root_self {R : Type*} [CommRing R] (f : R[X]) :
    aeval (AdjoinRoot.root f) f = 0 := by
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

/-- For `g ≠ 0`, `m_x(g)` is Mathlib's `rootMultiplicity x g`.
Catalogue: nt-def-multiplicity-of-a-root-of-a-polynomial. -/
theorem rootEMultiplicity_eq_rootMultiplicity {R : Type*} [CommRing R] {g : R[X]} (hg : g ≠ 0)
    (x : R) : rootEMultiplicity x g = rootMultiplicity x g := by
  classical
  rw [rootMultiplicity_eq_multiplicity, if_neg hg, rootEMultiplicity,
    (finiteMultiplicity_X_sub_C x hg).emultiplicity_eq_multiplicity]

/-- `m_x(0) = ∞`: the zero polynomial has every `x` as a root of infinite multiplicity.
Catalogue: nt-def-multiplicity-of-a-root-of-a-polynomial. -/
theorem rootEMultiplicity_zero {R : Type*} [CommRing R] (x : R) :
    rootEMultiplicity x (0 : R[X]) = ⊤ :=
  emultiplicity_zero _

/-- `m_1(2X³ − 2X² + X − 1) = 1`, since `2X³ − 2X² + X − 1 = (X − 1)(2X² + 1)` and
`2X² + 1` does not vanish at `1`.
Catalogue: nt-def-multiplicity-of-a-root-of-a-polynomial. -/
theorem rootEMultiplicity_example :
    rootEMultiplicity (1 : ℤ) (2 * X ^ 3 - 2 * X ^ 2 + X - 1) = 1 := by
  have e : (2 * X ^ 3 - 2 * X ^ 2 + X - 1 : ℤ[X]) = (X - C 1) * (2 * X ^ 2 + 1) := by
    rw [map_one]; ring
  have h2 : (2 * X ^ 2 + 1 : ℤ[X]) ≠ 0 := fun h => by
    have := congrArg (eval 0) h
    norm_num at this
  have hne : (X - C 1) * (2 * X ^ 2 + 1 : ℤ[X]) ≠ 0 := mul_ne_zero (X_sub_C_ne_zero 1) h2
  rw [e, rootEMultiplicity_eq_rootMultiplicity hne, rootMultiplicity_mul hne,
    rootMultiplicity_X_sub_C_self, rootMultiplicity_eq_zero (by norm_num [IsRoot.def])]
  rfl

/-- `m_0(X²) = 2`.
Catalogue: nt-def-multiplicity-of-a-root-of-a-polynomial. -/
theorem rootEMultiplicity_X_sq : rootEMultiplicity (0 : ℤ) (X ^ 2) = 2 := by
  have h : (X ^ 2 : ℤ[X]) = (X - C 0) ^ 2 := by simp
  rw [h, rootEMultiplicity_eq_rootMultiplicity (pow_ne_zero _ (X_sub_C_ne_zero 0)),
    rootMultiplicity_X_sub_C_pow]
  rfl

/-- `1` is a simple root of `2X³ − 2X² + X − 1`.
Catalogue: nt-def-multiplicity-of-a-root-of-a-polynomial. -/
theorem isSimpleRoot_example : IsSimpleRoot (2 * X ^ 3 - 2 * X ^ 2 + X - 1 : ℤ[X]) 1 :=
  rootEMultiplicity_example

/-- `0` is a root of `X²` but not a simple root.
Catalogue: nt-def-multiplicity-of-a-root-of-a-polynomial. -/
theorem not_isSimpleRoot_X_sq : (X ^ 2 : ℤ[X]).IsRoot 0 ∧ ¬IsSimpleRoot (X ^ 2 : ℤ[X]) 0 := by
  refine ⟨by simp, fun h => ?_⟩
  rw [IsSimpleRoot, rootEMultiplicity_X_sq] at h
  exact absurd h (by exact_mod_cast (by decide : (2 : ℕ) ≠ 1))

/-- `0` is a multiple root of `X²`; `1` is not a multiple root of `2X³ − 2X² + X − 1`.
Catalogue: nt-def-multiplicity-of-a-root-of-a-polynomial. -/
theorem isMultipleRoot_examples :
    IsMultipleRoot (X ^ 2 : ℤ[X]) 0 ∧ ¬IsMultipleRoot (2 * X ^ 3 - 2 * X ^ 2 + X - 1 : ℤ[X]) 1 := by
  refine ⟨?_, fun h => ?_⟩
  · rw [IsMultipleRoot, rootEMultiplicity_X_sq]
    exact_mod_cast (by decide : (1 : ℕ) < 2)
  · rw [IsMultipleRoot, rootEMultiplicity_example] at h
    exact lt_irrefl _ h

/-- Every `x` is a multiple root of the zero polynomial (`m_x(0) = ∞ > 1`).
Catalogue: nt-def-multiplicity-of-a-root-of-a-polynomial. -/
theorem isMultipleRoot_zero {R : Type*} [CommRing R] (x : R) : IsMultipleRoot (0 : R[X]) x := by
  rw [IsMultipleRoot, rootEMultiplicity_zero]
  exact ENat.one_lt_top

open Complex.QuotientModel in
/-- `i² = −1` in `ℝ[X]/(X² + 1)`.
Catalogue: nt-def-construction-of-the-complex-numbers-as-a-quotient-ring. -/
theorem quotientModel_I_sq : (I : Complex.QuotientModel) ^ 2 = -1 := by
  have h0 := AdjoinRoot.eval₂_root (X ^ 2 + 1 : ℝ[X])
  simp only [eval₂_add, eval₂_X_pow, eval₂_one] at h0
  exact eq_neg_of_add_eq_zero_left h0

open Complex.QuotientModel in
/-- The comparison `ℝ[X]/(X² + 1) ≅ ℂ` sends `i = [X]` to `Complex.I`.
Catalogue: nt-def-construction-of-the-complex-numbers-as-a-quotient-ring. -/
theorem equivComplex_I : equivComplex I = Complex.I := by
  simp [equivComplex, I]

open Complex.QuotientModel in
/-- Every element of `ℝ[X]/(X² + 1)` is `a + b i` with `a, b ∈ ℝ`.
Catalogue: nt-def-construction-of-the-complex-numbers-as-a-quotient-ring. -/
theorem quotientModel_exists_eq (z : Complex.QuotientModel) :
    ∃ a b : ℝ, z = algebraMap ℝ Complex.QuotientModel a + b • I := by
  refine ⟨(equivComplex z).re, (equivComplex z).im, equivComplex.injective ?_⟩
  rw [map_add, map_smul, AlgEquiv.commutes, equivComplex_I, Complex.coe_algebraMap,
    Complex.real_smul, Complex.re_add_im]

open Complex.QuotientModel in
/-- Conjugation sends `i` to `−i` (Shoup, Example 7.57).
Catalogue: nt-def-complex-conjugation-2. -/
theorem conj_I : conj I = -I := by
  simp [conj, I]

open Complex.QuotientModel in
/-- Under `ℝ[X]/(X² + 1) ≅ ℂ`, conjugation is Mathlib's complex conjugation `starRingEnd ℂ`.
Catalogue: nt-def-complex-conjugation-2. -/
theorem equivComplex_conj (z : Complex.QuotientModel) :
    equivComplex (conj z) = starRingEnd ℂ (equivComplex z) := by
  obtain ⟨a, b, rfl⟩ := quotientModel_exists_eq z
  simp only [map_add, map_smul, AlgEquiv.commutes, conj_I, map_neg, equivComplex_I,
    Complex.coe_algebraMap, Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, smul_neg]

end PolynomialElementarySanity

namespace AliasAgreement.RingB
open Polynomial

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: nt-def-polynomial-ring. -/
theorem polynomial_agreement (R : Type*) [CommRing R] :
    (∀ g : R[X], {i | g.coeff i ≠ 0}.Finite) ∧
      (∀ g h : R[X], g = h ↔ ∀ i, g.coeff i = h.coeff i) ∧
      (∀ (g h : R[X]) (i : ℕ), (g + h).coeff i = g.coeff i + h.coeff i ∧
        (g * h).coeff i = ∑ jk ∈ Finset.antidiagonal i, g.coeff jk.1 * h.coeff jk.2) ∧
      (∀ (c : R) (j i : ℕ), (C c * X ^ j : R[X]).coeff i = if i = j then c else 0) ∧
      (∀ c d : R, C (c + d) = C c + C d ∧ C (c * d) = C c * C d) ∧
      Function.Injective (C : R → R[X]) ∧
      ∀ g : R[X], g = ∑ i ∈ Finset.range (g.natDegree + 1), C (g.coeff i) * X ^ i := by
  first
  | exact Aliases.RingB.polynomial_agreement
      (R := R)
  | exact Aliases.RingB.polynomial_agreement
      (R := R) ..
  | (apply Aliases.RingB.polynomial_agreement <;> assumption)

end AliasAgreement.RingB
