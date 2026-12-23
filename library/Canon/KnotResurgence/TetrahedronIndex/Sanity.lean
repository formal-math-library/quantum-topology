/-
Tests of the tetrahedron index.
-/
import Canon.KnotResurgence.TetrahedronIndex
import Canon.Lemmas.Checks.TetrahedronProduct
import Canon.Lemmas.KnotResurgence.TetrahedronIdentities.Pentagon

/-!
# Tests: the tetrahedron index

The first coefficients of tetrahedron indices, the product that has them as coefficients, the two
recursions, duality, the quadratic and the pentagon identity, and the symmetry and translation law
of the symmetric form.
-/

noncomputable section

open Finset HahnSeries ThreeDIndex

namespace ThreeDIndex.TetrahedronIndexSanity

/-- `I(0, 0) = 1 - q - 2q² - ⋯`. -/
theorem coeff_tetrahedronIndex_zero_zero :
    (tetrahedronIndex 0 0).coeff 0 = 1 ∧ (tetrahedronIndex 0 0).coeff 1 = 0 ∧
      (tetrahedronIndex 0 0).coeff 2 = -1 ∧ (tetrahedronIndex 0 0).coeff 4 = -2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rw [coeff_tetrahedronIndex_eq_sum (N := 5) (by norm_num)]
    simp +decide [sum_range_succ, coeff_term, exponent, Finset.Nat.antidiagonal_succ,
      coeff_invPochhammer]

/-- `I(0, 1) = 1 - q² - ⋯`, `I(1, 0) = -q - ⋯` and `I(1, 1) = -q^(3/2) - ⋯`. -/
theorem coeff_tetrahedronIndex_values :
    (tetrahedronIndex 0 1).coeff 0 = 1 ∧ (tetrahedronIndex 0 1).coeff 2 = 0 ∧
      (tetrahedronIndex 1 0).coeff 0 = 0 ∧ (tetrahedronIndex 1 0).coeff 2 = -1 ∧
      (tetrahedronIndex 1 1).coeff 3 = -1 ∧ (tetrahedronIndex 0 (-1)).coeff 2 = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [coeff_tetrahedronIndex_eq_sum (N := 6) (by norm_num)]
    simp +decide [sum_range_succ, coeff_term, exponent, Finset.Nat.antidiagonal_succ,
      coeff_invPochhammer]

/-- Only whole powers of `q` occur in `I(0, 1)`. -/
theorem coeff_tetrahedronIndex_zero_one_odd : (tetrahedronIndex 0 1).coeff 1 = 0 := by
  rw [coeff_tetrahedronIndex_eq_sum (N := 5) (by norm_num)]
  simp +decide [sum_range_succ, coeff_term, exponent, Finset.Nat.antidiagonal_succ,
    coeff_invPochhammer]

/-- The two recursions. -/
theorem tetrahedronIndex_recursions (m e : ℤ) :
    single e (1 : ℤ) * tetrahedronIndex (m + 1) e +
        single (-m) (1 : ℤ) * tetrahedronIndex m (e + 1) = tetrahedronIndex m e ∧
      single e (1 : ℤ) * tetrahedronIndex (m - 1) e +
        single (-m) (1 : ℤ) * tetrahedronIndex m (e - 1) = tetrahedronIndex m e :=
  ⟨tetrahedronIndex_recursion m e, tetrahedronIndex_recursion' m e⟩

/-- Duality. -/
theorem tetrahedronIndex_duality (m e : ℤ) :
    tetrahedronIndex (-e) (-m) = tetrahedronIndex m e :=
  tetrahedronIndex_neg_swap m e

/-- **The product of Dimofte, Gaiotto and Gukov**: a series in `t` over the series in `ζ` is
`∑ e, I(m, e) ζ ^ e` exactly when it is the product over `r ≥ 0` of
`(1 - q ^ (r + 1 - m / 2) ζ⁻¹) / (1 - q ^ (r - m / 2) ζ)`. -/
theorem coeff_eq_coeff_tetrahedronIndex_iff (m : ℤ) (x : LaurentSeries (LaurentSeries ℤ)) :
    (∀ d e, (x.coeff d).coeff e = (tetrahedronIndex m e).coeff d) ↔
      ∀ d, ∀ᶠ N in Filter.atTop,
        (x * ∏ r ∈ range N, (1 - single (2 * r - m : ℤ) (single (1 : ℤ) (1 : ℤ)))).coeff d =
          (∏ r ∈ range N, (1 - single (2 * r + 2 - m : ℤ) (single (-1 : ℤ) (1 : ℤ)))).coeff d := by
  refine Iff.trans ⟨fun h => HahnSeries.ext (funext fun d => HahnSeries.ext (funext fun e =>
    h d e)), fun h d e => ?_⟩ Checks.TetrahedronProduct.eq_fugacityIndex_iff
  rw [h, Checks.TetrahedronProduct.coeff_fugacityIndex]

/-- **The quadratic identity**: the series `q ^ e I(m, e) I(m, e + c)` sum to `1` for `c = 0` and to
`0` otherwise. -/
theorem hsum_quadratic (m c : ℤ) :
    ∃ s : SummableFamily ℤ ℤ ℤ, (∀ e, s e = single (2 * e) (1 : ℤ) *
      (tetrahedronIndex m e * tetrahedronIndex m (e + c))) ∧ s.hsum = if c = 0 then 1 else 0 :=
  exists_family_quadratic m c

/-- **The pentagon identity**: a product of two indices is a sum of products of three. -/
theorem hsum_pentagon (m₁ m₂ e₁ e₂ : ℤ) :
    ∃ s : SummableFamily ℤ ℤ ℤ, (∀ e, s e = single (2 * e) (1 : ℤ) *
      (tetrahedronIndex m₁ (e₁ + e) * (tetrahedronIndex m₂ (e₂ + e) *
        tetrahedronIndex (m₁ + m₂) e))) ∧
      s.hsum = tetrahedronIndex (m₁ - e₂) e₁ * tetrahedronIndex (m₂ - e₁) e₂ :=
  exists_family_pentagon m₁ m₂ e₁ e₂

/-- The symmetric index is invariant under the permutations of its arguments, and adding `s` to
all three multiplies it by `(-q^(1/2))^(-s)`. -/
theorem symmetricIndex_laws (a b c s : ℤ) :
    symmetricIndex a b c = symmetricIndex b a c ∧ symmetricIndex a b c = symmetricIndex c b a ∧
      symmetricIndex (a + s) (b + s) (c + s) =
        single (-s) ((-s).negOnePow : ℤ) * symmetricIndex a b c :=
  ⟨symmetricIndex_comm_left a b c, symmetricIndex_rev a b c, symmetricIndex_add a b c s⟩

theorem coeff_symmetricIndex_zero :
    (symmetricIndex 0 0 0).coeff 0 = 1 ∧ (symmetricIndex 0 0 0).coeff 2 = -1 ∧
      (symmetricIndex 1 1 1).coeff (-1) = -1 := by
  have h := coeff_tetrahedronIndex_zero_zero
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [symmetricIndex, negVarPow, coeff_single_mul, h.1, h.2.2.1]

/-- `J(1, 0, 0)`, `J(0, 1, 0)` and `J(0, 0, 1)` all begin with `1`. -/
theorem coeff_symmetricIndex_unit :
    (symmetricIndex 1 0 0).coeff 0 = 1 ∧ (symmetricIndex 0 1 0).coeff 0 = 1 ∧
      (symmetricIndex 0 0 1).coeff 0 = 1 :=
  ⟨coeff_symmetricIndex_lowestExponent 1 0 0, coeff_symmetricIndex_lowestExponent 0 1 0,
    coeff_symmetricIndex_lowestExponent 0 0 1⟩

end ThreeDIndex.TetrahedronIndexSanity

end
