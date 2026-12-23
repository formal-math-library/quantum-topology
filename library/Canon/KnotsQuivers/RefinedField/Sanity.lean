/-
Tests for the field of refined invariants.
-/
import Canon.Homfly.SymmetricColoured
import Canon.KnotsQuivers.RefinedField
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Cardinal
import Mathlib.FieldTheory.RatFunc.Degree

/-!
# Tests for `ℚ(a, q, t)`

* the field is countable, its coefficients being rational;
* `a`, `q` and `t` are independent: different monomials in integer exponents differ;
* `t` is transcendental over `ℚ(a, q)`, has degree one and is not in the image of `ℚ(a, q)`;
* every element is a quotient of polynomials in `t` over `ℚ(a, q)`;
* the unknot coloured by the vector representation has the value `(a - a⁻¹) / (q - q⁻¹)`.
-/

noncomputable section

namespace KnotsQuivers.RefinedFieldSanity

open Homfly

/-- A monomial in the variables of `ℚ(a, q)` is one only when both exponents vanish. -/
theorem aq_monomial_eq_one {i j : ℤ}
    (h : (AQField.a : AQField) ^ i * (AQField.q : AQField) ^ j = 1) : i = 0 ∧ j = 0 := by
  obtain ⟨i₁, i₂, rfl⟩ : ∃ x y : ℕ, i = x - y :=
    ⟨i.toNat, (-i).toNat, (Int.toNat_sub_toNat_neg i).symm⟩
  obtain ⟨j₁, j₂, rfl⟩ : ∃ x y : ℕ, j = x - y :=
    ⟨j.toNat, (-j).toNat, (Int.toNat_sub_toNat_neg j).symm⟩
  rw [zpow_sub₀ AQField.a.ne_zero, zpow_sub₀ AQField.q.ne_zero, zpow_natCast, zpow_natCast,
    zpow_natCast, zpow_natCast, div_mul_div_comm,
    div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero _ AQField.a.ne_zero)
      (pow_ne_zero _ AQField.q.ne_zero))] at h
  have h' : (MvPolynomial.X 0 ^ i₁ * MvPolynomial.X 1 ^ j₁ : MvPolynomial (Fin 2) ℚ) =
      MvPolynomial.X 0 ^ i₂ * MvPolynomial.X 1 ^ j₂ :=
    IsFractionRing.injective _ AQField (by simpa [AQField.a, AQField.q, AQField.var] using h)
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
    MvPolynomial.monomial_mul, mul_one, MvPolynomial.monomial_left_inj one_ne_zero] at h'
  have h0 := DFunLike.congr_fun h' 0
  have h1 := DFunLike.congr_fun h' 1
  simp at h0 h1
  omega

/-- The monomials `a ^ i q ^ j t ^ l` are independent. -/
theorem monomial_eq_one {i j l : ℤ} (h : AQTField.a ^ i * AQTField.q ^ j * AQTField.t ^ l = 1) :
    i = 0 ∧ j = 0 ∧ l = 0 := by
  have hc : AQTField.a ^ i * AQTField.q ^ j =
      RatFunc.C ((AQField.a : AQField) ^ i * (AQField.q : AQField) ^ j) := by
    simp [AQTField.a, AQTField.q, AQTField.ofAQ, map_zpow₀]
  have hne : ((AQField.a : AQField) ^ i * (AQField.q : AQField) ^ j) ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ AQField.a.ne_zero) (zpow_ne_zero _ AQField.q.ne_zero)
  have hl : l = 0 := by
    have hdeg : ∀ m : ℕ, (AQTField.t ^ m).intDegree = (m : ℤ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have ht : (RatFunc.X : RatFunc AQField) ≠ 0 := RatFunc.X_ne_zero
        simp only [AQTField.t] at ih ⊢
        rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ ht) ht, ih, RatFunc.intDegree_X]
        push_cast
        ring
    have hd := congrArg RatFunc.intDegree h
    rw [hc, RatFunc.intDegree_mul ((map_ne_zero_iff _ RatFunc.C_injective).2 hne)
        (zpow_ne_zero l (show AQTField.t ≠ 0 from RatFunc.X_ne_zero)),
      RatFunc.intDegree_C, RatFunc.intDegree_one, zero_add] at hd
    rcases Int.eq_nat_or_neg l with ⟨m, rfl | rfl⟩
    · rw [zpow_natCast, hdeg] at hd
      exact_mod_cast hd
    · rw [zpow_neg, zpow_natCast, RatFunc.intDegree_inv, hdeg] at hd
      exact hd
  subst hl
  rw [zpow_zero, mul_one, hc, ← map_one RatFunc.C] at h
  obtain ⟨hi, hj⟩ := aq_monomial_eq_one (RatFunc.C_injective h)
  exact ⟨hi, hj, rfl⟩

/-- The coefficients are rational: the field is countable. -/
theorem countable : Countable AQTField := by
  have : Countable (MvPolynomial (Fin 2) ℚ) :=
    Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans (by simp))
  have : Countable AQField :=
    (IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin 2) ℚ))).countable
  have : Countable (Polynomial AQField) :=
    Cardinal.mk_le_aleph0_iff.1 (Polynomial.cardinalMk_le_max.trans (by simp))
  exact Function.Injective.countable (f := fun x : AQTField => (x.num, x.denom)) fun x y h => by
    obtain ⟨hn, hd⟩ : x.num = y.num ∧ x.denom = y.denom := Prod.ext_iff.1 h
    rw [← x.num_div_denom, ← y.num_div_denom, hn, hd]

/-- The variable `t` has degree one. -/
theorem intDegree_t : AQTField.t.intDegree = 1 :=
  RatFunc.intDegree_X

/-- Substituting `t` is the inclusion of polynomials in rational functions. -/
theorem eval₂_t (p : Polynomial AQField) :
    p.eval₂ AQTField.ofAQ AQTField.t = algebraMap (Polynomial AQField) (RatFunc AQField) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp [AQTField.ofAQ, AQTField.t, ← Polynomial.C_mul_X_pow_eq_monomial]

/-- No polynomial over `ℚ(a, q)` vanishes at `t`. -/
theorem transcendental_t (p : Polynomial AQField) (h : p.eval₂ AQTField.ofAQ AQTField.t = 0) :
    p = 0 :=
  RatFunc.algebraMap_injective AQField (((eval₂_t p).symm.trans h).trans (map_zero _).symm)

/-- The variable `t` is no element of `ℚ(a, q)`. -/
theorem t_not_mem_range : AQTField.t ∉ Set.range AQTField.ofAQ := by
  rintro ⟨c, hc⟩
  have h := congrArg RatFunc.intDegree hc
  rw [intDegree_t] at h
  simp [AQTField.ofAQ] at h

/-- The field is generated by `t` over `ℚ(a, q)`. -/
theorem exists_quotient (x : AQTField) : ∃ f g : Polynomial AQField,
    g.eval₂ AQTField.ofAQ AQTField.t ≠ 0 ∧
      x = f.eval₂ AQTField.ofAQ AQTField.t / g.eval₂ AQTField.ofAQ AQTField.t := by
  refine ⟨x.num, x.denom, ?_, ?_⟩
  · rw [eval₂_t]
    exact RatFunc.algebraMap_ne_zero x.denom_ne_zero
  · rw [eval₂_t, eval₂_t, RatFunc.num_div_denom]

/-- The variable `a` and the variable `q` are the images of those of `ℚ(a, q)`; their values at
two monomials of the trefoil differ. -/
theorem trefoil_monomials_ne :
    AQTField.a ^ (-2 : ℤ) * AQTField.q ^ (2 : ℤ) * AQTField.t ^ (-2 : ℤ) ≠
      AQTField.a ^ (-2 : ℤ) * AQTField.q ^ (-2 : ℤ) * AQTField.t ^ (0 : ℤ) := by
  intro h
  have hq : AQTField.q ≠ 0 := by simp [AQTField.q, AQTField.ofAQ]
  have ha : AQTField.a ≠ 0 := by simp [AQTField.a, AQTField.ofAQ]
  have hq' : AQTField.a ^ (0 : ℤ) * AQTField.q ^ (4 : ℤ) * AQTField.t ^ (-2 : ℤ) = 1 := by
    rw [zpow_zero, one_mul, show (4 : ℤ) = 2 + 2 from rfl, zpow_add₀ hq]
    rw [zpow_zero, mul_one, mul_assoc] at h
    rw [mul_assoc, mul_left_cancel₀ (zpow_ne_zero _ ha) h, ← zpow_add₀ hq]
    norm_num
  exact absurd (monomial_eq_one hq').2.1 (by norm_num)

/-- The unreduced invariant of the unknot for the vector representation is
`(a - a⁻¹) / (q - q⁻¹)`. -/
theorem unknot_value :
    AQTField.ofAQ (symmetricUnknotValue 1) =
      (AQTField.a - AQTField.a⁻¹) / (AQTField.q - AQTField.q⁻¹) := by
  simp [symmetricUnknotValue, AQTField.a, AQTField.q, map_div₀]

end KnotsQuivers.RefinedFieldSanity

end
