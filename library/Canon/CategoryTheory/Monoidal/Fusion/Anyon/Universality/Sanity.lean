import Canon.CategoryTheory.Monoidal.Fusion.Anyon.Universality
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Tests of d-numbers

* A complex number with a power that is a nonzero integer is a d-number: the nonzero integers and
  `√2` for example.  So are products of d-numbers.
* `1 / 2` is none, since it is no algebraic integer, and neither is the algebraic integer `2 + i`.
* A nonzero algebraic integer is a d-number exactly if the ideal that it generates in the ring of
  algebraic integers is mapped to itself by all automorphisms.
* The automorphisms of `ℂ` in the definition can be replaced by those of the field of algebraic
  numbers.
-/

namespace ComplementaryLemmas.DNumber

/-- A complex number with a power that is a nonzero integer is a d-number. -/
theorem isDNumber_of_pow_eq {α : ℂ} {k : ℕ} {n : ℤ} (hk : k ≠ 0) (hn : n ≠ 0)
    (h : α ^ k = n) : IsDNumber α := by
  have h0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow hk] at h
    exact hn (by exact_mod_cast h.symm)
  have hi (σ : ℂ ≃ₐ[ℚ] ℂ) : (σ α) ^ k = α ^ k := by rw [← map_pow, h, map_intCast]
  refine ⟨.of_pow (Nat.pos_of_ne_zero hk) (h ▸ isIntegral_algebraMap (x := n)), h0, fun σ => ?_⟩
  constructor <;> refine .of_pow (Nat.pos_of_ne_zero hk) ?_ <;>
    rw [div_pow, hi, div_self (pow_ne_zero _ h0)] <;> exact isIntegral_one

/-- Nonzero integers are d-numbers. -/
theorem isDNumber_intCast {n : ℤ} (hn : n ≠ 0) : IsDNumber n :=
  isDNumber_of_pow_eq one_ne_zero hn (pow_one _)

/-- The square root of two is a d-number. -/
theorem isDNumber_sqrt_two : IsDNumber (√2 : ℝ) :=
  isDNumber_of_pow_eq two_ne_zero two_ne_zero (by norm_cast; simp)

/-- Products of d-numbers are d-numbers. -/
theorem isDNumber_mul {α β : ℂ} (ha : IsDNumber α) (hb : IsDNumber β) : IsDNumber (α * β) := by
  refine ⟨ha.1.mul hb.1, mul_ne_zero ha.2.1 hb.2.1, fun σ => ?_⟩
  rw [map_mul, mul_div_mul_comm, mul_div_mul_comm]
  exact ⟨(ha.2.2 σ).1.mul (hb.2.2 σ).1, (ha.2.2 σ).2.mul (hb.2.2 σ).2⟩

/-- A rational number that is an algebraic integer is an integer. -/
theorem exists_intCast_eq {q : ℚ} (h : IsIntegral ℤ (algebraMap ℚ ℂ q)) : ∃ n : ℤ, (n : ℚ) = q :=
  IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).1 h)

/-- One half is no d-number: it is no algebraic integer. -/
theorem not_isDNumber_half : ¬ IsDNumber (1 / 2) := by
  intro h
  obtain ⟨n, hn⟩ := exists_intCast_eq (q := 1 / 2) (by simpa using h.1)
  have : 2 * n = 1 := by
    have : (2 * n : ℚ) = 1 := by rw [hn]; norm_num
    exact_mod_cast this
  omega

/-- The algebraic integer `2 + i` is no d-number: complex conjugation moves the prime ideal that it
generates. -/
theorem not_isDNumber_two_add_I : ¬ IsDNumber (2 + Complex.I) := by
  intro h
  have h1 := h.2.2 (Complex.conjAe.restrictScalars ℚ)
  have e1 : (2 + Complex.I) ≠ 0 := h.2.1
  have e2 : (2 - Complex.I) ≠ 0 := fun e => by simpa using congrArg Complex.re e
  have e3 : Complex.conjAe.restrictScalars ℚ (2 + Complex.I) = 2 - Complex.I := by
    apply Complex.ext <;> simp
  have e4 : algebraMap ℚ ℂ (6 / 5) =
      (2 - Complex.I) / (2 + Complex.I) + (2 + Complex.I) / (2 - Complex.I) := by
    rw [div_add_div _ _ e1 e2, eq_div_iff (mul_ne_zero e1 e2), map_div₀]
    simp only [map_ofNat]
    linear_combination (-(16 / 5)) * Complex.I_sq
  rw [e3] at h1
  obtain ⟨n, hn⟩ := exists_intCast_eq (e4 ▸ h1.1.add h1.2)
  have : 5 * n = 6 := by
    have : (5 * n : ℚ) = 6 := by rw [hn]; norm_num
    exact_mod_cast this
  omega

/-- A nonzero algebraic integer is a d-number exactly if all automorphisms map the ideal that it
generates in the ring of algebraic integers to itself. -/
theorem isDNumber_iff_map_span {a : integralClosure ℤ ℂ} (ha : a ≠ 0) :
    IsDNumber a ↔ ∀ σ : ℂ ≃ₐ[ℚ] ℂ,
      (Ideal.span {a}).map (σ.restrictScalars ℤ).mapIntegralClosure = Ideal.span {a} := by
  have h0 : (a : ℂ) ≠ 0 := by simpa using ha
  have key (x y : integralClosure ℤ ℂ) (hy : (y : ℂ) ≠ 0) :
      y ∣ x ↔ IsIntegral ℤ ((x : ℂ) / y) := by
    refine ⟨?_, fun h => ⟨⟨_, h⟩, Subtype.ext (mul_div_cancel₀ _ hy).symm⟩⟩
    rintro ⟨z, rfl⟩
    rw [MulMemClass.coe_mul, mul_div_cancel_left₀ _ hy]
    exact z.2
  have hσ (σ : ℂ ≃ₐ[ℚ] ℂ) : ((σ.restrictScalars ℤ).mapIntegralClosure a : ℂ) ≠ 0 :=
    σ.map_ne_zero_iff.2 h0
  simp only [IsDNumber, Ideal.map_span, Set.image_singleton]
  refine ⟨fun h σ => le_antisymm ?_ ?_, fun h => ⟨a.2, h0, fun σ => ⟨?_, ?_⟩⟩⟩
  · exact Ideal.span_singleton_le_span_singleton.2 ((key _ _ h0).2 (h.2.2 σ).1)
  · exact Ideal.span_singleton_le_span_singleton.2 ((key _ _ (hσ σ)).2 (h.2.2 σ).2)
  · exact (key _ _ h0).1 (Ideal.span_singleton_le_span_singleton.1 (h σ).le)
  · exact (key _ _ (hσ σ)).1 (Ideal.span_singleton_le_span_singleton.1 (h σ).ge)

/-- An automorphism of the field of algebraic numbers is the restriction of one of `ℂ`. -/
theorem exists_extension (τ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ x : algebraicClosure ℚ ℂ, σ x = τ x := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (algebraicClosure ℚ ℂ) ℂ
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let e : Algebra.adjoin (algebraicClosure ℚ ℂ) (Set.range ((↑) : s → ℂ)) ≃+*
      Algebra.adjoin (algebraicClosure ℚ ℂ) (Set.range ((↑) : s → ℂ)) :=
    (hs.1.aevalEquiv.symm.toRingEquiv.trans (MvPolynomial.mapEquiv s τ.toRingEquiv)).trans
      hs.1.aevalEquiv.toRingEquiv
  have he (x : algebraicClosure ℚ ℂ) : e (algebraMap _ _ x) = algebraMap _ _ (τ x) := by
    simpa [e] using hs.1.aevalEquiv.commutes (τ x)
  refine ⟨(IsAlgClosure.equivOfEquiv ℂ ℂ e).toRatAlgEquiv, fun x => ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ e (algebraMap _ _ x)
  rw [he] at h
  exact h

/-- The definition can be read with the automorphisms of the field of algebraic numbers. -/
theorem isDNumber_iff_algebraicClosure (a : algebraicClosure ℚ ℂ) :
    IsDNumber a ↔ IsIntegral ℤ a ∧ a ≠ 0 ∧
      ∀ τ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ,
        IsIntegral ℤ (τ a / a) ∧ IsIntegral ℤ (a / τ a) := by
  have hi (x : algebraicClosure ℚ ℂ) : IsIntegral ℤ (x : ℂ) ↔ IsIntegral ℤ x :=
    isIntegral_algebraMap_iff (algebraMap (algebraicClosure ℚ ℂ) ℂ).injective
  refine and_congr (hi a) (and_congr (by simp) ⟨fun h τ => ?_, fun h σ => ?_⟩)
  · obtain ⟨σ, hσ⟩ := exists_extension τ
    simpa only [hσ, ← IntermediateField.coe_div, hi] using h σ
  · have h1 := h (algebraicClosure.algEquivOfAlgEquiv σ)
    rwa [← hi, ← hi] at h1

end ComplementaryLemmas.DNumber
