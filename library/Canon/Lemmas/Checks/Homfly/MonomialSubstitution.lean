import Canon.Homfly.HalfPowerExpansion

/-!
# When a substitution of monomials in a Laurent series is defined

A substitution of signed monomials in `v` and `a` for `q` and `t` has a result on a series exactly
when finitely many monomials of the series go to each power of `v` and their images cancel for all
sufficiently negative powers.  Otherwise the relation `Homfly.IsMonomialSubstitution` holds for no
series.
-/

namespace Checks.MonomialSubstitution

open Homfly

variable {A B : ℤˣ × ℤ × ℤ} {χ : LaurentSeries (LaurentPolynomial ℤ)}

/-- The monomials `q ^ j t ^ l` of the series `χ` that go to the power `v ^ e`. -/
def fibre (A B : ℤˣ × ℤ × ℤ) (χ : LaurentSeries (LaurentPolynomial ℤ)) (e : ℤ) : Set (ℤ × ℤ) :=
  {p | A.2.2 * p.1 + B.2.2 * p.2 = e ∧ (χ.coeff p.1).coeff p.2 ≠ 0}

/-- The image of the monomial `q ^ j t ^ l` of the series `χ`, without its power of `v`. -/
noncomputable def image (A B : ℤˣ × ℤ × ℤ) (χ : LaurentSeries (LaurentPolynomial ℤ)) (p : ℤ × ℤ) :
    RatFunc ℚ :=
  (((χ.coeff p.1).coeff p.2 * ((A.1 ^ p.1 * B.1 ^ p.2 : ℤˣ) : ℤ) : ℤ) : RatFunc ℚ) *
    RatFunc.X ^ (A.2.1 * p.1 + B.2.1 * p.2)

/-- The sum in the definition runs over the monomials that occur in the series. -/
theorem finsum_eq (e : ℤ) :
    ∑ᶠ (p : ℤ × ℤ) (_ : A.2.2 * p.1 + B.2.2 * p.2 = e), image A B χ p =
      ∑ᶠ p ∈ fibre A B χ e, image A B χ p :=
  finsum_mem_inter_support_eq (image A B χ) {p | A.2.2 * p.1 + B.2.2 * p.2 = e} _ <|
    Set.ext fun p => ⟨fun h => ⟨⟨h.1, fun h0 => h.2 (by simp [image, h0])⟩, h.2⟩,
      fun h => ⟨h.1.1, h.2⟩⟩

/-- **A substitution has a result exactly when it is defined**: the monomials that go to one power
of `v` are finitely many, and their images add up to zero for all powers below some bound. -/
theorem exists_isMonomialSubstitution_iff :
    (∃ S, IsMonomialSubstitution A B χ S) ↔ (∀ e, (fibre A B χ e).Finite) ∧
      ∃ N, ∀ e < N, ∑ᶠ p ∈ fibre A B χ e, image A B χ p = 0 := by
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨fun e => (hS e).1, S.order, fun e he => (finsum_eq e).symm.trans
      ((hS e).2.symm.trans (HahnSeries.coeff_eq_zero_of_lt_order he))⟩
  · rintro ⟨hf, N, hN⟩
    refine ⟨HahnSeries.ofSuppBddBelow (fun e => ∑ᶠ p ∈ fibre A B χ e, image A B χ p)
      ⟨N, fun e he => not_lt.1 fun h => he (hN e h)⟩, fun e => ⟨hf e, (finsum_eq e).symm⟩⟩

/-- If infinitely many monomials go to one power of `v` the substitution has no result. -/
theorem not_isMonomialSubstitution_of_infinite {e : ℤ} (h : (fibre A B χ e).Infinite)
    (S : LaurentSeries (RatFunc ℚ)) : ¬ IsMonomialSubstitution A B χ S :=
  fun hS => h (hS e).1

end Checks.MonomialSubstitution
