/-
The leading coefficient of the normalised decorated bracket.
-/
import Canon.ColoredJones.Tail.Normalisation
import Canon.Lemmas.LinkPoly.ChebyshevNonvanishing

/-!
# The leading coefficient of the normalised bracket

The decorated bracket of a diagram is not zero, so the constant coefficient of its normalisation
at the highest term, the absolute value of its top coefficient, is positive.

## Main results

* `LinkPoly.coeff_zero_topNormalised_decoratedBracket_pos`: the leading coefficient is positive.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- The normalised decorated bracket of every diagram has a positive leading coefficient. -/
theorem coeff_zero_topNormalised_decoratedBracket_pos (D : PD) (N : ℕ) :
    0 < PowerSeries.coeff 0 (topNormalised (decoratedBracket D N)) := by
  have hf : decoratedBracket D N ≠ 0 := multiBracket_chebyshevS_ne_zero_of_any D N
  have hs : (decoratedBracket D N).coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.2 fun h => hf (LaurentPolynomial.ext fun k => by simp [h])
  obtain ⟨M, hM⟩ := Finset.max_of_nonempty hs
  have hMne := Finsupp.mem_support_iff.1 (Finset.mem_of_max hM)
  rw [topNormalised, PowerSeries.coeff_mk, topExponent, hM, Nat.cast_zero, sub_zero,
    WithBot.unbotD_coe, Int.sign_mul_self_eq_natAbs]
  exact_mod_cast Int.natAbs_pos.2 hMne

end LinkPoly
