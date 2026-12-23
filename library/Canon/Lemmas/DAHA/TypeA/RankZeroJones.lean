/-
Tilde-normalised DAHA-Jones polynomials in rank zero.
-/
import Canon.DAHA.TypeA.Superpolynomial
import Canon.Lemmas.DAHA.TypeA.RationalParameters
import Canon.Lemmas.DAHA.TypeA.WeightJonesValues

/-!
# Tilde-normalised DAHA-Jones polynomials

In rank `0` the tilde-normalised DAHA-Jones polynomials are `1`, whatever the knot and the colour.

## Main results

* `Supplements.eq_of_isTildeNormalization`: the normalisation is unique.
* `Supplements.eq_one_of_isTildeNormalization_zero`: rank `0`.
-/

noncomputable section

open DAHA.TypeA MvPolynomial

namespace Supplements

variable {u v : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
  (hu : (u : FractionRing (MvPolynomial (Fin 2) ℚ)) =
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0))
  (hv : (v : FractionRing (MvPolynomial (Fin 2) ℚ)) =
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1))
include hu hv

/-- A value has at most one tilde-normalisation. -/
theorem eq_of_isTildeNormalization {d : ℕ} {F : FractionRing (MvPolynomial (Fin 2) ℚ)}
    {p p' : MvPolynomial (Fin 2) ℤ} (h : IsTildeNormalization u v d F p)
    (h' : IsTildeNormalization u v d F p') : p = p' := by
  obtain ⟨hd, -, h0, a, b, hF⟩ := h
  obtain ⟨-, -, h0', a', b', hF'⟩ := h'
  exact (monomial_factor_unique_of_ne_zero hu hv hd h0 h0' (hF.symm.trans hF')).2.2

/-- **In rank `0` every tilde-normalised DAHA-Jones polynomial is `1`.** -/
theorem eq_one_of_isTildeNormalization_zero {r s : ℤ} {b : YoungDiagram}
    {F : FractionRing (MvPolynomial (Fin 2) ℚ)} {p : MvPolynomial (Fin 2) ℤ}
    (hF : IsWeightJonesPolynomial 0 u v r s b F) (hp : IsTildeNormalization u v 2 F p) :
    p = 1 := by
  obtain rfl := eq_one_of_isWeightJonesPolynomial_zero hF
  exact eq_of_isTildeNormalization hu hv hp
    ⟨hp.1, hp.2.1, by simp, 0, 0, by simp⟩

end Supplements

end
