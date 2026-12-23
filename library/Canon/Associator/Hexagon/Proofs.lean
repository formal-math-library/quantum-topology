import Canon.Associator.Hexagon.Statements
import Canon.Lemmas.Associator.PentagonHexagon.Main
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Proof of Furusho's theorem

The pentagon equation gives the two-cycle relation, so every inverse in the hexagon equations is
the value at the exchanged pair. In that form existence and uniqueness up to sign are the main
lemmas of `Canon.Lemmas.Associator.PentagonHexagon.Main`.

## Main results

* `Associator.exists_satisfiesHexagons_of_satisfiesPentagon_proved`: existence.
* `Associator.eq_or_eq_neg_of_satisfiesHexagons_proved`: uniqueness up to sign.
-/

open PowerSeries ChordDiagram

namespace Associator

/-- Where the two-cycle relation holds, the inverse of a value is the value at the exchanged
pair. -/
theorem inverse_eval_eq_eval_swap {k : Type*} [CommRing k]
    {φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))} (hφ : IsGroupLike φ)
    (h5 : SatisfiesPentagon φ) {S : Type*} [Ring S] [Algebra k S] (a b : S) :
    Ring.inverse (eval φ a b) = eval φ b a :=
  Ring.inverse_unit
    (⟨eval φ a b, eval φ b a, eval_mul_eval_swap h5 hφ b a, eval_mul_eval_swap h5 hφ a b⟩ :
      (PowerSeries S)ˣ)

/-- Furusho's theorem, existence: a group-like complex series that satisfies the pentagon
equation satisfies both hexagon equations for some `μ`.

Route: that a solution has no terms of degree one, the first part of Furusho's Lemma on the
five-cycle relation, is `Associator.component_one_eq_zero`; his Lemma on the two-cycle relation is
`Associator.eval_mul_eval_swap`, his reduction of the hexagons to two free variables, which he
takes from Drinfeld, is `Associator.map_hexagonSide_free`.

Departure: the five-cycle relation on spherical strands, his Lie algebra theorem (four pentagons
on five spherical strands), his Lemma on composites with an automorphism taken from Schneps, and
the passage through Drinfeld's Grothendieck-Teichmüller groups and the associator torsors are not
used. A direct induction on the degree takes their place: four pentagons on four strands make the
lowest defect of a hexagon a cocycle (`Associator.coeff_hexagonSide_cocycle`), and a primitive
cocycle of degree at least three is zero (`Associator.eq_zero_of_cocycle`); degree two fixes the
square of `μ` (`Associator.coeff_two_hexagonSide`). -/
theorem exists_satisfiesHexagons_of_satisfiesPentagon_proved
    (φ : ComplexSeriesAB)
    (hφ : IsGroupLike φ) (h5 : SatisfiesPentagon φ) :
    ∃ μ : ℂ, SatisfiesHexagons μ φ := by
  obtain ⟨c, h₁, h₂⟩ := exists_hexagon_of_pentagon h5 hφ
  refine ⟨(2 : ℚ) • c, ?_⟩
  unfold SatisfiesHexagons
  rw [smul_smul, inv_mul_cancel₀ (two_ne_zero' ℚ), one_smul]
  simp only [inverse_eval_eq_eval_swap hφ h5]
  exact ⟨h₁, h₂⟩

/-- Furusho's theorem, uniqueness: two hexagon constants of a group-like complex pentagon
solution are equal or opposite.

Route: Furusho's comparison of the coefficients of degree two is
`Associator.hexagon_parameter_sq_eq`, after his two-cycle relation
`Associator.eval_mul_eval_swap`. -/
theorem eq_or_eq_neg_of_satisfiesHexagons_proved
    (φ : ComplexSeriesAB)
    (hφ : IsGroupLike φ) (h5 : SatisfiesPentagon φ) (μ₁ μ₂ : ℂ)
    (h₁ : SatisfiesHexagons μ₁ φ) (h₂ : SatisfiesHexagons μ₂ φ) :
    μ₁ = μ₂ ∨ μ₁ = -μ₂ := by
  unfold SatisfiesHexagons at h₁ h₂
  simp only [inverse_eval_eq_eval_swap hφ h5] at h₁ h₂
  have h := hexagon_parameter_sq_eq h5 hφ h₁.1 h₂.1
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact Or.inl (smul_right_injective ℂ (inv_ne_zero (two_ne_zero' ℚ)) h)
  · exact Or.inr (smul_right_injective ℂ (inv_ne_zero (two_ne_zero' ℚ))
      (by simpa only [smul_neg] using h))

end Associator
