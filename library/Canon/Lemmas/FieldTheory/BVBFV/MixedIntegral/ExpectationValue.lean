/-
Expectation values are normalised integrals over even and odd coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.MixedIntegral.FibreIntegral

/-!
# Expectation values as integrals

The expectation value of a function that is polynomial in the lines is its integral over the lines
against the Gaussian weight, divided by the Gaussian integral: the oscillatory integral over the
coordinates of even degree of the Berezin integral over those of odd degree.  The quotient is right
up to a sign that depends on the weight alone, that of the order of the odd coordinates.

## Main results

* `Supplements.MixedIntegral.exists_sign_expectationValue`
-/

open BVBFV Filter MeasureTheory Topology
open scoped Matrix

noncomputable section

namespace Supplements.MixedIntegral

variable {m : ℕ} {deg : Fin m → ℤ}

/-- **Expectation values are normalised Gaussian integrals**, for coordinates of all degrees: let
`g` be polynomial in the lines on a list `l` of parameters.  Its expectation value is a polynomial
`f` in `ħ`.  The Berezin integral of the weight times `g` over the odd coordinates is a function `H`
of the even ones, and the damped integrals of `H` tend to the Gaussian integral times `f ħ`, up to a
sign that depends on the weight alone. -/
theorem exists_sign_expectationValue (q : GL (Fin m) ℝ)
    (hpar : ∀ r s, q r s ≠ 0 → Even (deg r + deg s))
    (hsymm : ∀ r s, q r s = koszulSign ℝ (deg r) (deg s) * q s r) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ (W : GradedSpace.{0}),
      ∀ g ∈ formalFunctions (W.prod (lineSpace deg)) ℂ, ∀ (l : List W.Point) (N : ℕ),
      (∀ k, N < k.length → atParameters deg W l g k = 0) →
      ∃ f : Polynomial ℂ, (f : PowerSeries ℂ) = expectationValue deg q W g l ∧
        ∀ ħ : ℝ, 0 < ħ → ∃ H : ({r // Even (deg r)} → ℝ) → ℂ,
          (∀ x, HasSum (berezinTerm
            (mul (exp (lineQuadratic deg (q : Matrix (Fin m) (Fin m) ℝ) (Complex.I / ħ) W)) g) l x)
            (H x)) ∧
          Tendsto (fun δ : ℝ => ∫ x : {r // Even (deg r)} → ℝ,
            Complex.exp (-(δ * (x ⬝ᵥ x : ℝ))) * H x) (𝓝[>] 0)
              (𝓝 (ε * gaussianIntegral deg q ħ * f.eval (ħ : ℂ))) := by
  obtain ⟨ε, hε, h⟩ := exists_sign_berezinTerm hpar q.det_ne_zero hsymm
  refine ⟨ε, hε, fun W g hg l N hN => ?_⟩
  have hC (k : ℕ) (hk : N < k) : (contraction deg (q : Matrix (Fin m) (Fin m) ℝ) W)^[k] g
      (l.map (parameterPoint deg W)) = 0 := by
    rw [← iterate_contraction_atParameters hpar q.det_ne_zero hg, iterate_contraction_eq
      ⟨atParameters deg W l g, atParameters_mem l hg, hN⟩]
    exact contractWith_pow_apply_eq_zero _ _ k _ (by rw [List.length_nil]; omega)
  refine ⟨(expectationValue deg q W g l).trunc (N + 1), ?_, fun ħ hħ => ?_⟩
  · ext k
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hk
    · rfl
    · rw [coeff_expectationValue]
      exact ((congrArg _ (hC k (by omega))).trans (mul_zero _)).symm
  · obtain ⟨H, hH, hlim⟩ := h W g hg l N hN ħ hħ
    refine ⟨H, hH, ?_⟩
    convert hlim using 3
    rw [Polynomial.eval, PowerSeries.eval₂_trunc_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_expectationValue, mul_div_right_comm, mul_pow, RingHom.id_apply, mul_right_comm,
      div_mul_eq_mul_div]

end Supplements.MixedIntegral
