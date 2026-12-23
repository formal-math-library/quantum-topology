import Canon.AlgebraicTopology.Spectrum.Equivariant.CofiberSequence
import Canon.AlgebraicTopology.Spectrum.Equivariant.CofiberSequence.Widening.FurtherChecks2

noncomputable section

namespace CircleQuotPrintedT

open OnePoint unitInterval CoordinateFree.GPrespectrum

/-- The circle coordinate `circleQuot` differs on `(0, 1)` from `t` as we read it in
(3.1.32), `t(x) = (2x - 1)/(x(1 - x))`: in Lean the equation fails at `x = 3/4`, where `t(x) = 8/3`.
See more: Schwede, Global homotopy theory, (3.1.32), Construction 3.1.31.
Catalogue: ht-def-connecting-homomorphism-4. -/
theorem circleQuot_ne_printedT :
    ¬ ∀ x : I, 0 < (x : ℝ) → (x : ℝ) < 1 →
      circleQuot x = (((2 * (x : ℝ) - 1) / ((x : ℝ) * (1 - x)) : ℝ) : OnePoint ℝ) := by
  intro h
  let x : I := ⟨3 / 4, by norm_num, by norm_num⟩
  have hx : (x : ℝ) = 3 / 4 := rfl
  have h0 : 0 < (x : ℝ) := by rw [hx]; norm_num
  have h1 : (x : ℝ) < 1 := by rw [hx]; norm_num
  obtain ⟨r, hr, ht⟩ :=
    CoordinateFree.GPrespectrum.FurtherChecks.printedT_eq_signReparam_circleQuot x h0 h1
  have e := h x h0 h1
  rw [hr, OnePoint.coe_eq_coe] at e
  rw [hx] at e ht
  norm_num at e
  subst e
  norm_num [abs_of_pos] at ht

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
