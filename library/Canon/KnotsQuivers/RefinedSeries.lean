/-
The series that a quiver gives for the Poincaré polynomials of quadruply graded homology.
-/
import Canon.Algebra.BigOperators.QPochhammer
import Canon.KnotsQuivers.MotivicSeries
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The quiver series in four variables

* `KnotsQuivers.refinedSeries C a Q tr tc α l τ`: the series in `x` whose coefficient of `x ^ r`
  is the sum over the dimension vectors `d` of total `r` of
  `tc ^ (d·C·d) ∏_i (a ^ α_i Q ^ l_i tr ^ τ_i) ^ d_i / ∏_i (tc²; tc²)_{d_i}`.
-/

noncomputable section

namespace KnotsQuivers

open scoped Classical in
/-- The generating series `∑_r P_r(a, Q, t_r, t_c) x ^ r / (t_c²; t_c²)_r` of the polynomials
(quad-C) of the matrix `C` and the degrees `α`, `l`, `τ`: its coefficient of `x ^ r` is the sum
over the dimension vectors `d` of total `r` of
`tc ^ (d·C·d) ∏_i (a ^ α_i Q ^ l_i tr ^ τ_i) ^ d_i / ∏_i (tc²; tc²)_{d_i}`.

See more: krss-knots-quivers-correspondence p.12
See more: krss-knots-quivers-correspondence p.14
Convention: `a`, `Q`, `tr`, `tc` lie in any field and are meant independent; a term with a vanishing denominator is zero. At `(a, q, -1, q)` it is the series (PxC), at `(a, q, -t, -q)` the motivic series at `x_i = (-t) ^ τ_i q ^ l_i a ^ α_i x`. `C` is any integer matrix. -/
def refinedSeries {σ : Type*} [Fintype σ] {F : Type*} [Field F] (C : Matrix σ σ ℤ)
    (a Q tr tc : F) (α l τ : σ → ℤ) : PowerSeries F :=
  PowerSeries.mk fun r => ∑ d ∈ (Finset.univ : Finset σ).finsuppAntidiag r,
    tc ^ quadraticForm C d * (∏ i, (a ^ α i * Q ^ l i * tr ^ τ i) ^ d i) /
      ∏ i, qPochhammerSelf (tc ^ 2) (d i)

end KnotsQuivers
