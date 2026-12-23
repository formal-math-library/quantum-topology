/-
The specialisation of a motivic series at multiples of one variable.
-/
import Canon.Homfly.TwoVariableField
import Canon.Algebra.BigOperators.QPochhammer
import Canon.KnotsQuivers.MotivicSeries
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The motivic series at `x_i = c_i x`

* `KnotsQuivers.specializedSeries C c`: the series in one variable over `ℚ(a, q)`.
-/

noncomputable section

namespace KnotsQuivers

open Homfly

open scoped Classical in
/-- The motivic series of `C` at `x_i = c_i q⁻¹ x`, in the form of the correspondence: the power
series in `x` over `ℚ(a, q)` whose coefficient of `x ^ r` is
`∑_{|d| = r} (-q) ^ (d · C · d) ∏ c_i ^ d_i / ∏ (q²; q²)_{d i}`. For a knot the multipliers `c_i`
are `(-1) ^ (σ i) a ^ (α i) q ^ (l i)`.

See more: krss-knots-quivers-correspondence p.12
See more: stosic-wedrich-rational-links-dt p.2
Convention: the `q` of (PxC) is `-q` here, as in the motivic series, so the sign `(-1) ^ (d · C · d)` is built in; the shift `l_i - 1` of the specialisation is in the form; the multipliers `c_i` are any elements of `ℚ(a, q)`. -/
def specializedSeries {σ : Type*} [Fintype σ] (C : Matrix σ σ ℤ) (c : σ → AQField) :
    PowerSeries AQField :=
  PowerSeries.mk fun r => ∑ d ∈ (Finset.univ : Finset σ).finsuppAntidiag r,
    (-(AQField.q : AQField)) ^ quadraticForm C d * (∏ i, c i ^ d i) /
      ∏ i, qPochhammerSelf ((AQField.q : AQField) ^ 2) (d i)

end KnotsQuivers
