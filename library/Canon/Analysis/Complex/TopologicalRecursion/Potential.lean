/-
Integrals of multidifferentials from the origin.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Potentials of multidifferentials

## Main definition

* `TopologicalRecursion.potential f s`: the iterated integral of `f` from `0` to each `s i`.
-/

noncomputable section

namespace TopologicalRecursion

open MeasureTheory

/-- The integral `∫₀^(s₁) ⋯ ∫₀^(s_h) f` of a multidifferential written as a function `f`, each
variable running along the segment from `0`: the product of the `s i` times the integral of
`f (t₁ s₁, …, t_h s_h)` over the unit cube. For `f` holomorphic on a polydisc around `0` it is the
indefinite integral `∫ f ds₁ ⋯ ds_h` based at `0`: the one holomorphic function whose mixed
derivative is `f` and that vanishes where a coordinate is `0`
(`TopologicalRecursion.eqOn_potential_iff`). Any other primitive has the same coefficients of the
monomials with all exponents positive (`TopologicalRecursion.coeff_eq_of_iteratedFDeriv_eq`).

See more: bem-torus-knots-mirror p.8
Convention: the source's indefinite integral, based at the expansion point `z = 1/p = 0`, the origin of `s`; another base changes no coefficient of a monomial with all exponents positive; segments as paths; meant for `f` continuous on them, otherwise the value is Mathlib's integral (0 if not integrable). -/
def potential {h : ℕ} (f : (Fin h → ℂ) → ℂ) (s : Fin h → ℂ) : ℂ :=
  (∏ i, s i) * ∫ t in Set.Icc (0 : Fin h → ℝ) 1, f (fun i => (t i : ℂ) * s i)

end TopologicalRecursion
