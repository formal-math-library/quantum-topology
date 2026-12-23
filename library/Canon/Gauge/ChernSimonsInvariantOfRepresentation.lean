/-
The Chern–Simons invariant of a unitary representation of the fundamental group of a closed
three-manifold.
-/
import Canon.Gauge.ChernSimons
import Canon.Gauge.HolonomyRepresentation
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The Chern–Simons invariant of a representation

For a closed oriented 3-manifold `M` and a representation `ρ` of its fundamental group in
`SU(n)`, the Chern–Simons invariant of `ρ` is the class in `ℝ / ℤ` of the Chern–Simons functional
of a flat connection on the trivial bundle whose holonomy is conjugate to `ρ`.

## Main definitions

* `Gauge.IsChernSimonsInvariant o ρ c`: the class `c` is the Chern–Simons invariant of `ρ`.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {n : ℕ}

/-- The class `c` in `ℝ / ℤ` is the Chern–Simons invariant of the representation `ρ` of the
fundamental group of the oriented manifold `M` in `SU(n)`: some flat connection `A` on the trivial
bundle `M × SU(n)` has holonomy representation conjugate to `ρ`, and `c` is the class of
`CS(A) = 1 / (8 π²) ∫_M trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)`, a real number.

See more: hikami-kirillov-torus-knot-minimal p.7
See more: ohtsuki-problems-invariants p.111
Convention: values modulo `1`: `1 / (2 π²)` times the `(1/4) ∫ Tr` of Hikami and Kirillov; meant for closed connected 3-manifolds, where the source asserts that connections exist and give one class; the real part of `Gauge.chernSimons` is taken, which is the number itself for unitary groups. -/
def IsChernSimonsInvariant (o : Manifold.Orientation I M) {x₀ : M}
    (ρ : FundamentalGroup M x₀ →* Matrix.specialUnitaryGroup (Fin n) ℂ)
    (c : AddCircle (1 : ℝ)) : Prop :=
  ∃ (A : Connection I M (Matrix.specialUnitaryGroup (Fin n) ℂ))
    (g : Matrix.specialUnitaryGroup (Fin n) ℂ),
    A.IsFlat ∧ A.HasHolonomy x₀ ((MulAut.conj g).toMonoidHom.comp ρ) ∧
      (((chernSimons o A).re : ℝ) : AddCircle (1 : ℝ)) = c

end Gauge
