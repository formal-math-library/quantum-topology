/-
The space of gauge equivalence classes of connections on the trivial principal bundle of a special
unitary group.
-/
import Canon.Gauge.GaugeEquivalence
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The space of gauge equivalence classes of connections

Let `X` be a smooth manifold and `SU(n)` the group of unitary complex `n × n` matrices of
determinant one.  The connections on the trivial principal `SU(n)`-bundle over `X` are the smooth
one-forms on `X` with values in the Lie algebra of `SU(n)` (`Gauge.Connection`), and the gauge
group, the group of smooth maps `g : X → SU(n)` (`Gauge.GaugeTransformation`), acts on them by
`g · A = g⁻¹ A g + g⁻¹ dg`.  The orbits of this action are the gauge equivalence classes of
connections.

## Main definitions

* `Gauge.GaugeClasses I X n`: the space `F_X` of gauge equivalence classes of connections on the
  trivial principal `SU(n)`-bundle over `X`.
* `Gauge.GaugeClasses.mk A`: the class of the connection `A`, a point of `F_X`.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (X : Type*) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- The space `F_X` of gauge equivalence classes of connections on the trivial principal
`SU(n)`-bundle over the manifold `X`: the set of orbits of the gauge group, the smooth maps
`g : X → SU(n)`, acting on the connections, the smooth one-forms `A` on `X` with values in the
Lie algebra of `SU(n)`, by `g · A = g⁻¹ A g + g⁻¹ dg`.  It is the quotient of the set of
connections in which two connections give the same point when some gauge transformation carries
one to the other, that is, when they are gauge equivalent (`Gauge.GaugeEquivalent`).

See more: freed-remarks-chern-simons p.6
See more: freed-remarks-chern-simons p.5
See more: freed-remarks-chern-simons p.6
Convention: `X` is any smooth manifold and `n` any natural number, where the source takes a closed oriented three-manifold and `n ≥ 2`; for `n ≤ 1` the group is trivial and the space is a point; the space is the set of orbits, a type, and carries no topology. -/
def GaugeClasses (n : ℕ) : Type _ :=
  Quot fun A A' : Connection I X (Matrix.specialUnitaryGroup (Fin n) ℂ) => GaugeEquivalent A A'

variable {I X}

/-- The gauge equivalence class of the connection `A`, a point of the space `F_X` of gauge
equivalence classes of connections. -/
def GaugeClasses.mk {n : ℕ} (A : Connection I X (Matrix.specialUnitaryGroup (Fin n) ℂ)) :
    GaugeClasses I X n :=
  Quot.mk _ A

end Gauge
