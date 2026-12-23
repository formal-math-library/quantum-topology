/-
The Dynkin index of a group of complex matrices.
-/
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Trace
import Canon.Gauge.Connection

/-!
# The Dynkin index of a matrix group

Let `G` be a group of complex `n × n` matrices whose complexified Lie algebra `𝔤`, the complex
span of `Gauge.lieAlgebra G` in the algebra of matrices, is simple.  The trace form
`(X, Y) ↦ tr (X Y)` is an invariant bilinear form on `𝔤`, hence a multiple of the basic form,
the invariant form in which the coroot `θ^∨` of the highest root has square length `2`.  That
multiple is the Dynkin index of `G` in its defining representation, `tr (θ^∨ θ^∨) / 2`.

An `sl₂`-triple `(h, e, f)` in `𝔤` spans a copy of `sl₂`, and `h` is conjugate to an element of
the coroot lattice of `𝔤`.  Its square length in the basic form is `2 j` for a positive integer
`j`, Dynkin's index of the copy, and `j = 1` for the copy that belongs to a long root, where
`h = θ^∨`.  So `tr (h h) / 2` is `j` times the Dynkin index of `G`, and the least of these
numbers is the Dynkin index.  It is `1` for `SU(n)` and for `SL(2, ℝ)`, and `4` for `SO(3)`.

## Main definition

* `Gauge.dynkinIndex G`: the infimum of the numbers `tr (h * h) / 2` over the `sl₂`-triples
  `(h, e, f)` in the complex span of the Lie algebra of `G`.
-/

open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Gauge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The **Dynkin index** of a group `G` of complex matrices in its defining representation.  When
the complexified Lie algebra of `G` is simple, the trace form `tr (X Y)` is `Gauge.dynkinIndex G`
times the basic invariant form, the one in which the coroot `θ^∨` of the highest root has square
length `2`: this is `Gauge.trace_mul_eq_dynkinIndex_mul`.

The index is defined as the infimum of the real numbers `r` with `tr (h * h) = 2 r` for an
`sl₂`-triple `(h, e, f)` in the complexified Lie algebra of `G`, the complex linear span of
`Gauge.lieAlgebra G` in the algebra of matrices, with the commutator as bracket: `h ≠ 0`,
`⁅e, f⁆ = h`, `⁅h, e⁆ = 2 e` and `⁅h, f⁆ = -2 f`.  The numbers `tr (h * h)` are real and at least
`2`, so that the infimum is `0` when there is no such triple and at least `1` otherwise.  When the
Lie algebra is simple, the least value belongs to the triple of a long root, where `h = θ^∨`.  The
index is `1` exactly when the trace form is the basic form, as for `SU(n)`
(`Gauge.dynkinIndex_specialUnitaryGroup_of_two_le`) and `SL(2, ℝ)`; it is `4` for `SO(3)`
(`Gauge.dynkinIndex_map_specialOrthogonalGroup_three`).

See more: standard textbooks
Convention: the Dynkin index of the defining representation, in Dynkin's normalisation (`1` for `SU(n)`), when the complexified Lie algebra of `G` is simple, the `sl₂`-triple of a long root giving the least value; for other `G` the least value over all `sl₂`-triples, and `0` if there is none (as for `U(1)`). -/
def dynkinIndex (G : Submonoid (Matrix n n ℂ)) : ℝ :=
  sInf {r : ℝ | ∃ h ∈ Submodule.span ℂ (lieAlgebra G), ∃ e ∈ Submodule.span ℂ (lieAlgebra G),
    ∃ f ∈ Submodule.span ℂ (lieAlgebra G), IsSl2Triple h e f ∧ (h * h).trace = ((2 * r : ℝ) : ℂ)}

end Gauge
