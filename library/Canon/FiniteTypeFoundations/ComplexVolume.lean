/-
The extended Rogers dilogarithm of a flattening and oriented hyperbolic manifolds, as used in the
complex volume formula.
-/
import Canon.Analysis.SpecialFunctions.Dilogarithm.Core
import Canon.Hyperbolic.ChernSimons
import Canon.RingTheory.KTheory.FlattenedBloch
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Notions of the complex volume formula

For a flattening `(z; p, q)` with integers of either parity the extended Rogers dilogarithm
`R (z; p, q)` is a number modulo `π²`. An oriented hyperbolic manifold is a manifold with an
orientation and a complete hyperbolic structure whose projection from hyperbolic space preserves
orientation.

## Main definitions

* `FiniteTypeFoundations.extendedRogers`: the extended Rogers dilogarithm of a flattening.
* `FiniteTypeFoundations.IsOrientedUniformisation`: a hyperbolic structure of an oriented manifold.
-/

noncomputable section

open scoped Manifold Real

namespace FiniteTypeFoundations

/-- The extended Rogers dilogarithm of a flattening `(z; p, q)`, a number modulo `π²`:
`Li₂ z + ½ Log z Log (1 - z) + (πi/2) (q Log z + p Log (1 - z)) - π²/6`, with the principal
logarithm `Log` and `Li₂ z` the integral of `-Log (1 - t) / t` along the segment from `0` to `z`.

See more: neumann-extended-bloch-group p.6
Convention: on the cuts `Log` has imaginary part in `(-π, π]`, as in `Flattening.logParam`, and `Li₂` on `(1, ∞)` is its limit from the lower half-plane, where `Log (1 - z)` is continuous up to the cut too; so the value at a real `z` is the limit along the cover. -/
def extendedRogers (F : FlattenedBloch.Flattening) : ℂ ⧸ AddSubgroup.zmultiples ((π : ℂ) ^ 2) :=
  QuotientAddGroup.mk
    (Complex.dilog F.z.1 + Complex.log F.z.1 * Complex.log (1 - F.z.1) / 2
      + π * Complex.I / 2 * (F.q * Complex.log F.z.1 + F.p * Complex.log (1 - F.z.1))
      - (π : ℂ) ^ 2 / 6)

/-- The complete hyperbolic structure `S` on `M`, an identification of `M` with `H³/Γ`, is that
of the oriented hyperbolic manifold `(M, o)`: the projection `H³ → M` has invertible differential
everywhere and carries the standard orientation of hyperbolic space, that of the coordinates
`(x, y, t)` with `z = x + i y`, to `o`.

See more: standard textbooks
Convention: hyperbolic space is oriented by `(Re z, Im z, t)`, so that an ideal simplex has shape in the upper half-plane when the order of its vertices gives this orientation. -/
def IsOrientedUniformisation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (S : Hyperbolic.CompleteStructure M) : Prop :=
  S.IsPositive o

end FiniteTypeFoundations

end
