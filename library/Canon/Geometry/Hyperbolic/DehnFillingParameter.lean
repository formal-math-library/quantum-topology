import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The parameter of a Dehn filling as a point of the sphere

Generalized Dehn surgery on a cusp of a hyperbolic three-manifold is given by an ordered pair of
real numbers `(a, b)`, which says how a solid torus is glued to the boundary torus `T`, or by the
decision to glue nothing in. The plane of the pairs is `H₁(T; ℝ) ≅ ℝ²`, and its one-point
compactification `ℝ² ∪ {∞}` is a sphere `S²`. The filling data of the cusp give a point of this
sphere: the pair `(a, b)` itself, or `∞` when the cusp is left unfilled.

## Main definition

* `Hyperbolic.dehnFillingParameter`: the point of `S² = ℝ² ∪ {∞}` of the filling data.
-/

open scoped OnePoint

namespace Hyperbolic

/-- The point `d` of the sphere `S² = ℝ² ∪ {∞}`, the one-point compactification of the plane
`ℝ² ≅ H₁(T; ℝ)`, attached to the filling data of a cusp: `d = (a, b)` when a solid torus is
attached according to the ordered pair of real numbers `(a, b)`, and `d = ∞` when the cusp is
left unfilled.

See more: thurston-gt3m-notes p.114
See more: thurston-gt3m-notes p.68
Convention: the filling data are `some (a, b)` for a solid torus attached according to `(a, b)` and `none` for an unfilled cusp; the sphere is Mathlib's one-point compactification of `ℝ × ℝ`, and the pair is taken in this order. -/
def dehnFillingParameter : Option (ℝ × ℝ) → OnePoint (ℝ × ℝ)
  | some (a, b) => ((a, b) : ℝ × ℝ)
  | none => ∞

end Hyperbolic
