import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Submanifolds of a manifold with corners

A submanifold of a manifold with corners `X` is a manifold with corners `Y` with a map
`i : Y → X` that is a topological embedding, is smooth in local coordinates and has injective
differential at every point.

## Main definition

* `Manifold.IsEmbeddedSubmanifold J I i`: the pair `(Y, i)` is a submanifold of `X`.
-/

open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']

/-- The pair `(Y, i)` is a submanifold of the manifold with corners `X`: `Y` is a manifold
with corners and `i : Y → X` is a topological embedding (continuous, injective and a
homeomorphism onto its image) that is smooth in local coordinates and whose differential
`mfderiv J I i y` is injective at every point `y` of `Y`.

Here a manifold with corners is a space with charts in a model with corners over a real normed
space, with smooth changes of coordinates (`IsManifold I ∞ X`); the Euclidean quadrants are such
models. The differential at `y` is the derivative, within the range of the model of `Y`, of the
expression of `i` in the charts at `y` and at `i y`; it is the derivative of any smooth
extension of this expression to an open set.

See more: schommer-pries-thesis-2d-extended-tqft p.204 -/
structure IsEmbeddedSubmanifold (J : ModelWithCorners ℝ E' H') (I : ModelWithCorners ℝ E H)
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y] (i : Y → X) :
    Prop where
  /-- The map is a homeomorphism onto its image. -/
  isEmbedding : Topology.IsEmbedding i
  /-- The map is smooth in local coordinates. -/
  contMDiff : ContMDiff J I ∞ i
  /-- The differential is injective at every point. -/
  injective_mfderiv (y : Y) : Function.Injective (mfderiv J I i y)

end Manifold
