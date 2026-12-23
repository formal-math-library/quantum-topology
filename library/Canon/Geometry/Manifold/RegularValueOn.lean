/-
Regular values of a map of manifolds, throughout a subset of the source.
-/
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Regular values throughout a subset

A point `y` of a manifold `N` is a regular value of a map `f : M → N` of manifolds when the
differential of `f` is surjective at every point of the fibre `f⁻¹(y)`; one also says that `f` is
transverse to `y`.  More generally, for a subset `X` of `M`, the point `y` is a regular value of
`f` throughout `X` when the differential of `f` is surjective at every point of `f⁻¹(y) ∩ X`.

## Main definition

* `Manifold.IsRegularValueOn I J f y X`: the point `y` is a regular value of `f` throughout `X`.
  The case `X = Set.univ` is that of a regular value of `f`.
-/

open scoped Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A point `y` of `N` is a **regular value of `f : M → N` throughout a subset `X` of `M`**, and
`f` is said to be transverse to `y` throughout `X`, when at every point `x` of `X` with `f x = y`
the map `f` is differentiable and its differential `mfderiv I J f x`, from the tangent space of
`M` at `x` to the tangent space of `N` at `y`, is surjective.  For `X = Set.univ` the condition
is on the whole fibre `f⁻¹(y)`, and `y` is called a *regular value* of `f`.

Convention: `f` is any map between the two manifolds.  At a point of `f⁻¹(y) ∩ X` where `f` is
not differentiable the point `y` is not regular; for a smooth map the condition is the
surjectivity of the differentials alone.

See more: standard textbooks -/
def IsRegularValueOn (f : M → N) (y : N) (X : Set M) : Prop :=
  ∀ x ∈ X, f x = y → MDifferentiableAt I J f x ∧ Function.Surjective (mfderiv I J f x)

end Manifold
