import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Topology.Algebra.Module.Alternating.Basic

/-!
# Pullback of two-forms on manifolds

A two-form on a manifold is given by an alternating bilinear form on each tangent space.  Its
pullback along a map evaluates it on the images of tangent vectors under the differential.

## Main definitions

* `Manifold.pullbackTwoForm I J f α`: the pullback `f^* α`.
-/

noncomputable section

open scoped Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The **pullback** `f^* α` of a two-form `α` along a map `f : M → N`: at `x` it takes on tangent
vectors `v` and `w` the value of `α` at `f x` on `df v` and `df w`.

See more: standard textbooks
Convention: a two-form is any family of alternating bilinear forms on the tangent spaces, smoothness not asked; where `f` is not differentiable its differential, and so the pullback, is zero. -/
def pullbackTwoForm {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N] (J : ModelWithCorners ℝ E' H')
    (f : M → N) (α : (y : N) → TangentSpace J y [⋀^Fin 2]→L[ℝ] ℝ) (x : M) :
    TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ :=
  (α (f x)).compContinuousLinearMap (mfderiv I J f x)

end Manifold

end
