/-
The unit tangent bundle of a manifold with a Riemannian metric.
-/
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The unit tangent bundle

Let `M` be a smooth manifold with a Riemannian metric `g`.  The unit tangent bundle `U M` is the
subspace of the tangent bundle of `M` formed by the tangent vectors of length one.  Its points
are the pairs `(p, v)` of a point `p` of `M` and a vector `v` tangent at `p` with `g_p(v, v) = 1`,
and it lies over `M` by `(p, v) ↦ p`.

## Main definitions

* `Manifold.IsUnitTangentVector g v`: the tangent vector `v` has length one for `g`.
* `Manifold.UnitTangentBundle g`: the unit tangent bundle of `M` for the metric `g`, with the
  topology of a subspace of the tangent bundle.
-/

noncomputable section

open scoped Manifold ContDiff
open Bundle

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A point `v = (p, w)` of the tangent bundle of `M`, with `w` a tangent vector at `p`, is a
*unit tangent vector* for the Riemannian metric `g` when `g_p(w, w) = 1`, that is, when the
length `‖w‖ = √(g_p(w, w))` of `w` is one. -/
def IsUnitTangentVector (g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (v : TangentBundle I M) : Prop :=
  g.inner v.proj v.2 v.2 = 1

/-- The *unit tangent bundle* `U M` of a smooth manifold `M` with a Riemannian metric `g`: its
points are the pairs `(p, w)` of a point `p` of `M` and a tangent vector `w` at `p` of length
one, `g_p(w, w) = 1`.  It is a subspace of the tangent bundle of `M`, and it lies over `M` by
the canonical projection `(p, w) ↦ p`, the restriction of the projection of the tangent bundle.

See more: costantino-le-stated-skein p.64
See more: karuo-korinman-semi-weight p.19
See more: costantino-le-stated-skein p.64
See more: karuo-korinman-semi-weight p.19
Convention: the manifold has any dimension, may have boundary and corners and need be neither connected nor oriented; the metric is an argument, a smooth Riemannian metric of Mathlib on the tangent bundle, and length one means `g_p(w, w) = 1`. -/
abbrev UnitTangentBundle (g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)) :
    Type _ :=
  {v : TangentBundle I M // IsUnitTangentVector g v}

end Manifold
