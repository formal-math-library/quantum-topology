/-
Double points of a map from a manifold to a real vector space.
-/
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Double points of a curve in a vector space

A point `p` is a double point of a map `f` from a one-dimensional manifold to a real vector space
if `p` has exactly two preimages and the derivative vectors of `f` at these two preimages are
linearly independent: the curve `f` crosses itself transversally at `p`.

## Main definitions

* `Manifold.IsDoublePoint J f p`: the point `p` is a double point of the map `f`.
-/

open scoped Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The point `p` is a double point (a simple double point) of the map `f : N → F` from a
manifold `N`, modelled on `J`, to a real normed space `F`: the preimage of `p` consists of
exactly two points `t₁ ≠ t₂`, and there are tangent vectors of `N` at `t₁` and at `t₂` whose
images under the differential of `f` are linearly independent vectors of `F`.  For a
one-dimensional `N` the images of the tangent vectors at `t` are the multiples of the derivative
vector `f′(t)`, so the condition says that `f′(t₁)` and `f′(t₂)` are linearly independent.

See more: cdm-vassiliev-book p.72
Convention: the source has `N` one-dimensional, `F = ℝ³` and `f` differentiable; here `N` is any manifold and `F` any real normed space; the differential is Mathlib's `mvfderiv`, which is zero where `f` is not differentiable, so a point with a preimage at which `f` is not differentiable is not a double point. -/
def IsDoublePoint (J : ModelWithCorners ℝ E H) (f : N → F) (p : F) : Prop :=
  ∃ t₁ t₂ : N, t₁ ≠ t₂ ∧ f ⁻¹' {p} = {t₁, t₂} ∧
    ∃ (v₁ : TangentSpace J t₁) (v₂ : TangentSpace J t₂),
      LinearIndependent ℝ ![mvfderiv J f t₁ v₁, mvfderiv J f t₂ v₂]

end Manifold
