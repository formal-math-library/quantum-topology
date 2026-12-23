/-
Quotient manifolds.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Quotient manifolds

A manifold `N` with a map `π : M → N` is the quotient manifold of the manifold `M` by the fibres
of `π` when `π` is a surjective smooth submersion.  A map on `N` is then smooth as soon as its
composite with `π` is, so the manifold structure of `N` is the only one of this kind.

## Main definition

* `Manifold.IsQuotientManifold I J π`: `π` presents `N` as a quotient manifold of `M`.
-/

namespace Manifold

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- `π : M → N` presents `N` as the **quotient manifold** of `M` by the fibres of `π`: it is
surjective and smooth, and its differential is surjective at every point.  For the orbit space of
a group action, `π` the projection, this is the manifold structure of the quotient.

See more: standard textbooks
Convention: finite-dimensional manifolds without boundary are meant, where such a `π` is open and has smooth local sections, so that it is a quotient map and fixes the structure of `N`; the condition is written for any models. -/
def IsQuotientManifold (π : M → N) : Prop :=
  Function.Surjective π ∧ ContMDiff I J ∞ π ∧ ∀ x, Function.Surjective (mfderiv I J π x)

end Manifold
