/-
Normal vector fields along parametrised curves.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Normal vector fields along curves

A field of tangent vectors of a manifold along a parametrised curve frames the curve when, at
every time, it points out of the tangent line of the curve.

## Main definitions

* `Export.IsNormalField I c ν`: the field `ν` along the curve `c` is smooth and nowhere tangent
  to it.
-/

open scoped Manifold ContDiff

namespace Export

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The field `ν` is a **normal vector field along the curve** `c : ℝ → M`: it is a smooth map to
the tangent bundle of `M`, its vector at the time `t` sits at the point `c t`, and the velocity
of `c` at `t` and this vector are linearly independent.  So the curve is immersed and the field
is nowhere tangent to it; in particular it vanishes nowhere.

See more: standard textbooks
Convention: normal means nowhere tangent to the curve, no metric being given; the field is smooth and is given by the parameter, so a closed curve asks separately for a periodic field. -/
def IsNormalField (c : ℝ → M) (ν : ℝ → TangentBundle I M) : Prop :=
  ContMDiff 𝓘(ℝ) I.tangent ∞ ν ∧ (∀ t, (ν t).proj = c t) ∧
    ∀ t, LinearIndependent ℝ ![(mfderiv 𝓘(ℝ) I c t (1 : ℝ) : E), ((ν t).2 : E)]

end Export
