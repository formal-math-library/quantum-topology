/-
The cotangent bundle of a manifold and its induced coordinates.
-/
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The cotangent bundle

## Main definitions

* `Manifold.CotangentBundle I M`: the cotangent bundle `T*M`.
* `Manifold.covectorInChart I x₀ p`: the coordinates of the covector `p` in the chart at `x₀`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The cotangent bundle `T*M` of a manifold: pairs of a point `x` of `M` and a continuous linear
functional on the tangent space at `x`. As the total space of the dual of the tangent bundle it
carries the topology and charts of that vector bundle.

See more: standard textbooks -/
abbrev CotangentBundle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] :=
  Bundle.TotalSpace (E →L[ℝ] ℝ) fun x : M => TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The fibre coordinate `ξ` of the covector `p` in the coordinates `(x, ξ)` of `T*M` induced by
the chart of `M` at `x₀`: the functional that `p` becomes on the model space.

See more: standard textbooks
Convention: the chart is the preferred one at `x₀`; outside its domain the value is unused. -/
def covectorInChart [IsManifold I 1 M] (x₀ : M) (p : CotangentBundle I M) : E →L[ℝ] ℝ :=
  ((chartAt (ModelProd H (E →L[ℝ] ℝ)) (⟨x₀, 0⟩ : CotangentBundle I M)) p).2

end Manifold
