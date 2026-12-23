/-
Convergence in `C^∞` of maps and of fields of endomorphisms of the tangent spaces.
-/
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Convergence in `C^∞`, locally uniformly

## Main definitions

* `Manifold.TendstoSmoothlyOn I f g p S`: the maps `f i` converge to `g` along the filter `p` in
  `C^∞` on compact parts of the subset `S` of a normed space.
* `Manifold.TendstoSmoothlyEndomorphism I J J' p`: fields of endomorphisms of the tangent spaces
  converge in `C^∞` on compact parts of the manifold.
-/

open Filter Set
open scoped Manifold ContDiff Topology

namespace Manifold

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- The maps `f i` of the subset `S` of a normed space into a manifold **converge to `g` in
`C^∞` on compact parts of `S`** along the filter `p`: `g` is smooth on `S`, and every point of
`S` has a neighbourhood `K` within `S` which `g` and, eventually, all `f i` send into the chart
at the image of that point under `g`, all `f i` being smooth within `S` on `K`, such that the
coordinate expressions converge uniformly on `K` with the derivatives of every order.

See more: standard textbooks
Convention: derivatives are taken within `S`, which is meant to be open or a closed disc less finitely many points, so that they are unique; only the values of the maps on `S` matter. -/
def TendstoSmoothlyOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ι → V → M) (g : V → M) (p : Filter ι) (S : Set V) : Prop :=
  ContMDiffOn 𝓘(ℝ, V) I ∞ g S ∧
    ∀ z₀ ∈ S, ∃ K ∈ 𝓝[S] z₀, K ⊆ S ∧
      (∀ z ∈ K, g z ∈ (extChartAt I (g z₀)).source) ∧
      (∀ᶠ i in p, ∀ z ∈ K, f i z ∈ (extChartAt I (g z₀)).source ∧
        ContMDiffWithinAt 𝓘(ℝ, V) I ∞ (f i) S z) ∧
      ∀ k : ℕ, TendstoUniformlyOn
        (fun i => iteratedFDerivWithin ℝ k (extChartAt I (g z₀) ∘ f i) S)
        (iteratedFDerivWithin ℝ k (extChartAt I (g z₀) ∘ g) S) p K

/-- The fields `J i` of endomorphisms of the tangent spaces of a manifold **converge to `J'` in
`C^∞` on compact parts of the manifold** along the filter `p`: in the chart at every point their
matrices, as maps on the image of the chart, converge to that of `J'` in `C^∞` on compact parts.

See more: standard textbooks -/
def TendstoSmoothlyEndomorphism [IsManifold I ∞ M]
    (J : ι → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (J' : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (p : Filter ι) : Prop :=
  ∀ x : M, TendstoSmoothlyOn 𝓘(ℝ, E →L[ℝ] E)
    (fun i y => inTangentCoordinates I I id id (J i) x ((extChartAt I x).symm y))
    (fun y => inTangentCoordinates I I id id J' x ((extChartAt I x).symm y))
    p (extChartAt I x).target

end Manifold
