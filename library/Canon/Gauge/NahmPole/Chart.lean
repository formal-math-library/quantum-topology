/-
Oriented and product charts of a Riemannian four-manifold with boundary.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Canon.Gauge.KapustinWitten
import Canon.Manifold.Orientation

/-!
# Charts of a four-manifold with boundary, normal coordinate last

A chart of a four-manifold with boundary gives coordinates in `KapustinWitten.Coord` with the
non-negative coordinate `y` last.  This file reads a metric and an orientation in them and says
what it means that the manifold is a Riemannian product near its boundary.

## Main definitions

* `KapustinWitten.IsOrientedChart o φ`: the coordinate frame of the chart is positively oriented.
* `KapustinWitten.IsProductChart g φ`: the metric is `h(x) + dy²` in the chart.
* `KapustinWitten.IsProductNearBoundary g`: such charts surround every boundary point.
-/

open Set Module
open scoped Manifold ContDiff Bundle

noncomputable section

namespace KapustinWitten

/-- The coordinates `(x⁰, x¹, x², y)` in the model space, whose distinguished coordinate, here
`y`, comes first. -/
def reorder : Coord ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin 4 => ℝ) (finRotate 4)).trans
    (EuclideanSpace.equiv (Fin 4) ℝ).symm

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]

/-- The coordinates of a point in the chart `φ`, the normal one last. -/
def coords (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (x : W) : Coord :=
  reorder.symm (φ.extend (𝓡∂ 4) x)

/-- The point with given coordinates in the chart `φ`. -/
def param (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (z : Coord) : W :=
  (φ.extend (𝓡∂ 4)).symm (reorder z)

/-- The range of the coordinates of the chart `φ`, a relatively open set of `0 ≤ z 3`. -/
def domain (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) : Set Coord :=
  reorder ⁻¹' (φ.extend (𝓡∂ 4)).target

/-- The coordinate vectors `∂₀, …, ∂₃` of the chart `φ`. -/
def frame (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (z : Coord) (μ : Fin 4) :
    TangentSpace (𝓡∂ 4) (param φ z) :=
  mfderivWithin 𝓘(ℝ, Coord) (𝓡∂ 4) (param φ) (domain φ) z (Pi.single μ (1 : ℝ) : Coord)

variable [IsManifold (𝓡∂ 4) ∞ W]

/-- The Gram matrix of the metric in the chart `φ`. -/
def gram (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (z : Coord) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun μ ν => g.inner (param φ z) (frame φ z μ) (frame φ z ν)

/-- The chart `φ` of the oriented four-manifold with boundary is an **oriented chart**: it is
smooth, and its coordinate frame `(∂₀, ∂₁, ∂₂, ∂_y)`, the normal one last, is positively oriented.

See more: standard textbooks
Convention: the inward normal coordinate comes last, as the `x⁴ = y` of the source, so the boundary is oriented by `∂₀, ∂₁, ∂₂` followed by the inward normal. -/
def IsOrientedChart (o : Manifold.Orientation (𝓡∂ 4) W)
    (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) : Prop :=
  φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W ∧ ∀ z ∈ domain φ,
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (TangentSpace (𝓡∂ 4) (param φ z)),
      (∀ μ, b μ = frame φ z (finCongr finrank_euclideanSpace_fin μ)) ∧
        b.orientation = o.toFun (param φ z)

/-- The chart `φ` is a **product chart** for the metric: in it the metric is `h(x) + dy²`, with
`h` a metric in the tangential coordinates `x` that does not depend on `y`.

See more: standard textbooks
Convention: Gram matrices at two points with the same tangential coordinates are equal. -/
def IsProductChart (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) : Prop :=
  φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W ∧
    (∀ z ∈ domain φ, gram g φ z 3 3 = 1 ∧ ∀ a : Fin 3, gram g φ z a.castSucc 3 = 0) ∧
    ∀ z ∈ domain φ, ∀ z' ∈ domain φ, Fin.init z = Fin.init z' → gram g φ z = gram g φ z'

/-- The Riemannian four-manifold with boundary is **a product near its boundary**: every boundary
point lies in a product chart, so that near the boundary the metric is `h + dy²` with `y` the
distance to the boundary.

See more: mazzeo-witten-nahm-pole-boundary p.5
See more: mazzeo-witten-nahm-pole-boundary p.36
Convention: a condition near the boundary only, stated by charts, and no global decomposition `W × I`; on a compact manifold it is the same as an isometry of a neighbourhood of the boundary `Y` with `Y × [0, δ)`. -/
def IsProductNearBoundary (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞
      (EuclideanSpace ℝ (Fin 4)) (fun x : W => TangentSpace (𝓡∂ 4) x)) : Prop :=
  ∀ x ∈ (𝓡∂ 4).boundary W, ∃ φ, x ∈ φ.source ∧ IsProductChart g φ

end KapustinWitten

end
