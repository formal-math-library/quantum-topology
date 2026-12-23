import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Riemannian manifolds

A Riemannian manifold of dimension `n` is a smooth manifold of dimension `n` together with a
Riemannian metric: on each tangent space a bilinear form that is symmetric and positive definite,
depending smoothly on the point.

## Main definitions

* `RiemannianManifold n`: the Riemannian manifolds of dimension `n`, each a smooth manifold with
  its Riemannian metric.

The metric of a Riemannian manifold is a smooth Riemannian metric of Mathlib on the tangent
bundle, a `Bundle.ContMDiffRiemannianMetric`, and each of these makes the manifold a Riemannian
manifold; this is proved with the tests.
-/

open scoped Manifold ContDiff
open Bundle

universe u

/-- A Riemannian manifold of dimension `n`: a smooth manifold `M` of dimension `n`, that is a
Hausdorff space with a countable basis and a smooth atlas modelled on `ℝⁿ`, together with a
Riemannian metric `g` on `M`: for every point `p` a bilinear form `g_p` on the tangent space at
`p` that is symmetric and positive definite, the family `p ↦ g_p` being a smooth section of the
bundle of bilinear forms on the tangent spaces. With the coordinates that the tangent space at
`p` has as a copy of `ℝⁿ`, the metric is `g_p(v, w) = ∑ g_{ij}(p) vⁱ wʲ` with the coefficients
`g_{ij}(p) = g_p(e_i, e_j)`.

See more: clay-harmonic-analysis-trace-formula p.280
See more: milne-intro-shimura-varieties p.6
See more: milne-intro-shimura-varieties p.6
See more: clay-harmonic-analysis-trace-formula p.280
Convention: a manifold is Hausdorff with a countable basis and has no boundary; the bilinear forms are continuous, as all are in finite dimension; smooth dependence on the point: the family is a smooth section (`ContMDiffSection`) of the vector bundle of bilinear forms on the tangent spaces. -/
structure RiemannianManifold (n : ℕ) where
  /-- The set of points of the manifold. -/
  carrier : Type u
  /-- The topology of the manifold. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- The manifold is a Hausdorff space. -/
  [t2Space : T2Space carrier]
  /-- The topology of the manifold has a countable basis. -/
  [secondCountableTopology : SecondCountableTopology carrier]
  /-- The atlas of the manifold, with charts in `ℝⁿ`. -/
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin n)) carrier]
  /-- The changes of charts are smooth. -/
  [isManifold : IsManifold (𝓡 n) ∞ carrier]
  /-- The Riemannian metric: a bilinear form on each tangent space. -/
  metric (p : carrier) : TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ
  /-- The metric is symmetric. -/
  metric_symm (p : carrier) (v w : TangentSpace (𝓡 n) p) : metric p v w = metric p w v
  /-- The metric is positive definite. -/
  metric_pos (p : carrier) (v : TangentSpace (𝓡 n) p) : v ≠ 0 → 0 < metric p v v
  /-- The metric is a smooth 2-tensor field: it is a smooth section of the bundle of bilinear
  forms on the tangent spaces. -/
  contMDiff_metric :
    ∃ g : ContMDiffSection (𝓡 n)
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∞
        (fun p : carrier => TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ),
      ∀ p : carrier, g p = metric p

namespace RiemannianManifold

variable {n : ℕ} (M : RiemannianManifold.{u} n)

instance instTopologicalSpaceCarrier : TopologicalSpace M.carrier :=
  M.topologicalSpace

instance instT2SpaceCarrier : T2Space M.carrier :=
  M.t2Space

instance instSecondCountableTopologyCarrier : SecondCountableTopology M.carrier :=
  M.secondCountableTopology

instance instChartedSpaceCarrier : ChartedSpace (EuclideanSpace ℝ (Fin n)) M.carrier :=
  M.chartedSpace

instance instIsManifoldCarrier : IsManifold (𝓡 n) ∞ M.carrier :=
  M.isManifold

end RiemannianManifold
