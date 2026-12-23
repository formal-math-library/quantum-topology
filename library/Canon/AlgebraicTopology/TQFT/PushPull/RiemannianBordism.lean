import Canon.Geometry.Manifold.Bordism.Cobordism
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Bordisms with Riemannian metrics

This file sets up the data of the Riemannian bordism category. An object is a closed oriented
manifold carrying a Riemannian metric. A morphism is a compact oriented Riemannian manifold whose
boundary is isometrically identified with the source and the target, and whose metric splits as a
product close to the boundary.

## Main definitions

* `RiemannianClosedManifold d`: the objects, closed oriented `d`-manifolds with a Riemannian
  metric; the bordisms between them have dimension `d + 1`.
* `RiemannianCobordism M₀ M₁`: the bordisms from `M₀` to `M₁`, with a Riemannian metric which
  near each end is the product metric of a collar.
* `RiemannianCobordism.IsGluing`: the relation saying that one Riemannian bordism is the result of
  gluing two others along the end they share.
-/

open Set Topology
open ClosedOrientedManifold
open scoped Manifold ContDiff

noncomputable section

universe u

local notation "𝓑" k:max =>
  ModelWithCorners.prod (𝓡 k) (𝓡∂ 1)

/-- A closed oriented manifold of dimension `d` equipped with a `C^∞` Riemannian metric. The
metric gives an inner product `metric.inner y` on the tangent space at every point `y`, and
smoothness means that `y ↦ metric.inner y` is a smooth section of the bundle of bilinear forms on
the tangent bundle. Such manifolds are the objects of the Riemannian bordism category in
dimension `d + 1`.

See more: fht-consistent-orientation-moduli p.3
See more: fht-consistent-orientation-moduli p.3
-/
structure RiemannianClosedManifold (d : ℕ)
    extends ClosedOrientedManifold.{u} d where
  metric : Bundle.RiemannianMetric (fun q : carrier ↦ TangentSpace (𝓡 d) q)
  contMDiff_metric :
    ContMDiff (𝓡 d)
      ((𝓡 d).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin d) →L[ℝ]
          EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
      ∞
      fun q : carrier ↦
        Bundle.TotalSpace.mk'
          (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) q (metric.inner q)

/-- The collar of width `r` over `M`, namely `M × [0, r)`, as a subset of `M × [0, ∞)`: it
consists of the pairs `(y, t)` with `t < r`. -/
def RiemannianClosedManifold.collar {d : ℕ}
    (M : RiemannianClosedManifold.{u} d) (r : ℝ) : Set (M.carrier × EuclideanHalfSpace 1) :=
  {q | q.2.1 0 < r}

/-- A cobordism `W` from `M₀` to `M₁` together with a `C^∞` Riemannian metric that is a product
near the boundary. As for closed manifolds, the metric is a family of inner products
`metric.inner x` on the tangent spaces, smooth in `x`.

The product condition asks for a width `ε > 0` and for maps `c₀ : M₀ × [0, ∞) → W` and
`c₁ : M₁ × [0, ∞) → W` such that
* at `t = 0` they are the inclusions of the incoming and of the outgoing end;
* restricted to `M₀ × [0, ε)` and `M₁ × [0, ε)`, they combine to an open embedding of the
  disjoint union of these collars;
* at the points of the collars they are smooth, and the metric of `W` pulls back along them to
  the product metric `g + dt²`.

It follows that both ends are included isometrically. The outgoing end `M₁` is written `Y₁` in the
convention below.

See more: fht-consistent-orientation-moduli p.3
See more: fht-consistent-orientation-moduli p.3

Convention: each collar is parametrised by the distance t, 0 ≤ t < ε, from its end, so the outgoing collar Y₁ × (-ε, 0] of the source is read through t ↦ -t; the boundary is oriented as for cobordisms, outward vector last.
-/
structure RiemannianCobordism {d : ℕ}
    (M₀ M₁ : RiemannianClosedManifold.{u} d)
    extends Cobordism M₀.toClosedOrientedManifold M₁.toClosedOrientedManifold where
  metric : Bundle.RiemannianMetric (fun z : W ↦ TangentSpace (𝓑 d) z)
  contMDiff_metric :
    ContMDiff (𝓑 d)
      ((𝓑 d).prod
        𝓘(ℝ,
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
            EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))
      ∞
      fun z : W ↦
        Bundle.TotalSpace.mk'
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
            EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) z (metric.inner z)
  exists_collar :
    ∃ δ : ℝ, 0 < δ ∧
      ∃ (c₀ : M₀.carrier × EuclideanHalfSpace 1 → W)
        (c₁ : M₁.carrier × EuclideanHalfSpace 1 → W),
        (∀ a, c₀ (a, 0) = inclIn a) ∧
        (∀ b, c₁ (b, 0) = inclOut b) ∧
        IsOpenEmbedding
          (Sum.elim ((M₀.collar δ).domRestrict c₀) ((M₁.collar δ).domRestrict c₁)) ∧
        (∀ q ∈ M₀.collar δ, ContMDiffAt (𝓑 d) (𝓑 d) ∞ c₀ q ∧ ∀ ξ η,
          metric.inner (c₀ q) (mfderiv (𝓑 d) (𝓑 d) c₀ q ξ) (mfderiv (𝓑 d) (𝓑 d) c₀ q η) =
            M₀.metric.inner q.1 ξ.1 η.1 + inner ℝ ξ.2 η.2) ∧
        ∀ q ∈ M₁.collar δ, ContMDiffAt (𝓑 d) (𝓑 d) ∞ c₁ q ∧ ∀ ξ η,
          metric.inner (c₁ q) (mfderiv (𝓑 d) (𝓑 d) c₁ q ξ) (mfderiv (𝓑 d) (𝓑 d) c₁ q η) =
            M₁.metric.inner q.1 ξ.1 η.1 + inner ℝ ξ.2 η.2

/-- The statement that `V` is the Riemannian bordism got by gluing `V₁` to `V₂` along `M₁`. It
asks for smooth closed embeddings `V₁ → V` and `V₂ → V` that are isometric, in that the metric of
`V` pulls back to the given ones, and orientation preserving. Together their images fill `V`, and
their intersection is precisely the image of `M₁`, where the two embeddings coincide. Finally,
the incoming end of `V` is that of `V₁`, and its outgoing end is that of `V₂`.

See more: fht-consistent-orientation-moduli p.3
-/
def RiemannianCobordism.IsGluing {d : ℕ}
    {M₀ M₁ M₂ : RiemannianClosedManifold.{u} d} (V₁ : RiemannianCobordism M₀ M₁)
    (V₂ : RiemannianCobordism M₁ M₂) (V : RiemannianCobordism M₀ M₂) : Prop :=
  ∃ (f : V₁.W → V.W) (g : V₂.W → V.W),
    ContMDiff (𝓑 d) (𝓑 d) ∞ f ∧
    IsClosedEmbedding f ∧
    (∀ z ξ η,
      V.metric.inner (f z) (mfderiv (𝓑 d) (𝓑 d) f z ξ) (mfderiv (𝓑 d) (𝓑 d) f z η) =
        V₁.metric.inner z ξ η) ∧
    ContMDiff (𝓑 d) (𝓑 d) ∞ g ∧
    IsClosedEmbedding g ∧
    (∀ z ξ η,
      V.metric.inner (g z) (mfderiv (𝓑 d) (𝓑 d) g z ξ) (mfderiv (𝓑 d) (𝓑 d) g z η) =
        V₂.metric.inner z ξ η) ∧
    V₁.orientation.IsPreservedBy V.orientation f ∧
    V₂.orientation.IsPreservedBy V.orientation g ∧
    range f ∪ range g = univ ∧
    range f ∩ range g = range (f ∘ V₁.inclOut) ∧
    f ∘ V₁.inclOut = g ∘ V₂.inclIn ∧
    f ∘ V₁.inclIn = V.inclIn ∧
    g ∘ V₂.inclOut = V.inclOut
