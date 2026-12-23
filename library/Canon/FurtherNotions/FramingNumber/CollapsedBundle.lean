/-
The vector bundle to which the tangent bundle of a four-manifold descends when its framed
boundary is collapsed to a point.
-/
import Canon.Lemmas.KTheory.Collapse
import Canon.Manifold.FramingNumber
import Canon.Topology.VectorBundle.Oriented

/-!
# The tangent bundle of a four-manifold with its framed boundary collapsed

Let `W` be a compact oriented four-manifold with boundary `M`, and `τ` a framing of `M`.  Along `M`
the outward normal `ν` and `τ` form a frame of the tangent bundle `TW`.  When `M` is collapsed to a
point, this frame identifies the tangent spaces of `W` at the points of `M` with one another, and
`TW` descends to an oriented real vector bundle `E` of rank four over `W/M`.  The characteristic
classes of `E` are those of `TW` relative to the frame.

## Main definition

* `ComparisonTheorems.FramingNumber.CollapsedTangentBundle W τ`: the bundle `E` over `W/M` to which `TW`
  descends, with the map `TW → E`.
-/

open Bundle Module
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.FramingNumber

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The pointed space `W/M`: the manifold `W` bounded by `M` with its boundary collapsed to the base
point. -/
abbrev CollapsedSpace (W : BordismB.Bounding (𝓡 3) M o) : Type :=
  KTheory.Collapse W.carrier (((𝓡∂ 1).prod (𝓡 3)).boundary W.carrier)

/-- The map `W → W/M`. -/
abbrev collapse (W : BordismB.Bounding (𝓡 3) M o) : C(W.carrier, CollapsedSpace W) :=
  KTheory.collapseIncl _

/-- The frame `(ν, τ)` of the tangent space of `W` at the point `p` of its boundary `M`: the outward
normal `ν`, which is minus the first coordinate vector of the collar, then the three vectors of the
framing `τ`. -/
def boundaryFrame (W : BordismB.Bounding (𝓡 3) M o)
    (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (p : M) (i : Fin 4) :
    TangentSpace ((𝓡∂ 1).prod (𝓡 3)) (W.collar (Manifold.halfLineMk 0, p)) :=
  mfderiv ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)) W.collar (Manifold.halfLineMk 0, p)
    (Manifold.collarFrame τ (Manifold.halfLineMk 0, p) i)

/-- An oriented real vector bundle `E` of rank four over `W/M` to which the tangent bundle `TW` of
the compact oriented four-manifold `W` **descends**, when its boundary `M` is collapsed to a point,
by the trivialisation of `TW` along `M` with the frame `(ν, τ)` of the outward normal and the
framing `τ`.  It comes with linear isomorphisms of the tangent spaces of `W` onto the fibres of `E`
which

* form a continuous map `TW → E` over `W → W/M`;
* take the `i`-th vector of the frame at any two points of `M` to one and the same vector of `E`;
* carry the orientation of `W` to that of `E`.

There is such a bundle for every smooth positive framing `τ`, and any two are isomorphic by an
isomorphism that respects the orientations and the maps from `TW`.

See more: Kirby and Melvin, Canonical framings for 3-manifolds (1999), §1
See more: Randal-Williams, Characteristic classes and K-theory, proof of Proposition 3.3.2
Convention: `W/M` is pointed: if `M` is empty, it is `W` with an isolated base point, over which `E` is any oriented vector space of dimension four; the outward normal is that of the collar of `W`. -/
structure CollapsedTangentBundle (W : BordismB.Bounding (𝓡 3) M o)
    (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) extends
    VectorBundleOfRank ℝ (CollapsedSpace W) 4 where
  /-- The orientation of `E`. -/
  orientation : VectorBundleOrientation (EuclideanSpace ℝ (Fin 4)) E
  /-- The isomorphism of the tangent space of `W` at `x` onto the fibre of `E` over the image of
  `x`. -/
  fiberEquiv : ∀ x : W.carrier, TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x ≃ₗ[ℝ] E (collapse W x)
  /-- The map `TW → E` is continuous. -/
  continuous_fiberEquiv : Continuous fun v : TangentBundle ((𝓡∂ 1).prod (𝓡 3)) W.carrier =>
    TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) (collapse W v.proj) (fiberEquiv v.proj v.2)
  /-- Each vector of the frame `(ν, τ)` has the same image at all points of `M`. -/
  fiberEquiv_boundaryFrame : ∀ (p q : M) (i : Fin 4),
    TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) _ (fiberEquiv _ (boundaryFrame W τ p i)) =
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) _ (fiberEquiv _ (boundaryFrame W τ q i))
  /-- The isomorphisms carry the orientation of `W` to that of `E`. -/
  map_orientation : ∀ x : W.carrier,
    _root_.Orientation.reindex ℝ _ (finCongr (by simp))
      (_root_.Orientation.map (Fin (finrank ℝ Manifold.BoundingModel)) (fiberEquiv x)
        (W.orientation.toFun x)) = orientation.orientation (collapse W x)

end ComparisonTheorems.FramingNumber
