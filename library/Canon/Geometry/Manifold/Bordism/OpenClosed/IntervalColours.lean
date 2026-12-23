/-
The colour pair of an interval component of the black boundary.
-/
import Canon.Geometry.Manifold.Bordism.OpenClosed

/-!
# The colours of an interval of the black boundary

The black boundary `∂₀` of an `S`-coloured open-closed cobordism is a compact curve, so each of
its connected components is a circle or an interval.  The two end points of an interval are
corners of the surface and lie on the coloured boundary `∂₁`, where each of them has a colour.
The orientation of the surface orders the two end points, and the interval is assigned the pair
of their colours in that order.

## Main definitions

* `OpenClosedCobordism.AssignsColourPair C I a b`: the cobordism `C` assigns the colour pair
  `(a, b)` to the interval `I` of its black boundary.
-/

open Set Module
open scoped Manifold ContDiff

universe u v

namespace OpenClosedCobordism

/-- The `S`-coloured open-closed cobordism `C` *assigns the colour pair* `(a, b)` to the interval
`I` of its black boundary: `I` is a connected component of the black boundary `∂₀ C`, and there
is a diffeomorphism `φ` from `[0, 1]` onto `I`, a smooth map on `[0, 1]` with image `I` that has
an inverse `ψ` smooth on `I`, which preserves the orientation for the orientation that the
surface induces on its boundary, whose two end points `φ 1` and `φ 0` lie on the coloured
boundary `∂₁ C`, and such that `a` is the colour of the connected component of `φ 1` in `∂₁ C`
and `b` is the colour of the connected component of `φ 0`.  Preserving the orientation means
that at each time `t` strictly between `0` and `1`, every basis of the tangent plane at `φ t`
that consists of a vector pointing out of the surface followed by the velocity of `φ` at `t` is
positively oriented.

See more: lauda-pfeiffer-open-closed-strings p.14
Convention: the source does not say which orientation the boundary inherits; here it is the outward-normal-first one, an outward vector followed by a positive tangent vector of the boundary being a positive basis of the surface, checked at the times `t` with `0 < t < 1`, as the end points are corners. -/
def AssignsColourPair {S : Type v} (C : OpenClosedCobordism.{u} S) (I : Set C.carrier)
    (a b : S) : Prop :=
  (∃ x : C.faces.face 0, I = Subtype.val '' connectedComponent x) ∧
    ∃ (φ : ℝ → C.carrier) (ψ : C.carrier → ℝ),
      ContMDiffOn 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2) ∞ φ (Icc 0 1) ∧
      φ '' Icc 0 1 = I ∧
      ContMDiffOn (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) ∞ ψ I ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ψ (φ t) = t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        ∀ e : Basis (Fin 2) ℝ (TangentSpace (modelWithCornersEuclideanQuadrant 2) (φ t)),
          EuclideanQuadrant.IsOutward
              (extChartAt (modelWithCornersEuclideanQuadrant 2) (φ t) (φ t)) (e 0) →
            e 1 = mfderivWithin 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2) φ (Icc 0 1) t
              (1 : ℝ) →
            e.orientation = C.orientation.toFun (φ t)) ∧
      ∃ (h₁ : φ 1 ∈ C.faces.face 1) (h₀ : φ 0 ∈ C.faces.face 1),
        C.colouring (.mk ⟨φ 1, h₁⟩) = a ∧ C.colouring (.mk ⟨φ 0, h₀⟩) = b

end OpenClosedCobordism
