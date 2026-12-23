/-
The 0-trace of a knot in the three-sphere.
-/
import Canon.Kirby.Dotted

/-!
# The 0-trace of a knot

The 0-trace `X₀(K)` of a knot `K` in `S³ = ∂B⁴` is the compact smooth oriented 4-manifold with
boundary made from the ball `B⁴` and one 2-handle `D² × D²`, glued along a tubular neighbourhood
of `K` in such a way that the parallels of the tube do not link `K`, the corners being rounded.
It is determined up to diffeomorphism, so it is described by a relation between knots and
manifolds rather than by a chosen type.

## Main definitions

* `Kirby.IsZeroTrace K W o`: the oriented 4-manifold `(W, o)` is the 0-trace of the knot `K`.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Kirby

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The maps `φ`, `g`, `η` exhibit `(W, o)` as the trace of the attaching map of the tube `T`:
`g` and `η` are `φ` on the ball and on the handle, each is smooth with bijective differential up to
and on its boundary away from the torus where the corner is rounded, and in the open ball `g`
carries the standard orientation of `ℝ⁴` to `o`. -/
def IsZeroTraceData {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]
    (o : Manifold.Orientation I W) (T : Knot.Tube K) (φ : Trace (attachingMap T) ≃ₜ W)
    (g : EuclideanSpace ℝ (Fin 4) → W) (η : ℂ × ℂ → W) : Prop :=
  (∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
    g p = φ (Trace.ball (attachingMap T) p)) ∧
  (∀ q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1,
    η ((q.1 : ℂ), (q.2 : ℂ)) = φ (Trace.handle (attachingMap T) 0 q)) ∧
  (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 \ Subtype.val '' T.boundaryTorus 0,
    IsLocalDiffeomorphWithinAt I g (closedBall 0 1) p) ∧
  (∀ q ∈ (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) \
      (sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1),
    IsLocalDiffeomorphWithinAt I η (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) q) ∧
  ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
    (Manifold.Orientation.euclidean 4).PreservesAt o g p

/-- The oriented manifold `(W, o)` is the **0-trace** `X₀(K)` of the knot `K` of the three-sphere.

Convention: a relation up to diffeomorphism, on manifolds of any model; framing 0 is linking number 0 of a parallel with the knot; the handle is `D² × D²` with `∂D² × D²` glued; the corner is rounded, so only continuity is asked there; `o` extends the standard orientation of `B⁴ ⊂ ℝ⁴`. 

The trace `X` of the source, the ball `B⁴` with a 2-handle attached along a tube of framing 0 and
the corner straightened in collar coordinates, exists, is unique up to oriented diffeomorphism and
is in this relation: `Kirby.IsZeroTrace.exists_unique_rounded`.  Rounding the corner with a smooth
profile gives the same `X`: `Kirby.isRoundedZeroTrace_iff`, `Kirby.IsZeroTrace.exists_unique_model`.

At the corner the relation asks only continuity.  The theorems on traces do not depend on this: each
`W` in it has the oriented interior of `X` (`Kirby.IsZeroTrace.exists_homeomorph_interior`) and
embeds in the same manifolds without boundary (`Kirby.IsZeroTrace.exists_isSmoothEmbedding_iff`).
Any two such `W` embed in the interior of each other: `Kirby.IsZeroTrace.exists_embedding`. The
Conway knot and its companion have the same `X` (`Knot.conwayKnot_exists_companion_same_trace`).  No
proof is known that `W` is always diffeomorphic to `X`: it would imply the smooth Schoenflies
conjecture in dimension four.

In detail: for a tube `T` of `K` whose parallel has linking number `0` with `K`, `W` is the ball
with a handle `D² × D²` glued along `T`.  The maps of both are smooth with bijective differential
off the torus of the corner, and that of the ball respects the orientations.

See more: beke-hayden-tour-dimension-four p.24
See more: piccirillo-conway-knot-not p.2 -/
def IsZeroTrace (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (W : Type*) [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]
    (o : Manifold.Orientation I W) : Prop :=
  IsManifold I ∞ W ∧
  ∃ T : Knot.Tube K, (T.corePair 0).sphereLinkingNumber 0 1 = 0 ∧
    ∃ (φ : Trace (attachingMap T) ≃ₜ W) (g : EuclideanSpace ℝ (Fin 4) → W) (η : ℂ × ℂ → W),
      IsZeroTraceData o T φ g η

end Kirby

end
