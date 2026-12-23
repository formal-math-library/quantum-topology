/-
The 4-manifold obtained from the ball by attaching 2-handles along a framed link.
-/
import Canon.Kirby.Dotted

/-!
# 2-handlebodies

A framed link `L` with `n` components in `S³ = ∂B⁴` gives a compact smooth oriented 4-manifold
with boundary: the ball with one handle `D² × D²` attached along a tubular neighbourhood of each
component, the parallels of the tubes having the linking numbers prescribed by the framings, and
the corners rounded.  As for the 0-trace of a knot, which is the case of one component of
framing `0`, the manifold is described by a relation.

## Main definitions

* `Kirby.IsTwoHandlebodyData o T φ g η`: maps of the 0-handle and of the 2-handles exhibiting
  `(W, o)` as the 2-handlebody of the tube `T`.
* `Kirby.IsTwoHandlebody L W o`: the oriented 4-manifold `(W, o)` is the 2-handlebody of the
  framed link `L`.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Kirby

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- The map `g` of the ball and the maps `η i` of the handles are the homeomorphism `φ` of the
trace of the tube `T` with `W` read on these pieces, they are smooth with bijective differential
up to and on the boundary except at the tori where corners are rounded, and in the open ball `g`
carries the standard orientation of `ℝ⁴` to `o`. -/
def IsTwoHandlebodyData {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]
    (o : Manifold.Orientation I W) (T : Knot.Tube K) (φ : Trace (attachingMap T) ≃ₜ W)
    (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin n → ℂ × ℂ → W) : Prop :=
  (∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
    g p = φ (Trace.ball (attachingMap T) p)) ∧
  (∀ (i : Fin n) (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1),
    η i ((q.1 : ℂ), (q.2 : ℂ)) = φ (Trace.handle (attachingMap T) i q)) ∧
  (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 \ ⋃ i, Subtype.val '' T.boundaryTorus i,
    IsLocalDiffeomorphWithinAt I g (closedBall 0 1) p) ∧
  (∀ i, ∀ q ∈ (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) \
      (sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1),
    IsLocalDiffeomorphWithinAt I (η i) (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) q) ∧
  ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
    (Manifold.Orientation.euclidean 4).PreservesAt o g p

/-- The oriented manifold `(W, o)` is the 4-manifold obtained from `B⁴` by attaching 2-handles
along the framed link `L` in its boundary sphere: the 2-handlebody `B⁴(L)`.

The manifold `W` is smooth, and there is a tube `T` of `L` such that the parallel
`t ↦ T i (t, 1)` of each component has linking number with it equal to its framing, together with
a homeomorphism with `W` of the trace of the attaching maps of this tube which is, on the ball
and on each handle, a diffeomorphism up to and on the boundary away from the tori
`∂D² × ∂D²`, where the corners are rounded, and which carries the standard orientation of the
open ball to `o`.

See more: sullivan-zhang-kirby-belts-categorified p.25
See more: hrw-kirby-color-khovanov p.6
Convention: a relation up to diffeomorphism, on manifolds of any model; handles are `D² × D²` glued along `∂D² × D²`; corners are rounded, so only continuity is asked at them; `o` extends the orientation of `B⁴ ⊂ ℝ⁴`; the orientations of the components play no part; no components gives the ball. -/
def IsTwoHandlebody (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (W : Type*) [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]
    (o : Manifold.Orientation I W) : Prop :=
  IsManifold I ∞ W ∧
  ∃ T : Knot.Tube L.toLink, (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
    ∃ (φ : Trace (attachingMap T) ≃ₜ W) (g : EuclideanSpace ℝ (Fin 4) → W)
      (η : Fin n → ℂ × ℂ → W), IsTwoHandlebodyData o T φ g η

end Kirby

end
