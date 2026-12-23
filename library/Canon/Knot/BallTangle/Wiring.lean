/-
Wirings of a ball with marked points into a larger ball with marked points, after Aiston and
Morton, Idempotents of Hecke algebras of type A, section 4.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Wirings of a ball into a ball

Let `B` be a 3-ball that lies in the interior of a 3-ball `B'`, each with inputs and outputs
marked on its boundary sphere. A wiring of `B` into `B'` consists of framed oriented arcs in the
shell between the two spheres that join the marked points, so that a framed oriented tangle in `B`
together with the arcs of the wiring is a framed oriented tangle in `B'`.

## Main definitions

* `Knot.IsSmoothBall B`: the set `B` of three-space is a smooth closed 3-ball.
* `Knot.BallWiring B PI PO B' PI' PO'`: the wirings of the ball `B` with inputs `PI` and outputs
  `PO` into the ball `B'` with inputs `PI'` and outputs `PO'`.
-/

open Set Metric
open scoped ContDiff Manifold

namespace Knot

/-- The set `B` of three-space is a smooth closed 3-ball: the image of the closed unit ball under
a diffeomorphism of the space onto itself. Its boundary sphere is `frontier B`, the image of the
unit sphere, and its interior is `interior B`. -/
def IsSmoothBall (B : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3), φ '' closedBall 0 1 = B

/-- A wiring of `(B, P)` into `(B', P')`, where `B` and `B'` are smooth 3-balls of three-space,
the set `P` of marked points of the sphere `∂B` is the union of the inputs `PI` and the outputs
`PO`, as many of the one as of the other, and `P'` on `∂B'` is the union of `PI'` and `PO'`. The
ball `B` lies in the interior of `B'`. The wiring consists of finitely many framed oriented arcs,
the images of `[0, 1]` under the smooth maps `arc i`: each is an embedded arc, different arcs do
not meet, and they lie in the shell between the two spheres, which they meet exactly in their end
points and to which they are nowhere tangent. Every marked point is an end of exactly one arc, and
the orientations fit the marking: the arcs start exactly at the outputs of `B` and at the inputs
of `B'`, and they end exactly at the inputs of `B` and at the outputs of `B'`. So `P'` also has as
many inputs as outputs, and the arcs of a tangle in `(B, P)`, which run from inputs to outputs,
are continued by the arcs of the wiring to a curve that runs from the inputs of `B'` to the
outputs of `B'`. Every arc is framed, that is, it has a chosen parallel, given by the smooth field
of vectors `arcFrame i` along it, which is nowhere a multiple of the velocity.

See more: aiston-morton-idempotents-hecke p.9
See more: aiston-morton-idempotents-hecke p.9
Convention: 3-balls are the images of the closed unit ball under diffeomorphisms of `ℝ³`, with `B ⊆ int B'` as sets; arcs are parametrised, transverse to the spheres, framed by a nowhere tangent field; compatible: they start at outputs of `B` or inputs of `B'`, end at inputs of `B` or outputs of `B'`.
-/
structure BallWiring (B PI PO B' PI' PO' : Set (EuclideanSpace ℝ (Fin 3))) where
  isSmoothBall : IsSmoothBall B
  isSmoothBall' : IsSmoothBall B'
  subset_interior : B ⊆ interior B'
  inner_subset_frontier : PI ∪ PO ⊆ frontier B
  outer_subset_frontier : PI' ∪ PO' ⊆ frontier B'
  inner_ncard_eq : PI.ncard = PO.ncard
  /-- The number of arcs. -/
  arcs : ℕ
  /-- The arcs; only the restriction of `arc i` to `[0, 1]` matters. -/
  arc : Fin arcs → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The framing of the arcs; only the restriction of `arcFrame i` to `[0, 1]` matters. -/
  arcFrame : Fin arcs → ℝ → EuclideanSpace ℝ (Fin 3)
  arc_contDiff : ∀ i, ContDiff ℝ ∞ (arc i)
  arcFrame_contDiff : ∀ i, ContDiff ℝ ∞ (arcFrame i)
  arc_deriv_ne_zero : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (arc i) t ≠ 0
  arc_injective : ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    arc i t = arc i' t' → i = i' ∧ t = t'
  arc_mem_shell : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, arc i t ∈ interior B' \ B
  range_arc_zero : range (fun i => arc i 0) = PO ∪ PI'
  range_arc_one : range (fun i => arc i 1) = PI ∪ PO'
  arc_transverse_inner : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
    deriv (arc i) t ∉ tangentConeAt ℝ (frontier B) (arc i t)
  arc_transverse_outer : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
    deriv (arc i) t ∉ tangentConeAt ℝ (frontier B') (arc i t)
  arcFrame_ne_smul : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : ℝ, arcFrame i t ≠ a • deriv (arc i) t

end Knot
