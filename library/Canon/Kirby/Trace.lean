/-
The trace of surgery: the 4-ball with 2-handles attached along solid tori in its boundary sphere.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The trace of surgery

Let `t i : S¹ × D² → S³`, `i : Fin m`, be a family of maps of solid tori into the unit sphere of
`ℝ⁴` (in the intended use: pairwise disjoint closed tubular neighbourhoods of the components of a
link, parametrised according to a framing).

* `Kirby.Trace t`: the space obtained from the closed unit ball `B⁴` by attaching `m` handles
  `D² × D²`, the part `∂D² × D²` of the `i`-th handle being glued to `B⁴` by `t i`.
* `Kirby.Trace.ball`, `Kirby.Trace.handle`: the canonical maps of the ball and of the handles into
  the trace.
* `Kirby.Trace.exterior t`: the points of the sphere outside the open solid tori.
* `Kirby.Trace.surgeredSphere t`: the part of the trace made of the exterior and of the parts
  `D² × ∂D²` of the handles; for the tube of a link it is the boundary of the trace.

Here `S¹` is Mathlib's `Circle`, `D²` is the closed unit disc of `ℂ`, and `S³`, `B⁴` are the unit
sphere and the closed unit ball of `EuclideanSpace ℝ (Fin 4)`.  These are topological spaces only:
no smooth structure and no orientation is put on them here.
-/

open Metric

noncomputable section

namespace Kirby

variable {m : ℕ}

/-- The gluing relation of `Kirby.Trace`: for `a` on the unit circle and `b` in the unit disc, the
point `t i (a, b)` of the boundary sphere of the ball is related to the point `(a, b)` of the
`i`-th handle. -/
def traceRel (t : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (x y : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
      Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) : Prop :=
  ∃ (i : Fin m) (a : Circle) (b : closedBall (0 : ℂ) 1),
    x = Sum.inl ⟨t i (a, b), sphere_subset_closedBall (t i (a, b)).2⟩ ∧
      y = Sum.inr (i, ⟨a, mem_closedBall_zero_iff.2 a.norm_coe.le⟩, b)

/-- The trace of the attaching maps `t i : S¹ × D² → S³`, `i : Fin m`: the quotient of the
disjoint union of the closed unit ball `B⁴` of `ℝ⁴` and of `m` handles `D² × D²` that glues, for
every `i`, the part `∂D² × D²` of the `i`-th handle to the ball along `t i`, so that `(a, b)` with
`|a| = 1` becomes the point `t i (a, b)` of the sphere `S³ = ∂B⁴`.  It is a topological space,
with the quotient topology of the disjoint union.  This is a construction step of
`Kirby.IsSurgery`, where the `t i` parametrise disjoint closed tubular neighbourhoods of the
components of a framed link, the curve `t i (·, 1)` being a parallel of the `i`-th component that
links it as many times as its framing says; those conditions are not part of this construction,
which is made for arbitrary maps `t i`. -/
def Trace (t : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Type :=
  Quot (traceRel t)
deriving TopologicalSpace

namespace Trace

variable (t : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- The canonical map of the ball `B⁴` into the trace. -/
def ball (x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) : Trace t :=
  Quot.mk _ (Sum.inl x)

/-- The canonical map of the `i`-th handle `D² × D²` into the trace. -/
def handle (i : Fin m) (p : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) : Trace t :=
  Quot.mk _ (Sum.inr (i, p))

/-- The points of the sphere `S³` that lie in none of the open solid tori `t i (S¹ × int D²)`. -/
def exterior : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | ∀ (i : Fin m) (a : Circle) (b : closedBall (0 : ℂ) 1), ‖(b : ℂ)‖ < 1 → t i (a, b) ≠ x}

/-- The sphere surgered along the attaching maps `t i : S¹ × D² → S³`, as a subset of the trace:
the classes of the points of the sphere `S³ = ∂B⁴` that lie in none of the open solid tori
`t i (S¹ × int D²)`, together with the parts `D² × ∂D²` of the handles.  So each solid torus
`t i (S¹ × D²)` of the sphere is replaced by the solid torus `D² × ∂D²`, whose meridian
`∂D² × {b}` is glued to the curve `t i (·, b)`.  When the `t i` parametrise disjoint closed
tubular neighbourhoods of the components of a link, this subset is the boundary of the trace, the
space obtained from the sphere by surgery along the solid tori.  It is a topological space with
the subspace topology; no orientation is put on it here.  This is a construction step of
`Kirby.IsSurgery`, made for arbitrary maps `t i`. -/
def surgeredSphere : Set (Trace t) :=
  (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      ball t ⟨x, sphere_subset_closedBall x.2⟩) '' exterior t ∪
    ⋃ i, handle t i '' {p | ‖(p.2 : ℂ)‖ = 1}

end Trace

end Kirby

end
