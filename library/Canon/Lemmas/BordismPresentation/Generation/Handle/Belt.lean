/-
Belt circles of handles of index one.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.Basic

/-!
# Belt circles

The solid cylinder of a handle of index one meets the outgoing end in a tube, whose middle
circle is the belt of the handle.

## Main definitions

* `BordismPresentation.Handle.HasBelt W c`: the bordism `W` is a handle of index one with belt
  circle `c`.
-/

open scoped Manifold ContDiff unitInterval
open Set Function Metric BordismB

noncomputable section

namespace BordismPresentation.Handle

variable {L L' : ClosedOrientedManifold 2}

/-- A bordism is a handle of index one with belt `c` when, for some decomposition into a cylinder
on the incoming end and a solid cylinder, the set `c` of the outgoing end is the middle circle
of the side of the solid cylinder. -/
def HasBelt (W : BordismB L L') (c : Set L'.carrier) : Prop :=
  ∃ (d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier) (e : L.carrier × I → W.carrier)
    (h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier),
    IsDiscPair d ∧ IsEndCylinder W e ∧ Continuous h ∧ Injective h ∧
    range e ∪ range h = univ ∧ (∀ z, h (0, z) = e (d false z, 1)) ∧
    (∀ z, h (1, z) = e (d true z, 1)) ∧ (∀ q, h q ∈ range e → q.1 = 0 ∨ q.1 = 1) ∧
    W.outEnd '' c =
      h '' {q | (q.1 : ℝ) = 1 / 2 ∧ ‖(q.2 : EuclideanSpace ℝ (Fin 2))‖ = 1}

end BordismPresentation.Handle
