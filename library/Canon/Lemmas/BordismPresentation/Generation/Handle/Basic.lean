/-
Topological recognition of handles of index zero and one.
-/
import Canon.Bordism.Ends
import Mathlib.Topology.UnitInterval

/-!
# Handles of index zero and one

A bordism `W` of dimension three from a closed surface `L` is a handle of index zero when it is
the disjoint union of a cylinder on `L` and a closed ball.  It is a handle of index one along a
pair `d` of smoothly embedded planes in `L` when it is the union of such a cylinder and a closed
solid cylinder, attached to the top of the former along the two closed unit discs of `d`.  The
conditions are topological: only continuity and injectivity of the maps are asked, so that pieces
with corners can be used as they are.

## Main definitions

* `BordismPresentation.Handle.IsDiscPair d`: two disjoint smoothly embedded planes.
* `BordismPresentation.Handle.IsZeroHandle W`: a handle of index zero.
* `BordismPresentation.Handle.IsOneHandle W d`: a handle of index one with feet `d`.
-/

open scoped Manifold ContDiff unitInterval
open Set Function Metric BordismB

noncomputable section

namespace BordismPresentation.Handle

variable {L L' L'' : ClosedOrientedManifold 2}

/-- A pair of disjoint smoothly embedded planes in a surface; their closed unit discs are the
feet of a handle of index one. -/
structure IsDiscPair (d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier) : Prop where
  /-- Each plane is a local diffeomorphism. -/
  isLocalDiffeomorph : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (d i)
  /-- The two planes are embedded and disjoint. -/
  injective : Injective (uncurry d)

/-- A cylinder on the incoming end of a bordism: an embedding of `L × [0, 1]` with bottom the
incoming end. -/
structure IsEndCylinder (W : BordismB L L') (c : L.carrier × I → W.carrier) : Prop where
  /-- The cylinder is continuous. -/
  continuous : Continuous c
  /-- The cylinder is embedded. -/
  injective : Injective c
  /-- The bottom of the cylinder is the incoming end. -/
  apply_zero : ∀ x, c (x, 0) = W.inEnd x

/-- A bordism is a handle of index zero when it consists of a cylinder on its incoming end and
of a closed ball disjoint from it. -/
def IsZeroHandle (W : BordismB L L') : Prop :=
  ∃ (c : L.carrier × I → W.carrier)
    (b : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → W.carrier),
    IsEndCylinder W c ∧ Continuous b ∧ Injective b ∧ IsCompl (range c) (range b)

/-- A bordism is a handle of index one with feet the closed unit discs of `d` when it consists of
a cylinder on its incoming end and of a solid cylinder `[0, 1] × D²` whose two ends are the discs
at the top of the cylinder and which meets the cylinder in these alone. -/
def IsOneHandle (W : BordismB L L') (d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier) : Prop :=
  IsDiscPair d ∧
  ∃ (c : L.carrier × I → W.carrier)
    (h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier),
    IsEndCylinder W c ∧ Continuous h ∧ Injective h ∧ range c ∪ range h = univ ∧
    (∀ z, h (0, z) = c (d false z, 1)) ∧ (∀ z, h (1, z) = c (d true z, 1)) ∧
    ∀ q, h q ∈ range c → q.1 = 0 ∨ q.1 = 1

/-- The two planes of a pair may be exchanged. -/
theorem IsDiscPair.swap {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier} (hd : IsDiscPair d) :
    IsDiscPair fun i => d (!i) := by
  refine ⟨fun i => hd.isLocalDiffeomorph _, fun p q hpq => ?_⟩
  have := @hd.injective (!p.1, p.2) (!q.1, q.2) hpq
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 this
  exact Prod.ext (Bool.not_inj h₁) h₂

/-- The planes of a pair are disjoint. -/
theorem IsDiscPair.ne {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier} (hd : IsDiscPair d)
    (z w : EuclideanSpace ℝ (Fin 2)) : d false z ≠ d true w := fun h =>
  Bool.false_ne_true (congrArg Prod.fst (@hd.injective (false, z) (true, w) h))

end BordismPresentation.Handle
