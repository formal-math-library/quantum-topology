/-
Fibred submanifolds in normal position with a disc system, and their sections on the discs.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.EdgeArcs
import Canon.Knot.StateSurfaceGuts.Proofs.Interface
import Canon.Manifold3.CharacteristicSubmanifold

/-!
# Normal fibred submanifolds

A fibred submanifold is normal against a disc system when it is a product in each closed slab,
its frontier meets each disc in finitely many chords between different edges, and each part of
the frontier in a ball is a square between two different sides.  A component of its section of a
disc meets some edges, and lies in one region on either side.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.IsNormalFibred`.
* `SkeinStructure.Guts.DiscSystem.meetingEdges`: the edges met by a component of a section.
* `SkeinStructure.Guts.DiscSystem.region`: the components in the balls.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} (D : DiscSystem P m)

/-- The section of `C` by the middle disc `i`. -/
def middleTrace (C : Set X) (i : Fin m) : Set (closedBall (0 : ℂ) 1) :=
  {z | D.slab i (z, 0) ∈ C}

/-- The edges met by the component of `z` in the section of `C` by the disc `i`. -/
def meetingEdges (C : Set X) (i : Fin m) (z : closedBall (0 : ℂ) 1) : Set (Fin (D.sides i)) :=
  {j | (connectedComponentIn (D.middleTrace C i) z ∩ D.edgeArc i j).Nonempty}

/-- The component of `x` in the part of `C` in the balls. -/
def region (C : Set X) (x : X) : Set X :=
  connectedComponentIn (C ∩ D.cut) x

/-- A fibred submanifold in normal position against the discs. -/
structure IsNormalFibred (C : Set X) : Prop where
  isFibred : Manifold3.IsFibredSubmanifold P C
  slab_mem_iff : ∀ i z (t : ℝ), |t| ≤ 1 → (D.slab i (z, t) ∈ C ↔ D.slab i (z, 0) ∈ C)
  finite_chords : ∀ i,
    (connectedComponentIn (D.middleTrace (frontier C) i) '' D.middleTrace (frontier C) i).Finite
  chord : ∀ i, ∀ z ∈ D.middleTrace (frontier C) i, ∃ q : C(I, closedBall (0 : ℂ) 1),
    IsEmbedding q ∧ range q = connectedComponentIn (D.middleTrace (frontier C) i) z ∧
      q 0 ∈ D.edges i ∧ q 1 ∈ D.edges i ∧ q 1 ∉ connectedComponentIn (D.edges i) (q 0) ∧
      ∀ s, ‖(q s : ℂ)‖ = 1 → s = 0 ∨ s = 1
  square : ∀ x ∈ frontier C ∩ D.cut, ∃ (c : C(I × I, X)) (w w' : Fin m × Bool),
    w ≠ w' ∧ IsEmbedding c ∧ range c = connectedComponentIn (frontier C ∩ D.cut) x ∧
      (∀ s, c (0, s) ∈ range (D.side w.1 w.2)) ∧ (∀ s, c (1, s) ∈ range (D.side w'.1 w'.2)) ∧
      ∀ p, c p ∈ P ↔ p.2 = 0 ∨ p.2 = 1

variable {D}

/-- The section of a normal fibred submanifold is read the same on both sides. -/
theorem IsNormalFibred.side_mem_iff {C : Set X} (hC : D.IsNormalFibred C) (i : Fin m) (b : Bool)
    (z : closedBall (0 : ℂ) 1) : D.side i b z ∈ C ↔ z ∈ D.middleTrace C i :=
  hC.slab_mem_iff i z (height b) (by cases b <;> simp [height])

end SkeinStructure.Guts.DiscSystem

end
