/-
Raw codes of diagrams: crossings, arcs and over/under labels, with no condition of planarity.
-/
import Canon.Diagram.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Raw codes

A raw code has the data of a diagram code, the crossings with their four cyclically ordered
darts, the arcs pairing the darts, the over/under labels and the number of components without
crossings, but it need not be the code of a diagram drawn on the sphere.  Raw codes are a tool of
proofs: a construction that produces the data of a code from other data (a permutation of the
passages of a plane curve, a Gauss code, a relabelling of the arcs) lives here until its result is
shown to be planar.

## Main definitions

* `Diagram.RawPD`: raw codes.
* `Diagram.RawPD.numFaces`, `Diagram.RawPD.numPieces`, `Diagram.RawPD.IsPlanar`: the faces and the
  connected pieces of a raw code, and Euler's formula for the sphere.
* `Diagram.RawPD.Orientation`: the directions of the strands of a raw code.
* `Diagram.PD.toRaw`: the raw code of a diagram code.
* `Diagram.RawPD.toPD`: the diagram code of a planar raw code, and `Diagram.RawPD.isPlanar_iff`:
  planarity of a raw code is the condition `Diagram.IsPlanarPairing` on its arcs.
-/

namespace Diagram

/-- A raw code with `numCrossings` crossings.  The pairs `(c, i)` with `i` modulo `4` are the four
ends of strands at the crossing `c`, in their cyclic order, and are called darts; `edge` exchanges
the two ends of every arc; `isOver` tells whether a dart lies on the overcrossing strand, and the
labels alternate around each crossing; `loops` counts the components without crossings.  No
condition of planarity is imposed. -/
structure RawPD where
  /-- The number of crossings. -/
  numCrossings : ℕ
  /-- The arc leaving a crossing at the dart `d` ends at the dart `edge d`. -/
  edge : Fin numCrossings × ZMod 4 → Fin numCrossings × ZMod 4
  /-- Following an arc from its second end returns to its first end. -/
  edge_edge : ∀ d, edge (edge d) = d
  /-- The two ends of an arc are different darts. -/
  edge_ne : ∀ d, edge d ≠ d
  /-- Whether a dart lies on the overcrossing strand of its crossing. -/
  isOver : Fin numCrossings × ZMod 4 → Bool
  /-- Around a crossing, overcrossing and undercrossing darts alternate. -/
  isOver_rot : ∀ c i, isOver (c, i + 1) = !isOver (c, i)
  /-- The number of components without crossings. -/
  loops : ℕ

namespace RawPD

/-- The crossings of a raw code. -/
abbrev Crossing (D : RawPD) : Type := Fin D.numCrossings

/-- The darts of a raw code: the ends of strands at the crossings. -/
abbrev Dart (D : RawPD) : Type := D.Crossing × ZMod 4

/-- The next dart counterclockwise at the same crossing. -/
def rot (D : RawPD) (d : D.Dart) : D.Dart := (d.1, d.2 + 1)

/-- The dart across the crossing on the same strand. -/
def opp (D : RawPD) (d : D.Dart) : D.Dart := (d.1, d.2 + 2)

/-- Whether the strand through the darts `1` and `3` of a crossing is the overcrossing. -/
def oddOver (D : RawPD) (c : D.Crossing) : Bool := D.isOver (c, 1)

/-- The arcs, as a permutation of the darts. -/
def edgePerm (D : RawPD) : Equiv.Perm D.Dart :=
  Function.Involutive.toPerm D.edge D.edge_edge

/-- Counterclockwise rotation about the crossings, as a permutation of the darts. -/
def rotPerm (D : RawPD) : Equiv.Perm D.Dart where
  toFun := D.rot
  invFun d := (d.1, d.2 - 1)
  left_inv d := by simp [rot]
  right_inv d := by simp [rot]

/-- The number of faces of the connected pieces of a raw code, each piece drawn on a closed
surface of its own: following an arc and then turning to the next dart counterclockwise runs once
around the boundary of a face. -/
def numFaces (D : RawPD) : ℕ := numCycles (D.rotPerm * D.edgePerm)

/-- The crossings that can be reached from `c` along at most `k` arcs. -/
def ball (D : RawPD) (c : D.Crossing) : ℕ → Finset D.Crossing
  | 0 => {c}
  | k + 1 => D.ball c k ∪ (D.ball c k).biUnion fun c' => Finset.univ.image fun i => (D.edge (c', i)).1

/-- The number of connected pieces of a raw code that contain a crossing. -/
def numPieces (D : RawPD) : ℕ := (Finset.univ.image fun c => D.ball c D.numCrossings).card

/-- A raw code is planar when it can be drawn on the sphere: by Euler's formula, when its faces
number `numCrossings + 2 * numPieces`. -/
def IsPlanar (D : RawPD) : Prop := D.numFaces = D.numCrossings + 2 * D.numPieces

instance (D : RawPD) : Decidable D.IsPlanar := inferInstanceAs (Decidable (_ = _))

/-- An orientation of a raw code: `out d` tells whether the strand leaves its crossing at the dart
`d`.  An arc leaves one of its ends and arrives at the other, a strand arrives at a crossing on
one side and leaves it on the opposite side, and each component without crossings carries one of
its two directions. -/
structure Orientation (D : RawPD) where
  /-- Whether the strand leaves the crossing at this dart. -/
  out : D.Dart → Bool
  /-- An arc leaves exactly one of its two ends. -/
  out_edge : ∀ d, out (D.edge d) = !out d
  /-- A strand leaves a crossing opposite to where it arrives. -/
  out_opp : ∀ d, out (D.opp d) = !out d
  /-- The direction of each component without crossings. -/
  loopDir : Fin D.loops → Bool

variable (D : RawPD)

/-- The rotation permutation applied to a dart. -/
theorem rotPerm_apply (d : D.Dart) : D.rotPerm d = D.rot d :=
  rfl

/-- The arc permutation applied to a dart. -/
theorem edgePerm_apply (d : D.Dart) : D.edgePerm d = D.edge d :=
  rfl

end RawPD

/-- The raw code of a diagram code: the same crossings, arcs, labels and loops. -/
def PD.toRaw (D : PD) : RawPD :=
  ⟨D.numCrossings, D.edge, D.edge_edge, D.edge_ne, D.isOver, D.isOver_rot, D.loops⟩

/-- The faces of the raw code of a diagram code are the faces of the diagram code. -/
theorem PD.numFaces_toRaw (D : PD) : D.toRaw.numFaces = D.numFaces :=
  rfl

/-- The crossings reached along the arcs of the raw code of a diagram code. -/
theorem PD.ball_toRaw (D : PD) (c : D.Crossing) (k : ℕ) : D.toRaw.ball c k = D.ball c k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [RawPD.ball, PD.ball, ih]; rfl

/-- The connected pieces of the raw code of a diagram code are the pieces of the diagram code. -/
theorem PD.numPieces_toRaw (D : PD) : D.toRaw.numPieces = D.numPieces :=
  congrArg Finset.card (Finset.image_congr fun c _ => D.ball_toRaw c D.numCrossings)

/-- The faces of a raw code are the faces cut out by its arcs. -/
theorem RawPD.faceCount_edge (R : RawPD) : faceCount R.edge R.edge_edge = R.numFaces :=
  rfl

/-- The crossings reached along the arcs of a raw code. -/
theorem RawPD.reach_edge (R : RawPD) (c : R.Crossing) (k : ℕ) :
    reach R.edge c k = R.ball c k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [reach, RawPD.ball, ih]

/-- The connected pieces of a raw code are the pieces into which its arcs join its crossings. -/
theorem RawPD.pieceCount_edge (R : RawPD) : pieceCount R.edge = R.numPieces := by
  simp only [pieceCount, RawPD.numPieces, RawPD.reach_edge]

/-- A raw code is planar exactly when its arcs are a planar pairing of the ends of strands: the
condition that a diagram code carries. -/
theorem RawPD.isPlanar_iff (R : RawPD) : R.IsPlanar ↔ IsPlanarPairing R.edge := by
  rw [isPlanarPairing_iff R.edge_edge, R.faceCount_edge, R.pieceCount_edge]
  rfl

/-- The diagram code of a planar raw code: the same crossings, arcs, labels and loops. -/
def RawPD.toPD (R : RawPD) (h : R.IsPlanar) : PD where
  numCrossings := R.numCrossings
  edge := R.edge
  edge_edge := R.edge_edge
  edge_ne := R.edge_ne
  isOver := R.isOver
  isOver_rot := R.isOver_rot
  loops := R.loops
  planar := ⟨R.isPlanar_iff.1 h⟩

/-- The raw code of the diagram code of a planar raw code is the raw code itself. -/
theorem RawPD.toRaw_toPD (R : RawPD) (h : R.IsPlanar) : (R.toPD h).toRaw = R :=
  rfl

end Diagram
