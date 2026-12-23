/-
Combinatorial link diagrams: crossings with four cyclically ordered ends, arcs, over/under data.
-/
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Combinatorial link diagrams

A link diagram is recorded by its crossings, the four ends of strands at each crossing in their
counterclockwise order, the arcs joining these ends, the labelling of the ends as over or under,
and the number of components that meet no crossing.  The record is that of a diagram in the
plane: the graph it describes, with these cyclic orders at its vertices, is planar.

## Main definitions

* `Diagram.PD`: a link diagram, as a labelled planar graph given by its code.
* `Diagram.PD.numComponentsB`: the number of link components of a diagram.
* `Diagram.PD.smooth`, `Diagram.PD.numCircles`: the smoothing of the crossings prescribed by a
  state of a diagram (`Diagram.PD.State`), and the number of circles it produces.
* `Diagram.PD.Orientation`, `Diagram.PD.sign`, `Diagram.PD.writhe`: orientations, local writhe of
  a crossing, total writhe.
* `Diagram.PD.mirror`, `Diagram.PD.crossingChange`: change of all crossings, or of one.
* `Diagram.PD.Iso`: two codes that differ by a relabelling.

## Main statements

* `Diagram.PD.numFaces_eq`: Euler's formula for a diagram, in terms of its crossings, faces and
  connected pieces.
-/

namespace Diagram

/-- The number of cycles of a permutation of a finite type, fixed points included. -/
def numCycles {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) : ℕ :=
  haveI : DecidableRel (Equiv.Perm.SameCycle.setoid σ).r := fun a b =>
    inferInstanceAs (Decidable (σ.SameCycle a b))
  Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid σ))

/-- The quarter turn about the crossings: it takes each of the four ends of strands at a crossing
to the next end counterclockwise at the same crossing. -/
def quarterTurn (n : ℕ) : Equiv.Perm (Fin n × ZMod 4) where
  toFun d := (d.1, d.2 + 1)
  invFun d := (d.1, d.2 - 1)
  left_inv d := by simp
  right_inv d := by simp

/-- The number of faces cut out by `n` crossings whose ends are joined in pairs by the arcs
`edge`, when every connected piece is drawn on a closed surface of its own with the ends at each
crossing in counterclockwise order: following an arc and then turning to the next end
counterclockwise runs once around the boundary of a face. -/
def faceCount {n : ℕ} (edge : Fin n × ZMod 4 → Fin n × ZMod 4) (h : ∀ d, edge (edge d) = d) : ℕ :=
  numCycles (quarterTurn n * Function.Involutive.toPerm edge h)

/-- The crossings that can be reached from the crossing `c` along at most `k` of the arcs
`edge`. -/
def reach {n : ℕ} (edge : Fin n × ZMod 4 → Fin n × ZMod 4) (c : Fin n) : ℕ → Finset (Fin n)
  | 0 => {c}
  | k + 1 => reach edge c k ∪
      (reach edge c k).biUnion fun c' => Finset.univ.image fun i => (edge (c', i)).1

/-- The number of connected pieces into which the arcs `edge` join `n` crossings. -/
def pieceCount {n : ℕ} (edge : Fin n × ZMod 4 → Fin n × ZMod 4) : ℕ :=
  (Finset.univ.image fun c => reach edge c n).card

/-- The arcs `edge` pair the ends at `n` crossings as in a diagram on the sphere.  A connected
piece with `v` crossings has `2 v` arcs and at most `v + 2` faces, and by Euler's formula it has
`v + 2` faces exactly when the closed surface on which it is drawn, with the ends at each crossing
in counterclockwise order, is a sphere; so the pairing is planar when its faces number
`n + 2 * pieceCount edge`. -/
def IsPlanarPairing {n : ℕ} (edge : Fin n × ZMod 4 → Fin n × ZMod 4) : Prop :=
  ∃ h : ∀ d, edge (edge d) = d, faceCount edge h = n + 2 * pieceCount edge

instance {n : ℕ} (edge : Fin n × ZMod 4 → Fin n × ZMod 4) : Decidable (IsPlanarPairing edge) :=
  inferInstanceAs (Decidable (∃ _ : ∀ d, edge (edge d) = d, _))

/-- For arcs known to pair the ends, planarity is Euler's count of the faces. -/
theorem isPlanarPairing_iff {n : ℕ} {edge : Fin n × ZMod 4 → Fin n × ZMod 4}
    (h : ∀ d, edge (edge d) = d) :
    IsPlanarPairing edge ↔ faceCount edge h = n + 2 * pieceCount edge :=
  ⟨fun ⟨_, hp⟩ => hp, fun hp => ⟨h, hp⟩⟩

/-- A link diagram with `numCrossings` crossings, in combinatorial terms: a labelled planar graph
with vertices of degree four, together with a number of loops.  The pairs `(c, 0)`, `(c, 1)`,
`(c, 2)`, `(c, 3)` are the four ends of strands at the crossing `c`, in their cyclic order,
counterclockwise, and are called darts.  Every arc between two consecutive crossings joins two
darts, and `edge` exchanges them.  The label `isOver` tells whether a dart lies on the
overcrossing or on the undercrossing strand of its crossing; the labels alternate around the
crossing, so the darts `(c, 0)` and `(c, 2)` lie on one strand through `c` and `(c, 1)` and
`(c, 3)` on the other.  The number `loops` counts the components without crossings.  Finally
`planar` says that the graph is drawn in the plane, or on the sphere, with these cyclic orders at
its crossings (`Diagram.IsPlanarPairing`, Euler's formula for each connected piece).  The diagram
may be empty (no crossings, no loops).

Every link diagram in the plane has such a code (`Diagram.PD.exists_presents` in
`Canon/Lemmas/Diagram/Presents.lean`).

See more: hass-lagarias-pippenger-complexity p.8
See more: purcell-hyperbolic-knot-theory p.15
Convention: the planar graph is given by its code, up to isotopy of the sphere and the places of its pieces: four ends at each crossing counterclockwise, `edge` pairing the ends of each edge, Euler's formula V - E + F = 2 for each connected piece; `isOver` is true on the overcrossing ends, `loops` counts loops. -/
structure PD where
  /-- The number of crossings. -/
  numCrossings : ℕ
  /-- The arc leaving a crossing at the dart `d` ends at the dart `edge d`. -/
  edge : Fin numCrossings × ZMod 4 → Fin numCrossings × ZMod 4
  /-- Following an arc from its second end returns to its first end. -/
  edge_edge : ∀ d, edge (edge d) = d := by decide
  /-- The two ends of an arc are different darts. -/
  edge_ne : ∀ d, edge d ≠ d := by decide
  /-- Whether a dart lies on the overcrossing strand of its crossing. -/
  isOver : Fin numCrossings × ZMod 4 → Bool
  /-- Around a crossing, overcrossing and undercrossing darts alternate. -/
  isOver_rot : ∀ c i, isOver (c, i + 1) = !isOver (c, i) := by decide
  /-- The number of components without crossings. -/
  loops : ℕ
  /-- The diagram is drawn on the sphere: Euler's formula for each connected piece. -/
  [planar : Fact (IsPlanarPairing edge)]

/-- A pairing of the ends at no crossing is planar: the code of a diagram without crossings. -/
instance isPlanarPairing_zero (edge : Fin 0 × ZMod 4 → Fin 0 × ZMod 4) :
    Fact (IsPlanarPairing edge) :=
  ⟨by
    obtain rfl : edge = id := funext fun d => d.1.elim0
    decide⟩

namespace PD

instance (D : PD) : Fact (IsPlanarPairing D.edge) := D.planar

/-- The labelling of the darts in which the strand through the darts `1` and `3` of a crossing
`c` is the overcrossing when `b c` is true, and the strand through `0` and `2` otherwise. -/
def overOfOdd {n : ℕ} (b : Fin n → Bool) (d : Fin n × ZMod 4) : Bool :=
  decide (d.2 = 1 ∨ d.2 = 3) == b d.1

theorem overOfOdd_rot {n : ℕ} (b : Fin n → Bool) (c : Fin n) (i : ZMod 4) :
    overOfOdd b (c, i + 1) = !overOfOdd b (c, i) := by
  have key : ∀ (t : Bool) (j : ZMod 4),
      (decide (j + 1 = 1 ∨ j + 1 = 3) == t) = !(decide (j = 1 ∨ j = 3) == t) := by decide
  exact key (b c) i

/-- The crossings of a diagram. -/
abbrev Crossing (D : PD) : Type := Fin D.numCrossings

/-- The darts of a diagram: the ends of strands at the crossings. -/
abbrev Dart (D : PD) : Type := D.Crossing × ZMod 4

/-- The next dart counterclockwise at the same crossing. -/
def rot (D : PD) (d : D.Dart) : D.Dart := (d.1, d.2 + 1)

/-- The dart across the crossing on the same strand. -/
def opp (D : PD) (d : D.Dart) : D.Dart := (d.1, d.2 + 2)

/-- Whether the strand through the darts `1` and `3` of a crossing is the overcrossing. -/
def oddOver (D : PD) (c : D.Crossing) : Bool := D.isOver (c, 1)

/-- The labels of the four darts of a crossing are determined by the label of the dart `1`. -/
theorem isOver_eq (D : PD) (c : D.Crossing) (i : ZMod 4) :
    D.isOver (c, i) = (decide (i = 1 ∨ i = 3) == D.oddOver c) := by
  have key : ∀ f : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) →
      ∀ j, f j = (decide (j = 1 ∨ j = 3) == f 1) := by decide
  exact key (fun j => D.isOver (c, j)) (D.isOver_rot c) i

/-- The dart before a given one around its crossing carries the other label. -/
theorem isOver_sub_one (D : PD) (c : D.Crossing) (i : ZMod 4) :
    D.isOver (c, i - 1) = !D.isOver (c, i) := by
  have h := D.isOver_rot c (i - 1)
  rw [sub_add_cancel] at h
  rw [h, Bool.not_not]

/-- The arcs, as a permutation of the darts. -/
def edgePerm (D : PD) : Equiv.Perm D.Dart :=
  Function.Involutive.toPerm D.edge D.edge_edge

/-- Counterclockwise rotation about the crossings, as a permutation of the darts. -/
def rotPerm (D : PD) : Equiv.Perm D.Dart where
  toFun := D.rot
  invFun d := (d.1, d.2 - 1)
  left_inv d := by simp [rot]
  right_inv d := by simp [rot]

/-- Passage across the crossings along the strands, as a permutation of the darts. -/
def oppPerm (D : PD) : Equiv.Perm D.Dart where
  toFun := D.opp
  invFun d := (d.1, d.2 - 2)
  left_inv d := by simp [opp]
  right_inv d := by simp [opp]

/-- The number of components of the link drawn by a diagram.  Passing along an arc and then
across a crossing to the opposite dart follows a component; every component with crossings is
followed in this way in its two directions, and the components without crossings are added.

See more: hass-lagarias-pippenger-complexity p.8
See more: cdm-vassiliev-book p.20 -/
def numComponentsB (D : PD) : ℕ := numCycles (D.oppPerm * D.edgePerm) / 2 + D.loops

/-- The number of faces of a diagram on the sphere: following an arc and then turning to the next
dart counterclockwise runs once around the boundary of a face.  A diagram that is not connected
is drawn with each connected piece on a sphere of its own. -/
def numFaces (D : PD) : ℕ := numCycles (D.rotPerm * D.edgePerm)

/-- The crossings that can be reached from `c` along at most `k` arcs. -/
def ball (D : PD) (c : D.Crossing) : ℕ → Finset D.Crossing
  | 0 => {c}
  | k + 1 => D.ball c k ∪ (D.ball c k).biUnion fun c' => Finset.univ.image fun i => (D.edge (c', i)).1

/-- The number of connected pieces of the diagram that contain a crossing. -/
def numPieces (D : PD) : ℕ := (Finset.univ.image fun c => D.ball c D.numCrossings).card

theorem faceCount_edge (D : PD) : faceCount D.edge D.edge_edge = D.numFaces := rfl

theorem reach_edge (D : PD) (c : D.Crossing) (k : ℕ) : reach D.edge c k = D.ball c k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [reach, ball, ih]

theorem pieceCount_edge (D : PD) : pieceCount D.edge = D.numPieces := by
  simp only [pieceCount, numPieces, reach_edge]

/-- **Euler's formula** for a link diagram: a diagram with `v` crossings, and hence `2 v` arcs,
has `v + 2` faces when it is connected, and in general two more faces than crossings for each
of its connected pieces, every piece being drawn on a sphere of its own. -/
theorem numFaces_eq (D : PD) : D.numFaces = D.numCrossings + 2 * D.numPieces := by
  rw [← D.faceCount_edge, ← D.pieceCount_edge]
  exact (isPlanarPairing_iff D.edge_edge).1 D.planar.out

/-- Euler's formula for a diagram, as a proposition: the form in which lemmas take planarity as
a hypothesis.  It holds for every diagram (`Diagram.PD.isPlanar`). -/
def IsPlanar (D : PD) : Prop := D.numFaces = D.numCrossings + 2 * D.numPieces

instance (D : PD) : Decidable D.IsPlanar := inferInstanceAs (Decidable (_ = _))

theorem isPlanar (D : PD) : D.IsPlanar := D.numFaces_eq

/-- A state of a diagram assigns to every crossing one of its two smoothings: `false` is the
`0`-resolution, or `A`-smoothing, and `true` the `1`-resolution, or `B`-smoothing.  A state is
thus the indicator of the set of crossings that get the `B`-smoothing. -/
abbrev State (D : PD) : Type := D.Crossing → Bool

/-- The smoothing of the crossings prescribed by a state `s`, as a pairing of the darts at each
crossing: the two arcs replacing the crossing join each dart `d` to `smooth s d`.  The
`A`-smoothing joins each dart of the overcrossing strand to the next dart clockwise, the
`B`-smoothing joins it to the next dart counterclockwise.

See more: futer-kalfagianni-purcell-slopes p.2
See more: rasmussen-slice-genus p.3
Convention: a state is the indicator of the crossings that get the B-smoothing (1-resolution); the others get the A-smoothing (0-resolution), which turns clockwise from the over strand; a smoothing is recorded as the pairing of the four darts of a crossing by its two new arcs. -/
def smooth (D : PD) (s : D.State) (d : D.Dart) : D.Dart :=
  if D.isOver d = s d.1 then (d.1, d.2 + 1) else (d.1, d.2 - 1)

theorem smooth_involutive (D : PD) (s : D.State) : Function.Involutive (D.smooth s) := by
  rintro ⟨c, i⟩
  by_cases hc : D.isOver (c, i) = s c
  · have e1 : D.smooth s (c, i) = (c, i + 1) := if_pos hc
    have hc' : ¬ D.isOver (c, i + 1) = s c := by
      rw [D.isOver_rot c i, hc]
      cases s c <;> simp
    rw [e1]
    exact (if_neg hc').trans (congrArg (Prod.mk c) (add_sub_cancel_right i 1))
  · have e1 : D.smooth s (c, i) = (c, i - 1) := if_neg hc
    have hc' : D.isOver (c, i - 1) = s c := by
      rw [D.isOver_sub_one c i]
      revert hc
      cases D.isOver (c, i) <;> cases s c <;> simp
    rw [e1]
    exact (if_pos hc').trans (congrArg (Prod.mk c) (sub_add_cancel i 1))

/-- The smoothing of a state, as a permutation of the darts. -/
def smoothPerm (D : PD) (s : D.State) : Equiv.Perm D.Dart := (D.smooth_involutive s).toPerm

/-- The number of circles into which the smoothing of a state `s` turns the diagram.  Passing
along an arc and then along the smoothing of a crossing follows a circle; every circle through a
smoothed crossing is followed in this way in its two directions, and the components without
crossings are added.

See more: futer-kalfagianni-purcell-slopes p.2
Convention: the state circles are counted on the code of the diagram, as the closed curves made of arcs and smoothing arcs (each gives two cycles of the permutation, one per direction) plus the loops; they are the state circles of the diagram in the projection plane. -/
def numCircles (D : PD) (s : D.State) : ℕ := numCycles (D.smoothPerm s * D.edgePerm) / 2 + D.loops

/-- An orientation of a diagram: `out d` tells whether the strand leaves its crossing at the dart
`d`.  An arc leaves one of its ends and arrives at the other, a strand arrives at a crossing on
one side and leaves it on the opposite side, and each component without crossings carries one of
its two directions.

See more: cdm-vassiliev-book p.21
See more: cdm-vassiliev-book p.20 -/
structure Orientation (D : PD) where
  /-- Whether the strand leaves the crossing at this dart. -/
  out : D.Dart → Bool
  /-- An arc leaves exactly one of its two ends. -/
  out_edge : ∀ d, out (D.edge d) = !out d
  /-- A strand leaves a crossing opposite to where it arrives. -/
  out_opp : ∀ d, out (D.opp d) = !out d
  /-- The direction of each component without crossings. -/
  loopDir : Fin D.loops → Bool

/-- The local writhe of a crossing of an oriented diagram: `+1` at a positive crossing, where the
direction of the under strand is obtained from that of the over strand by a counterclockwise
quarter turn, and `-1` at a negative crossing.

See more: cdm-vassiliev-book p.22
Convention: a crossing is positive when the over strand turns counterclockwise onto the under strand, directions taken into account (the right-handed rule); the left-handed trefoil has writhe -3. -/
def sign (D : PD) (o : D.Orientation) (c : D.Crossing) : ℤ :=
  if (o.out (c, 0) == o.out (c, 1)) != D.oddOver c then 1 else -1

/-- The writhe of an oriented diagram: the sum of the local writhes of its crossings.

See more: cdm-vassiliev-book p.22 -/
def writhe (D : PD) (o : D.Orientation) : ℤ := ∑ c, D.sign o c

/-- The diagram with the crossing `c` changed: the over strand at `c` becomes the under strand and
the under strand the over strand; everything else is kept.

See more: standard textbooks -/
def crossingChange (D : PD) (c : D.Crossing) : PD :=
  { D with
    isOver := fun d => if d.1 = c then !D.isOver d else D.isOver d
    isOver_rot := fun c' i => by
      by_cases h : c' = c
      · simp [h, D.isOver_rot c i]
      · simp [h, D.isOver_rot c' i] }

/-- The mirror image of a diagram: over and under are exchanged at every crossing.

See more: ozsvath-szabo-knot-invariants p.2 -/
def mirror (D : PD) : PD :=
  { D with
    isOver := fun d => !D.isOver d
    isOver_rot := fun c i => by rw [D.isOver_rot c i] }

/-- Two codes describe the same diagram when they differ by a relabelling: a bijection `e` of the
crossings together with a rotation `r c` of the labels of the four darts at each crossing, which
carries arcs to arcs and over strands to over strands, and the same number of components without
crossings.

See more: standard textbooks -/
def Iso (D D' : PD) : Prop :=
  D.loops = D'.loops ∧ ∃ (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4),
    (∀ c i, D'.edge (e c, i + r c) =
      (e (D.edge (c, i)).1, (D.edge (c, i)).2 + r (D.edge (c, i)).1)) ∧
    ∀ c i, D'.isOver (e c, i + r c) = D.isOver (c, i)

instance (D D' : PD) : Decidable (D.Iso D') := by
  unfold Iso
  infer_instance

end PD

end Diagram
