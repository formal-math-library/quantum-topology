import Canon.Bridge.Proofs.ShadowStateSum.Rows.Shape
import Canon.Bridge.Proofs.ShadowStateSum.Rows.Steps
import Canon.Topology.PiecewiseLinear.Shadow.StateSum

/-!
# The blocks in the row of a triangulated shadow

A true vertex has two letters `H` and a shift, a singular vertex of valence two a theta.  On the
bundle of each of their germs are the steps of the germ; a sector is merged from the left by
circles and goes in at its step; the cycle of any other vertex is merged by two circles fewer than
it has nodes.  At each vertex the arcs run positively round it, so a bundle of three lists the
legs of its germ on its first side, and on one of two the left strand leaves upwards.

## Main definitions

* `Canon.ShadowRow.RowBlock`, `Canon.ShadowRow.ThreeJoint`, `Canon.ShadowRow.TwoJoint`: the blocks
  and the pairs of sides.
* `Canon.ShadowRow.blockShape`, `Canon.ShadowRow.blockSide`, `Canon.ShadowRow.arcStrand`,
  `Canon.ShadowRow.blockPattern`: the shape of a block, the sides at its fingers, the triangle and
  the direction of each of its arcs, and its pattern.
* `Canon.ShadowRow.jointSlots`, `Canon.ShadowRow.jointStrand`: the strands of a pair on its first
  side.
* `Canon.ShadowRow.rowHalves`: the half turns of the crossings on a triangle.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex
open Geometry.SimplicialComplex.ShadowPicture (BlockPattern)

namespace Canon.ShadowRow

variable {E : Type} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}

/-- The triangles. -/
abbrev Triangle (T : SimplicialComplex ℝ E) : Type :=
  {t : Finset E // t ∈ T.faces ∧ t.card = 3}

/-- The germs of singular edges, each by its vertex and the other end of its edge. -/
abbrev Germ (T : SimplicialComplex ℝ E) : Type :=
  {e : E × E // T.IsSingularEdge e.1 e.2}

/-- The edges that are not singular, each listed once. -/
abbrev RegularEdge (T : SimplicialComplex ℝ E) : Type :=
  {e : E × E // IsRegularEdge T e.1 e.2 ∧ WellOrderingRel e.1 e.2}

/-- The vertices of edges, off the singular graph. -/
abbrev DiscVertex (T : SimplicialComplex ℝ E) : Type :=
  {v : E // T.branches v = ∅ ∧ ∃ x, IsRegularEdge T v x}

open Classical in
/-- The edge of a vertex off the singular graph to the start of its cycle. -/
def DiscVertex.startEdge (v : DiscVertex T) : RegularEdge T :=
  have h : IsRegularEdge T v.1 (discStart T v.1) := by
    rw [discStart, dif_pos v.2.2]; exact v.2.2.choose_spec
  if hlt : WellOrderingRel v.1 (discStart T v.1) then ⟨(v.1, discStart T v.1), h, hlt⟩
  else ⟨(discStart T v.1, v.1), h.swap,
    ((trichotomous_of WellOrderingRel _ _).resolve_left hlt).resolve_left h.1⟩

/-- The singular vertices of valence two. -/
abbrev PairVertex (T : SimplicialComplex ℝ E) : Type :=
  {v : E // (T.branches v).ncard = 2}

/-- The true vertices. -/
abbrev TrueVertex (T : SimplicialComplex ℝ E) : Type :=
  {v : E // (T.branches v).ncard = 4}

variable (ε : T.RegionOrientation) (F : T.GermFrame)

/-- The sectors with nodes, each by the leg it starts at. -/
abbrev Sector : Type :=
  {s : Germ T × Fin 3 // HasSector ε F s.1.1.1 s.1.1.2 s.2}

/-- The first node of a sector. -/
abbrev sectorStart (s : Sector ε F) : E :=
  F.side s.1.1.1.1 s.1.1.1.2 s.1.2

/-- The blocks. -/
inductive RowBlock : Type
  | pairCore (v : PairVertex T)
  | trueCore (v : TrueVertex T) (part : Fin 3)
  | step (g : Germ T) (j : Fin (germSteps ε F g.1.1 g.1.2).length)
  | sector (s : Sector ε F) (i : Fin (sectorLength ε s.1.1.1.1 (sectorStart ε F s) - 1))
  | disc (v : DiscVertex T) (i : Fin (discLength ε v.1 - 2))

/-- The pairs of three strands or four. -/
inductive ThreeJoint : Type
  | edge (e : FirstEnds F)
  | step (g : Germ T) (j : Fin (germSteps ε F g.1.1 g.1.2).length)
  | core (v : TrueVertex T) (second : Bool)

/-- The pairs of two strands. -/
inductive TwoJoint : Type
  | edge (e : RegularEdge T)
  | sector (s : Sector ε F) (i : Fin (sectorLength ε s.1.1.1.1 (sectorStart ε F s) - 1))
  | disc (v : DiscVertex T) (i : Fin (discLength ε v.1 - 3))

/-- All pairs of sides. -/
abbrev RowJoint : Type := ThreeJoint ε F ⊕ TwoJoint ε F

open Classical in
/-- The side at `v` of the pair of the edge `v y`, and `d` if there is none. -/
def edgeSide (v y : E) (d : RowJoint ε F × Bool) : RowJoint ε F × Bool :=
  if h : T.IsSingularEdge v y ∧ F.isFirst v y then (.inl (.edge ⟨(v, y), h⟩), false)
  else if h : T.IsSingularEdge y v ∧ F.isFirst y v then (.inl (.edge ⟨(y, v), h⟩), true)
  else if h : IsRegularEdge T v y ∧ WellOrderingRel v y then (.inr (.edge ⟨(v, y), h⟩), true)
  else if h : IsRegularEdge T y v ∧ WellOrderingRel y v then (.inr (.edge ⟨(y, v), h⟩), false)
  else d

theorem germSteps_length_pos (v x : E) : 0 < (germSteps ε F v x).length := by
  simp [germSteps, stepList]

/-- The side of the core at a germ. -/
def coreSide (g : Germ T) : RowJoint ε F × Bool :=
  (.inl (.step g ⟨0, germSteps_length_pos ε F _ _⟩), false)

/-- A germ of a vertex of valence two. -/
def PairVertex.germ (v : PairVertex T) (i : Fin 2) : Germ T :=
  ⟨(v.1, F.pairNumbering v.1 i), (F.pair_spec v.1 v.2).1.subset ⟨i, rfl⟩⟩

/-- A germ of a true vertex. -/
def TrueVertex.germ (v : TrueVertex T) (p : Fin 4) : Germ T :=
  ⟨(v.1, F.quadNumbering v.1 p), (F.quad_spec v.1 v.2).1.subset ⟨p, rfl⟩⟩

open Classical in
/-- The core takes the germ at the right finger of a letter `H`. -/
def rightAtCore (v x : E) : Bool :=
  decide ((T.branches v).ncard = 4 ∧
    (F.quadNumbering v 1 = x ∨ F.quadNumbering v 2 = x))

open Classical in
/-- Whether the outer bundle of a step is on the strands `1 2 3` at that step. -/
def outerFlag (g : Germ T) (j : ℕ) : Bool :=
  decide (j + 1 < (germSteps ε F g.1.1 g.1.2).length ∨ F.isFirst g.1.1 g.1.2)

/-- Whether the inner bundle of a step is on the strands `1 2 3` at that step. -/
def innerFlag (g : Germ T) (j : ℕ) : Bool :=
  decide (j = 0) && rightAtCore F g.1.1 g.1.2

/-- The shape of a block. -/
def blockShape : RowBlock ε F → RowShape
  | .pairCore _ => .theta true true
  | .trueCore _ part => ![.bar, .shift, .bar] part
  | .step g j =>
    match (germSteps ε F g.1.1 g.1.2).get j with
    | .theta => .theta (innerFlag F g j) (outerFlag ε F g j)
    | .cross high => .cross high (innerFlag F g j) (outerFlag ε F g j)
    | .mid => .mid
  | .sector _ _ | .disc _ _ => .circle

open Classical in
/-- What is at the node of the sector of a leg, on the step where it is put on: the last pair of
its circles, or the edge of its only node. -/
def sectorKey (g : Germ T) (i : Fin 3) : (RowJoint ε F × Bool) ⊕ (E × E) :=
  if h : HasSector ε F g.1.1 g.1.2 i ∧ 1 < sectorLength ε g.1.1 (F.side g.1.1 g.1.2 i) then
    .inl (.inr (.sector ⟨(g, i), h.1⟩
      ⟨sectorLength ε g.1.1 (F.side g.1.1 g.1.2 i) - 2, by
        have := h.2; dsimp only [sectorStart]; omega⟩), true)
  else .inr (g.1.1, F.side g.1.1 g.1.2 i)

/-- What is at a finger of a block: a side of a pair within its vertex, or the edge from the vertex
to a node of its link. -/
def fingerKey : RowBlock ε F → Fin 5 → (RowJoint ε F × Bool) ⊕ (E × E)
  | .pairCore v, k => .inl (coreSide ε F (v.germ F (if k = 0 then 0 else 1)))
  | .trueCore v part, k =>
    if part = 1 then .inl (.inl (.core v (decide (k ≠ 0))), false)
    else if k = 1 then .inl (.inl (.core v (decide (part = 2))), true)
    else .inl (coreSide ε F (v.germ F
      (if part = 0 then (if k = 0 then 0 else 1) else (if k = 0 then 3 else 2))))
  | .step g j, k =>
    let inner : (RowJoint ε F × Bool) ⊕ (E × E) := .inl (.inl (.step g j), true)
    let outer := if h : (j : ℕ) + 1 < (germSteps ε F g.1.1 g.1.2).length then
        .inl (.inl (.step g ⟨j + 1, h⟩), false)
      else .inr (g.1.1, g.1.2)
    if (germSteps ε F g.1.1 g.1.2).get j = .mid then
      if k = 0 then outer
      else if k = 1 then sectorKey ε F g ((stateAt ε F g.1.1 g.1.2 (j + 1)).order 0)
      else inner
    else if k = 0 then inner else outer
  | .sector s i, k =>
    let node := fun n ↦ chainPoint ε s.1.1.1.1 s.1.1.1.2 (sectorStart ε F s) n
    if k = 0 then
      if (i : ℕ) = 0 then .inr (s.1.1.1.1, node 1)
      else .inl (.inr (.sector s ⟨i - 1, by omega⟩), true)
    else if k = 1 then .inr (s.1.1.1.1, node (i + 2))
    else .inl (.inr (.sector s i), false)
  | .disc v i, k =>
    let node := fun n ↦ chainPoint ε v.1 (discStart T v.1) (nextPoint ε v.1 (discStart T v.1)) n
    if k = 0 then
      if h : (i : ℕ) = 0 then .inr (v.1, node 1)
      else .inl (.inr (.disc v ⟨i - 1, by omega⟩), true)
    else if k = 1 then .inr (v.1, node (i + 2))
    else if h : (i : ℕ) < discLength ε v.1 - 3 then .inl (.inr (.disc v ⟨i, h⟩), false)
    else .inr (v.1, node (i + 3))

/-- A side at the block, for where a node has no edge. -/
def someSide : RowBlock ε F → RowJoint ε F × Bool
  | .pairCore v => coreSide ε F (v.germ F 0)
  | .trueCore v _ => coreSide ε F (v.germ F 0)
  | .step g j => (.inl (.step g j), true)
  | .sector s i => (.inr (.sector s i), false)
  | .disc v _ => (.inr (.edge v.startEdge), false)

/-- The side at a finger of a block. -/
def blockSide (ξ : RowBlock ε F) (k : Fin 5) : RowJoint ε F × Bool :=
  Sum.elim id (fun p ↦ edgeSide ε F p.1 p.2 (someSide ε F ξ)) (fingerKey ε F ξ k)

variable [Nonempty (Triangle T)]

open Classical in
/-- A set of points as a triangle, where it is one. -/
def toTriangle (t : Finset E) : Triangle T :=
  if h : t ∈ T.faces ∧ t.card = 3 then ⟨t, h⟩ else Classical.arbitrary _

/-- A triangle of the walk round `v` through `x` and `y`, counted from that of `v x y`. -/
def chainTriangle (v x y : E) (n : ℕ) : Triangle T :=
  toTriangle {v, chainPoint ε v x y n, chainPoint ε v x y (n + 1)}

/-- A leg of a germ in a bundle: its triangle there, and whether it points forwards. -/
def legStrand (g : Germ T) (s : GermState) (k : Fin 3) : Triangle T × Bool :=
  let y := F.side g.1.1 g.1.2 (s.order k)
  (chainTriangle ε g.1.1 g.1.2 y (if s.passed (s.order k) then sectorLength ε g.1.1 y else 0),
    decide (ε.toFun ![g.1.1, g.1.2, y] = 1))

/-- The leg at a place of the bundle at the core. -/
def coreLeg (g : Germ T) (k : Fin 3) : Triangle T × Bool :=
  legStrand ε F g (stateAt ε F g.1.1 g.1.2 0) k

/-- Opposite. -/
def flipStrand (p : Triangle T × Bool) : Triangle T × Bool :=
  (p.1, !p.2)

/-- The arcs of a circle that merges the node `i + 2` of a walk to those before. -/
def circleStrands (v x y : E) (i : ℕ) : Fin 10 → Triangle T × Bool :=
  let Δ := chainTriangle (T := T) ε v x y
  ![(Δ (i + 1), false), (Δ (i + 2), false), (Δ 0, true), (Δ 0, true), (Δ 0, true), (Δ 0, true),
    (Δ 0, true), (Δ 0, true), (Δ 0, true), (Δ 0, true)]

/-- The arcs of a letter `H` between the germs `g` and `g'`. -/
def barStrands (g g' : Germ T) : Fin 10 → Triangle T × Bool :=
  ![flipStrand (coreLeg ε F g 0), flipStrand (coreLeg ε F g 1), coreLeg ε F g' 2, coreLeg ε F g' 1,
    flipStrand (coreLeg ε F g 2), coreLeg ε F g 0, coreLeg ε F g 0, coreLeg ε F g 0,
    coreLeg ε F g 0, coreLeg ε F g 0]

/-- The triangle of an arc of a block and whether it runs backwards from its pattern. -/
def arcStrand : RowBlock ε F → Fin 10 → Triangle T × Bool
  | .pairCore v, j =>
    flipStrand (coreLeg ε F (v.germ F 0) (![0, 1, 2, 0, 0, 0, 0, 0, 0, 0] j))
  | .trueCore v part, j =>
    ![barStrands ε F (v.germ F 0) (v.germ F 1),
      fun j ↦ flipStrand (coreLeg ε F (v.germ F (![0, 0, 1, 1, 0, 0, 0, 0, 0, 0] j))
        (![0, 1, 1, 2, 0, 0, 0, 0, 0, 0] j)),
      barStrands ε F (v.germ F 3) (v.germ F 2)] part j
  | .step g n, j =>
    let inner := legStrand ε F g (stateAt ε F g.1.1 g.1.2 n)
    let outer := legStrand ε F g (stateAt ε F g.1.1 g.1.2 (n + 1))
    if (germSteps ε F g.1.1 g.1.2).get n = .mid then
      ![((outer 0).1, false), ((inner 0).1, false), flipStrand (outer 1), flipStrand (outer 2),
        inner 0, inner 0, inner 0, inner 0, inner 0, inner 0] j
    else inner (![2, 1, 0, 0, 0, 0, 0, 0, 0, 0] j)
  | .sector s i, j =>
    circleStrands ε s.1.1.1.1 s.1.1.1.2 (sectorStart ε F s) i j
  | .disc v i, j =>
    circleStrands ε v.1 (discStart T v.1) (nextPoint ε v.1 (discStart T v.1)) i j

/-- The pattern of a block. -/
def blockPattern (ξ : RowBlock ε F) : BlockPattern :=
  (blockShape ε F ξ).pattern.turn fun j ↦ (arcStrand ε F ξ j).2

/-- The used strands of a pair, counted on its first side. -/
def jointSlots : RowJoint ε F → Finset (Fin 4)
  | .inl (.edge _) => threeSlots false
  | .inl (.step g j) => threeSlots (innerFlag F g j)
  | .inl (.core _ _) => Finset.univ
  | .inr _ => {1, 2}

/-- Three strands spread over the slots of a bundle of three. -/
def spreadThree {α : Type*} (a : Bool) (f : Fin 3 → α) : Fin 4 → α :=
  cond a ![f 0, f 0, f 1, f 2] ![f 0, f 1, f 2, f 2]

/-- The bundle of two with the triangles `l` and `r`, the left one leaving upwards. -/
def doubleStrand (l r : Triangle T) : Fin 4 → Triangle T × Bool :=
  ![(l, true), (l, true), (r, false), (r, false)]

/-- The triangle and the direction of a strand of a pair on its first side. -/
def jointStrand : RowJoint ε F → Fin 4 → Triangle T × Bool
  | .inl (.edge e) =>
    spreadThree false (legStrand ε F ⟨e.1, e.2.1⟩ ⟨id, fun _ ↦ false⟩)
  | .inl (.step g j) =>
    spreadThree (innerFlag F g j) (legStrand ε F g (stateAt ε F g.1.1 g.1.2 j))
  | .inl (.core v second) =>
    let g := v.germ F (cond second 3 0)
    let g' := v.germ F (cond second 2 1)
    ![coreLeg ε F g 0, coreLeg ε F g 1, coreLeg ε F g' 1, coreLeg ε F g' 2]
  | .inr (.edge e) =>
    doubleStrand (toTriangle {e.1.1, e.1.2, prevPoint ε e.1.1 e.1.2})
      (toTriangle {e.1.1, e.1.2, nextPoint ε e.1.1 e.1.2})
  | .inr (.sector s i) =>
    let Δ := chainTriangle (T := T) ε s.1.1.1.1 s.1.1.1.2 (sectorStart ε F s)
    doubleStrand (Δ 0) (Δ (i + 2))
  | .inr (.disc v i) =>
    let Δ := chainTriangle (T := T) ε v.1 (discStart T v.1) (nextPoint ε v.1 (discStart T v.1))
    doubleStrand (Δ 0) (Δ (i + 2))

open Classical in
/-- The half turns that all crossings of the row give a triangle. -/
def rowHalves (Δ : Triangle T) : ℤ :=
  ∑ᶠ (ξ : RowBlock ε F) (j : Fin 10),
    if (arcStrand ε F ξ j).1 = Δ then (blockShape ε F ξ).halves j else 0

end Canon.ShadowRow
