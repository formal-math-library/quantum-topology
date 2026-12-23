/-
Tests for the linking matrix of a link together with a graph.
-/
import Canon.Diagram.Linking.Graph
import Canon.Lemmas.Braid.ClosureInertia
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.FurtherTheory.GraphDiagram.Flow
import Canon.Lemmas.FurtherTheory.GraphDiagram.LinkPart
import Canon.Lemmas.FurtherTheory.GraphDiagram.OfLink
import Canon.Lemmas.ReshetikhinTuraev.ClosureDiagramLinking
import Mathlib.LinearAlgebra.Matrix.Notation

namespace FurtherTheory.GraphPD.Sanity

open scoped Manifold

/-! ### Examples -/

/-- The permutation given by a map that is its own inverse. -/
abbrev pairing {D : Type*} (f : D → D) (h : ∀ d, f (f d) = d) : Equiv.Perm D :=
  Function.Involutive.toPerm f h

/-- Two segments that cross once, the edges `0` and `1`.  The ends `0`, `1`, `2`, `3` of the
crossing lie to the south, east, north and west.  The edge `1` runs from west to east; the edge `0`
runs from south to north if `north` is true, and from north to south otherwise.  The edge `1` is the
upper one exactly when `above` is true. -/
def crossed (above north : Bool) : GraphPD (Fin 2) where
  numCrossings := 1
  numTips := 4
  turn := 1
  arc := pairing (Sum.elim (fun x => Sum.inr x.2) fun i => Sum.inl (0, i)) (by decide)
  arc_arc := by decide
  planar := by decide
  oddOver := fun _ => above
  out := Sum.elim (fun x => (![!north, true, north, false] : Fin 4 → Bool) x.2)
    ![north, false, !north, true]
  out_arc := by revert north; decide
  out_opp := by revert north; decide
  edge := Sum.elim (fun x => (![0, 1, 0, 1] : Fin 4 → Fin 2) x.2) ![0, 1, 0, 1]
  edge_eq_iff := fun d e =>
    Iff.trans (by revert d e; decide) (eqvGen_iff_circleRel (by decide) d e).symm

/-- A graph with two vertices and the edges `1`, `2`, `3` from the first vertex to the second, and a
circle, the edge `0`, which runs once around the edge `1`. -/
def theta : GraphPD (Fin 4) where
  numCrossings := 2
  numTips := 6
  turn := (Equiv.swap 0 2 * Equiv.swap 0 1) * (Equiv.swap 3 4 * Equiv.swap 3 5)
  arc := pairing (Sum.elim
    (fun x => (![![Sum.inr 0, Sum.inl (1, 1), Sum.inl (1, 0), Sum.inl (1, 3)],
      ![Sum.inl (0, 2), Sum.inl (0, 1), Sum.inr 3, Sum.inl (0, 3)]] :
        Fin 2 → Fin 4 → Dart 2 6) x.1 x.2)
    ![Sum.inl (0, 0), Sum.inr 4, Sum.inr 5, Sum.inl (1, 2), Sum.inr 1, Sum.inr 2]) (by decide)
  arc_arc := by decide
  planar := by decide +kernel
  oddOver := ![true, false]
  out := Sum.elim
    (fun x => (![![false, true, true, false], ![false, false, true, true]] :
      Fin 2 → Fin 4 → Bool) x.1 x.2)
    ![true, true, true, false, false, false]
  out_arc := by decide
  out_opp := by decide
  edge := Sum.elim (fun x => (![1, 0, 1, 0] : Fin 4 → Fin 4) x.2) ![1, 2, 3, 1, 2, 3]
  edge_eq_iff := fun d e =>
    Iff.trans (by revert d e; decide +kernel) (eqvGen_iff_circleRel (by decide) d e).symm

/-- A segment, the edge `1`, and a circle, the edge `0`, which lies above the segment and encloses
the end of the segment at which it starts. -/
def ringAbove : GraphPD (Fin 2) where
  numCrossings := 1
  numTips := 2
  turn := 1
  arc := pairing (Sum.elim
    (fun x => (![Sum.inr 0, Sum.inl (0, 3), Sum.inr 1, Sum.inl (0, 1)] : Fin 4 → Dart 1 2) x.2)
    ![Sum.inl (0, 0), Sum.inl (0, 2)]) (by decide)
  arc_arc := by decide
  planar := by decide
  oddOver := fun _ => true
  out := Sum.elim (fun x => (![false, false, true, true] : Fin 4 → Bool) x.2) ![true, false]
  out_arc := by decide
  out_opp := by decide
  edge := Sum.elim (fun x => (![1, 0, 1, 0] : Fin 4 → Fin 2) x.2) ![1, 1]
  edge_eq_iff := fun d e =>
    Iff.trans (by revert d e; decide) (eqvGen_iff_circleRel (by decide) d e).symm

/-- The segment and the circle of `ringAbove`, after the circle has been moved off the segment. -/
def ringBeside : GraphPD (Fin 2) where
  numCrossings := 0
  numTips := 2
  turn := 1
  arc := pairing (Sum.elim (fun x => x.1.elim0) ![Sum.inr 1, Sum.inr 0]) (by decide)
  arc_arc := by decide
  planar := by decide
  oddOver := fun c => c.elim0
  out := Sum.elim (fun x => x.1.elim0) ![true, false]
  out_arc := by decide
  out_opp c := c.elim0
  edge := fun _ => 1
  edge_eq_iff := fun d e =>
    Iff.trans (by revert d e; decide) (eqvGen_iff_circleRel (by decide) d e).symm

/-- A segment that crosses itself once.  It runs from south to north across the crossing, turns to
the right and runs from east to west.  The part from east to west is the upper one exactly when
`above` is true. -/
def curl (above : Bool) : GraphPD (Fin 1) where
  numCrossings := 1
  numTips := 2
  turn := 1
  arc := pairing (Sum.elim
    (fun x => (![Sum.inr 0, Sum.inl (0, 2), Sum.inl (0, 1), Sum.inr 1] : Fin 4 → Dart 1 2) x.2)
    ![Sum.inl (0, 0), Sum.inl (0, 3)]) (by decide)
  arc_arc := by decide
  planar := by decide
  oddOver := fun _ => above
  out := Sum.elim (fun x => (![false, false, true, true] : Fin 4 → Bool) x.2) ![true, false]
  out_arc := by decide
  out_opp := by decide
  edge := fun _ => 0
  edge_eq_iff := fun d e =>
    Iff.trans (by revert d e; decide) (eqvGen_iff_circleRel (by decide) d e).symm

/-- Two edges that are loops at one vertex and cross once.  Four arcs join the vertex to the
crossing, and on the sphere their ends follow each other in opposite orders at these two points:
counterclockwise at the vertex and clockwise at the crossing. -/
theorem exists_loops :
    ∃ (G : GraphPD (Fin 2)) (tip : ZMod 4 ≃ Fin G.numTips) (c : Fin G.numCrossings),
      G.numCrossings = 1 ∧ (∀ i, G.turn (tip i) = tip (i + 1)) ∧
        ∀ i, G.arc (Sum.inr (tip i)) = Sum.inl (c, -i) :=
  ⟨{  numCrossings := 1
      numTips := 4
      turn := finRotate 4
      arc := pairing (Sum.elim (fun x => Sum.inr (-x.2 : ZMod 4))
        fun i => Sum.inl (0, (-i : Fin 4))) (by decide)
      arc_arc := by decide
      planar := by decide
      oddOver := fun _ => true
      out := Sum.elim (fun x => (![false, true, true, false] : Fin 4 → Bool) x.2)
        ![true, true, false, false]
      out_arc := by decide
      out_opp := by decide
      edge := Sum.elim (fun x => (![0, 1, 0, 1] : Fin 4 → Fin 2) x.2) ![0, 1, 0, 1]
      edge_eq_iff := fun d e =>
        Iff.trans (by revert d e; decide) (eqvGen_iff_circleRel (by decide) d e).symm },
    Equiv.refl (Fin 4), (0 : Fin 1), rfl, by decide, by decide⟩

/-! ### Values -/

/-- The four values at a single crossing between two edges `i = 0` and `j = 1`.  If `j` is above
`i`, the entry in the row of `i` and the column of `j` is `1` when the direction of `i` is to the
left of that of `j`, and `-1` when it is to the right.  If `i` is above `j`, the entry is `0`. -/
theorem linkingMatrix_crossed :
    (crossed true true).linkingMatrix 0 1 = 1 ∧ (crossed true false).linkingMatrix 0 1 = -1 ∧
      (crossed false true).linkingMatrix 0 1 = 0 ∧ (crossed false false).linkingMatrix 0 1 = 0 := by
  decide

/-- A crossing of an edge with itself counts once: an edge with one curl has the entry `1` or `-1`
on the diagonal. -/
theorem linkingMatrix_curl :
    (curl false).linkingMatrix = !![1] ∧ (curl true).linkingMatrix = !![-1] := by
  decide

/-- A circle around one edge of a graph is linked with this edge and with no other. -/
theorem linkingMatrix_theta :
    theta.linkingMatrix = !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  decide

/-- The linking matrix depends on the projection: a circle that lies above the end of a segment
gives an entry `-1`, and no entry after it has been moved off the segment. -/
theorem linkingMatrix_ringAbove :
    ringAbove.linkingMatrix = !![0, 0; -1, 0] ∧ ringBeside.linkingMatrix = 0 := by
  decide

/-- The linking matrix of a link diagram, whose edges are the components of the link. -/
theorem linkingMatrix_link (D : Diagram.PD) (o : D.Orientation) :
    (ofLink D o).linkingMatrix = D.linkingMatrix o :=
  linkingMatrix_ofLink D o

/-- A projection of a link alone is an oriented link diagram, and its linking matrix is the linking
matrix of the diagram. -/
theorem exists_link {ι : Type*} [Finite ι] [DecidableEq ι] (G : GraphPD ι) (h : G.numTips = 0) :
    ∃ (D : Diagram.PD) (o : D.Orientation) (e : ι ≃ D.Component), G.rename e = ofLink D o ∧
      ∀ i j, G.linkingMatrix i j = D.linkingMatrix o (e i) (e j) := by
  obtain ⟨D, o, e, he⟩ := G.exists_rename_eq_ofLink h
  refine ⟨D, o, e, he, fun i j => ?_⟩
  rw [← linkingMatrix_ofLink, ← he, linkingMatrix_rename]

/-- The component of the closure of a braid word through a dart of its diagram. -/
def strand {n : ℕ} (w : List (Fin (n - 1) × Bool)) (d : (Braid.closureDiagram w).Dart) :
    ReshetikhinTuraev.Component w :=
  .mk w (ReshetikhinTuraev.startOf w (Braid.dartPoint w d).1 (Braid.dartPoint w d).2)

/-- For the diagram of a closed braid the matrix is the linking matrix of the braid word. -/
theorem linkingMatrix_closedBraid {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (d d' : (Braid.closureDiagram w).Dart) :
    (ofLink (Braid.closureDiagram w) (Braid.closureOrientation w)).linkingMatrix
        ((Braid.closureDiagram w).componentOf d) ((Braid.closureDiagram w).componentOf d') =
      ReshetikhinTuraev.linkingMatrix w (strand w d) (strand w d') := by
  rw [linkingMatrix_ofLink]
  exact ReshetikhinTuraev.linkingMatrix_closureDiagram w d d'

/-- For the diagram of a closed braid the matrix is the linking matrix of the link `L` in the
three-sphere that is the closure of the braid, with its framing by the plane of the diagram: the
components of `L` through `d` and `d'` are those with the numbers `a` and `b`. -/
theorem linkingMatrix_framedLink {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → ReshetikhinTuraev.Component w} (h : Braid.IsFramedClosure w L e) {a b : Fin m}
    {d d' : (Braid.closureDiagram w).Dart} (hd : strand w d = e a) (hd' : strand w d' = e b) :
    (ofLink (Braid.closureDiagram w) (Braid.closureOrientation w)).linkingMatrix
        ((Braid.closureDiagram w).componentOf d) ((Braid.closureDiagram w).componentOf d') =
      L.toLink.linkingMatrix L.framing a b := by
  rw [linkingMatrix_closedBraid, hd, hd', h.linkingMatrix_apply]

/-! ### Properties -/

/-- Without the graph a projection is an oriented diagram of the link.  Its crossings are those of
the link with itself, and its linking matrix is the block at the components of the link. -/
theorem exists_linkDiagram {ι : Type*} [Finite ι] [DecidableEq ι] (G : GraphPD ι) :
    ∃ (D : Diagram.PD) (o : D.Orientation) (f : D.Crossing ↪ Fin G.numCrossings)
      (e : D.Component ≃ {i // ∀ p, G.edge (Sum.inr p) ≠ i}),
      (∀ c, c ∈ Set.range f ↔ ∀ i p, G.edge (Sum.inr p) ≠ G.edge (Sum.inl (c, i))) ∧
      (∀ c, D.oddOver c = G.oddOver (f c)) ∧
      (∀ c i, o.out (c, i) = G.out (Sum.inl (f c, i))) ∧
      (∀ c i, (e (D.componentOf (c, i))).1 = G.edge (Sum.inl (f c, i))) ∧
      ∀ a b, D.linkingMatrix o a b = G.linkingMatrix (e a) (e b) := by
  obtain ⟨D, o, f, e, hf, -, h⟩ := GraphPD.exists_linkDiagram G
  exact ⟨D, o, f, e, hf, h⟩

/-- In a diagram of a link the names on which no dart lies are exactly the components without
crossings. -/
theorem forall_edge_ne_iff (D : Diagram.PD) (o : D.Orientation) (a : D.Component) :
    (∀ d, (ofLink D o).edge d ≠ a) ↔ ∃ k, a = D.loopComponent k := by
  constructor
  · intro h
    obtain ⟨d, rfl⟩ | ⟨k, rfl⟩ := D.exists_eq_componentOf_or_loopComponent a
    · exact absurd rfl (h (Sum.inl d))
    · exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩ (d | i)
    · exact D.componentOf_ne_loopComponent d k
    · exact i.elim0

/-- A component of the link without crossings has a zero row and a zero column. -/
theorem linkingMatrix_eq_zero {ι : Type*} [Finite ι] [DecidableEq ι] (G : GraphPD ι) {i : ι}
    (hi : ∀ d, G.edge d ≠ i) (j : ι) : G.linkingMatrix i j = 0 ∧ G.linkingMatrix j i = 0 := by
  constructor
  · exact Finset.sum_eq_zero (s := {c | G.upper c = j ∧ G.lower c = i}) fun _ hc =>
      absurd (Finset.mem_filter.1 hc).2.2 (hi _)
  · exact Finset.sum_eq_zero (s := {c | G.upper c = i ∧ G.lower c = j}) fun _ hc =>
      absurd (Finset.mem_filter.1 hc).2.1 (hi _)

/-- Every arc has two ends: there are twice as many darts, four at each crossing and one at each end
of an edge of the graph, as arcs. -/
theorem two_mul_numCycles_arc {ι : Type*} [Finite ι] (G : GraphPD ι) :
    2 * Diagram.numCycles G.arc = 4 * G.numCrossings + G.numTips := by
  rw [Diagram.numCycles_eq_numOrbits,
    ← CombinatorialMapB.card_eq_two_mul_numOrbits G.arc_arc G.arc_ne, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card, mul_comm]

/-- Two different edges can cross. -/
theorem exists_upper_ne_lower :
    ∃ (G : GraphPD (Fin 2)) (c : Fin G.numCrossings), G.upper c ≠ G.lower c :=
  ⟨crossed true true, (0 : Fin 1), by decide⟩

/-- An edge goes straight on across a crossing. -/
theorem edge_opposite {ι : Type*} [Finite ι] (G : GraphPD ι) (c : Fin G.numCrossings) (i : ZMod 4) :
    G.edge (Sum.inl (c, i + 2)) = G.edge (Sum.inl (c, i)) :=
  G.edge_across (Sum.inl (c, i))

/-- Two components of the link pass over each other equally often, counted with signs. -/
theorem linkingMatrix_symm {ι : Type*} [Finite ι] [DecidableEq ι] (G : GraphPD ι) {i j : ι}
    (hi : ∀ p, G.edge (Sum.inr p) ≠ i) (hj : ∀ p, G.edge (Sum.inr p) ≠ j) :
    G.linkingMatrix i j = G.linkingMatrix j i :=
  G.linkingMatrix_comm hi hj

/-- Let numbers `x j` on the directed edges have the same sum over the incoming and over the
outgoing edges at every vertex of the graph, as the classes of the meridians have.  Then the row and
the column of a component of the link give the same relation between them. -/
theorem row_eq_column {ι : Type*} [Fintype ι] [DecidableEq ι] (G : GraphPD ι) {i : ι}
    (hi : ∀ p, G.edge (Sum.inr p) ≠ i) {x : ι → ℤ}
    (hx : ∀ p, ∑ q with G.turn.SameCycle p q,
      (if G.out (Sum.inr q) then x (G.edge (Sum.inr q)) else -x (G.edge (Sum.inr q))) = 0) :
    ∑ j, G.linkingMatrix i j * x j = ∑ j, G.linkingMatrix j i * x j :=
  G.sum_linkingMatrix_mul_comm hi hx

/-- The projection with the direction of the edge `k` reversed. -/
def reverse {ι : Type*} [Finite ι] [DecidableEq ι] (G : GraphPD ι) (k : ι) : GraphPD ι :=
  { G with
    out := fun d => if G.edge d = k then !G.out d else G.out d
    out_arc := fun d => by
      rw [G.edge_arc, G.out_arc]
      split_ifs <;> rfl
    out_opp := fun c i => by
      have h : G.edge (Sum.inl (c, i + 2)) = G.edge (Sum.inl (c, i)) := edge_opposite G c i
      rw [h, G.out_opp]
      split_ifs <;> rfl }

/-- Reversing an edge changes the signs of its entries with the other edges, and no other entry. -/
theorem linkingMatrix_reverse {ι : Type*} [Finite ι] [DecidableEq ι] (G : GraphPD ι) (k i j : ι) :
    (reverse G k).linkingMatrix i j =
      (if i = k ↔ j = k then 1 else -1) * G.linkingMatrix i j := by
  have h : ∀ c : Fin G.numCrossings, (reverse G k).sign c =
      (if G.lower c = k ↔ G.upper c = k then 1 else -1) * G.sign c := by
    intro c
    unfold sign lower upper reverse
    by_cases h₀ : G.edge (Sum.inl (c, 0)) = k <;> by_cases h₁ : G.edge (Sum.inl (c, 1)) = k <;>
      cases G.oddOver c <;> cases ho : G.out (Sum.inl (c, 0)) <;>
      cases ho' : G.out (Sum.inl (c, 1)) <;> simp [h₀, h₁, ho, ho']
  change ∑ c with G.upper c = j ∧ G.lower c = i, (reverse G k).sign c =
    _ * ∑ c with G.upper c = j ∧ G.lower c = i, G.sign c
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨-, rfl, rfl⟩ := Finset.mem_filter.1 hc
  exact h c

/-- The graph with two vertices and three edges between them is drawn in the plane when the edges
follow each other in opposite cyclic orders at the two vertices, and not when the orders agree. -/
theorem isPlanar_theta_iff :
    IsPlanar (D := Fin 6) (Equiv.swap 0 2 * Equiv.swap 0 1 * (Equiv.swap 3 4 * Equiv.swap 3 5))
        (Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5) ∧
      ¬ IsPlanar (D := Fin 6)
        (Equiv.swap 0 2 * Equiv.swap 0 1 * (Equiv.swap 3 5 * Equiv.swap 3 4))
        (Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5) := by
  decide

/-- Two edges beside each other are drawn in the plane, although they are not connected. -/
theorem isPlanar_twoEdges : IsPlanar (D := Fin 4) 1 (Equiv.swap 0 1 * Equiv.swap 2 3) := by
  decide

end FurtherTheory.GraphPD.Sanity
