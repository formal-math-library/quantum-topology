/-
Winding-number labellings of the diagrams of the graphical language of autonomous categories.
-/
import Canon.Autonomous.Diagram

/-!
# Winding-number labellings

In the graphical language of autonomous categories a wire may turn back, so that the pieces of a
wire do not all run in the same direction.  Joyal and Street keep track of this by a labelling:
every piece of every wire carries an object variable and an integer, its winding number, which
counts the half-turns that the wire has made, with sign.  The labels at a box and at the two
sides of the diagram are those of the wires of the domain and codomain terms.

## Main definitions

* `Autonomous.IsSide edges x ws`: the edges that end on the vertical line of abscissa `x` carry,
  from top to bottom, the labels `ws`.
* `Autonomous.IsWindingLabelling edges boxes left right bottom top X Y`: the edges and the
  boxes make up a planar string diagram in the rectangle, and the labels of the edges are a
  winding-number labelling of it, with domain term `X` and codomain term `Y`.
-/

namespace Autonomous

universe u

/-- The edges with an end point on the vertical line of abscissa `x`, listed from top to bottom,
carry the labels `ws`.  The list `l` holds the heights of these end points with the labels of
their edges. -/
def IsSide {α : Type u} (edges : List (Edge α)) (x : ℝ) (ws : List (α × ℤ)) : Prop :=
  ∃ l : List (ℝ × α × ℤ),
    l.map Prod.snd = ws ∧
    l.Pairwise (fun a b => b.1 < a.1) ∧
    (∀ a ∈ l, ∃ e ∈ edges, e.EndsAt (x, a.1) ∧ e.label = a.2) ∧
    ∀ e ∈ edges, ∀ p, e.EndsAt p → p.1 = x → (p.2, e.label) ∈ l

/-- The labels of the straight edges `edges`, an object variable and an integer (the winding
number) for each edge, are a winding-number labelling of the planar string diagram that these
edges form with the boxes `boxes` in the rectangle `[left, right] × (bottom, top)`, with domain
term `X` and codomain term `Y`.

The edges and the boxes make up a planar string diagram, drawn from left to right:

* the edges are distinct straight segments in the rectangle, and the boxes are distinct points
  of its interior;
* distinct edges meet only in common end points, and no edge passes through a box;
* away from the boxes and the two sides, every end point of an edge is the target of exactly
  one edge and the source of exactly one edge, so that the edges make up directed wires, which
  end at boxes or on the two sides only;
* no edge at a box or at a side is vertical.

The labels obey the rules of the winding number:

* an edge with an even winding number runs from left to right, and an edge with an odd winding
  number runs from right to left;
* two consecutive edges of a wire carry the same object variable; if they run the same way
  they carry the same winding number, and if the wire turns back the number goes up by `1` at
  a counterclockwise turn and down by `1` at a clockwise turn;
* the edges on the left of a box `f` carry, from top to bottom, the labels of the wires of the
  term `S.dom f`, and the edges on its right those of the wires of `S.cod f`;
* the edges that end on the left side carry, from top to bottom, the labels of the wires of
  `X`, and the edges that end on the right side those of the wires of `Y`.

The wires of a term are those of `ObjTerm.wires`: `A**` is the wire `(A, 2)` and `***B` is the
wire `(B, -3)`.  An edge that points straight up counts as running to the right, and an edge
that points straight down as running to the left.  With the two sides read from top to bottom,
the half-turns are the unit `I ⟶ A ⊗ A*` and the counit `A* ⊗ A ⟶ I` of the right dual, as in
Mathlib; a source whose unit is `I ⟶ A* ⊗ A` reads the tensor products from bottom to top.

See more: standard textbooks

Convention: the straight edges stand for the horizontal segments of polygonal wires, and boxes are points; a vertical edge runs right if it points up; inputs lie on the left side and outputs on the right side, both read from top to bottom, so that the right dual `A*` has unit `I ⟶ A ⊗ A*`, as in Mathlib. -/
structure IsWindingLabelling {S : Signature.{u}} (edges : List (Edge S.Obj))
    (boxes : List ((ℝ × ℝ) × S.Mor)) (left right bottom top : ℝ) (X Y : ObjTerm S.Obj) :
    Prop where
  /-- The left side lies on the left of the right side. -/
  left_lt_right : left < right
  /-- The lower side lies below the upper side. -/
  bottom_lt_top : bottom < top
  /-- The edges are distinct. -/
  edges_nodup : edges.Nodup
  /-- The boxes are distinct points. -/
  boxes_nodup : (boxes.map Prod.fst).Nodup
  /-- An edge is a segment of positive length. -/
  edge_ne : ∀ e ∈ edges, e.src ≠ e.tgt
  /-- The edges lie in the rectangle. -/
  edge_mem : ∀ e ∈ edges, ∀ p, e.EndsAt p → left ≤ p.1 ∧ p.1 ≤ right ∧ bottom < p.2 ∧ p.2 < top
  /-- The boxes lie in the interior of the rectangle. -/
  box_mem : ∀ b ∈ boxes, left < b.1.1 ∧ b.1.1 < right ∧ bottom < b.1.2 ∧ b.1.2 < top
  /-- Distinct edges meet only in common end points. -/
  planar : ∀ e ∈ edges, ∀ e' ∈ edges, e ≠ e' → ∀ p ∈ segment ℝ e.src e.tgt,
    p ∈ segment ℝ e'.src e'.tgt → e.EndsAt p ∧ e'.EndsAt p
  /-- No edge passes through a box. -/
  box_planar : ∀ b ∈ boxes, ∀ e ∈ edges, b.1 ∈ segment ℝ e.src e.tgt → e.EndsAt b.1
  /-- Away from the boxes and the sides, a wire goes on after the target of an edge. -/
  next : ∀ e ∈ edges, left < e.tgt.1 → e.tgt.1 < right → e.tgt ∉ boxes.map Prod.fst →
    ∃ e' ∈ edges, e'.src = e.tgt
  /-- Away from the boxes and the sides, a wire arrives at the source of an edge. -/
  prev : ∀ e ∈ edges, left < e.src.1 → e.src.1 < right → e.src ∉ boxes.map Prod.fst →
    ∃ e' ∈ edges, e'.tgt = e.src
  /-- Away from the boxes, a point is the target of one edge at most. -/
  tgt_inj : ∀ e ∈ edges, ∀ e' ∈ edges, e.tgt = e'.tgt → e.tgt ∉ boxes.map Prod.fst → e = e'
  /-- Away from the boxes, a point is the source of one edge at most. -/
  src_inj : ∀ e ∈ edges, ∀ e' ∈ edges, e.src = e'.src → e.src ∉ boxes.map Prod.fst → e = e'
  /-- Two consecutive edges do not meet on a side. -/
  joint_mem : ∀ e ∈ edges, ∀ e' ∈ edges, e.tgt = e'.src → left < e.tgt.1 ∧ e.tgt.1 < right
  /-- No edge at a side is vertical. -/
  side : ∀ e ∈ edges, ∀ p, e.EndsAt p → p.1 = left ∨ p.1 = right → e.src.1 ≠ e.tgt.1
  /-- No edge at a box is vertical. -/
  box_side : ∀ b ∈ boxes, ∀ e ∈ edges, e.EndsAt b.1 → e.src.1 ≠ e.tgt.1
  /-- Even winding numbers run to the right, odd ones to the left. -/
  runs : ∀ e ∈ edges, Runs (e.tgt - e.src) e.num
  /-- The object variable is constant along a wire. -/
  obj_eq : ∀ e ∈ edges, ∀ e' ∈ edges, e.tgt = e'.src → e.tgt ∉ boxes.map Prod.fst →
    e'.obj = e.obj
  /-- The winding number is kept where the wire keeps its direction, goes up by `1` where it
  turns back counterclockwise and down by `1` where it turns back clockwise. -/
  num_eq : ∀ e ∈ edges, ∀ e' ∈ edges, e.tgt = e'.src → e.tgt ∉ boxes.map Prod.fst →
    ((Forward (e.tgt - e.src) ↔ Forward (e'.tgt - e'.src)) ∧ e'.num = e.num) ∨
    (¬ (Forward (e.tgt - e.src) ↔ Forward (e'.tgt - e'.src)) ∧
      ((0 < cross (e.tgt - e.src) (e'.tgt - e'.src) ∧ e'.num = e.num + 1) ∨
        (cross (e.tgt - e.src) (e'.tgt - e'.src) < 0 ∧ e'.num = e.num - 1)))
  /-- The inputs of a box carry the wires of its domain. -/
  box_dom : ∀ b ∈ boxes, IsFan edges b.1 (-1) (S.dom b.2).wires
  /-- The outputs of a box carry the wires of its codomain. -/
  box_cod : ∀ b ∈ boxes, IsFan edges b.1 1 (S.cod b.2).wires
  /-- The inputs of the diagram carry the wires of the domain term. -/
  dom : IsSide edges left X.wires
  /-- The outputs of the diagram carry the wires of the codomain term. -/
  cod : IsSide edges right Y.wires

end Autonomous
