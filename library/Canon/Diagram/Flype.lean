/-
Flypes of combinatorial link diagrams.
-/
import Canon.Diagram.Reidemeister

/-!
# Flypes

A flype changes a link diagram on the sphere inside a disc.  A closed curve that passes through one
crossing `c` and meets the diagram in two further points cuts the diagram into two tangles.  The
flype keeps the first tangle, turns the second one over (its picture is reflected and all its
crossings are changed), lets the two strands that met at `c` run side by side, and makes the two
strands at the two points cross instead.

For the codes `Diagram.PD` all of this is combinatorial.  The curve is recorded by the crossing
`c`, by the index `j` of one of the two opposite corners of `c` through which it passes, and by
the darts `y₁`, `y₂` of the arcs that it crosses, each from the right of the dart to its left.  If
the two points lie on two arcs, these are the darts with which the arcs leave the second tangle;
if they lie on one arc, they are its two ends.  The second tangle is recorded by the set `S` of
its crossings.

A diagram may be in several pieces and may have components without crossings.  A code records
each piece that has a crossing with its faces, and the components without crossings by their
number; it leaves open where the pieces lie on the sphere.  The two further points of the curve
may lie on the piece of `c`: then the curve runs through three faces of that piece.  They may also
lie on another piece or on a component without crossings: then the curve meets the piece of `c`
in `c` alone, and the flype carries the crossing over from one piece to the other
(`Diagram.PD.IsFlypeAcross`, `Diagram.PD.IsFlypeAcrossLoop`).  A piece that the curve does not
meet lies in one of the two tangles, and the pieces whose crossings belong to `S` are turned over
with the second tangle.

## Main definitions

* `Diagram.PD.IsFlype D D'`: the diagram `D'` is obtained from `D` by one flype.
* `Diagram.PD.FlypeRelated D D'`: the diagrams are related by a finite sequence of flypes,
  inverses of flypes and relabellings.
-/

namespace Diagram

namespace PD

/-- The curve through the crossing `c` that crosses first the arc of the dart `y₁` and then the arc
of the dart `y₂`, each from the right of the dart to its left, closes up on the surface: there are
three faces in a cycle, the face of the corner of `c` before the dart `(c, j + 1)`, which is the
face on the right of `y₁`, the face on the left of `y₁` and on the right of `y₂`, and the face on
the left of `y₂`, which is the face of the opposite corner of `c`, before the dart `(c, j + 3)`.
The two darts are different; they may be the two ends of one arc, which the curve then crosses
twice.  Two darts have the same face on their right exactly when they lie in one cycle of
`rotPerm * edgePerm`. -/
def IsFlypingCircle (D : PD) (c : D.Crossing) (j : ZMod 4) (y₁ y₂ : D.Dart) : Prop :=
  y₂ ≠ y₁ ∧
    (D.rotPerm * D.edgePerm).SameCycle (c, j + 1) y₁ ∧
    (D.rotPerm * D.edgePerm).SameCycle (D.edge y₁) y₂ ∧
    (D.rotPerm * D.edgePerm).SameCycle (D.edge y₂) (c, j + 3)

instance (D : PD) (c : D.Crossing) (j : ZMod 4) (y₁ y₂ : D.Dart) :
    Decidable (D.IsFlypingCircle c j y₁ y₂) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Whether the dart `d` lies on the side of the second tangle: it is a dart of a crossing of `S`,
or one of the two darts `(c, j + 1)`, `(c, j + 2)` of the crossing `c`. -/
def flypeSide (D : PD) (c : D.Crossing) (j : ZMod 4) (S : Finset D.Crossing) (d : D.Dart) : Bool :=
  decide (d.1 ∈ S) || decide (d = (c, j + 1)) || decide (d = (c, j + 2))

/-- The set `S` is the set of crossings of the second tangle: it does not contain `c`; every arc
that the curve does not cross has both its ends on the same side; if the curve crosses two arcs,
they leave the side of the second tangle at the darts `y₁` and `y₂`; if it crosses one arc twice,
the two ends `y₁`, `y₂` of that arc lie on the same side. -/
def IsFlypeTangle (D : PD) (c : D.Crossing) (j : ZMod 4) (y₁ y₂ : D.Dart)
    (S : Finset D.Crossing) : Prop :=
  c ∉ S ∧
    (∀ d, d ≠ y₁ → d ≠ y₂ → d ≠ D.edge y₁ → d ≠ D.edge y₂ →
      D.flypeSide c j S (D.edge d) = D.flypeSide c j S d) ∧
    if y₂ = D.edge y₁ then D.flypeSide c j S y₂ = D.flypeSide c j S y₁
    else D.flypeSide c j S y₁ = true ∧ D.flypeSide c j S y₂ = true ∧
      D.flypeSide c j S (D.edge y₁) = false ∧ D.flypeSide c j S (D.edge y₂) = false

instance (D : PD) (c : D.Crossing) (j : ZMod 4) (y₁ y₂ : D.Dart) (S : Finset D.Crossing) :
    Decidable (D.IsFlypeTangle c j y₁ y₂ S) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The arcs of the diagram after a new crossing has been put on the two points where the curve
crosses the diagram.  The four darts of the new crossing are the elements `Sum.inr a`.  At the
first point, on the arc of `y₁`, the dart `j + 3` of the new crossing points into the second
tangle and the dart `j + 1` out of it; at the second point, on the arc of `y₂`, the dart `j`
points into the second tangle and the dart `j + 2` out of it.

If the two points lie on two arcs, the darts `j + 3`, `j + 1`, `j`, `j + 2` are thus joined to
`y₁`, `edge y₁`, `y₂`, `edge y₂`.  If they lie on one arc, with the ends `y₁` and `y₂`, the piece
of that arc between the two points joins two darts of the new crossing.  When the ends of the arc
lie on the side of the second tangle (`inner`), these are the darts `j + 1` and `j + 2`, and `y₁`,
`y₂` are joined to `j + 3`, `j`; otherwise they are the darts `j + 3` and `j`, and `y₁`, `y₂` are
joined to `j + 2`, `j + 1`. -/
def flypeInsert (D : PD) (j : ZMod 4) (y₁ y₂ : D.Dart) (inner : Bool) :
    D.Dart ⊕ ZMod 4 → D.Dart ⊕ ZMod 4
  | Sum.inl d =>
    if y₂ = D.edge y₁ then
      if d = y₁ then Sum.inr (if inner then j + 3 else j + 2)
      else if d = y₂ then Sum.inr (if inner then j else j + 1)
      else Sum.inl (D.edge d)
    else if d = y₁ then Sum.inr (j + 3) else if d = D.edge y₁ then Sum.inr (j + 1)
    else if d = y₂ then Sum.inr j else if d = D.edge y₂ then Sum.inr (j + 2)
    else Sum.inl (D.edge d)
  | Sum.inr a =>
    if y₂ = D.edge y₁ then
      if inner then
        if a = j + 3 then Sum.inl y₁ else if a = j then Sum.inl y₂
        else if a = j + 1 then Sum.inr (j + 2) else Sum.inr (j + 1)
      else
        if a = j + 2 then Sum.inl y₁ else if a = j + 1 then Sum.inl y₂
        else if a = j then Sum.inr (j + 3) else Sum.inr j
    else if a = j + 3 then Sum.inl y₁ else if a = j + 1 then Sum.inl (D.edge y₁)
    else if a = j then Sum.inl y₂ else Sum.inl (D.edge y₂)

/-- A path that arrives at a dart of the old crossing `c` goes straight across `c` and on along
the arc that leaves there; any other dart is left as it is. -/
def flypeThrough (D : PD) (c : D.Crossing) (j : ZMod 4) (y₁ y₂ : D.Dart) (inner : Bool) :
    D.Dart ⊕ ZMod 4 → D.Dart ⊕ ZMod 4
  | Sum.inl d => if d.1 = c then D.flypeInsert j y₁ y₂ inner (Sum.inl (D.opp d)) else Sum.inl d
  | Sum.inr a => Sum.inr a

/-- The arcs of the flyped diagram, before the second tangle is turned over: the new crossing is
put on the two points, the old crossing `c` is removed, its two strands running straight across,
and the new crossing takes the name `c`. -/
def flypeEdge (D : PD) (c : D.Crossing) (j : ZMod 4) (y₁ y₂ : D.Dart) (inner : Bool)
    (d : D.Dart) : D.Dart :=
  Sum.elim id (fun a => (c, a))
    (D.flypeThrough c j y₁ y₂ inner (D.flypeThrough c j y₁ y₂ inner
      (D.flypeInsert j y₁ y₂ inner (if d.1 = c then Sum.inr d.2 else Sum.inl d))))

/-- Turning the second tangle over reverses the cyclic order of the darts at each crossing of
`S`. -/
def flypeReflect (D : PD) (S : Finset D.Crossing) (d : D.Dart) : D.Dart :=
  if d.1 ∈ S then (d.1, -d.2) else d

/-- The code `D'` has the arcs `f` with the tangle formed by the crossings of `S` turned over, and
it has `n` components without crossings, when the crossings of `D'` are named through the
bijection `e`: at each crossing of `S` the cyclic order of the darts is reversed and the crossing
is changed, and every other crossing has the darts and the over bit that it has in `D`. -/
def IsFlypeResult (D D' : PD) (e : D.Crossing ≃ D'.Crossing) (S : Finset D.Crossing)
    (f : D.Dart → D.Dart) (n : ℕ) : Prop :=
  (∀ x, D'.oddOver (e x) = (D.oddOver x != decide (x ∈ S))) ∧
    (∀ d, D'.edge (e (D.flypeReflect S d).1, (D.flypeReflect S d).2) =
      (e (D.flypeReflect S (f d)).1, (D.flypeReflect S (f d)).2)) ∧
    D'.loops = n

instance (D D' : PD) (e : D.Crossing ≃ D'.Crossing) (S : Finset D.Crossing)
    (f : D.Dart → D.Dart) (n : ℕ) : Decidable (D.IsFlypeResult D' e S f n) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The code `D'` is the result of the flype of the code `D` along the closed curve recorded by the
crossing `c`, the index `j` and the darts `y₁`, `y₂`, with the set `S` of crossings on the side of
the darts `(c, j + 1)` and `(c, j + 2)`, when the crossings of `D'` are named through the
bijection `e`.  The crossings off `S` and the arcs between them are those of `D`.  The tangle
formed by the crossings of `S` is turned over: the cyclic order of the darts at each of its
crossings is reversed and each of its crossings is changed.  The two strands through `c` no longer
cross, and the strands at the two points met by the curve now cross each other, at a crossing
that takes the place of `c` and has the same over bit.  The two codes have the same number of
components without crossings. -/
def IsFlypeVia (D D' : PD) (e : D.Crossing ≃ D'.Crossing) (c : D.Crossing) (j : ZMod 4)
    (y₁ y₂ : D.Dart) (S : Finset D.Crossing) : Prop :=
  D.IsFlypingCircle c j y₁ y₂ ∧ D.IsFlypeTangle c j y₁ y₂ S ∧
    D.IsFlypeResult D' e S (D.flypeEdge c j y₁ y₂ (D.flypeSide c j S y₁)) D.loops

instance (D D' : PD) (e : D.Crossing ≃ D'.Crossing) (c : D.Crossing) (j : ZMod 4)
    (y₁ y₂ : D.Dart) (S : Finset D.Crossing) : Decidable (D.IsFlypeVia D' e c j y₁ y₂ S) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The code `D'` is the result of a flype of the code `D` along a closed curve that meets the piece
of its crossing `c` in no other point and crosses another piece of the diagram, first the arc of
the dart `y₁` and then the arc of the dart `y₂`, each from the right of the dart to its left.  The
two opposite corners of `c` through which the curve passes lie on one face of the piece of `c`,
and the curve runs across the other piece from one of its faces to another one and back.

As in `Diagram.PD.IsFlypeVia` the set `S` of crossings is turned over, the two strands through `c`
no longer cross, and the strands at the two points cross instead.  So the crossing goes over to the
other piece, and if the piece of `c` has no other crossing, it becomes a component without
crossings. -/
def IsFlypeAcross (D D' : PD) (e : D.Crossing ≃ D'.Crossing) (c : D.Crossing) (j : ZMod 4)
    (y₁ y₂ : D.Dart) (S : Finset D.Crossing) : Prop :=
  (y₂ ≠ y₁ ∧ y₁.1 ∉ D.ball c D.numCrossings ∧
    (D.rotPerm * D.edgePerm).SameCycle (c, j + 1) (c, j + 3) ∧
    (D.rotPerm * D.edgePerm).SameCycle (D.edge y₁) y₂ ∧
    (D.rotPerm * D.edgePerm).SameCycle (D.edge y₂) y₁) ∧
  D.IsFlypeTangle c j y₁ y₂ S ∧
  D.IsFlypeResult D' e S (D.flypeEdge c j y₁ y₂ (D.flypeSide c j S y₁))
    (D.loops + D.closedStrands [c])

instance (D D' : PD) (e : D.Crossing ≃ D'.Crossing) (c : D.Crossing) (j : ZMod 4)
    (y₁ y₂ : D.Dart) (S : Finset D.Crossing) : Decidable (D.IsFlypeAcross D' e c j y₁ y₂ S) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The arcs of the flyped diagram, before the second tangle is turned over, when the two points lie
on a component without crossings: the two strands through the old crossing `c` are pulled straight,
and the new crossing, which takes the name `c`, is put on that component.  The part of the
component in the second tangle joins the darts `j` and `j + 3` of the new crossing, and the other
part joins its darts `j + 1` and `j + 2`. -/
def flypeEdgeLoop (D : PD) (c : D.Crossing) (j : ZMod 4) (d : D.Dart) : D.Dart :=
  if d.1 = c then (c, 2 * j + 3 - d.2) else D.straightened [c] d

/-- The code `D'` is the result of a flype of the code `D` along a closed curve that meets the piece
of its crossing `c` in no other point and crosses a component without crossings twice.  The two
opposite corners of `c` through which the curve passes lie on one face, and no arc leads from the
side of the second tangle to the other side.  The crossing goes over to the component, which thus
is no longer one without crossings. -/
def IsFlypeAcrossLoop (D D' : PD) (e : D.Crossing ≃ D'.Crossing) (c : D.Crossing) (j : ZMod 4)
    (S : Finset D.Crossing) : Prop :=
  (0 < D.loops ∧ (D.rotPerm * D.edgePerm).SameCycle (c, j + 1) (c, j + 3)) ∧
  (c ∉ S ∧ ∀ d, D.flypeSide c j S (D.edge d) = D.flypeSide c j S d) ∧
  D.IsFlypeResult D' e S (D.flypeEdgeLoop c j) (D.loops - 1 + D.closedStrands [c])

instance (D D' : PD) (e : D.Crossing ≃ D'.Crossing) (c : D.Crossing) (j : ZMod 4)
    (S : Finset D.Crossing) : Decidable (D.IsFlypeAcrossLoop D' e c j S) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The diagram `D'` is obtained from the diagram `D` by one flype.  Both are diagrams on the
sphere.  There are a crossing `c` of `D` and a closed curve on the sphere that passes through two
opposite corners of `c` and crosses the diagram in two further points.  The curve cuts `D` into
two tangles.  The flype keeps the first tangle, turns the second one over, so that its picture is
reflected and all its crossings are changed, lets the two strands that crossed at `c` run side by
side, and makes the strands at the two points met by the curve cross each other instead.  The
code `D'` is any code of the diagram that results: a relabelling of the code `D₁` that the flype
gives.

Either tangle may have no crossing: the flype along a curve that crosses the two arcs right next
to `c` does not change the diagram, and the flype along a curve that goes round all other
crossings of a connected diagram turns the whole diagram over.  The two points may lie on one
arc: then `c` is a nugatory crossing, and the flype carries it to a kink on that arc.

The diagram may be in several pieces.  The two points may lie on another piece than `c`, or on a
component without crossings: then `c` is a nugatory crossing as well, and the flype carries it over
to that piece or component.  Each piece that the curve does not meet lies in one of the two
tangles.

See more: kindred-geometric-flyping p.6
See more: kindred-geometric-flyping p.7
Convention: the circle is given by its crossing `c`, a corner `j` and the ends `y₁`, `y₂` of the arcs it crosses, if it crosses no component without crossings; `S` is the reflected tangle; `D'` is any code of the result (`Diagram.PD.Iso`); both mirror forms occur; the first two clauses say that both codes are diagrams on the sphere, as every code is; a code leaves open where its pieces lie on the sphere, and every position counts. -/
def IsFlype (D D' : PD) : Prop :=
  IsPlanarPairing D.edge ∧ IsPlanarPairing D'.edge ∧
    ∃ (D₁ : PD) (e : D.Crossing ≃ D₁.Crossing) (c : D.Crossing) (j : ZMod 4)
      (S : Finset D.Crossing), ((∃ y₁ y₂ : D.Dart,
        D.IsFlypeVia D₁ e c j y₁ y₂ S ∨ D.IsFlypeAcross D₁ e c j y₁ y₂ S) ∨
          D.IsFlypeAcrossLoop D₁ e c j S) ∧ D₁.Iso D'

/-- Two diagrams on the sphere are flype-related when one is obtained from the other by a finite
sequence of flypes, inverses of flypes and relabellings of the code; an isotopy of the sphere that
carries one diagram to the other changes the code by a relabelling only.  The diagrams may be in
several pieces or have no component at all, and every diagram on the sphere is flype-related to
itself.

See more: kindred-geometric-flyping p.7
Convention: an isotopy of the sphere that carries one diagram to another changes the code by a relabelling only, and is recorded by one (`Diagram.PD.Iso`); the first two clauses say that both codes are diagrams on the sphere, as every code is (`Diagram.IsPlanarPairing`); a code leaves open where its pieces lie on the sphere, and every position counts. -/
def FlypeRelated (D D' : PD) : Prop :=
  IsPlanarPairing D.edge ∧ IsPlanarPairing D'.edge ∧
    Relation.EqvGen (fun D D' => D.IsFlype D' ∨ D.Iso D') D D'

end PD

end Diagram
