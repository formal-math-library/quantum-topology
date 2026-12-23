/-
Sliced link diagrams: products of simple tangle diagrams built from elementary ones, and the
combinatorial link diagrams that they draw.
-/
import Canon.Diagram.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Int.Basic

/-!
# Sliced diagrams

A tangle or link diagram in general position with respect to the height function is cut by
horizontal lines into rows, each of which is a row of elementary pieces: vertical strands,
crossings, maxima and minima.  This file records such a picture as a word, follows the strands
of the word, and reads off the code `Diagram.PD` of a sliced link diagram: the crossings in
reading order, the arcs by following the strands from one crossing to the next, and the number of
components that meet no crossing.

## Main definitions

* `Diagram.Elementary`: the five elementary pieces, with their pictures: the end points
  `Diagram.Elementary.ends`, the strands `Diagram.Elementary.through`, the strand of a crossing
  that passes over, `Diagram.Elementary.over`, and the crossings, `Diagram.Elementary.isCross`.
* `Diagram.IsSliced`: the words, lists of rows of pieces listed from the top row down, in which
  consecutive rows fit together.
* `Diagram.Sliced.next`: following a strand from one piece into the next one.
* `Diagram.Sliced.leaders`: one starting point on each component of a sliced link diagram.
* `Diagram.Sliced.IsOrientation`: directions on the strands of a word.
* `Diagram.Sliced.whitneyDegree`: the rotation number of a component run through in a chosen
  direction.
* `Diagram.Sliced.passages`: the crossings met along a component, with the rotation of the
  tangent up to each of them.
* `Diagram.Sliced.toPD`: the combinatorial link diagram drawn by a sliced link diagram.
-/

namespace Diagram

/-- The elementary pieces of a sliced tangle diagram, each with its picture: a vertical strand
`id`, the two crossings `crossPos` and `crossNeg`, a maximum `max` and a minimum `min`.  The
picture of a piece is given by four functions: `ends` counts its end points on its top side and
on its bottom side, `through` says which end points its strands join, `over` says which of the
two strands of a crossing passes over, and `isCross` says whether the piece is a crossing.  A
vertical strand has one end point below and one above, joined by the strand.  A crossing has two
end points below and two above; one strand joins the bottom left one to the top right one, the
other strand the bottom right one to the top left one, and the first of them passes over in
`crossPos`, the second one in `crossNeg`.  A maximum has two end points below, joined by a cap,
and none above; a minimum has two end points above, joined by a cup, and none below.

See more: cdm-vassiliev-book p.31
Convention: sides: `true` top, `false` bottom; end points counted from the left from 0 (other numbers get unused values of the same formulas); at `crossPos` = X₊ the strand from the bottom left to the top right passes over, so X₊ is positive when both strands point up; at `crossNeg` = X₋ the other strand. -/
inductive Elementary : Type
  | id : Elementary
  | crossPos : Elementary
  | crossNeg : Elementary
  | max : Elementary
  | min : Elementary
with
  /-- The number of end points of an elementary piece on its top side (`true`) or on its bottom
  side (`false`): one on each side of a vertical strand, two on each side of a crossing, two at
  the bottom of a maximum and none at its top, two at the top of a minimum and none at its
  bottom. -/
  @[computed_field] ends : Elementary → Bool → ℕ
    | .id => fun _ => 1
    | .crossPos => fun _ => 2
    | .crossNeg => fun _ => 2
    | .max => fun b => match b with
      | true => 0
      | false => 2
    | .min => fun b => match b with
      | true => 2
      | false => 0
  /-- The strand of an elementary piece that starts at the end point number `x.2` (counted from
  the left, from `0`) of the side `x.1` (`true` for the top) arrives at the end point
  `through e x`, given in the same way: a vertical strand joins its bottom end point to its top
  end point, the strands of a crossing join opposite corners, a maximum joins its two bottom end
  points and a minimum its two top end points. -/
  @[computed_field] through : Elementary → Bool × ℕ → Bool × ℕ
    | .id => fun x => (!x.1, 0)
    | .crossPos => fun x => (!x.1, 1 - x.2)
    | .crossNeg => fun x => (!x.1, 1 - x.2)
    | .max => fun x => (x.1, 1 - x.2)
    | .min => fun x => (x.1, 1 - x.2)
  /-- Whether the strand of an elementary piece that has the end point `x` (on the side `x.1`,
  `true` for the top, with the number `x.2` from the left, from `0`) passes over another strand:
  in `crossPos` the strand through the bottom left and the top right end points does, in
  `crossNeg` the strand through the bottom right and the top left end points, and no strand of a
  piece without crossing. -/
  @[computed_field] over : Elementary → Bool × ℕ → Bool
    | .id => fun _ => false
    | .crossPos => fun x => x.1 == decide (x.2 = 1)
    | .crossNeg => fun x => x.1 != decide (x.2 = 1)
    | .max => fun _ => false
    | .min => fun _ => false
  /-- Whether an elementary piece is a crossing. -/
  @[computed_field] isCross : Elementary → Bool
    | .crossPos => true
    | .crossNeg => true
    | _ => false
  deriving DecidableEq

/-- The number of ends on the top side (`true`) or on the bottom side (`false`) of a row of
elementary pieces placed side by side. -/
def simpleEnds (s : List Elementary) (b : Bool) : ℕ := (s.map fun e => e.ends b).sum

/-- The strand that starts at the end `x` of a row of elementary pieces (side `x.1`, `true` for
the top, and number `x.2` counted from the left along the whole row) arrives at the end
`simpleThrough s x` of the row. -/
def simpleThrough : List Elementary → Bool × ℕ → Bool × ℕ
  | [], x => x
  | e :: s, x =>
    if x.2 < e.ends x.1 then e.through x
    else ((simpleThrough s (x.1, x.2 - e.ends x.1)).1,
      (simpleThrough s (x.1, x.2 - e.ends x.1)).2 +
        e.ends (simpleThrough s (x.1, x.2 - e.ends x.1)).1)

/-- The piece of a row to which the end `x` belongs: its place in the row, its kind, and the
number of the end among the ends of that piece on the same side. -/
def simplePiece : List Elementary → Bool × ℕ → Option (ℕ × Elementary × ℕ)
  | [], _ => none
  | e :: s, x =>
    if x.2 < e.ends x.1 then some (0, e, x.2)
    else (simplePiece s (x.1, x.2 - e.ends x.1)).map fun p => (p.1 + 1, p.2)

/-- A sliced tangle diagram with `b` end points at the bottom and `t` end points at the top: a
product of simple tangles, each of which is a tensor product of elementary pieces.  The word `w`
lists the simple tangles from the top one down, as a product is written, and each simple tangle
lists its elementary pieces from left to right; the top of the first simple tangle has `t` ends,
the bottom of every simple tangle has as many ends as the top of the next one, and the bottom of
the last one has `b` ends.  The empty word is the diagram of `b = t` vertical strands.  Sliced
link diagrams are the words with `b = t = 0`.

The pieces carry no directions: this is the unoriented case.  Directions of the strands are a
separate datum on a word, `Diagram.Sliced.IsOrientation`, given on the lines between the rows, so
that two consecutive rows of an oriented word are directed alike where they meet.

See more: cdm-vassiliev-book p.31
See more: cdm-vassiliev-book p.28
Convention: the source's unoriented case, five pieces without directions (its oriented case adds the directions of `Diagram.Sliced.IsOrientation`, which carry the consistency of orientations); rows are listed from the top down, the first factor of a product on top, each row from left to right. -/
def IsSliced : List (List Elementary) → ℕ → ℕ → Prop
  | [], b, t => b = t
  | s :: w, b, t => simpleEnds s true = t ∧ IsSliced w b (simpleEnds s false)

/-- Whether a word is a sliced diagram with given numbers of end points can be decided row by
row. -/
instance IsSliced.instDecidable : ∀ (w : List (List Elementary)) (b t : ℕ),
    Decidable (IsSliced w b t)
  | [], b, t => inferInstanceAs (Decidable (b = t))
  | s :: w, b, _ =>
    haveI := IsSliced.instDecidable w b (simpleEnds s false)
    inferInstanceAs (Decidable (_ ∧ _))

namespace Sliced

/-- The row number `j` of a word, counted from the top and from `0`; the empty row beyond the
end of the word. -/
def layer (w : List (List Elementary)) (j : ℕ) : List Elementary := w.getD j []

/-- The other end, in the same row, of the piece strand that starts at `g`.  Here and below a
triple `g = (j, b, a)` stands for the end number `a`, counted from the left and from `0`, on the
side `b` (`true` for the top) of the row `j` of the word. -/
def exit (w : List (List Elementary)) (g : ℕ × Bool × ℕ) : ℕ × Bool × ℕ :=
  (g.1, simpleThrough (layer w g.1) g.2)

/-- The same point of the picture seen from the neighbouring row: the top end `a` of the row `j`
is the bottom end `a` of the row `j - 1`, and the bottom end `a` of the row `j` is the top end
`a` of the row `j + 1`. -/
def cross (g : ℕ × Bool × ℕ) : ℕ × Bool × ℕ :=
  if g.2.1 then (g.1 - 1, false, g.2.2) else (g.1 + 1, true, g.2.2)

/-- Following a strand: a strand that enters a piece at its end `g` leaves it at the end
`exit w g` and there enters a piece of the neighbouring row at the end `next w g`. -/
def next (w : List (List Elementary)) (g : ℕ × Bool × ℕ) : ℕ × Bool × ℕ := cross (exit w g)

/-- Whether `g` is an end on the boundary of the picture: a top end of the first row or a bottom
end of the last row. -/
def isOuter (w : List (List Elementary)) (g : ℕ × Bool × ℕ) : Bool :=
  if g.2.1 then decide (g.1 = 0) else decide (g.1 + 1 = w.length)

/-- The total number of ends of pieces in all rows of a word. -/
def numEnds (w : List (List Elementary)) : ℕ :=
  (w.map fun s => simpleEnds s true + simpleEnds s false).sum

/-- The ends at which a strand enters the pieces it meets, starting from `g` and stopping after
`n` pieces, or when it leaves the picture, or when it is about to enter at `g₀`. -/
def orbitAux (w : List (List Elementary)) (g₀ : ℕ × Bool × ℕ) :
    ℕ → ℕ × Bool × ℕ → List (ℕ × Bool × ℕ)
  | 0, _ => []
  | n + 1, g =>
    g :: (if isOuter w (exit w g) || decide (next w g = g₀) then []
      else orbitAux w g₀ n (next w g))

/-- The ends at which the strand that enters a piece at `g` enters the pieces it meets: for a
closed component once around, from `g` back to `g`; for an arc of a tangle diagram entered at
one of its end points, up to its other end point. -/
def orbit (w : List (List Elementary)) (g : ℕ × Bool × ℕ) : List (ℕ × Bool × ℕ) :=
  orbitAux w g (numEnds w) g

/-- The piece of the word to which the end `g` belongs: its place in its row, its kind, and the
number of the end among the ends of that piece on the same side. -/
def pieceAt (w : List (List Elementary)) (g : ℕ × Bool × ℕ) : Option (ℕ × Elementary × ℕ) :=
  simplePiece (layer w g.1) g.2

/-- The ends of an elementary piece `e` of the row `j`, counterclockwise from the bottom left:
the bottom ends from left to right, then the top ends from right to left; `t` and `b` are the
numbers of ends of the row to the left of the piece, on the top and on the bottom. -/
def pieceEnds (j : ℕ) (e : Elementary) (t b : ℕ) : List (ℕ × Bool × ℕ) :=
  ((List.range (e.ends false)).map fun a => (j, false, b + a)) ++
    ((List.range (e.ends true)).map fun a => (j, true, t + a)).reverse

/-- All ends of all pieces of a word in reading order: row after row from the top, in each row
piece after piece from the left, and the ends of each piece counterclockwise from the bottom
left. -/
def allEnds (w : List (List Elementary)) : List (ℕ × Bool × ℕ) :=
  (List.range w.length).flatMap fun j =>
    (List.range (layer w j).length).flatMap fun k =>
      pieceEnds j ((layer w j).getD k Elementary.id) (simpleEnds ((layer w j).take k) true)
        (simpleEnds ((layer w j).take k) false)

/-- Whether the end `g` is the left end of a maximum. -/
def isMaxEnd (w : List (List Elementary)) (g : ℕ × Bool × ℕ) : Bool :=
  match pieceAt w g with
  | some (_, Elementary.max, 0) => true
  | _ => false

/-- Whether the maximum with left end `g` lies on the strand followed from `g'`. -/
def onOrbit (w : List (List Elementary)) (g' g : ℕ × Bool × ℕ) : Bool :=
  decide (g ∈ orbit w g') || decide ((g.1, false, g.2.2 + 1) ∈ orbit w g')

/-- From a list of left ends of maxima, those that do not lie on the component of an earlier
one, appended to the list `acc` of those already found. -/
def leadersAux (w : List (List Elementary)) :
    List (ℕ × Bool × ℕ) → List (ℕ × Bool × ℕ) → List (ℕ × Bool × ℕ)
  | [], acc => acc
  | g :: gs, acc =>
    if acc.any fun g' => onOrbit w g' g then leadersAux w gs acc
    else leadersAux w gs (acc ++ [g])

/-- One starting point on each component of a sliced link diagram: the left end of the first
maximum, in reading order, of the component.  The components are thereby numbered, and
`orbit w g` follows the component of the leader `g` in the direction that runs over its first
maximum from left to right. -/
def leaders (w : List (List Elementary)) : List (ℕ × Bool × ℕ) :=
  leadersAux w ((allEnds w).filter (isMaxEnd w)) []

/-- The rotation of the tangent of a strand in the piece that it enters at `g`, in half turns:
`1` at an extremum run through counterclockwise (a minimum from left to right, a maximum from
right to left), `-1` at an extremum run through clockwise, and `0` in a vertical strand or a
crossing. -/
def bend (w : List (List Elementary)) (g : ℕ × Bool × ℕ) : ℤ :=
  match pieceAt w g with
  | some (_, Elementary.min, 0) => 1
  | some (_, Elementary.max, 1) => 1
  | some (_, Elementary.max, 0) => -1
  | some (_, Elementary.min, 1) => -1
  | _ => 0

/-- The contribution of the piece entered at `g` to the rotation number: `1` at a minimum run
through from left to right, where the tangent turns counterclockwise through the direction
pointing to the right, `-1` at a maximum run through from left to right, where it turns
clockwise through that direction, and `0` otherwise. -/
def turn (w : List (List Elementary)) (g : ℕ × Bool × ℕ) : ℤ :=
  match pieceAt w g with
  | some (_, Elementary.min, 0) => 1
  | some (_, Elementary.max, 0) => -1
  | _ => 0

/-- The rotation number, or Whitney degree, of the component of a sliced link diagram that is
followed from `g` once around: the total counterclockwise rotation of its tangent vector, in full
turns, counted as the number of times the tangent passes the direction pointing to the right,
with sign.  A circle run through counterclockwise has rotation number `1`.  Along a strand that
does not close up, such as an arc of a tangle diagram, the same count is taken; it is then not
the total rotation of the tangent, which `rotation` gives in half turns. -/
def whitneyDegree (w : List (List Elementary)) (g : ℕ × Bool × ℕ) : ℤ :=
  ((orbit w g).map (turn w)).sum

/-- Whether the directions `t` of the top ends and `b` of the bottom ends of a row (`true` for
upwards), listed from left to right, fit the pieces of the row: a vertical strand has the same
direction at both ends, each strand of a crossing has the same direction at its two ends, and the
two ends of a maximum, or of a minimum, have opposite directions. -/
def orientedRow : List Elementary → List Bool → List Bool → Bool
  | [], [], [] => true
  | Elementary.id :: s, x :: t, y :: b => (x == y) && orientedRow s t b
  | Elementary.crossPos :: s, x₀ :: x₁ :: t, y₀ :: y₁ :: b =>
    (x₀ == y₁) && (x₁ == y₀) && orientedRow s t b
  | Elementary.crossNeg :: s, x₀ :: x₁ :: t, y₀ :: y₁ :: b =>
    (x₀ == y₁) && (x₁ == y₀) && orientedRow s t b
  | Elementary.max :: s, t, y₀ :: y₁ :: b => (y₀ != y₁) && orientedRow s t b
  | Elementary.min :: s, x₀ :: x₁ :: t, b => (x₀ != x₁) && orientedRow s t b
  | _, _, _ => false

/-- An orientation of a sliced tangle diagram `w`: a direction, upwards (`true`) or downwards
(`false`), for each strand at each of the horizontal lines that bound the rows, such that every
piece is directed consistently.  The list `o` gives the directions along the line above the first
row, then along the line between the first two rows, and so on down to the line below the last
row, each from left to right.  A vertical strand is directed upwards or downwards, the two strands
of a crossing are directed independently, and a maximum or a minimum is run through from left to
right or from right to left.

See more: cdm-vassiliev-book p.31
Convention: every direction of the two strands of a crossing is allowed. -/
def IsOrientation : List (List Elementary) → List (List Bool) → Prop
  | [], [_] => True
  | s :: w, t :: b :: o => orientedRow s t b = true ∧ IsOrientation w (b :: o)
  | _, _ => False

/-- Whether lists of directions are an orientation of a word can be decided row by row. -/
instance IsOrientation.instDecidable : ∀ (w : List (List Elementary)) (o : List (List Bool)),
    Decidable (IsOrientation w o)
  | [], [] => isFalse (by simp [IsOrientation])
  | [], [_] => isTrue trivial
  | [], _ :: _ :: _ => isFalse (by simp [IsOrientation])
  | _ :: _, [] => isFalse (by simp [IsOrientation])
  | _ :: _, [_] => isFalse (by simp [IsOrientation])
  | s :: w, t :: b :: o =>
    haveI := IsOrientation.instDecidable w (b :: o)
    inferInstanceAs (Decidable (orientedRow s t b = true ∧ IsOrientation w (b :: o)))

/-- Whether a strand that enters a piece at `g` runs in the direction given by `o`: it enters at
a top end where `o` points downwards, or at a bottom end where `o` points upwards. -/
def along (o : List (List Bool)) (g : ℕ × Bool × ℕ) : Bool :=
  if g.2.1 then !((o.getD g.1 []).getD g.2.2 false) else (o.getD (g.1 + 1) []).getD g.2.2 false

/-- The components of an oriented sliced link diagram: for each leader, the ends at which its
component enters the pieces it meets when it is followed once around in the direction given by
`o`, starting at its first maximum. -/
def strands (w : List (List Elementary)) (o : List (List Bool)) : List (List (ℕ × Bool × ℕ)) :=
  (leaders w).map fun g => orbit w (if along o g then g else (g.1, false, g.2.2 + 1))

/-- Whether the end `g` belongs to a crossing. -/
def isCrossEnd (w : List (List Elementary)) (g : ℕ × Bool × ℕ) : Bool :=
  match pieceAt w g with
  | some (_, e, _) => e.isCross
  | none => false

/-- The ends of all crossings of a word: the crossings are taken in reading order, rows from the
top down and each row from left to right, and the four ends of each one counterclockwise from
the bottom left: bottom left, bottom right, top right, top left. -/
def dartEnds (w : List (List Elementary)) : List (ℕ × Bool × ℕ) :=
  (allEnds w).filter (isCrossEnd w)

/-- The crossings met along the strand that passes the successive entrances `gs`, where `r` half
turns of the tangent have been made so far: for each crossing its number in reading order,
whether the strand is the overcrossing strand there, and the number of half turns made before
reaching it. -/
def passagesAux (w : List (List Elementary)) : List (ℕ × Bool × ℕ) → ℤ → List (ℕ × Bool × ℤ)
  | [], _ => []
  | g :: gs, r =>
    match pieceAt w g with
    | some (_, Elementary.crossPos, a) =>
      ((dartEnds w).idxOf g / 4, Elementary.crossPos.over (g.2.1, a), r) :: passagesAux w gs r
    | some (_, Elementary.crossNeg, a) =>
      ((dartEnds w).idxOf g / 4, Elementary.crossNeg.over (g.2.1, a), r) :: passagesAux w gs r
    | _ => passagesAux w gs (r + bend w g)

/-- The crossings met along the strand of a sliced diagram that is followed from the entrance
`g`, in the order in which they are met: the number of the crossing, counted from `0` in reading
order (rows from the top down, each row from left to right), whether the strand passes over at
it, and the rotation of the tangent between `g` and the crossing, counted in half turns: the
number of extrema run through counterclockwise minus the number of those run through clockwise.
For a word that is not sliced, or a `g` that is no end of a piece, it is the list read off by the
same rule. -/
def passages (w : List (List Elementary)) (g : ℕ × Bool × ℕ) : List (ℕ × Bool × ℤ) :=
  passagesAux w (orbit w g) 0

/-- The rotation of the tangent along the whole strand followed from `g`, in half turns. -/
def rotation (w : List (List Elementary)) (g : ℕ × Bool × ℕ) : ℤ :=
  ((orbit w g).map (bend w)).sum

/-- Whether the end `g` belongs to a `crossNeg`. -/
def isNegEnd (w : List (List Elementary)) (g : ℕ × Bool × ℕ) : Bool :=
  match pieceAt w g with
  | some (_, Elementary.crossNeg, _) => true
  | _ => false

/-- The local writhes of the crossings with ends `gs` (four ends for each crossing, starting with
the bottom left and the bottom right one) of an oriented word: `1` at a positive crossing and
`-1` at a negative one.  A `crossPos` is positive exactly when its two strands are both directed
upwards or both directed downwards, and a `crossNeg` exactly when they are not. -/
def signsAux (w : List (List Elementary)) (o : List (List Bool)) : List (ℕ × Bool × ℕ) → List ℤ
  | g₀ :: g₁ :: _ :: _ :: gs =>
    (if (along o g₀ == along o g₁) != isNegEnd w g₀ then 1 else -1) :: signsAux w o gs
  | _ => []

/-- The local writhes of the crossings of an oriented sliced diagram, in reading order. -/
def signs (w : List (List Elementary)) (o : List (List Bool)) : List ℤ :=
  signsAux w o (dartEnds w)

/-- The writhe of an oriented sliced diagram: the sum of the local writhes of its crossings. -/
def writhe (w : List (List Elementary)) (o : List (List Bool)) : ℤ := (signs w o).sum

/-- Following a strand from the end `g`, at which it enters a piece, until it enters a crossing,
through at most as many pieces as the list `l` has entries. -/
def walk (w : List (List Elementary)) : List (ℕ × Bool × ℕ) → ℕ × Bool × ℕ → ℕ × Bool × ℕ
  | [], g => g
  | _ :: l, g => if isCrossEnd w g then g else walk w l (next w g)

/-- The arc that leaves a crossing at its end number `d` in the list `dartEnds w` arrives at a
crossing at the end number `edgeIdx w d` of that list: the strand is followed from the
neighbouring piece on, through at most as many pieces as the word has ends, until it enters a
crossing. -/
def edgeIdx (w : List (List Elementary)) (d : ℕ) : ℕ :=
  (dartEnds w).idxOf (walk w (allEnds w) (cross ((dartEnds w).getD d (0, false, 0))))

/-- The arc map of a word on the darts of its crossings: the dart `i` of the crossing `c` is the
end number `4 * c + i` of the list `dartEnds w`. -/
def edgeFun (w : List (List Elementary)) (d : Fin ((dartEnds w).length / 4) × ZMod 4) :
    Fin ((dartEnds w).length / 4) × ZMod 4 :=
  (⟨edgeIdx w (4 * d.1.val + d.2.val) / 4 % ((dartEnds w).length / 4), Nat.mod_lt _ d.1.pos⟩,
    (edgeIdx w (4 * d.1.val + d.2.val) : ZMod 4))

/-- The combinatorial link diagram drawn by a sliced link diagram `w`.  Its crossings are the
crossings of the word in reading order (rows from the top down, each row from left to right); at
each crossing the darts `0`, `1`, `2`, `3` are the ends at the bottom left, bottom right, top
right and top left, so that the strand through the darts `1` and `3` is the overcrossing exactly
at a `crossNeg`; an arc joins two darts when the strand that leaves the first crossing there
reaches the second crossing there after running through vertical strands, maxima and minima only;
and the components without crossings are counted among the components of the word.  In a sliced
link diagram the arcs obtained in this way pair the darts, no arc joins a dart to itself, and the
pairing is planar (`Diagram.IsPlanarPairing`), the picture being drawn in the plane.

See more: cdm-vassiliev-book p.31
See more: cdm-vassiliev-book p.21
Convention: rows are read from the top down, pieces from left to right; the source's words are the sliced link diagrams `IsSliced w 0 0`, for which the conditions on the arcs in the definition always hold; any other word gets a default value, the empty diagram. -/
def toPD (w : List (List Elementary)) : PD :=
  if h : IsSliced w 0 0 ∧ (∀ d, edgeFun w (edgeFun w d) = d) ∧ (∀ d, edgeFun w d ≠ d) ∧
      IsPlanarPairing (edgeFun w) then
    { numCrossings := (dartEnds w).length / 4
      edge := edgeFun w
      edge_edge := h.2.1
      edge_ne := h.2.2.1
      planar := ⟨h.2.2.2⟩
      isOver := PD.overOfOdd fun c => isNegEnd w ((dartEnds w).getD (4 * c.val) (0, false, 0))
      isOver_rot := PD.overOfOdd_rot _
      loops := ((leaders w).filter fun g => (orbit w g).all fun x => !isCrossEnd w x).length }
  else
    { numCrossings := 0
      edge := fun d => d.1.elim0
      edge_edge := fun d => d.1.elim0
      edge_ne := fun d => d.1.elim0
      isOver := PD.overOfOdd fun _ => false
      isOver_rot := PD.overOfOdd_rot _
      loops := 0 }

end Sliced

end Diagram
