/-
Coloured diagrams of framed oriented links in layered form, their framed isotopy, and the labels
and shifts that the sl_n foam construction of Queffelec and Rose attaches to them.
-/
import Canon.Diagram.RegularIsotopy
import Mathlib.Data.Int.Order.Basic

/-!
# Coloured link diagrams for the sl_n foam complexes

A link coloured by exterior powers of the vector representation of `sl_n` is drawn in ladder
form: a sequence of layers, each with one crossing, one cup or one cap between adjacent points.
The diagrams are the layered diagrams of `Canon.Diagram.RegularIsotopy`, whose strands are
labelled by a colour and a direction.

The picture is drawn as in the source: it is read from right to left, so the first layer is the
rightmost one, and the words of strands are listed from the top to the bottom.  A crossing
`cross x y over` moves the strand `x` one place down and the strand `y` one place up; `x` is in
front when `over` is true.

## Main definitions

* `FoamCat.Strand n`: a colour between `1` and `n - 1` and a direction.
* `FoamCat.LinkDiagram n`: the coloured diagrams of links.
* `FoamCat.FramedIsotopic`: framed Reidemeister moves and planar isotopy.
* `FoamCat.strandCrossingSign`, `FoamCat.crossingShift`: the sign of a crossing and the shift of its
  Rickard complex.
* `FoamCat.stageObject`: the sequence of labels of a word at a given stage of stabilisation.
-/

namespace FoamCat

open Diagram.Layered

/-- A strand of a diagram of a coloured oriented link: its colour `a`, which stands for the
`a`-th exterior power of the vector representation of `sl_n` and lies between `1` and `n - 1`,
and whether it runs forwards, that is in the direction in which the diagram is read.

See more: queffelec-rose-athfraksl-n-foam p.180 -/
structure Strand (n : ℕ) where
  /-- The colour of the strand. -/
  colour : ℕ
  /-- The colour is not `0`. -/
  colour_pos : 0 < colour
  /-- The colour is less than `n`. -/
  colour_lt : colour < n
  /-- Whether the strand runs forwards. -/
  forward : Bool
  deriving DecidableEq

namespace Strand

variable {n : ℕ}

/-- The same strand run in the opposite direction; it is the second leg of a cup or a cap. -/
def reverse (x : Strand n) : Strand n :=
  { x with forward := !x.forward }

@[simp] theorem reverse_reverse (x : Strand n) : x.reverse.reverse = x := by
  cases x; simp [reverse]

@[simp] theorem reverse_colour (x : Strand n) : x.reverse.colour = x.colour := rfl

@[simp] theorem reverse_forward (x : Strand n) : x.reverse.forward = !x.forward := rfl

/-- The label in a ladder web of a strand: a strand of colour `a` has the label `a` when it
runs forwards and `n - a` when it runs backwards.

A forward strand runs from right to left in the source's pictures, the direction of every web
edge. -/
def label (x : Strand n) : ℕ :=
  if x.forward then x.colour else n - x.colour

end Strand

/-- A layer of a coloured diagram: one crossing, cup or cap between straight strands; there are
no nodes. -/
abbrev LinkLayer (n : ℕ) : Type :=
  Layer (Strand n) PEmpty.{1}

/-- A sequence of layers that leads from the word `u` to the word `v`. -/
abbrev IsTanglePath {n : ℕ} (u : List (Strand n)) (ls : List (LinkLayer n))
    (v : List (Strand n)) : Prop :=
  IsPath Strand.reverse PEmpty.elim PEmpty.elim u ls v

/-- A diagram of a framed oriented link coloured by integers in `1, …, n - 1`, drawn in ladder
form: layers of crossings, cups and caps that lead from the empty word to the empty word.  The
colour and the direction are carried along every strand, since a crossing keeps the labels of
its strands and the two legs of a cup or a cap have one colour and opposite directions.  The
framing is the blackboard framing.

See more: queffelec-rose-athfraksl-n-foam p.180
Convention: a diagram is read from right to left and its words are listed from the top to the bottom, as in the source's pictures; there is one elementary piece in each layer. -/
def LinkDiagram (n : ℕ) : Type :=
  {ls : List (LinkLayer n) // IsTanglePath [] ls []}

open Piece in
/-- The first Reidemeister move for framed links: a curl on one side of a strand becomes the
curl with the same crossing on the other side.  The two curls give the strand the same framing
and turn it opposite ways. -/
def CurlMove {n : ℕ} (M M' : List (LinkLayer n)) : Prop :=
  ∃ (x : Strand n) (over : Bool),
    M = [([x], cup x, []), ([], cross x x over, [x.reverse]), ([x], cap x.reverse, [])] ∧
    M' = [([], cup x.reverse, [x]), ([x.reverse], cross x x over, []), ([], cap x, [x])]

/-- One framed move: a move of regular isotopy, or a curl moved to the other side of its strand,
inside a sequence of layers. -/
def FramedStep {n : ℕ} (ls ls' : List (LinkLayer n)) : Prop :=
  Step Strand.reverse PEmpty.elim PEmpty.elim ls ls' ∨
    ∃ (B C M M' : List (LinkLayer n)) (p q : List (Strand n)), CurlMove M M' ∧
      ls = B ++ M.map (Layer.whisker p q) ++ C ∧ ls' = B ++ M'.map (Layer.whisker p q) ++ C

/-- Two coloured diagrams are isotopic as framed oriented links: they are related by framed
Reidemeister moves and planar isotopy.  These are the moves of regular isotopy (planar isotopy
and the second and third Reidemeister moves, for all directions and colours of the strands)
together with the framed first move `CurlMove`, each applied forwards or backwards to
consecutive layers.

See more: queffelec-rose-athfraksl-n-foam p.186
See more: queffelec-rose-athfraksl-n-foam p.188
Convention: the source lists generating moves, and this is the equivalence relation that they generate; the change of framing move is the equality of the two curls with the same crossing. -/
def FramedIsotopic {n : ℕ} (D D' : LinkDiagram n) : Prop :=
  Relation.EqvGen (fun D D' : LinkDiagram n => FramedStep D.1 D'.1) D D'

/-- The sign of the crossing `cross x y over` of a diagram: `1` for a positive, that is
right-handed, crossing and `-1` for a negative one.  In coordinates with the first axis to the
right and the second upwards the strand `x` runs between the upper right and the lower left end,
along `(-1, -1)` when it is forward, and `y` between the lower right and the upper left end, along
`(-1, 1)` when it is forward.  The crossing is positive when the direction of the strand in front, the
direction of the strand behind and the normal towards the reader make a right-handed frame: with
the directions `t` of `x` and `t'` of `y`, when `x` is in front exactly if `t₁ t'₂ - t₂ t'₁` is
positive.  Two left-directed strands so make a positive crossing when the upper right one is
behind.

See more: queffelec-rose-athfraksl-n-foam p.182
See more: queffelec-rose-athfraksl-n-foam p.183
Convention: forward is leftwards; `x` is the upper strand on the right and is in front when `over` is true; positive is right-handed, which agrees with the source's two pictures and extends the sign to all directions. -/
def strandCrossingSign {n : ℕ} (x y : Strand n) (over : Bool) : ℤ :=
  let tx : ℤ × ℤ := if x.forward then (-1, -1) else (1, 1)
  let ty : ℤ × ℤ := if y.forward then (-1, 1) else (1, -1)
  if over = decide (0 < tx.1 * ty.2 - tx.2 * ty.1) then 1 else -1

/-- The shift `k` of the complex of a crossing: the Rickard complex is shifted by `[k]` in
homological and by `{-k}` in quantum degree.  For strands of colours `a`, `b` with the same
direction it is `min a b` at a positive crossing and `- min a b` at a negative one; for opposite
directions `min a b` is replaced by `max 0 (a + b - n)`.

See more: queffelec-rose-athfraksl-n-foam p.181
See more: queffelec-rose-athfraksl-n-foam p.183
See more: queffelec-rose-athfraksl-n-foam p.182
Convention: one integer `k` gives both `[k]` and `{-k}`; equal directions are the source's; it builds other crossings from them by cups, caps and unshifted complexes at labels `n`, so their shift is `max 0 (a + b - n)`, the only one for which the fork relation holds and turned crossings keep degrees. -/
def crossingShift {n : ℕ} (x y : Strand n) (over : Bool) : ℤ :=
  strandCrossingSign x y over *
    ((if x.forward = y.forward then min x.colour y.colour else x.colour + y.colour - n : ℕ) : ℤ)

/-- The object that a word of strands occupies at the stage `s`, as a sequence of labels: the
labels of the strands, then `k` labels `n`, then `k` labels `0`, with `k = s - |u| / 2`.  Its
labels sum to `n * s` and there are `2 * s` of them, for every word `u` of a link diagram of
length at most `2 * s`.

The canonical sequence is completed by zeros to the fixed length `2 * s`; `s` counts the
`n`-labelled points of the empty word, and the value for a word longer than `2 * s` is not used. -/
def stageObject {n : ℕ} (s : ℕ) (u : List (Strand n)) : List ℕ :=
  u.map Strand.label ++ List.replicate (s - u.length / 2) n ++
    List.replicate (s - u.length / 2) 0

/-- The stage `s` is wide enough for a sequence of layers: no layer has more than `2 * s`
strands on either side. -/
def FitsStage {n : ℕ} (s : ℕ) (ls : List (LinkLayer n)) : Prop :=
  ∀ l ∈ ls, (l.dom Strand.reverse PEmpty.elim).length ≤ 2 * s ∧
    (l.cod Strand.reverse PEmpty.elim).length ≤ 2 * s

end FoamCat
