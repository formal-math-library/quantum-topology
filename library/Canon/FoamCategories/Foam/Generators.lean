/-
The generating sl_n foams between left-directed webs.
-/
import Canon.FoamCategories.Foam.Web

/-!
# Generating `sl_n` foams

The generators of the foams of Queffelec and Rose, placed between two sequences of labelled
points.

* `FoamCat.FoamPiece`: dots, cups, caps, zips, unzips, the two seam crossings of splits, and the
  exchanges of the heights of two distant vertices.
* `FoamCat.FoamGen`: a piece with the labels to its left and to its right.
* `FoamCat.FoamGen.degree`: the degree.
* `FoamCat.pieceCell`, `FoamCat.placed`: a piece between identity sheets, and placed in a web.
* `FoamCat.mergeLeft`, `FoamCat.mergeRight`, `FoamCat.splitLeft`, `FoamCat.splitRight`: the two
  ways of merging three edges and of splitting one into three.

A foam is written in the free algebra on layers `PresentedBicategory.PreCell`, read from the
bottom: `m * n` is `m` below `n`.
-/

universe u

open PresentedBicategory

namespace FoamCat

/-- The pieces from which the foams between left-directed webs are built, each between two
local webs.

* `dot a j`: the elementary symmetric function `e_{j+1}` on an `a`-facet.
* `cup a b`: from the edge `a + b` to the digon with edges `a`, `b`; `cap a b` is its reverse.
* `zip a b`: from the two edges `a`, `b` to their merge followed by the split; `unzip a b` is
  its reverse.
* `assoc a b c`: from the split of `a + b + c` into `a + b`, `c` and then `a`, `b` to the split
  into `a`, `b + c` and then `b`, `c`; `coassoc a b c` is its reverse.
* `interchange u M v`: vertices `u` and `v` with the edges `M` between them, `u` on the left:
  from `v` below `u` to `u` below `v` in the order of the word; `interchangeInv` is its reverse.

See more: queffelec-rose-athfraksl-n-foam p.59
See more: queffelec-rose-athfraksl-n-foam p.60
See more: queffelec-rose-athfraksl-n-foam p.62
Convention: pieces carry all labels and the level `n` enters through `webAct n`: the source's foams at level `n` are those between webs non-zero on labels in `{1, …, n}`, whose labels then lie there; `0` edges are erased; exchanges of heights and dots, the source's isotopies and decorations, are generators. -/
inductive FoamPiece : Type
  /-- The decoration `e_{j+1}` on an `a`-facet. -/
  | dot (a : ℕ) (j : Fin a)
  /-- The cup onto a digon. -/
  | cup (a b : ℕ)
  /-- The cap off a digon. -/
  | cap (a b : ℕ)
  /-- The zip of two parallel facets. -/
  | zip (a b : ℕ)
  /-- The unzip to two parallel facets. -/
  | unzip (a b : ℕ)
  /-- The seam crossing of two splits. -/
  | assoc (a b c : ℕ)
  /-- The reverse seam crossing of two splits. -/
  | coassoc (a b c : ℕ)
  /-- The exchange of the heights of two distant vertices. -/
  | interchange (u : Vertex) (M : List ℕ) (v : Vertex)
  /-- The reverse exchange of the heights of two distant vertices. -/
  | interchangeInv (u : Vertex) (M : List ℕ) (v : Vertex)

namespace FoamPiece

/-- The labels that determine a piece. -/
def labels : FoamPiece → List ℕ
  | .dot a _ => [a]
  | .cup a b => [a, b]
  | .cap a b => [a, b]
  | .zip a b => [a, b]
  | .unzip a b => [a, b]
  | .assoc a b c => [a, b, c]
  | .coassoc a b c => [a, b, c]
  | .interchange u _ v => u.labels ++ v.labels
  | .interchangeInv u _ v => u.labels ++ v.labels

/-- The labels at the source of the webs of a piece. -/
def source : FoamPiece → List ℕ
  | .dot a _ => [a]
  | .cup a b => [a + b]
  | .cap a b => [a + b]
  | .zip a b => [a, b]
  | .unzip a b => [a, b]
  | .assoc a b c => [a + b + c]
  | .coassoc a b c => [a + b + c]
  | .interchange u M v => u.input ++ M ++ v.input
  | .interchangeInv u M v => u.input ++ M ++ v.input

/-- The web below a piece, with positions counted from the piece. -/
def bottom : FoamPiece → List WebStep
  | .dot _ _ => []
  | .cup _ _ => []
  | .cap a _ => [.merge 0, .split 0 a]
  | .zip _ _ => []
  | .unzip a _ => [.split 0 a, .merge 0]
  | .assoc a b _ => [.split 0 a, .split 0 (a + b)]
  | .coassoc a b _ => [.split 1 b, .split 0 a]
  | .interchange u M v => [u.step 0, v.step (u.input.length + M.length)]
  | .interchangeInv u M v => [v.step (u.output.length + M.length), u.step 0]

/-- The web above a piece, with positions counted from the piece. -/
def top : FoamPiece → List WebStep
  | .dot _ _ => []
  | .cup a _ => [.merge 0, .split 0 a]
  | .cap _ _ => []
  | .zip a _ => [.split 0 a, .merge 0]
  | .unzip _ _ => []
  | .assoc a b _ => [.split 1 b, .split 0 a]
  | .coassoc a b _ => [.split 0 a, .split 0 (a + b)]
  | .interchange u M v => [v.step (u.output.length + M.length), u.step 0]
  | .interchangeInv u M v => [u.step 0, v.step (u.input.length + M.length)]

end FoamPiece

/-- A generating foam: a piece with identity sheets over the labels `left` to its left (back)
and `right` to its right (front).

See more: queffelec-rose-athfraksl-n-foam p.59
See more: queffelec-rose-athfraksl-n-foam p.62
Convention: as for `FoamPiece`, the labels are unrestricted and the generators at level `n` are those that join non-zero webs on sequences with labels in `{1, …, n}`; the webs are those of the piece beside identity sheets. -/
@[ext]
structure FoamGen : Type where
  /-- The labels of the sheets to the left of the piece. -/
  left : List ℕ
  /-- The piece. -/
  piece : FoamPiece
  /-- The labels of the sheets to the right of the piece. -/
  right : List ℕ

namespace FoamGen

/-- The object at the source of the webs of a generating foam. -/
def reg (g : FoamGen) : Option (List ℕ) := some (g.left ++ g.piece.source ++ g.right)

/-- The web below a generating foam. -/
def dom (g : FoamGen) : List WebStep := g.piece.bottom.map (WebStep.shift g.left.length)

/-- The web above a generating foam. -/
def cod (g : FoamGen) : List WebStep := g.piece.top.map (WebStep.shift g.left.length)

/-- The degree of a generating foam: `e_j` has degree `2j`; cups and caps have degree `-ab`;
zips and unzips have degree `ab`; seam crossings and exchanges of distant vertices have
degree `0`.

See more: queffelec-rose-athfraksl-n-foam p.97
See more: queffelec-rose-athfraksl-n-foam p.98
Convention: the values of the source's weighted Euler characteristic on the generators; degrees add under both compositions. -/
def degree (g : FoamGen) : ℤ :=
  match g.piece with
  | .dot _ j => 2 * ((j : ℕ) + 1)
  | .cup a b => -(a * b)
  | .cap a b => -(a * b)
  | .zip a b => a * b
  | .unzip a b => a * b
  | _ => 0

end FoamGen

variable (k : Type u) [CommRing k]

/-- The free algebra on the layers of generating foams. -/
abbrev FoamCell : Type u := PreCell k WebStep FoamGen

/-- A piece between identity sheets over `L` and `R` with the zeros erased; when the piece has
an erased edge it is an identity foam. -/
noncomputable def pieceCell (L : List ℕ) (π : FoamPiece) (R : List ℕ) : FoamCell k :=
  if 0 ∈ π.labels then 1
  else FreeAlgebra.ι k ([], ⟨eraseZeros L, π, eraseZeros R⟩, [])

/-- A piece placed in a web: the word `u` comes after it and the word `v` before it. -/
noncomputable def placed (u : List WebStep) (L : List ℕ) (π : FoamPiece) (R : List ℕ)
    (v : List WebStep) : FoamCell k :=
  whisk k u v (pieceCell k L π R)

variable (L : List ℕ) (a b c : ℕ)

/-- The merge of `a` and `b` followed by the merge with `c`. -/
def mergeLeft : List WebStep := mergeWord L (a + b) c ++ mergeWord L a b

/-- The merge of `b` and `c` followed by the merge with `a`. -/
def mergeRight : List WebStep := mergeWord L a (b + c) ++ mergeWord (L ++ [a]) b c

/-- The split of `a + b + c` into `a + b`, `c` followed by the split into `a`, `b`. -/
def splitLeft : List WebStep := splitWord L a b ++ splitWord L (a + b) c

/-- The split of `a + b + c` into `a`, `b + c` followed by the split into `b`, `c`. -/
def splitRight : List WebStep := splitWord (L ++ [a]) b c ++ splitWord L a (b + c)

end FoamCat
