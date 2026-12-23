/-
Framed tangles with named closed components, as layered diagrams, and their cables.
-/
import Canon.Diagram.RegularIsotopy
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Fintype.Basic

/-!
# Framed tangles with named components

A framed tangle in the thickened disc is drawn with the blackboard framing as a sequence of
layers, each a crossing, a cup or a cap among straight strands, read from the bottom to the top.
A strand carries the name of its component, one of `r` closed components or none for an arc, and
a direction.  Cabling replaces every strand by parallel strands, layer by layer.

## Main definitions

* `FoamCat.FramedTangle r u v`: framed tangle diagrams with `r` named closed components.
* `FoamCat.FramedTangle.IsFramedIsotopic`: framed isotopy of such diagrams.
* `FoamCat.cableLayer`, `FoamCat.parallelStrands`: cabling of a layer.
-/

namespace FoamCat

open Diagram.Layered

/-- A strand of a framed tangle with `r` closed components: the component, `none` for an arc,
and whether the strand runs upwards. -/
abbrev TangleStrand (r : ℕ) : Type := Option (Fin r) × Bool

/-- The same strand run the other way. -/
def TangleStrand.reverse {r : ℕ} (x : TangleStrand r) : TangleStrand r := (x.1, !x.2)

/-- A layer of a framed tangle: one crossing, cup or cap among straight strands. -/
abbrev TangleLayer (r : ℕ) : Type := Layer (TangleStrand r) PEmpty.{1}

variable {r : ℕ}

/-- A strand piece inside one layer: the strand, the point at which it begins along its direction
and the point at which it ends; a point is a level between layers and a place at that level. -/
abbrev Segment (r : ℕ) : Type := TangleStrand r × (ℕ × ℕ) × (ℕ × ℕ)

/-- The strand of a segment. -/
abbrev Segment.strand (s : Segment r) : TangleStrand r := s.1

/-- The point at which a segment begins. -/
abbrev Segment.tail (s : Segment r) : ℕ × ℕ := s.2.1

/-- The point at which a segment ends. -/
abbrev Segment.head (s : Segment r) : ℕ × ℕ := s.2.2

/-- The segment between `a` and `b` of a strand that runs from `a` to `b` if it runs upwards. -/
def Segment.ofUpward (x : TangleStrand r) (a b : ℕ × ℕ) : Segment r :=
  if x.2 then ⟨x, a, b⟩ else ⟨x, b, a⟩

/-- The segments of the layer between the levels `j` and `j + 1`, in the order: straight strands
before the piece, the strands of the piece, straight strands after it.  A cup and a cap have one
segment each, named by the same leg as the piece. -/
def layerSegments (l : TangleLayer r) (j : ℕ) : List (Segment r) :=
  let p := l.1.length
  l.1.mapIdx (fun i x => .ofUpward x (j, i) (j + 1, i)) ++
    (match l.2.1 with
      | .inl f => f.elim
      | .inr (.inl x) => [.ofUpward x (j, p + 1) (j, p)]
      | .inr (.inr (.inl x)) => [.ofUpward x (j + 1, p + 1) (j + 1, p)]
      | .inr (.inr (.inr (x, y, _))) =>
        [.ofUpward x (j, p) (j + 1, p + 1), .ofUpward y (j, p + 1) (j + 1, p)]) ++
    l.2.2.mapIdx fun i x => .ofUpward x
      (j, p + (l.2.1.dom TangleStrand.reverse PEmpty.elim).length + i)
      (j + 1, p + (l.2.1.cod TangleStrand.reverse PEmpty.elim).length + i)

/-- The segment number `s.2` of the layer number `s.1`. -/
def segmentAt (ls : List (TangleLayer r)) (s : ℕ × ℕ) : Option (Segment r) :=
  ls[s.1]?.bind fun l => (layerSegments l s.1)[s.2]?

/-- The segment `t` begins where the segment `s` ends. -/
def Follows (ls : List (TangleLayer r)) (s t : ℕ × ℕ) : Prop :=
  ∃ σ τ, segmentAt ls s = some σ ∧ segmentAt ls t = some τ ∧ σ.head = τ.tail

/-- The segments `path` make up, in this order, a closed curve of the component `c`, without
repetition. -/
def IsCycle (ls : List (TangleLayer r)) (c : Option (Fin r)) (path : List (ℕ × ℕ)) : Prop :=
  path ≠ [] ∧ path.Nodup ∧ (∀ s ∈ path, ∃ σ, segmentAt ls s = some σ ∧ σ.strand.1 = c) ∧
    List.IsChain (Follows ls) (path ++ path.take 1)

/-- The segments `path` go once around the component `i`: they form a closed curve and every
segment of the component is among them. -/
def IsCircuit (ls : List (TangleLayer r)) (i : Fin r) (path : List (ℕ × ℕ)) : Prop :=
  IsCycle ls (some i) path ∧
    ∀ s σ, segmentAt ls s = some σ → σ.strand.1 = some i → s ∈ path

/-- A **framed tangle diagram** in the disc times the interval with `r` named closed components,
from bottom ends directed as `u` to top ends directed as `v`: layers of crossings, cups and caps
with the blackboard framing.  Each of the `r` names is borne by exactly one closed curve, and
the curves without a name are the arcs.  For `u = v = []` these are the framed links.

See more: cdm-vassiliev-book p.33
See more: hrw-kirby-color-khovanov p.67
See more: hrw-kirby-color-khovanov p.3
Convention: diagrams read bottom to top in layers, blackboard-framed; a framed tangle is one up to `FramedTangle.IsFramedIsotopic`; `r` named closed components, oriented, numbered; arcs unnamed; framed links are the case without ends, drawn away from infinity; directions orient strands. -/
structure FramedTangle (r : ℕ) (u v : List Bool) where
  /-- The layers, the lowest first. -/
  layers : List (TangleLayer r)
  /-- The layers fit together and have arcs at the ends. -/
  isPath : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) layers
    (v.map fun b => (none, b))
  /-- Each name is borne by one closed curve. -/
  exists_circuit : ∀ i, ∃ path, IsCircuit layers i path
  /-- There is no closed curve without a name. -/
  not_isCycle_none : ∀ path, ¬ IsCycle layers none path

/-- The two curls with the same crossing on the two sides of a strand, which turn opposite
ways and change the framing alike. -/
def TangleCurlMove (M M' : List (TangleLayer r)) : Prop :=
  ∃ (x : TangleStrand r) (over : Bool),
    M = [([x], .cup x, []), ([], .cross x x over, [x.reverse]), ([x], .cap x.reverse, [])] ∧
    M' = [([], .cup x.reverse, [x]), ([x.reverse], .cross x x over, []), ([], .cap x, [x])]

/-- One move of framed isotopy inside a sequence of layers. -/
def TangleStep (ls ls' : List (TangleLayer r)) : Prop :=
  Step TangleStrand.reverse PEmpty.elim PEmpty.elim ls ls' ∨
    ∃ (B C M M' : List (TangleLayer r)) (p q : List (TangleStrand r)), TangleCurlMove M M' ∧
      ls = B ++ M.map (Layer.whisker p q) ++ C ∧ ls' = B ++ M'.map (Layer.whisker p q) ++ C

/-- **Framed isotopy** of framed tangle diagrams with fixed ends, as defined on diagrams: the
equivalence generated by plane isotopy, the second and third Reidemeister moves and the framed
first move, the exchange of two curls of equal writhe on the two sides of a strand.  It keeps
the names of the components.

See more: crane-kauffman-yetter-state-sum p.4
See more: cdm-vassiliev-book p.33
Convention: the definition by moves, for diagrams with fixed ends; that these moves give isotopy of the framed tangles in space is the framed Reidemeister theorem, which is not used; plane isotopy is spelled out in layers; components carry their names along. -/
def FramedTangle.IsFramedIsotopic {u v : List Bool} (T T' : FramedTangle r u v) : Prop :=
  Relation.EqvGen (fun T T' : FramedTangle r u v => TangleStep T.layers T'.layers) T T'

/-- `n` strands parallel to `x`, listed from left to right, their directions alternating and the
first one, seen along `x` from the left, directed like `x`.

See more: hrw-kirby-color-khovanov p.67
Convention: the parallels are numbered from the left as seen along the direction of the strand, the first in that direction. -/
def parallelStrands (n : ℕ) (x : TangleStrand r) : List (TangleStrand r) :=
  let L := (List.range n).map fun j => (x.1, decide (Even j))
  if x.2 then L else (L.map TangleStrand.reverse).reverse

/-- The layers that replace the layer `l` when its segment number `s` becomes the parallel
strands `e s`: nested cups or caps, or a grid of crossings with the same strand above. -/
def cableLayer (e : ℕ → List (TangleStrand r)) (l : TangleLayer r) : List (TangleLayer r) :=
  let P := (List.range l.1.length).flatMap e
  let Q := fun m => (List.range l.2.2.length).flatMap fun i => e (l.1.length + m + i)
  let X := e l.1.length
  match l.2.1 with
  | .inl f => f.elim
  | .inr (.inl _) => X.mapIdx fun j z =>
      (P ++ ((X.drop (j + 1)).map TangleStrand.reverse).reverse, .cap z, X.drop (j + 1) ++ Q 1)
  | .inr (.inr (.inl _)) => X.mapIdx fun j z =>
      (P ++ X.take j, .cup z, ((X.take j).map TangleStrand.reverse).reverse ++ Q 1)
  | .inr (.inr (.inr (_, _, over))) =>
      (X.mapIdx fun j z => (Layer.pass z over [] (e (l.1.length + 1))).map
        (Layer.whisker (P ++ X.take j) (X.drop (j + 1) ++ Q 2))).reverse.flatten

end FoamCat
