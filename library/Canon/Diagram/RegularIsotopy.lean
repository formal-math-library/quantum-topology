/-
Regular isotopy of diagrams of links and tangles with nodes, in layered form.
-/
import Mathlib.Logic.Relation
import Mathlib.Data.List.Basic

/-!
# Regular isotopy of diagrams of links and tangles

A diagram of a link or a tangle in general position with respect to the height is cut into
layers, each holding one piece: a crossing of two strands, a cap, a cup, or a node.  Two
diagrams are regularly isotopic when one is obtained from the other by planar isotopies, by
Reidemeister moves of the second and of the third kind and by slides of a strand across a node;
curls are never added or removed.  A node is an upright box, with the strands that enter it
below and the strands that leave it above: a planar isotopy moves a box and never turns it, as
in the diagrams of tensor calculus, and the full turn of a box together with its strands is
not among the moves.

The strands carry labels from a type `Λ`, and a map `τ : Λ → Λ` gives the label of the second
leg of a cup, or of the first leg of a cap, from the label of the other leg.  With one label
these are the plain diagrams; with the two directions of a strand as labels, exchanged by `τ`,
they are the oriented ones.  The nodes are named by a type `N`, and the maps `d` and `c` give
the words of the strands that enter and that leave each node.

## Main definitions

* `Diagram.Layered.Piece`, `Diagram.Layered.Layer`, `Diagram.Layered.IsPath`: the pieces, the
  layers, and the sequences of layers that are diagrams between two words.
* `Diagram.Layered.Move`, `Diagram.Layered.Step`: the local moves and their use in a diagram.
* `Diagram.Layered.RegularIsotopic`: regular isotopy of diagrams.
-/

namespace Diagram

namespace Layered

universe u v

variable {Λ : Type u} {N : Type v}

/-- The pieces of a diagram with strand labels in `Λ` and nodes named by `N`, as a sum of four
types: the nodes; the caps and the cups, named by the label of one leg; and the crossings,
named by the labels of their two strands and a truth value. -/
abbrev Piece (Λ : Type u) (N : Type v) : Type (max u v) :=
  N ⊕ Λ ⊕ Λ ⊕ (Λ × Λ × Bool)

namespace Piece

/-- The node named `f`. -/
def node (f : N) : Piece Λ N :=
  .inl f

/-- The cap that closes the strand `x` and the strand before it. -/
def cap (x : Λ) : Piece Λ N :=
  .inr (.inl x)

/-- The cup that opens the strand `x` and a strand after it. -/
def cup (x : Λ) : Piece Λ N :=
  .inr (.inr (.inl x))

/-- The crossing of the strand `x` with the strand `y` after it, in which the strand `x` passes
over when `over` is true and under otherwise. -/
def cross (x y : Λ) (over : Bool) : Piece Λ N :=
  .inr (.inr (.inr (x, y, over)))

/-- The word of the strands that enter a piece: those of `d f` for the node `f`, the strands
`τ x`, `x` for the cap of `x`, none for a cup, and `x`, `y` for their crossing. -/
def dom (τ : Λ → Λ) (d : N → List Λ) : Piece Λ N → List Λ
  | .inl f => d f
  | .inr (.inl x) => [τ x, x]
  | .inr (.inr (.inl _)) => []
  | .inr (.inr (.inr (x, y, _))) => [x, y]

/-- The word of the strands that leave a piece: those of `c f` for the node `f`, none for a
cap, the strands `x`, `τ x` for the cup of `x`, and `y`, `x` for the crossing of `x` and `y`. -/
def cod (τ : Λ → Λ) (c : N → List Λ) : Piece Λ N → List Λ
  | .inl f => c f
  | .inr (.inl _) => []
  | .inr (.inr (.inl x)) => [x, τ x]
  | .inr (.inr (.inr (x, y, _))) => [y, x]

end Piece

/-- A layer of a diagram: the straight strands before the piece, the piece, and the straight
strands after it. -/
abbrev Layer (Λ : Type u) (N : Type v) : Type (max u v) :=
  List Λ × Piece Λ N × List Λ

namespace Layer

/-- The word of the strands that enter a layer. -/
def dom (τ : Λ → Λ) (d : N → List Λ) (l : Layer Λ N) : List Λ :=
  l.1 ++ l.2.1.dom τ d ++ l.2.2

/-- The word of the strands that leave a layer. -/
def cod (τ : Λ → Λ) (c : N → List Λ) (l : Layer Λ N) : List Λ :=
  l.1 ++ l.2.1.cod τ c ++ l.2.2

/-- The layer `l` with the further straight strands `p` before it and `q` after it. -/
def whisker (p q : List Λ) (l : Layer Λ N) : Layer Λ N :=
  (p ++ l.1, l.2.1, l.2.2 ++ q)

/-- The layers in which the strand `z` crosses the strands `ws` one after the other, the strands
`p` that it has crossed already being before it; it passes over all of them when `over` is true
and under all of them otherwise. -/
def pass (z : Λ) (over : Bool) : List Λ → List Λ → List (Layer Λ N)
  | _, [] => []
  | p, x :: ws => (p, .cross z x over, ws) :: pass z over (p ++ [x]) ws

end Layer

/-- The sequence of layers `ls` is a diagram from the word `u` to the word `v`: the strands that
enter the first layer are those of `u`, the strands that leave each layer are those that enter
the next, and the strands that leave the last layer are those of `v`.  The empty sequence, of
straight strands only, is a diagram from `u` to `u`. -/
def IsPath (τ : Λ → Λ) (d c : N → List Λ) : List Λ → List (Layer Λ N) → List Λ → Prop
  | u, [], v => u = v
  | u, l :: ls, v => u = l.dom τ d ∧ IsPath τ d c (l.cod τ c) ls v

open Piece Layer in
/-- The local moves of regular isotopy, each between two sequences of layers.  In this order:

* the moves of planar isotopy: two pieces `g` and `h` side by side, with the strands `m`
  between them, are met in either order; a cup followed by a cap on one of its legs and a
  neighbouring strand is a straight strand, on either side; and the crossing of a strand `z`
  with one leg of a cap, or of a cup, is pushed through the turning point to the other leg, the
  same strand staying over;
* the second Reidemeister move: a crossing followed by the crossing back in which the same
  strand is over is two straight strands;
* the third Reidemeister move, for three strands of which the first is over the other two and
  the second over the third, or all the other way round;
* the slides across a node: a strand that passes over all the strands that leave a node, or
  under all of them, passes over, or under, all the strands that enter it instead. -/
def Move (τ : Λ → Λ) (d c : N → List Λ) (M M' : List (Layer Λ N)) : Prop :=
  (∃ (g h : Piece Λ N) (m : List Λ),
      M = [([], g, m ++ h.dom τ d), (g.cod τ c ++ m, h, [])] ∧
      M' = [(g.dom τ d ++ m, h, []), ([], g, m ++ h.cod τ c)]) ∨
    (∃ x : Λ, M = [([], cup x, [x]), ([x], cap x, [])] ∧ M' = []) ∨
    (∃ x : Λ, M = [([τ x], cup x, []), ([], cap x, [τ x])] ∧ M' = []) ∨
    (∃ (z x : Λ) (over : Bool),
      M = [([τ x], cross z x over, []), ([], cap x, [z])] ∧
      M' = [([], cross (τ x) z (!over), [x]), ([z], cap x, [])]) ∨
    (∃ (z x : Λ) (over : Bool),
      M = [([z], cup x, []), ([], cross z x over, [τ x])] ∧
      M' = [([], cup x, [z]), ([x], cross (τ x) z (!over), [])]) ∨
    (∃ (x y : Λ) (over : Bool),
      M = [([], cross x y over, []), ([], cross y x (!over), [])] ∧ M' = []) ∨
    (∃ (x y z : Λ) (over : Bool),
      M = [([], cross x y over, [z]), ([y], cross x z over, []), ([], cross y z over, [x])] ∧
      M' = [([x], cross y z over, []), ([], cross x z over, [y]), ([z], cross x y over, [])]) ∨
    ∃ (z : Λ) (f : N) (over : Bool),
      M = ([z], node f, []) :: pass z over [] (c f) ∧
      M' = pass z over [] (d f) ++ [([], node f, [z])]

/-- One step between two sequences of layers: a local move is applied to consecutive layers,
all of which carry the same further straight strands `p` before and `q` after those of the
move. -/
def Step (τ : Λ → Λ) (d c : N → List Λ) (ls ls' : List (Layer Λ N)) : Prop :=
  ∃ (B C M M' : List (Layer Λ N)) (p q : List Λ), Move τ d c M M' ∧
    ls = B ++ M.map (Layer.whisker p q) ++ C ∧ ls' = B ++ M'.map (Layer.whisker p q) ++ C

/-- **Regular isotopy** of diagrams of links and tangles, with or without nodes: the equivalence
relation on the diagrams from the word `u` to the word `v` that is generated by the local moves
of `Move`, each applied, forwards or backwards, to consecutive layers of a diagram.  A diagram
is cut into layers, each with one piece: a crossing of two strands, with the choice of the
strand that passes over, a cap, a cup, or a node.  The generators are

* planar isotopy, presented by its moves of layers: the interchange of two pieces side by
  side, the straightening of a zig-zag, and the rotation of a crossing through a cap or a cup;
  a node is an upright box, which such an isotopy moves and never turns;
* the second Reidemeister move `(R2)` and the third Reidemeister move `(R3)`;
* the two moves `(Λ1)` and `(Λ2)` that slide a strand across a node, over it and under it.

The first Reidemeister move `(R1)`, which adds or removes a curl, is not a generator, and it
does not follow from the others: regular isotopy is finer than the equivalence of diagrams that
corresponds to the isotopy of links and tangles in space.  It is a relation between the
diagrams themselves.  The diagrams from the empty word to itself are the diagrams of links.

See more: goodman-hauschild-affine-bmw p.5
See more: goodman-hauschild-affine-bmw p.6

Convention: a diagram is given in layered form, as layers between two words of strand labels (one label: plain diagrams); planar isotopy is presented by its moves of layers. A node is an upright box, entering strands below and leaving strands above, as in tensor calculus: isotopies move it and never turn it. -/
def RegularIsotopic {τ : Λ → Λ} {d c : N → List Λ} {u v : List Λ}
    (D D' : {ls : List (Layer Λ N) // IsPath τ d c u ls v}) : Prop :=
  Relation.EqvGen
    (fun D D' : {ls : List (Layer Λ N) // IsPath τ d c u ls v} => Step τ d c D.1 D'.1) D D'

end Layered

end Diagram
