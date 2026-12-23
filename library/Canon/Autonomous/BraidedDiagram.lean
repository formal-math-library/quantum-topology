/-
Diagrams of the braided autonomous language, up to regular isotopy.
-/
import Canon.Autonomous.Signature

/-!
# Diagrams of the braided autonomous language

The graphical language of braided autonomous categories has the diagrams of the language of
autonomous categories, with crossings of two wires as further pieces.  A diagram is cut into
layers, each holding one piece: a box, a cup, a cap or a crossing.  Two such sequences of layers
are the same diagram when they are regularly isotopic: related by the planar moves of layers,
by the second and third Reidemeister moves and by the slides of a strand over or under a box.
The first Reidemeister move is not among them.

## Main definitions

* `Autonomous.BraidedPiece S`, `Autonomous.BraidedLayer S`: the pieces and the layers.
* `Autonomous.BraidedMove`: the local moves that generate regular isotopy.
* `Autonomous.BraidedDiagram S u v`: the diagrams from the word `u` to the word `v`.
-/

namespace Autonomous

universe w

variable {S : Signature.{w}}

/-- The label of the dual of a wire: the same object variable, with the winding number raised
by `1`. -/
def dualWire {α : Type w} (x : α × ℤ) : α × ℤ :=
  (x.1, x.2 + 1)

/-- The elementary pieces of the diagrams of the braided autonomous language over `S`, as a sum
of four types: the boxes, named by the morphism variables; the caps and the cups, named by a
wire label; and the crossings, named by two wire labels and a truth value. -/
abbrev BraidedPiece (S : Signature.{w}) : Type w :=
  S.Mor ⊕ (S.Obj × ℤ) ⊕ (S.Obj × ℤ) ⊕ ((S.Obj × ℤ) × (S.Obj × ℤ) × Bool)

namespace BraidedPiece

/-- The box of the morphism variable `f`. -/
def box (f : S.Mor) : BraidedPiece S :=
  .inl f

/-- The cap that joins the dual of the wire `x` to the wire `x` after it. -/
def cap (x : S.Obj × ℤ) : BraidedPiece S :=
  .inr (.inl x)

/-- The cup that joins the wire `x` to its dual after it. -/
def cup (x : S.Obj × ℤ) : BraidedPiece S :=
  .inr (.inr (.inl x))

/-- The crossing of the wire `x` and the wire `y` after it; the strand of `x` passes over that
of `y` when `over` is true, and under it otherwise. -/
def cross (x y : S.Obj × ℤ) (over : Bool) : BraidedPiece S :=
  .inr (.inr (.inr (x, y, over)))

/-- The input word of a piece. -/
def dom : BraidedPiece S → List (S.Obj × ℤ)
  | .inl f => (S.dom f).wires
  | .inr (.inl x) => [dualWire x, x]
  | .inr (.inr (.inl _)) => []
  | .inr (.inr (.inr (x, y, _))) => [x, y]

/-- The output word of a piece. -/
def cod : BraidedPiece S → List (S.Obj × ℤ)
  | .inl f => (S.cod f).wires
  | .inr (.inl _) => []
  | .inr (.inr (.inl x)) => [x, dualWire x]
  | .inr (.inr (.inr (x, y, _))) => [y, x]

end BraidedPiece

/-- A layer of a diagram: the identity wires before the piece, the piece, and the identity wires
after the piece. -/
abbrev BraidedLayer (S : Signature.{w}) : Type w :=
  List (S.Obj × ℤ) × BraidedPiece S × List (S.Obj × ℤ)

namespace BraidedLayer

/-- The input word of a layer. -/
def dom (l : BraidedLayer S) : List (S.Obj × ℤ) :=
  l.1 ++ l.2.1.dom ++ l.2.2

/-- The output word of a layer. -/
def cod (l : BraidedLayer S) : List (S.Obj × ℤ) :=
  l.1 ++ l.2.1.cod ++ l.2.2

/-- The layer `l` with the further identity wires `p` before it and `q` after it. -/
def whisker (p q : List (S.Obj × ℤ)) (l : BraidedLayer S) : BraidedLayer S :=
  (p ++ l.1, l.2.1, l.2.2 ++ q)

/-- The layers in which the strand `z` crosses the wires `ws` one after the other, behind the
wires `p` that it has crossed already; it passes over all of them when `over` is true and
under all of them otherwise. -/
def pass (z : S.Obj × ℤ) (over : Bool) :
    List (S.Obj × ℤ) → List (S.Obj × ℤ) → List (BraidedLayer S)
  | _, [] => []
  | p, x :: ws => (p, .cross z x over, ws) :: pass z over (p ++ [x]) ws

/-- The sequence of layers `ls` leads from the word `u` to the word `v`: the input word of the
first layer is `u`, the output word of each layer is the input word of the next, and the output
word of the last layer is `v`.  The empty sequence leads from `u` to `u`. -/
def IsPath : List (S.Obj × ℤ) → List (BraidedLayer S) → List (S.Obj × ℤ) → Prop
  | u, [], v => u = v
  | u, l :: ls, v => u = l.dom ∧ IsPath l.cod ls v

end BraidedLayer

open BraidedPiece BraidedLayer in
/-- The local moves that generate regular isotopy, each between two sequences of layers that
lead from the same word to the same word.  In this order:

* two pieces `g` and `h` side by side, with the wires `m` between them, may be processed in
  either order;
* a cup followed by a cap is a straight wire, for the wire `x` and for its dual;
* a crossing of a strand `z` with one leg of a cap, or of a cup, may be pushed through the
  turning point to the other leg, the same strand staying over;
* the second Reidemeister move: a crossing followed by the crossing back, with the same strand
  over, is two straight wires;
* the third Reidemeister move, for three strands of which the first is over the other two and
  the third is under the other two, or the other way round;
* a strand that passes over, or under, all the output wires of a box may pass over, or under,
  all its input wires instead. -/
def BraidedMove (M M' : List (BraidedLayer S)) : Prop :=
  (∃ (g h : BraidedPiece S) (m : List (S.Obj × ℤ)),
      M = [([], g, m ++ h.dom), (g.cod ++ m, h, [])] ∧
      M' = [(g.dom ++ m, h, []), ([], g, m ++ h.cod)]) ∨
    (∃ x : S.Obj × ℤ, M = [([], cup x, [x]), ([x], cap x, [])] ∧ M' = []) ∨
    (∃ x : S.Obj × ℤ,
      M = [([dualWire x], cup x, []), ([], cap x, [dualWire x])] ∧ M' = []) ∨
    (∃ (z x : S.Obj × ℤ) (over : Bool),
      M = [([dualWire x], cross z x over, []), ([], cap x, [z])] ∧
      M' = [([], cross (dualWire x) z (!over), [x]), ([z], cap x, [])]) ∨
    (∃ (z x : S.Obj × ℤ) (over : Bool),
      M = [([z], cup x, []), ([], cross z x over, [dualWire x])] ∧
      M' = [([], cup x, [z]), ([x], cross (dualWire x) z (!over), [])]) ∨
    (∃ (x y : S.Obj × ℤ) (over : Bool),
      M = [([], cross x y over, []), ([], cross y x (!over), [])] ∧ M' = []) ∨
    (∃ (x y z : S.Obj × ℤ) (over : Bool),
      M = [([], cross x y over, [z]), ([y], cross x z over, []), ([], cross y z over, [x])] ∧
      M' = [([x], cross y z over, []), ([], cross x z over, [y]), ([z], cross x y over, [])]) ∨
    ∃ (z : S.Obj × ℤ) (f : S.Mor) (over : Bool),
      M = ([z], box f, []) :: pass z over [] (S.cod f).wires ∧
      M' = pass z over [] (S.dom f).wires ++ [([], box f, [z])]

/-- One step of regular isotopy between two sequences of layers: a local move is applied to
some consecutive layers, all of which carry the same further identity wires `p` before and `q`
after the layers of the move. -/
def BraidedStep (ls ls' : List (BraidedLayer S)) : Prop :=
  ∃ (A B M M' : List (BraidedLayer S)) (p q : List (S.Obj × ℤ)), BraidedMove M M' ∧
    ls = A ++ M.map (BraidedLayer.whisker p q) ++ B ∧
    ls' = A ++ M'.map (BraidedLayer.whisker p q) ++ B

/-- The diagrams of the braided autonomous language over the signature `S`, from the word `u`
to the word `v`.  A wire label is a pair `(A, n)` of an object variable and an integer, the
winding number, and a word is a list of wire labels; an object term is read as the word of its
wires, `ObjTerm.wires`.  A diagram from `u` to `v` is a finite sequence of layers, processed
from `u` to `v`, the output word of each layer being the input word of the next.  A layer holds
one elementary piece, with identity wires of any labels before and after it.  The pieces are:

* the box of a morphism variable `f`, from the word of `S.dom f` to the word of `S.cod f`;
* the cap, from the word `(A, n + 1), (A, n)` to the empty word, and the cup, from the empty
  word to the word `(A, n), (A, n + 1)`: they join a wire and its dual;
* the crossing, from the word `x, y` to the word `y, x`, with the choice of the strand that
  passes over the other.

Two sequences of layers from `u` to `v` are the same diagram when they are regularly isotopic:
joined by a chain of steps, forwards or backwards, each of which applies a move of
`BraidedMove` to consecutive layers.  The moves are the planar ones of the autonomous language
(interchange of pieces side by side, straightening of a zig-zag), the rotation of a crossing
through a cap or a cup, the second and the third Reidemeister move, and the slide of a strand
over or under a box.  The first Reidemeister move is not among them, and it does not follow
from them.

See more: standard textbooks

Convention: words are read as in the autonomous calculus of this library, the right dual raising the winding number by 1; a cap goes from (A,n+1),(A,n) to the empty word, a cup from the empty word to (A,n),(A,n+1); regular isotopy is presented by moves of layers. -/
def BraidedDiagram (S : Signature.{w}) (u v : List (S.Obj × ℤ)) : Type w :=
  Quot fun D D' : {ls : List (BraidedLayer S) // BraidedLayer.IsPath u ls v} =>
    BraidedStep D.1 D'.1

end Autonomous
