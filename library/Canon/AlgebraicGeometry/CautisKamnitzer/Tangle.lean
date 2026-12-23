/-
Oriented tangle diagrams as words in caps, cups and four types of crossings, their isotopy, and
the links that they draw.
-/
import Canon.Diagram.RegularIsotopy
import Canon.Diagram.Sliced
import Canon.Diagram.Presents

/-!
# Tangle diagrams for the Cautis–Kamnitzer construction

An oriented tangle diagram in general position with respect to the height is a word of layers,
each with one cap, cup or crossing among straight strands.  These are the layered diagrams of
`Canon.Diagram.RegularIsotopy` with the two directions of a strand as labels and without nodes.
The layers are listed from the bottom up; a label is `true` where the strand runs upwards.

A word is evaluated by composing values of its pieces from the top down.  This is the scheme by
which Cautis and Kamnitzer attach a functor, its kernel and a linear map to a diagram; the values
themselves are parameters here.

## Main definitions

* `CautisKamnitzer.TangleDiagram u v`: the diagrams from the bottom ends `u` to the top ends `v`.
* `CautisKamnitzer.crossingType`: the four types of crossings.
* `CautisKamnitzer.TangleDiagram.evaluate`: the composite of the values of the pieces.
* `CautisKamnitzer.TangleDiagram.stack`: one diagram below another.
* `CautisKamnitzer.TangleDiagram.Isotopic`: planar isotopy and the three Reidemeister moves.
* `CautisKamnitzer.TangleDiagram.IsDiagramOf`: a diagram without ends draws a given link.
-/

universe w

namespace CautisKamnitzer

open scoped Manifold

open Diagram Diagram.Layered

/-- A layer of an oriented tangle diagram: straight strands, one cap, cup or crossing, and
straight strands again, each strand with its direction, `true` for upwards. -/
abbrev TangleLayer : Type := Layer Bool PEmpty.{1}

/-- The other direction: the two ends of a cap or of a cup carry opposite directions. -/
abbrev opposite : Bool → Bool := Bool.not

/-- The layers `ls` lead from the bottom ends `u` to the top ends `v`. -/
abbrev IsTanglePath (u : List Bool) (ls : List TangleLayer) (v : List Bool) : Prop :=
  IsPath opposite PEmpty.elim PEmpty.elim u ls v

/-- An **oriented tangle diagram** with the ends `u` on the bottom line and `v` on the top line,
listed from the left with their directions, `true` for upwards: a composite of elementary
diagrams, each of them a cap, a cup or a crossing among straight strands, which meet with equal
directions.  The two ends of a cap or of a cup have opposite directions and a crossing keeps the
direction of each strand.  The empty composite is the diagram of straight strands.  The diagrams
with `u = v = []` are the diagrams of links.

See more: cautis-kamnitzer-knot-homology-derived p.15
Convention: layers are listed from the bottom up, strands from the left, `true` is upwards, one piece in each layer; a cap is a maximum of the height; in `Piece.cross x y over` the strand `x` rises from the lower left and is over when `over` is true. -/
abbrev TangleDiagram (u v : List Bool) : Type :=
  {ls : List TangleLayer // IsTanglePath u ls v}

/-- The type, one of four, of a crossing of the strand `x`, from the lower left, with the strand
`y`, from the lower right, `x` passing over exactly when `over` is true; `l : Fin 4` stands for
the source's type `l + 1`.  Let `σ` be the picture in which the strand from the lower left
passes over, so that `σ` is a right-handed crossing when both strands point upwards.  The
source's types are: `#1` for `σ` with strands pointing the same way, `#2` for the other picture
with strands pointing the same way, `#3` for `σ` with strands pointing opposite ways and `#4` for
the other picture with strands pointing opposite ways.  Turning both strands round keeps the
type.  So `#1` and `#4` are the right-handed (positive) crossings and `#2` and `#3` the
left-handed (negative) ones.

See more: cautis-kamnitzer-knot-homology-derived p.15
See more: cautis-kamnitzer-knot-homology-derived p.17
See more: cautis-kamnitzer-knot-homology-derived p.57
See more: cautis-kamnitzer-knot-homology-derived p.44
Convention: `0, 1, 2, 3` stand for the types #1, #2, #3, #4. Their pictures are the ones with which k₁ + k₄ counts the right-handed and k₂ + k₃ the left-handed crossings (p. 57) and with which #1, #3 share an unoriented picture, as do #2, #4 (p. 44). -/
def crossingType (x y over : Bool) : Fin 4 :=
  if x = y then (if over then 0 else 1) else (if over then 2 else 3)

namespace TangleDiagram

variable {u v m : List Bool}

/-- The number of strands of a layer on a side with the two strands of the piece. -/
theorem length_append_pair (p q : List Bool) (a b : Bool) :
    (p ++ [a, b] ++ q).length = p.length + q.length + 2 := by
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-- The number of strands of a layer on a side without ends of the piece. -/
theorem length_append_nil (p q : List Bool) : (p ++ [] ++ q).length = p.length + q.length := by
  simp

variable {K : ℕ → ℕ → Sort w}
  (one : ∀ k, K k k) (conv : ∀ {a b c}, K b c → K a b → K a c)
  (cap : ∀ k, Fin (k + 1) → K k (k + 2)) (cup : ∀ k, Fin (k + 1) → K (k + 2) k)
  (cross : Fin 4 → ∀ k, Fin (k + 1) → K (k + 2) (k + 2))

/-- The value of a layer, from its top ends to its bottom ends; `i : Fin (k + 1)` is the place of
the first of the two strands of the piece, with `p` strands before it. -/
def layerValue : ∀ l : TangleLayer,
    K (l.cod opposite PEmpty.elim).length (l.dom opposite PEmpty.elim).length
  | (_, .inl f, _) => f.elim
  | (p, .inr (.inl x), q) =>
    cast (congrArg₂ K (length_append_nil p q).symm (length_append_pair p q (opposite x) x).symm)
      (cap (p.length + q.length) ⟨p.length, by omega⟩)
  | (p, .inr (.inr (.inl x)), q) =>
    cast (congrArg₂ K (length_append_pair p q x (opposite x)).symm (length_append_nil p q).symm)
      (cup (p.length + q.length) ⟨p.length, by omega⟩)
  | (p, .inr (.inr (.inr (x, y, o))), q) =>
    cast (congrArg₂ K (length_append_pair p q y x).symm (length_append_pair p q x y).symm)
      (cross (crossingType x y o) (p.length + q.length) ⟨p.length, by omega⟩)

/-- The composite of the values of a sequence of layers, from the top down. -/
def pathValue : ∀ (u : List Bool) (ls : List TangleLayer) (v : List Bool),
    IsTanglePath u ls v → K v.length u.length
  | u, [], _, h =>
    cast (congrArg (fun n => K n u.length) (congrArg List.length h)) (one u.length)
  | _, l :: ls, v, h =>
    cast (congrArg (K v.length) (congrArg List.length h.1).symm)
      (conv (layerValue cap cup cross l) (pathValue _ ls v h.2))

/-- **The value of a tangle diagram**, for given values of the elementary tangles: scan the diagram
from the top down and compose along the way.  For the values `P_1, …, P_r` of the pieces, listed
from the top, the result is `P_r * (… * (P_1 * one))`, from the top ends to the bottom ends.

Here `cap k i` is the value of the cap with `k` ends above and `k + 2` below whose legs stand at
the places `i` and `i + 1`, `cup k i` that of the cup with `k + 2` ends above and `k` below, and
`cross l k i` that of the crossing of type `crossingType = l` of the strands at the places `i` and
`i + 1` among `k + 2`.

The source scans a diagram in this way with more than one system of values.  The functors of its
caps, cups and crossings give its functor `Ψ`; for their kernels `K a b` consists of objects on the
product of the varieties of `a` and `b` points, `conv` is convolution and `one` the structure sheaf
of the diagonal, as in `CautisKamnitzer.tangleKernel`.  Linear maps between the tensor powers of a
plane give the invariant `ψ` of Reshetikhin and Turaev.

See more: cautis-kamnitzer-knot-homology-derived p.15
See more: cautis-kamnitzer-knot-homology-derived p.17
See more: cautis-kamnitzer-knot-homology-derived p.16
See more: cautis-kamnitzer-knot-homology-derived p.35
Convention: places count from 0 at the left, so `i` is the source's `i + 1`; the values and their composition are parameters; the straight diagram has the unit as its value, and composites are bracketed to the right, ending with that unit. The source's functors give Ψ (p. 17), its linear maps give ψ (p. 35). -/
def evaluate (D : TangleDiagram u v) : K v.length u.length :=
  pathValue one conv cap cup cross u D.1 v D.2

/-- Two sequences of layers that meet make a sequence of layers. -/
theorem isTanglePath_append : ∀ {u m v : List Bool} {ls ls' : List TangleLayer},
    IsTanglePath u ls m → IsTanglePath m ls' v → IsTanglePath u (ls ++ ls') v := by
  intro u m v ls
  induction ls generalizing u with
  | nil => intro ls' h h'; simpa [IsTanglePath, IsPath] using h ▸ h'
  | cons l ls ih => intro ls' h h'; exact ⟨h.1, ih h.2 h'⟩

/-- The composite of two tangle diagrams: the first one is placed below the second one, whose
bottom ends have the directions of the top ends of the first.

See more: cautis-kamnitzer-knot-homology-derived p.15
Convention: in `T.stack T'` the diagram `T` is the lower one and `T'` the upper one, which is scanned first. -/
def stack (T : TangleDiagram u m) (T' : TangleDiagram m v) : TangleDiagram u v :=
  ⟨T.1 ++ T'.1, isTanglePath_append T.2 T'.2⟩

end TangleDiagram

open Piece in
/-- The curls that the first Reidemeister move removes: on the right or on the left of a strand
`x`, with either strand over. -/
def IsCurl (M : List TangleLayer) : Prop :=
  ∃ x over : Bool,
    M = [([x], cup x, []), ([], cross x x over, [!x]), ([x], cap (!x), [])] ∨
    M = [([], cup (!x), [x]), ([!x], cross x x over, []), ([], cap x, [x])]

/-- One move of isotopy of tangles: a move of regular isotopy, or a curl replaced by a straight
strand, inside a sequence of layers. -/
def IsotopyMove (ls ls' : List TangleLayer) : Prop :=
  Step opposite PEmpty.elim PEmpty.elim ls ls' ∨
    ∃ (B C M : List TangleLayer) (p q : List Bool), IsCurl M ∧
      ls = B ++ M.map (Layer.whisker p q) ++ C ∧ ls' = B ++ C

/-- **Isotopy of oriented tangle diagrams**: the equivalence relation generated by planar
isotopy, by exchanging the heights of pieces side by side, by the pitchfork moves and by the
Reidemeister moves of types (0), (I), (II) and (III), applied inside a diagram with its ends
fixed.  By the theorem of Reidemeister these are the diagrams of isotopic oriented tangles, so
the classes of this relation stand for the oriented tangles.

See more: cautis-kamnitzer-knot-homology-derived p.15
Convention: the moves are those of `Diagram.Layered.Move` in all directions and the removal of a curl on either side, either strand over; they generate the same relation as the source's list with reversals; that this is isotopy in space is a theorem, not part of the definition. -/
def TangleDiagram.Isotopic {u v : List Bool} (D D' : TangleDiagram u v) : Prop :=
  Relation.EqvGen (fun D D' : TangleDiagram u v => IsotopyMove D.1 D'.1) D D'

/-- The picture of a piece among the elementary pieces of `Canon.Diagram.Sliced`: a cap is a
maximum, a cup a minimum, and a crossing is `crossPos` when the strand from the lower left
passes over. -/
def elementaryPiece : Piece Bool PEmpty.{1} → Elementary
  | .inl f => f.elim
  | .inr (.inl _) => .max
  | .inr (.inr (.inl _)) => .min
  | .inr (.inr (.inr (_, _, over))) => if over then .crossPos else .crossNeg

/-- The row of elementary pieces of a layer. -/
def layerRow (l : TangleLayer) : List Elementary :=
  List.replicate l.1.length .id ++ elementaryPiece l.2.1 :: List.replicate l.2.2.length .id

namespace TangleDiagram

variable {u v : List Bool}

/-- The rows of a diagram, from the top down, as a sliced word. -/
def toSliced (D : TangleDiagram u v) : List (List Elementary) :=
  (D.1.map layerRow).reverse

/-- The directions on the lines between the rows, from the top down. -/
def lineDirections (D : TangleDiagram u v) : List (List Bool) :=
  (u :: D.1.map fun l => l.cod opposite PEmpty.elim).reverse

/-- The diagram `D`, which has no ends, presents the oriented link `L` in `ℝ³`: the code that
its rows draw, directed as the strands of `D`, is a diagram of `L`.

See more: cautis-kamnitzer-knot-homology-derived p.17
See more: cautis-kamnitzer-knot-homology-derived p.15
Convention: the plane of the diagram is that of the first two coordinates of ℝ³, seen from above; a link stands for its isotopy class; a circle without crossings may carry either direction, its reverse being isotopic to it. -/
def IsDiagramOf {n : ℕ} (D : TangleDiagram [] [])
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∃ o : (Sliced.toPD D.toSliced).Orientation,
    (∀ c i, o.out (c, i) = !Sliced.along D.lineDirections
      ((Sliced.dartEnds D.toSliced).getD (4 * c.val + i.val) (0, false, 0))) ∧
    (Sliced.toPD D.toSliced).IsDiagramOf o L

end TangleDiagram

end CautisKamnitzer
