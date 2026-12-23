/-
Double Stendhal diagrams, after Webster, Knot invariants and higher representation theory, §4.5.
-/
import Canon.RepresentationTheory.Categorification.TwoKacMoody.RootDatum

/-!
# Stacks of slices for double Stendhal diagrams

A double Stendhal diagram is a finite collection of oriented curves in the strip `ℝ × [0, 1]`:
red strands, labelled by dominant weights, which point downward and never cross each other, and
black strands, labelled by nodes of the Dynkin diagram, which carry dots, point in any
direction, may turn back, close into loops and cross the other strands and themselves; the
regions that the curves cut out are labelled by weights, and the labels of two regions that
meet along a strand differ by the label of the strand.

A diagram in general position is a stack of horizontal slices, each with a single dot, crossing,
cup or cap beside straight strands, and isotopic diagrams are the stacks related by the moves of
planar isotopy.  This file defines the stacks, their labellings and the moves, for a root datum
`D`.

## Main definitions

* `KLR.DoubleStendhalDiagram.Letter D`: the ends of strands on a horizontal line, with the
  change `Letter.weight` of the labels of the regions across an end.
* `KLR.DoubleStendhalDiagram.Gen D`, `KLR.DoubleStendhalDiagram.Piece D`: the dots, crossings,
  cups and caps, and the slices that contain one of them.
* `KLR.DoubleStendhalDiagram.IsStack w s t`: the list `w` of slices is a stack from the word `s`
  at its bottom to the word `t` at its top.
* `KLR.DoubleStendhalDiagram.IsLabelling w s f`: the weights `f k j` label the regions of the
  stack `w` in agreement with the rules at the strands.
* `KLR.DoubleStendhalDiagram.Exchange`, `KLR.DoubleStendhalDiagram.Slide`: the moves of planar
  isotopy.
-/

universe u v w

namespace KLR

variable {I : Type u} {C : Matrix I I ℤ} {X : Type v} {Y : Type w} [AddCommGroup X]
  [AddCommGroup Y]

namespace DoubleStendhalDiagram

/-- The ends of the strands of a double Stendhal diagram on a horizontal line: the end of a
black strand with a label `i` and a direction, which is `true` for a strand that points upward
and `false` for one that points downward, or the end of a red strand with a dominant weight.
A horizontal line meets a diagram in a list of ends, read from the left. -/
abbrev Letter (D : C.RootDatum X Y) : Type (max u v) :=
  (I × Bool) ⊕ D.dominantWeights

/-- The end of a black strand with the label `i`, pointing upward when `up` is true. -/
def black (D : C.RootDatum X Y) (i : I) (up : Bool) : Letter D :=
  Sum.inl (i, up)

/-- The end of a red strand with the dominant weight `μ`; red strands point downward. -/
def red (D : C.RootDatum X Y) (μ : D.dominantWeights) : Letter D :=
  Sum.inr μ

/-- The label of the region on the right of an end of a strand minus the label of the region
on its left: the weight `λ` at a red strand with the label `λ`, minus the simple root `α_i` at
a black strand with the label `i` that points downward, and `α_i` at one that points upward. -/
def Letter.weight (D : C.RootDatum X Y) : Letter D → X
  | Sum.inl x => if x.2 then D.simpleRoot x.1 else -D.simpleRoot x.1
  | Sum.inr μ => μ

/-- What a slice of a diagram contains beside straight strands, in this order: a dot on a black
strand with a label and a direction; a crossing of two strands, given by their ends at the
bottom from the left; a cup, in which a black strand turns back upward, given by the label and
the direction of its left end; a cap, in which a black strand turns back downward, given by
the label and the direction of its left end. -/
abbrev Gen (D : C.RootDatum X Y) : Type (max u v) :=
  (I × Bool) ⊕ (Letter D × Letter D) ⊕ (I × Bool) ⊕ (I × Bool)

/-- A dot on a black strand with the label `i`, pointing upward when `up` is true. -/
def dotG (D : C.RootDatum X Y) (i : I) (up : Bool) : Gen D :=
  Sum.inl (i, up)

/-- A crossing of two strands whose ends at the bottom are `x` on the left and `y` on the
right. -/
def crossG {D : C.RootDatum X Y} (x y : Letter D) : Gen D :=
  Sum.inr (Sum.inl (x, y))

/-- A cup of a black strand with the label `i`: its two ends are at the top, the left one
points upward when `up` is true, and the right one points the other way. -/
def cupG (D : C.RootDatum X Y) (i : I) (up : Bool) : Gen D :=
  Sum.inr (Sum.inr (Sum.inl (i, up)))

/-- A cap of a black strand with the label `i`: its two ends are at the bottom, the left one
points upward when `up` is true, and the right one points the other way. -/
def capG (D : C.RootDatum X Y) (i : I) (up : Bool) : Gen D :=
  Sum.inr (Sum.inr (Sum.inr (i, up)))

/-- A dot, a cup and a cap are local pictures of a double Stendhal diagram, and a crossing is
one unless both of its strands are red: red strands do not cross each other. -/
def Gen.IsValid {D : C.RootDatum X Y} : Gen D → Prop
  | Sum.inr (Sum.inl x) => ¬ (x.1.isRight ∧ x.2.isRight)
  | _ => True

/-- The ends at the bottom of a dot, crossing, cup or cap, from the left. -/
def Gen.bottom {D : C.RootDatum X Y} : Gen D → List (Letter D)
  | Sum.inl x => [Sum.inl x]
  | Sum.inr (Sum.inl x) => [x.1, x.2]
  | Sum.inr (Sum.inr (Sum.inl _)) => []
  | Sum.inr (Sum.inr (Sum.inr x)) => [Sum.inl x, Sum.inl (x.1, !x.2)]

/-- The ends at the top of a dot, crossing, cup or cap, from the left: a crossing exchanges the
two ends, and the two ends of a cup and of a cap point in opposite directions. -/
def Gen.top {D : C.RootDatum X Y} : Gen D → List (Letter D)
  | Sum.inl x => [Sum.inl x]
  | Sum.inr (Sum.inl x) => [x.2, x.1]
  | Sum.inr (Sum.inr (Sum.inl x)) => [Sum.inl x, Sum.inl (x.1, !x.2)]
  | Sum.inr (Sum.inr (Sum.inr _)) => []

/-- A slice of a double Stendhal diagram: the ends of the straight strands on the left, a dot,
crossing, cup or cap, and the ends of the straight strands on the right. -/
abbrev Piece (D : C.RootDatum X Y) : Type (max u v) :=
  List (Letter D) × Gen D × List (Letter D)

/-- The ends along the bottom of a slice, from the left. -/
def Piece.bottom {D : C.RootDatum X Y} (p : Piece D) : List (Letter D) :=
  p.1 ++ p.2.1.bottom ++ p.2.2

/-- The ends along the top of a slice, from the left. -/
def Piece.top {D : C.RootDatum X Y} (p : Piece D) : List (Letter D) :=
  p.1 ++ p.2.1.top ++ p.2.2

/-- The list `w` of slices, the first of them on top, is a stack from the list `s` of ends at
its bottom to the list `t` of ends at its top: each slice is a local picture, the ends along
the bottom of each slice are those along the top of the next one, the first slice has `t` along
its top and the last one has `s` along its bottom. The empty list is the stack with straight
strands, from `s` to `s`. -/
def IsStack {D : C.RootDatum X Y} :
    List (Piece D) → List (Letter D) → List (Letter D) → Prop
  | [], s, t => s = t
  | p :: w, s, t => p.2.1.IsValid ∧ p.top = t ∧ IsStack w s p.bottom

/-- The weights `ℓ 0`, `ℓ 1`, … label the regions along a horizontal line, from the left, in
agreement with the rules at the ends `s` of the strands that the line meets: the label on the
right of each end is the label on its left plus the weight of the end. -/
def IsLineLabelling (D : C.RootDatum X Y) (s : List (Letter D)) (ℓ : ℕ → X) : Prop :=
  ∀ (j : ℕ) (h : j < s.length), ℓ (j + 1) = ℓ j + Letter.weight D s[j]

/-- The weights `below 0`, `below 1`, … and `above 0`, `above 1`, … label the regions along
the bottom and along the top of a slice, from the left: they agree with the rules at the
strands, and each region on the left or on the right of the dot, crossing, cup or cap of the
slice has one label, the same along the bottom and along the top. -/
def Piece.IsLabelling {D : C.RootDatum X Y} (p : Piece D) (below above : ℕ → X) : Prop :=
  IsLineLabelling D p.bottom below ∧ IsLineLabelling D p.top above ∧
    (∀ j, j ≤ p.1.length → above j = below j) ∧
    ∀ j, j ≤ p.2.2.length →
      above (p.1.length + p.2.1.top.length + j) = below (p.1.length + p.2.1.bottom.length + j)

/-- The weights `f k j` label the regions of the list `w` of slices above the list `s` of
ends: `f k j` is the label of the `j`-th region from the left along the horizontal line that
has `k` slices above it, so that `f 0` labels the regions along the top, and the labels along
the bottom and the top of each slice obey `Piece.IsLabelling`. -/
def IsLabelling {D : C.RootDatum X Y} :
    List (Piece D) → List (Letter D) → (ℕ → ℕ → X) → Prop
  | [], s, f => IsLineLabelling D s (f 0)
  | p :: w, s, f => p.IsLabelling (f 1) (f 0) ∧ IsLabelling w s fun k => f (k + 1)

/-- The lists `p` and `q` of slices differ by a move of planar isotopy, in this order: two
dots, crossings, cups or caps in different places exchange their heights; a strand that turns
back twice, to its right and to its left, is straightened; a dot slides along a cap and along
a cup; a strand that crosses a cap or a cup moves from one of its two branches to the
other. -/
def Exchange {D : C.RootDatum X Y} (p q : List (Piece D)) : Prop :=
  (∃ (u m v : List (Letter D)) (g g' : Gen D),
    p = [(u, g, m ++ g'.top ++ v), (u ++ g.bottom ++ m, g', v)] ∧
    q = [(u ++ g.top ++ m, g', v), (u, g, m ++ g'.bottom ++ v)]) ∨
  (∃ (u v : List (Letter D)) (i : I) (up : Bool),
    p = [(u, capG D i up, black D i up :: v), (u ++ [black D i up], cupG D i (!up), v)] ∧
    q = []) ∨
  (∃ (u v : List (Letter D)) (i : I) (up : Bool),
    p = [(u ++ [black D i up], capG D i (!up), v), (u, cupG D i up, black D i up :: v)] ∧
    q = []) ∨
  (∃ (u v : List (Letter D)) (i : I) (up : Bool),
    p = [(u, capG D i up, v), (u, dotG D i up, black D i (!up) :: v)] ∧
    q = [(u, capG D i up, v), (u ++ [black D i up], dotG D i (!up), v)]) ∨
  (∃ (u v : List (Letter D)) (i : I) (up : Bool),
    p = [(u, dotG D i up, black D i (!up) :: v), (u, cupG D i up, v)] ∧
    q = [(u ++ [black D i up], dotG D i (!up), v), (u, cupG D i up, v)]) ∨
  (∃ (u v : List (Letter D)) (i : I) (up : Bool) (c : Letter D),
    p = [(u ++ [c], capG D i up, v), (u, crossG (black D i up) c, black D i (!up) :: v)] ∧
    q = [(u, capG D i up, c :: v), (u ++ [black D i up], crossG c (black D i (!up)), v)]) ∨
  (∃ (u v : List (Letter D)) (i : I) (up : Bool) (c : Letter D),
    p = [(u, crossG c (black D i up), black D i (!up) :: v), (u ++ [c], cupG D i up, v)] ∧
    q = [(u ++ [black D i up], crossG (black D i (!up)) c, v), (u, cupG D i up, c :: v)])

/-- The list `w'` of slices arises from the list `w` by one move of planar isotopy on
successive slices, the slices above and below them staying in place. -/
def Slide {D : C.RootDatum X Y} (w w' : List (Piece D)) : Prop :=
  ∃ a b p q : List (Piece D), Exchange p q ∧ w = a ++ p ++ b ∧ w' = a ++ q ++ b

end DoubleStendhalDiagram

end KLR
