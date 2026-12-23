/-
The Kauffman-state complex of a marked sliced knot diagram.
-/
import Canon.BorderedKnot.KauffmanState
import Canon.BorderedKnot.Minimum.Reduced
import Canon.BorderedKnot.Terminal
import Canon.BorderedKnot.UVComplex
import Canon.Lemmas.BorderedKnot.Assembly.EmptyLine
import Canon.Lemmas.BorderedKnot.CrossingBimodule
import Canon.Lemmas.FurtherTheory.BorderedKnot.StrandsBelow
import Mathlib.Algebra.Polynomial.Expand

/-!
# The Kauffman-state complex

The bimodules of the slabs of a marked sliced diagram are tensored from the top down, and the
terminal module of the marked minimum is tensored with the result.

## Main definitions

* `BorderedKnot.IsIteratedProduct`, `BorderedKnot.PartialProduct`: the iterated products of rows,
  and the stages of such a product.
* `BorderedKnot.MarkedSlicedDiagram.partialProduct`: the product of the bimodules of the rows
  above the last one.
* `BorderedKnot.MarkedSlicedDiagram.complex`: the complex.
* `BorderedKnot.MarkedSlicedDiagram.stateOfGen`: the corners chosen by a basis element.
-/

namespace BorderedKnot

open Diagram SliceAlgebra

/-- Operations without incoming strands form a type D structure on their line: they satisfy the
relations of a type DA bimodule, the line has twice as many points as occupied intervals, its
upward points are among its points, and they are adapted to some pairing of the points. -/
def IsTypeDOnLine {m k : ℕ} {S : Finset ℕ} (X : DAOperations m k S 0 0 ∅) : Prop :=
  X.IsDABimodule ∧ 2 * k = m ∧ S ⊆ Finset.Icc 1 m ∧ ∃ f : ℕ → ℕ, X.IsAdapted (Sum.map f id)

/-- The strand that starts at the point `t` below a row ends at the point `u` below it: it follows
the arcs `W` of the row, and above the row it runs from a point `s` to the point `f s`. -/
def IsStrandBelow (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) (f : ℕ → ℕ) (t u : ℕ) : Prop :=
  Relation.ReflTransGen (fun p q => ∃ s, p = .inr s ∧ q = W (.inr (f s))) (W (.inl t)) (.inl u)

/-- The bimodule of a row, with one-manifold `W`, gives a type D structure on the line below the row
if it is tensored with one on the line above it.  If that one is adapted to the pairs that strands
make above the row, the product is adapted to the pairs that they make below it. -/
def IsTypeDBelow {m k m' k' : ℕ} {S S' : Finset ℕ} (P : DAOperations m' k' S' m k S)
    (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) (X : DAOperations m k S 0 0 ∅) : Prop :=
  IsTypeDOnLine (P.box X) ∧
    ∀ f : ℕ → ℕ, X.IsAdapted (Sum.map f id) → ∃ g : ℕ → ℕ, (P.box X).IsAdapted (Sum.map g id) ∧
      (DAOperations.IsOrientedMatching m' S' m S W →
        ∀ t ∈ Finset.Icc 1 m', IsStrandBelow W f t (g t))

/-- A differential module at `v = 1`, as operations onto the line without points, whose algebra is
the field with two elements. -/
noncomputable abbrev DifferentialModule.atOne {m k : ℕ} {S : Finset ℕ}
    (T : DifferentialModule m k S) [Fintype T.Gen] : DAOperations 0 0 ∅ m k S where
  Gen := T.Gen
  fintype := inferInstance
  left _ := ⟨∅, by decide⟩
  right := T.state
  maslov := T.maslov
  alexander := T.alexander
  op x as y := (T.op x as y).eval 1 • 1

/-- The operations are the box tensor product formed row by row from the top, one bimodule below the
other, of crossings, maxima and minima onto the line without points, where a marked minimum enters
by its terminal module; the generators carry the corners chosen at the crossings; and the
proposition says that all these products are defined and, except below a marked minimum, type D
structures on their lines, adapted to the one-manifold of the rows above.

For a knot diagram this product and that of the source are homotopy equivalent above every line, and
so are the knot complexes: `ComparisonTheorems.IteratedProduct.upperProduct_homotopyEquivalent`.

See more: ozsvath-szabo-kauffman-states-bordered p.100
See more: ozsvath-szabo-kauffman-states-bordered p.7
Convention: any rows are allowed, marked minima (`v = 1`) among them; the last argument says whether each product can be taken, for other rows adapted to the strands above (if they fit). A minimum is `reducedMinimum`, on partial Kauffman states, homotopy equivalent to p.95's product `minimum`. -/
inductive IsIteratedProduct : {m k : ℕ} → {S : Finset ℕ} → (X : DAOperations m k S 0 0 ∅) →
    (X.Gen → List Corner) → Prop → Prop
  /-- nothing lies above the line without points -/
  | empty : IsIteratedProduct DAOperations.empty (fun _ => []) True
  /-- a positive crossing adds its corner -/
  | crossPos {m k : ℕ} {S : Finset ℕ} {X : DAOperations m k S 0 0 ∅} {cX : X.Gen → List Corner}
      {d : Prop} (c : ℕ) (h : IsIteratedProduct X cX d) :
      IsIteratedProduct ((positiveCrossing m k S c).box X)
        (fun p => cX p.1.2 ++ [CrossingState.corner p.1.1])
        (d ∧ (positiveCrossing m k S c).IsBoxDefined X ∧
          IsTypeDBelow (positiveCrossing m k S c) (crossingArcs c) X)
  /-- a negative crossing adds its corner -/
  | crossNeg {m k : ℕ} {S : Finset ℕ} {X : DAOperations m k S 0 0 ∅} {cX : X.Gen → List Corner}
      {d : Prop} (c : ℕ) (h : IsIteratedProduct X cX d) :
      IsIteratedProduct ((negativeCrossing m k S c).box X)
        (fun p => cX p.1.2 ++ [CrossingState.corner p.1.1])
        (d ∧ (negativeCrossing m k S c).IsBoxDefined X ∧
          IsTypeDBelow (negativeCrossing m k S c) (crossingArcs c) X)
  /-- a maximum keeps the corners -/
  | max {m k : ℕ} {S : Finset ℕ} {X : DAOperations m k S 0 0 ∅} {cX : X.Gen → List Corner}
      {d : Prop} (c : ℕ) (up : Bool) (h : IsIteratedProduct X cX d) :
      IsIteratedProduct ((maximum m k S c up).box X) (fun p => cX p.1.2)
        (d ∧ (maximum m k S c up).IsBoxDefined X ∧
          IsTypeDBelow (maximum m k S c up) (maximumArcs c) X)
  /-- a minimum keeps the corners -/
  | min {m k : ℕ} {S : Finset ℕ} {X : DAOperations m k S 0 0 ∅} {cX : X.Gen → List Corner}
      {d : Prop} (c : ℕ) (h : IsIteratedProduct X cX d) :
      IsIteratedProduct ((reducedMinimum m k c S).box X) (fun p => cX p.1.2)
        (d ∧ (reducedMinimum m k c S).IsBoxDefined X ∧
          IsTypeDBelow (reducedMinimum m k c S) (minimumArcs c) X)
  /-- a marked minimum gives a complex over the field with two elements and keeps the corners -/
  | terminal {S : Finset ℕ} {X : DAOperations 2 1 S 0 0 ∅} {cX : X.Gen → List Corner} {d : Prop}
      (hS : S = {1} ∨ S = {2}) (h : IsIteratedProduct X cX d) :
      IsIteratedProduct ((terminalModule S hS).atOne.box X) (fun p => cX p.1.2)
        (d ∧ (terminalModule S hS).atOne.IsBoxDefined X)

namespace IsIteratedProduct

variable {m k m' k' : ℕ} {S S' : Finset ℕ} {X : DAOperations m k S 0 0 ∅}
  {cX : X.Gen → List Corner} {d : Prop}

/-- A product whose steps are defined is a type D structure on its line, if this has points. -/
theorem isTypeDOnLine (h : IsIteratedProduct X cX d) (hd : d) (hm : m ≠ 0) : IsTypeDOnLine X := by
  cases h with
  | empty | terminal => exact absurd rfl hm
  | crossPos | crossNeg | max | min => exact hd.2.2.1

/-- The upward points of the line below a product whose steps are defined are among its points. -/
theorem upward_subset (h : IsIteratedProduct X cX d) (hd : d) : S ⊆ Finset.Icc 1 m := by
  cases h with
  | empty | terminal => exact Finset.empty_subset _
  | crossPos | crossNeg | max | min => exact hd.2.2.1.2.2.1

/-- A row gives a type D structure adapted to the strands below it if it gives one at all. -/
theorem typeDOnLine_iff {P : DAOperations m' k' S' m k S} {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ}
    (h : IsIteratedProduct X cX d)
    (hW : DAOperations.IsOrientedMatching m' S' m S W → S ⊆ Finset.Icc 1 m → ∀ f g : ℕ → ℕ,
      X.IsAdapted (Sum.map f id) → (P.box X).IsDABimodule → (P.box X).IsAdapted (Sum.map g id) →
        ∃ g : ℕ → ℕ, (∀ t ∈ Finset.Icc 1 m', Chain W f (W (.inl t)) (g t)) ∧
          (P.box X).IsAdapted (Sum.map g id)) :
    (d ∧ P.IsBoxDefined X ∧ IsTypeDOnLine (P.box X)) =
      (d ∧ P.IsBoxDefined X ∧ IsTypeDBelow P W X) := by
  refine propext ⟨fun ⟨hd, hb, hP⟩ => ⟨hd, hb, hP, fun f hf => ?_⟩,
    fun ⟨hd, hb, hP⟩ => ⟨hd, hb, hP.1⟩⟩
  obtain ⟨hB, -, -, g, hg⟩ := hP
  by_cases hM : DAOperations.IsOrientedMatching m' S' m S W
  · obtain ⟨g, h, hg⟩ := hW hM (h.upward_subset hd) f g hf hB hg
    exact ⟨g, hg, fun _ t ht => (h t ht).reflTransGen⟩
  · exact ⟨g, hg, fun h => absurd h hM⟩

/-- A type D structure below a positive crossing is adapted to the strands through it. -/
theorem positiveCrossing_iff (c : ℕ) (h : IsIteratedProduct X cX d) :
    (d ∧ (positiveCrossing m k S c).IsBoxDefined X ∧
        IsTypeDOnLine ((positiveCrossing m k S c).box X)) =
      (d ∧ (positiveCrossing m k S c).IsBoxDefined X ∧
        IsTypeDBelow (positiveCrossing m k S c) (crossingArcs c) X) :=
  h.typeDOnLine_iff fun hM _ _ _ hf hB _ => (DAOperations.crossing_below
    (positiveCrossing_isAdapted_of_matching hM) hf hB).imp fun _ h => ⟨fun t _ => h.1 t, h.2⟩

/-- A type D structure below a negative crossing is adapted to the strands through it. -/
theorem negativeCrossing_iff (c : ℕ) (h : IsIteratedProduct X cX d) :
    (d ∧ (negativeCrossing m k S c).IsBoxDefined X ∧
        IsTypeDOnLine ((negativeCrossing m k S c).box X)) =
      (d ∧ (negativeCrossing m k S c).IsBoxDefined X ∧
        IsTypeDBelow (negativeCrossing m k S c) (crossingArcs c) X) :=
  h.typeDOnLine_iff fun hM _ _ _ hf hB _ => (DAOperations.crossing_below
    (negativeCrossing_isAdapted_of_matching hM) hf hB).imp fun _ h => ⟨fun t _ => h.1 t, h.2⟩

/-- A type D structure below a maximum is adapted to the strands through it. -/
theorem maximum_iff (c : ℕ) (up : Bool) (h : IsIteratedProduct X cX d) :
    (d ∧ (maximum m k S c up).IsBoxDefined X ∧ IsTypeDOnLine ((maximum m k S c up).box X)) =
      (d ∧ (maximum m k S c up).IsBoxDefined X ∧
        IsTypeDBelow (maximum m k S c up) (maximumArcs c) X) :=
  h.typeDOnLine_iff fun hM hS _ _ hf hB _ => by
    obtain ⟨hc, hcm⟩ := maximum_range_of_matching hM
    exact (DAOperations.maximum_below hc hcm (maximum_isAdapted hS hc hcm) hf hB).imp
      fun _ h => ⟨fun t _ => h.1 t, h.2⟩

/-- A type D structure below a minimum is adapted to the strands through it. -/
theorem minimum_iff (c : ℕ) (h : IsIteratedProduct X cX d) :
    (d ∧ (reducedMinimum m k c S).IsBoxDefined X ∧
        IsTypeDOnLine ((reducedMinimum m k c S).box X)) =
      (d ∧ (reducedMinimum m k c S).IsBoxDefined X ∧
        IsTypeDBelow (reducedMinimum m k c S) (minimumArcs c) X) :=
  h.typeDOnLine_iff (W := minimumArcs c) fun hM hS f g hf hB hg => by
    obtain rfl | hm := eq_or_ne m 0
    · exact ⟨g, fun t ht => by simp at ht, hg⟩
    obtain ⟨hc, hcm⟩ := minimum_range_of_matching hm hM
    exact DAOperations.minimum_below hc hcm (minimum_isAdapted (fun _ _ _ _ =>
      positiveCrossing_isDABimodule) hc hcm hS (minimum_upward hc hcm hM).1) hf hB hg

end IsIteratedProduct

/-- A stage of the product of the bimodules of the rows, from the top: the data of the line below
them, the iterated product of finitely many rows over its algebra, the corners chosen by each
generator, and the condition that the box tensor products on the way are defined and, except below a
marked minimum, give adapted type D structures on their lines. All generators choose equally many
corners.

See more: ozsvath-szabo-kauffman-states-bordered p.100
Convention: the product is formed for any rows, and `defined` is exactly the condition that the source's tensor products can be taken, adapted, at every step; it is proved for the rows of a diagram. -/
structure PartialProduct : Type 1 where
  /-- The number of points of the line. -/
  points : ℕ
  /-- The number of occupied intervals. -/
  occupied : ℕ
  /-- The upward points of the line. -/
  upward : Finset ℕ
  /-- The operations of the type D structure. -/
  module : DAOperations points occupied upward 0 0 ∅
  /-- The corners chosen by a generator, one for each crossing passed. -/
  corners : module.Gen → List Corner
  /-- Whether all box tensor products formed so far are defined and, except below a marked minimum,
  give type D structures. -/
  defined : Prop
  /-- All generators choose one corner at each of the crossings passed, so equally many. -/
  length_corners : ∀ g h, (corners g).length = (corners h).length
  /-- The stage is the iterated product of finitely many rows, and `defined` is its condition. -/
  iterated : IsIteratedProduct module corners defined

/-- The product over no rows. -/
noncomputable def PartialProduct.start : PartialProduct :=
  ⟨0, 0, ∅, DAOperations.empty, fun _ => [], True, fun _ _ => rfl,
    .empty⟩

/-- One more row below a partial product: a crossing, a maximum or a minimum, whose product is to be
a type D structure adapted to the strands through the row; `below` are the directions on the line
below it.  A crossing adds its corner. -/
noncomputable def PartialProduct.boxRow :
    PartialProduct → List Elementary → List Bool → PartialProduct
  | ⟨m, k, S, X, cX, d, hcX, h⟩, s, below =>
    let c := pieceIndex s
    match pieceKind s with
    | .id => ⟨m, k, S, X, cX, d, hcX, h⟩
    | .crossPos =>
      ⟨_, _, _, (positiveCrossing m k S c).box X,
        fun p => cX p.1.2 ++ [CrossingState.corner p.1.1],
        d ∧ (positiveCrossing m k S c).IsBoxDefined X ∧
          IsTypeDBelow (positiveCrossing m k S c) (crossingArcs c) X,
        fun p q => by simp [hcX p.1.2 q.1.2], .crossPos c h⟩
    | .crossNeg =>
      ⟨_, _, _, (negativeCrossing m k S c).box X,
        fun p => cX p.1.2 ++ [CrossingState.corner p.1.1],
        d ∧ (negativeCrossing m k S c).IsBoxDefined X ∧
          IsTypeDBelow (negativeCrossing m k S c) (crossingArcs c) X,
        fun p q => by simp [hcX p.1.2 q.1.2], .crossNeg c h⟩
    | .max =>
      let up := below.getD (c - 1) false
      ⟨_, _, _, (maximum m k S c up).box X, fun p => cX p.1.2,
        d ∧ (maximum m k S c up).IsBoxDefined X ∧
          IsTypeDBelow (maximum m k S c up) (maximumArcs c) X,
        fun p q => hcX p.1.2 q.1.2, .max c up h⟩
    | .min =>
      ⟨_, _, _, (reducedMinimum m k c S).box X, fun p => cX p.1.2,
        d ∧ (reducedMinimum m k c S).IsBoxDefined X ∧
          IsTypeDBelow (reducedMinimum m k c S) (minimumArcs c) X,
        fun p q => hcX p.1.2 q.1.2, .min c h⟩

/-- A piece below a partial product, with the corners that the generators of the product carry:
equally many, and those of the iterated product with one more row. -/
noncomputable abbrev PartialProduct.below (A : PartialProduct) {m k : ℕ} {S : Finset ℕ}
    (P : DAOperations m k S A.points A.occupied A.upward)
    (cX : (P.box A.module).Gen → List Corner) (hcX : ∀ p q, (cX p).length = (cX q).length)
    (hP : IsIteratedProduct A.module A.corners A.defined →
      IsIteratedProduct (P.box A.module) cX
        (A.defined ∧ P.IsBoxDefined A.module ∧ IsTypeDOnLine (P.box A.module))) : PartialProduct :=
  ⟨_, _, _, P.box A.module, cX,
    A.defined ∧ P.IsBoxDefined A.module ∧ IsTypeDOnLine (P.box A.module), hcX, hP A.iterated⟩

/-- A crossing below a partial product: each generator gains the corner of the crossing. -/
noncomputable abbrev PartialProduct.addCrossing (A : PartialProduct) {S : Finset ℕ}
    (P : DAOperations A.points A.occupied S A.points A.occupied A.upward)
    (corner : P.Gen → Corner)
    (hP : IsIteratedProduct A.module A.corners A.defined →
      IsIteratedProduct (P.box A.module) (fun p => A.corners p.1.2 ++ [corner p.1.1])
        (A.defined ∧ P.IsBoxDefined A.module ∧ IsTypeDOnLine (P.box A.module))) :
    PartialProduct :=
  A.below P (fun p => A.corners p.1.2 ++ [corner p.1.1])
    (fun p q => by simp [A.length_corners p.1.2 q.1.2]) hP

/-- A maximum or a minimum below a partial product: the generators keep their corners. -/
noncomputable abbrev PartialProduct.addTurn (A : PartialProduct) {m k : ℕ} {S : Finset ℕ}
    (P : DAOperations m k S A.points A.occupied A.upward)
    (hP : IsIteratedProduct A.module A.corners A.defined →
      IsIteratedProduct (P.box A.module) (fun p => A.corners p.1.2)
        (A.defined ∧ P.IsBoxDefined A.module ∧ IsTypeDOnLine (P.box A.module))) : PartialProduct :=
  A.below P (fun p => A.corners p.1.2) (fun p q => A.length_corners p.1.2 q.1.2) hP

/-- A positive crossing of the strands at `c` and `c + 1` below a partial product. -/
noncomputable abbrev PartialProduct.addPositive (A : PartialProduct) (c : ℕ) : PartialProduct :=
  A.addCrossing (positiveCrossing A.points A.occupied A.upward c) CrossingState.corner
    fun h => h.positiveCrossing_iff c ▸ .crossPos c h

/-- A negative crossing of the strands at `c` and `c + 1` below a partial product. -/
noncomputable abbrev PartialProduct.addNegative (A : PartialProduct) (c : ℕ) : PartialProduct :=
  A.addCrossing (negativeCrossing A.points A.occupied A.upward c) CrossingState.corner
    fun h => h.negativeCrossing_iff c ▸ .crossNeg c h

/-- A maximum at `c` below a partial product, its left end upward exactly when `up`. -/
noncomputable abbrev PartialProduct.addMaximum (A : PartialProduct) (c : ℕ) (up : Bool) :
    PartialProduct :=
  A.addTurn (maximum A.points A.occupied A.upward c up)
    fun h => h.maximum_iff c up ▸ .max c up h

/-- A minimum of the strands at `c` and `c + 1` below a partial product. -/
noncomputable abbrev PartialProduct.addMinimum (A : PartialProduct) (c : ℕ) : PartialProduct :=
  A.addTurn (reducedMinimum A.points A.occupied c A.upward) fun h => h.minimum_iff c ▸ .min c h

/-- One more row below a partial product: a crossing, a maximum or a minimum; `below` are the
directions on the line below the row.  The product is to be a type D structure on its line, which is
then adapted to the strands (`PartialProduct.boxRow_eq_addRow`). -/
noncomputable def PartialProduct.addRow (A : PartialProduct) (s : List Elementary)
    (below : List Bool) : PartialProduct :=
  let c := pieceIndex s
  match pieceKind s with
  | .id => A
  | .crossPos => A.addPositive c
  | .crossNeg => A.addNegative c
  | .max => A.addMaximum c (below.getD (c - 1) false)
  | .min => A.addMinimum c

/-- If the product with a row is a type D structure on its line, it is adapted to the strands. -/
theorem PartialProduct.boxRow_eq_addRow (A : PartialProduct) (s : List Elementary)
    (below : List Bool) : A.boxRow s below = A.addRow s below := by
  obtain ⟨m, k, S, X, cX, d, hcX, h⟩ := A
  simp only [boxRow, addRow]
  cases pieceKind s with
  | id => rfl
  | crossPos => simp only [addPositive, addCrossing, PartialProduct.below, h.positiveCrossing_iff]
  | crossNeg => simp only [addNegative, addCrossing, PartialProduct.below, h.negativeCrossing_iff]
  | max => simp only [addMaximum, addTurn, PartialProduct.below, h.maximum_iff]
  | min => simp only [addMinimum, addTurn, PartialProduct.below, h.minimum_iff]

open Classical in
/-- The tensor product over `B(2, 1, S)` of the terminal module with a type D structure: the pairs
of generators with the same state, the gradings added, and the differential that multiplies the
generator of the terminal module by the output of `δ¹`.

See more: ozsvath-szabo-kauffman-states-bordered p.106
Convention: `S` is `{1}` or `{2}`, the two cases that the source has for the line above the marked minimum; the complex is over `F[v]`. -/
noncomputable abbrev closeUp {S : Finset ℕ} (hS : S = {1} ∨ S = {2})
    (X : DAOperations 2 1 S 0 0 ∅) : BigradedVComplex (1 / 2) where
  Gen := {p : (terminalModule S hS).Gen × X.Gen // (terminalModule S hS).state p.1 = X.left p.2}
  fintype := Subtype.fintype _
  maslov p := (terminalModule S hS).maslov p.1.1 + X.maslov p.1.2
  alexander p := (terminalModule S hS).alexander p.1.1 + X.alexander p.1.2
  coefficient p q := (terminalModule S hS).actOn p.1.1 (X.op p.1.2 [] q.1.2) q.1.1

/-- A complex over `F[v]` with integral Alexander gradings on its basis, restricted to `F[v ^ 2]`:
the same basis, and the coefficient of `v ^ (2 n)` becomes that of the `n`-th power of the new
variable. -/
noncomputable abbrev BigradedVComplex.restrictToSquare (C : BigradedVComplex (1 / 2)) :
    BigradedVComplex 1 where
  Gen := C.Gen
  fintype := C.fintype
  maslov := C.maslov
  alexander := C.alexander
  coefficient g h := Polynomial.contract 2 (C.coefficient g h)

/-- The complex with no generators. -/
noncomputable def BigradedVComplex.zero (w : ℚ) : BigradedVComplex w where
  Gen := Empty
  fintype := inferInstance
  maslov := Empty.elim
  alexander := Empty.elim
  coefficient := fun g => g.elim

/-- The complex closed up by the terminal module, with the corners chosen by each basis element;
the complex with no generators unless the line has two points, one of them upward, and one
occupied interval. -/
noncomputable def PartialProduct.close :
    PartialProduct → (C : BigradedVComplex (1 / 2)) × (C.Gen → List Corner)
  | ⟨2, 1, S, X, corners, _, _, _⟩ =>
    if h : S = {1} ∨ S = {2} then ⟨closeUp h X, fun p => corners p.1.2⟩
    else ⟨BigradedVComplex.zero _, Empty.elim⟩
  | _ => ⟨BigradedVComplex.zero _, Empty.elim⟩

namespace MarkedSlicedDiagram

variable (D : MarkedSlicedDiagram)

/-- The iterated box tensor product of the bimodules of the rows above the last one, slab by slab
from the top down.

See more: ozsvath-szabo-kauffman-states-bordered p.100
See more: ozsvath-szabo-kauffman-states-bordered p.107
See more: ozsvath-szabo-kauffman-states-bordered p.7
Convention: a minimum is `reducedMinimum`, on preferred states (partial Kauffman states, as p.100 says of every piece), homotopy equivalent to p.95's product `minimum`, whose further generators, in pairs joined by unit arrows, are cancelled. The pairs that `defined` asks for are those of the strands above. -/
noncomputable def partialProduct : PartialProduct :=
  (D.word.dropLast.zip D.dir.tail).foldl (fun A r => A.boxRow r.1 r.2) PartialProduct.start

/-- The product as a product of type D structures on their lines, the form with which `rw` unfolds
it. -/
theorem partialProduct_eq : D.partialProduct =
    (D.word.dropLast.zip D.dir.tail).foldl (fun A r => A.addRow r.1 r.2) PartialProduct.start := by
  simp only [← PartialProduct.boxRow_eq_addRow]
  rfl

attribute [eqns partialProduct_eq] partialProduct

/-- The complex over `F[v]` of a marked sliced diagram: the terminal module of its global
minimum tensored with the product of the bimodules of the other slabs.

See more: ozsvath-szabo-kauffman-states-bordered p.106
Convention: `v` has Maslov degree zero and Alexander degree one half; the empty default of `PartialProduct.close` is never reached, as is proved. -/
noncomputable def vComplex : BigradedVComplex (1 / 2) :=
  D.partialProduct.close.1

/-- The Kauffman-state complex of a marked sliced diagram: the terminal module over `F[v]` of its
global minimum tensored with the product of the bimodules of the other slabs, restricted to
`F[v ^ 2]`.

See more: ozsvath-szabo-kauffman-states-bordered p.100
See more: ozsvath-szabo-kauffman-states-bordered p.106
Convention: `U = v ^ 2` has Alexander degree one. Generators have integral gradings, so the coefficients are even in `v`; the empty default of `PartialProduct.close` is never reached; both are proved. A minimum contributes its partial Kauffman states. -/
noncomputable def complex : BigradedVComplex 1 :=
  D.vComplex.restrictToSquare

/-- The corners, crossing by crossing from the top, of the partial Kauffman states that make up
a basis element of the complex.  It is defined on the generators of the product alone: that
these lists are exactly the Kauffman states of the diagram is part of
`BorderedKnot.kauffmanStateComplex_assembled`.

See more: ozsvath-szabo-kauffman-states-bordered p.100
Convention: the value is a state written as its list of corners, one for each crossing from the top; that this is a bijection from the generators onto the lists satisfying `IsKauffmanState` is proved (`bijOn_stateOfGen`) rather than built into the type. -/
noncomputable def stateOfGen : D.complex.Gen → List Corner :=
  D.partialProduct.close.2

end MarkedSlicedDiagram

end BorderedKnot
