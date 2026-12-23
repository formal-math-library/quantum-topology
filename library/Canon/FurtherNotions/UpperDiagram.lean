/-
The type D structure of the part of a knot diagram above a line, with its grading on the strands.
-/
import Canon.BorderedKnot.Complex
import Canon.FurtherTheory.BimoduleHomotopy
import Canon.FloerAnalysis.FilteredHomotopy

/-!
# The type D structure of an upper diagram

The part of a sliced knot diagram above a line is a one-manifold, whose components are the strands.
It has a type D structure, the iterated tensor product of the bimodules of its rows, and the
Alexander grading of this type D structure has one value on each strand.  A minimum has two
bimodules, the iterated product of the source and its reduced model on partial Kauffman states, so
there are two type D structures.

## Main definitions

* `ComparisonTheorems.IteratedProduct.IsMinimumGrading`: the grading of the bimodule of a minimum.
* `ComparisonTheorems.IteratedProduct.IsUpperProduct`: the type D structures of the part above a line,
  with their gradings.
* `ComparisonTheorems.IteratedProduct.StrandHomotopyEquivalent`: homotopy equivalence of type D structures
  that keeps the grading on every strand.
* `ComparisonTheorems.IteratedProduct.FilteredEquivalentAtOne`: homotopy equivalence of the filtered
  complexes at `v = 1`.
-/

namespace ComparisonTheorems.IteratedProduct

open BorderedKnot Diagram SliceAlgebra FurtherTheory

/-! ### Strands -/

/-- Two points of the diagram are joined by an arc in one of its first `i` rows.  The point `(j, t)`
is the `t`-th one, from the left and from `1`, of the line above the row `j`. -/
def IsArcAbove (D : MarkedSlicedDiagram) (i : ℕ) (p q : ℕ × ℕ) : Prop :=
  ∃ j < i, ∃ x : Bool × ℕ,
    let y := simpleThrough (Sliced.layer D.word j) x
    p = (if x.1 then j else j + 1, x.2 + 1) ∧ q = (if y.1 then j else j + 1, y.2 + 1)

/-- The strands of the part of the diagram above the line `i`, which has the first `i` rows: the
classes of points that are joined by arcs. -/
def Strand (D : MarkedSlicedDiagram) (i : ℕ) : Type :=
  Quot (IsArcAbove D i)

/-- The strand above the line `i` through the point `t` of the line `j`. -/
def strandAt (D : MarkedSlicedDiagram) (i j t : ℕ) : Strand D i :=
  Quot.mk _ (j, t)

/-! ### The type D structure above a line -/

open Classical in
/-- The Alexander grading of the corner `q` of a positive crossing on the strand `s`: the sum of the
refined gradings of the corner at the passages of the strand through the crossing, upward ones
counted negatively.  The crossing lies above the points `c` and `c + 1` of a line with the upward
points `S`, and `e t` is the strand through the point `t` of that line. -/
noncomputable def cornerGrading {ι : Type} (e : ℕ → ι) (S : Finset ℕ) (c : ℕ) (q : Corner) (s : ι) :
    ℚ :=
  ((if e c = s then if c ∈ S then -(q.grading.1 : ℚ) else q.grading.1 else 0) +
    if e (c + 1) = s then if c + 1 ∈ S then -(q.grading.2 : ℚ) else q.grading.2 else 0) / 4

/-- The Alexander grading of the bimodule `Min^c` on the strands, where `e t` is the strand through
the point `t` of the line above it: zero for `c = 1`, and for larger `c` the sum over the three
factors of `Min^{c-1} ⊠ Pos^c ⊠ Pos^{c-1}`. -/
noncomputable def minimumGrading {ι : Type} {m k : ℕ} {S₂ : Finset ℕ} :
    (c : ℕ) → (S : Finset ℕ) → (e : ℕ → ι) → (minimumOver m k S₂ c S).Gen → ι → ℚ
  | 0, _, _, _ => 0
  | 1, _, _, _ => 0
  | i + 2, S, e, g =>
    let τ := Equiv.swap (i + 1) (i + 2)
    let τ' := Equiv.swap (i + 2) (i + 2 + 1)
    minimumGrading (i + 1) ((S.image τ).image τ') (e ∘ τ ∘ τ') g.1.1.1.1 +
      cornerGrading (e ∘ τ ∘ τ') ((S.image τ).image τ') (i + 2) (CrossingState.corner g.1.1.1.2) +
      cornerGrading (e ∘ τ) (S.image τ) (i + 1) (CrossingState.corner g.1.2)

/-- The tensor products `Min^{c-1} ⊠ Pos^c ⊠ Pos^{c-1}` that lead to `Min^c` are defined. -/
def IsMinimumDefined (m k : ℕ) (S₂ : Finset ℕ) : (c : ℕ) → (S : Finset ℕ) → Prop
  | 0, _ => True
  | 1, _ => True
  | i + 2, S =>
    let τ := Equiv.swap (i + 1) (i + 2)
    let τ' := Equiv.swap (i + 2) (i + 2 + 1)
    let M := minimumOver m k S₂ (i + 1) ((S.image τ).image τ')
    let P := positiveCrossing m k (S.image τ) (i + 2)
    IsMinimumDefined m k S₂ (i + 1) ((S.image τ).image τ') ∧ M.IsBoxDefined P ∧
      (M.box P).IsBoxDefined (positiveCrossing m k S (i + 1))

/-- `a` is the Alexander grading of the bimodule `Min^c`, whose tensor products are all defined: a
number for each generator and each strand, where `e t` is the strand through the point `t` of the
line above the minimum.  It is zero for `c = 1`, and the gradings of the factors add up in the
product `Min^{c-1} ⊠ Pos^c ⊠ Pos^{c-1}` that gives `Min^c` for larger `c`.

See more: ozsvath-szabo-kauffman-states-bordered p.95
See more: ozsvath-szabo-kauffman-states-bordered p.53
See more: ozsvath-szabo-kauffman-states-bordered p.46 -/
def IsMinimumGrading {ι : Type} {m k c : ℕ} {S : Finset ℕ} (e : ℕ → ι)
    (a : (minimum m k c S).Gen → ι → ℚ) : Prop :=
  IsMinimumDefined m k (minimumPoints c S) c S ∧ a = minimumGrading c S e

/-- The row `j` lies above the one of the global minimum, and its one piece that is not a vertical
strand is `x`, on the strands `c` and `c + 1`. -/
def HasPiece (D : MarkedSlicedDiagram) (j : ℕ) (x : Elementary) (c : ℕ) : Prop :=
  j + 1 < D.word.length ∧ pieceKind (Sliced.layer D.word j) = x ∧
    pieceIndex (Sliced.layer D.word j) = c

/-- `X` is the type D structure of the part of the diagram above the line `j`: the iterated tensor
product of the bimodules `Pos^c`, `Neg^c`, `Max^c` and `Min^c` of its rows, from the top down, where
`Min^c` is replaced by its reduced model on partial Kauffman states if `reduced`.  Each tensor
product is defined.

Its Alexander grading has a value `a x t` for each generator `x` and each strand above the line `i`,
given by its point `t` on that line.  At a crossing it is the refined grading of the corner, at a
maximum, at `Min^1` and at the reduced minima it is zero, and in a tensor product it adds up.

See more: ozsvath-szabo-kauffman-states-bordered p.100
See more: ozsvath-szabo-kauffman-states-bordered p.95
See more: ozsvath-szabo-kauffman-states-bordered p.46
Convention: the source's product has `reduced := false`; the other has the reduced models of the minima instead. Lines are numbered from the top down, and the product starts with the trivial bimodule of the empty line. A class in `H¹(W, ∂W; ℚ)` is a function of the points, constant on arcs. -/
inductive IsUpperProduct (D : MarkedSlicedDiagram) (i : ℕ) :
    (reduced : Bool) → (j : ℕ) → {m k : ℕ} → {S : Finset ℕ} → (X : DAOperations m k S 0 0 ∅) →
      (a : X.Gen → ℕ → ℚ) → Prop
  /-- no strands lie above the first row -/
  | top {r : Bool} : IsUpperProduct D i r 0 DAOperations.empty 0
  /-- a positive crossing below the other rows -/
  | positive {r : Bool} {j c m k : ℕ} {S : Finset ℕ} {X : DAOperations m k S 0 0 ∅}
      {a : X.Gen → ℕ → ℚ} (hX : IsUpperProduct D i r j X a) (hc : HasPiece D j .crossPos c)
      (h : (positiveCrossing m k S c).IsBoxDefined X) :
      IsUpperProduct D i r (j + 1) ((positiveCrossing m k S c).box X) fun g t =>
        cornerGrading (strandAt D i (j + 1)) (S.image (Equiv.swap c (c + 1))) c
          (CrossingState.corner g.1.1) (strandAt D i i t) + a g.1.2 t
  /-- a negative crossing -/
  | negative {r : Bool} {j c m k : ℕ} {S : Finset ℕ} {X : DAOperations m k S 0 0 ∅}
      {a : X.Gen → ℕ → ℚ} (hX : IsUpperProduct D i r j X a) (hc : HasPiece D j .crossNeg c)
      (h : (negativeCrossing m k S c).IsBoxDefined X) :
      IsUpperProduct D i r (j + 1) ((negativeCrossing m k S c).box X) fun g t =>
        -cornerGrading (strandAt D i (j + 1)) (S.image (Equiv.swap c (c + 1))) c
          (CrossingState.corner g.1.1) (strandAt D i i t) + a g.1.2 t
  /-- a maximum, with its left end upward if `up`, as the directions on the line below say -/
  | maximum {r : Bool} {j c m k : ℕ} {S : Finset ℕ} {X : DAOperations m k S 0 0 ∅}
      {a : X.Gen → ℕ → ℚ} {up : Bool} (hX : IsUpperProduct D i r j X a) (hc : HasPiece D j .max c)
      (hup : (D.dir.getD (j + 1) []).getD (c - 1) false = up)
      (h : (maximum m k S c up).IsBoxDefined X) :
      IsUpperProduct D i r (j + 1) ((maximum m k S c up).box X) fun g => a g.1.2
  /-- a minimum, with the bimodule `Min^c` -/
  | minimum {j c m k : ℕ} {S : Finset ℕ} {X : DAOperations m k S 0 0 ∅} {a : X.Gen → ℕ → ℚ}
      {p : (minimum m k c S).Gen → Strand D i → ℚ} (hX : IsUpperProduct D i false j X a)
      (hc : HasPiece D j .min c) (hp : IsMinimumGrading (strandAt D i j) p)
      (h : (minimum m k c S).IsBoxDefined X) :
      IsUpperProduct D i false (j + 1) ((minimum m k c S).box X) fun g t =>
        p g.1.1 (strandAt D i i t) + a g.1.2 t
  /-- a minimum, with the reduced model of `Min^c` -/
  | reducedMinimum {j c m k : ℕ} {S : Finset ℕ} {X : DAOperations m k S 0 0 ∅} {a : X.Gen → ℕ → ℚ}
      (hX : IsUpperProduct D i true j X a) (hc : HasPiece D j .min c)
      (h : (reducedMinimum m k c S).IsBoxDefined X) :
      IsUpperProduct D i true (j + 1) ((reducedMinimum m k c S).box X) fun g => a g.1.2

/-! ### Homotopy equivalence of type D structures -/

section TypeD

variable {m k : ℕ} {S : Finset ℕ} {X Y : DAOperations m k S 0 0 ∅}

open Classical in
/-- The maps keep the gradings `a` and `b` on the strand through each point `t` of the line, where
`e t` is this strand: the value of a generator is that of its image plus half the weights of the
output at the points of the strand, upward ones counted negatively. -/
def KeepsStrands {ι : Type} (e : ℕ → ι) (a : X.Gen → ℕ → ℚ) (b : Y.Gen → ℕ → ℚ) (f : DAMaps X Y) :
    Prop :=
  ∀ x as y, ∀ c : PureElement m k S, coeff (f x as y) c ≠ 0 → ∀ t ∈ Finset.Icc 1 m,
    a x t = b y t + ∑ u ∈ Finset.Icc 1 m with e u = e t,
      (if u ∈ S then -1 else 1) * ((c.totalWeight u : ℚ) / 2)

/-- The type D structure `X` over `B(m, k, S)` is adapted to the part of the diagram above the line
`i`, with the Alexander grading `a`.  The line has `m` points, two for each of the `k` strands, and
the upward ones are `S`.  The grading has one value on each strand, given at both of its ends.  The
sum over the strands is the Alexander grading of `X`, and the operations keep every value. -/
def IsAdaptedAbove (D : MarkedSlicedDiagram) (i : ℕ) (X : DAOperations m k S 0 0 ∅)
    (a : X.Gen → ℕ → ℚ) : Prop :=
  let line := D.dir.getD i []
  let e := strandAt D i i
  (m = line.length ∧ m = 2 * k ∧ S = upwardPoints line) ∧
    X.IsDABimodule ∧ KeepsStrands e a a X.op ∧ ∀ x,
      X.alexander x = (∑ t ∈ Finset.Icc 1 m, a x t) / 2 ∧
        ∀ t ∈ Finset.Icc 1 m, ∀ u ∈ Finset.Icc 1 m, e t = e u → a x t = a x u

/-- Two type D structures of the part of a diagram above the line `i`, that is, type DA bimodules
without incoming strands, are homotopy equivalent: there are homomorphisms in both directions whose
composites are homotopic to the identities.  Both are adapted to the one-manifold above the line,
and all these maps keep the Maslov grading and on every strand the Alexander gradings `a` and `b`.

See more: ozsvath-szabo-kauffman-states-bordered p.46
See more: ozsvath-szabo-kauffman-states-bordered p.45
See more: ozsvath-szabo-kauffman-states-bordered p.14
See more: ozsvath-szabo-kauffman-states-bordered p.18
See more: ozsvath-szabo-kauffman-states-bordered p.19
Convention: `a x t` is the value on the strand through the point `t` of the line; upward points count negatively, as in `IsAdapted`. The sum over the strands, the Alexander grading of the two structures, is kept too. A type D structure is a type DA bimodule without incoming strands. -/
def StrandHomotopyEquivalent (D : MarkedSlicedDiagram) (i : ℕ) (X Y : DAOperations m k S 0 0 ∅)
    (a : X.Gen → ℕ → ℚ) (b : Y.Gen → ℕ → ℚ) : Prop :=
  let e := strandAt D i i
  IsAdaptedAbove D i X a ∧ IsAdaptedAbove D i Y b ∧
    ∃ (f : DAMaps X Y) (g : DAMaps Y X) (h : DAMaps X X) (h' : DAMaps Y Y),
      (f.IsMorphism 0 ∧ KeepsStrands e a b f ∧ f.differential = 0) ∧
      (g.IsMorphism 0 ∧ KeepsStrands e b a g ∧ g.differential = 0) ∧
      (h.IsMorphism 1 ∧ KeepsStrands e a a h ∧ f.comp g - DAMaps.id X = h.differential) ∧
      h'.IsMorphism 1 ∧ KeepsStrands e b b h' ∧ g.comp f - DAMaps.id Y = h'.differential

end TypeD

/-! ### Homotopy equivalence of filtered complexes -/

section Filtered

variable {w : ℚ} (C C' : BigradedVComplex w)

/-- The part of Maslov grading `d` of a complex at `v = 1`, whose coefficients lie in the field with
two elements, the polynomial ring without variables. -/
noncomputable def gradeAtOne (d : ℤ) : AddSubgroup (C.Gen →₀ MvPolynomial (Fin 0) (ZMod 2)) :=
  (Finsupp.supported _ (MvPolynomial (Fin 0) (ZMod 2)) {g | C.maslov g = d}).toAddSubgroup

/-- The level `s` of the Alexander filtration of a complex at `v = 1`. -/
noncomputable def levelAtOne (s : Unit → ℚ) :
    Submodule (MvPolynomial (Fin 0) (ZMod 2)) (C.Gen →₀ MvPolynomial (Fin 0) (ZMod 2)) :=
  Finsupp.supported _ _ {g | C.alexander g ≤ s ()}

/-- The differential of a complex at `v = 1`. -/
noncomputable def differentialAtOne : (C.Gen →₀ MvPolynomial (Fin 0) (ZMod 2)) →ₗ[
    MvPolynomial (Fin 0) (ZMod 2)] C.Gen →₀ MvPolynomial (Fin 0) (ZMod 2) :=
  Finsupp.linearCombination _ fun g =>
    ∑ h, Finsupp.single h (MvPolynomial.C ((C.coefficient g h).eval 1))

/-- Two complexes over `F[v]` are homotopy equivalent as filtered complexes over `F`, the field with
two elements: for `v = 1` they are complexes over `F`, graded by the Maslov grading and filtered by
the Alexander grading, and there are chain homotopy equivalences between them that keep the Maslov
grading and the Alexander filtration.

See more: ozsvath-szabo-kauffman-states-bordered p.97
See more: ozsvath-szabo-kauffman-states-bordered p.106
See more: most-combinatorial-link-floer p.5 -/
def FilteredEquivalentAtOne : Prop :=
  FloerAnalysis.FilteredHomotopyEquivalent (fun i : Fin 0 => i.elim0)
    (gradeAtOne C) (levelAtOne C) (differentialAtOne C)
    (gradeAtOne C') (levelAtOne C') (differentialAtOne C')

end Filtered

end ComparisonTheorems.IteratedProduct
