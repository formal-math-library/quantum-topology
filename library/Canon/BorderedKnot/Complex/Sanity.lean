/-
Tests of the Kauffman-state complex.
-/
import Canon.BorderedKnot.Complex
import Canon.BorderedKnot.Crossing.Sanity
import Canon.BorderedKnot.KauffmanState.Sanity
import Canon.BorderedKnot.Terminal.Sanity
import Canon.BorderedKnot.UVComplex.Sanity
import Canon.Lemmas.BorderedKnot.Assembly.Defined
import Canon.Lemmas.BorderedKnot.Assembly.PlatTrefoil
import Canon.Lemmas.BorderedKnot.SmallValues
import Canon.Lemmas.BorderedKnot.PartialProductLaws
import Canon.Lemmas.BorderedKnot.CrossingBimodule
import Canon.Lemmas.BorderedKnot.Euler.Knot
import Canon.Lemmas.BorderedKnot.Invariance.Closing
import Canon.Lemmas.BorderedKnot.Invariance.MaximumCurl
import Canon.Lemmas.BorderedKnot.Invariance.MinimumFirstZigMove
import Canon.Lemmas.BorderedKnot.Invariance.Words
import Canon.Lemmas.BorderedKnot.KauffmanBasis.Basis
import Canon.Lemmas.BorderedKnot.MinimumProduct
import Canon.Lemmas.BorderedKnot.SliceAlgebraGenerators

/-!
# Tests of the Kauffman-state complex

* Closing up a type D structure gives a complex: a generator without terminal partner drops out,
  gradings add,
  and an arrow weighted `U_1` becomes multiplication by `v ^ 2`, which is `U` over `F[v ^ 2]`.
* With a marked minimum every product can be taken and is a complex filtered by the Alexander
  grading, with the product at `v = 0` as associated graded complex.
* The circle: one generator in bidegree `(0, 0)` with zero differential, and a defined product,
  whose type D structure has `δ¹(Z) = C_1 U_2 ⊗ Z`.
* The circle run through in the other sense ends on a line with the other point upward.
* The curl: one generator, with the corner east and bidegree `(0, 0)`.
* The two trefoils: a basis element with three corners, listed from the top, and its bidegree; it
  is a Kauffman state of the trefoil.
* The trefoil as a plat: all three basis elements and the differential, one arrow with
  coefficient `U`, which is `v ^ 2` over `F[v]`.
* The pairs that a defined product is adapted to are those of the strands through its rows; for
  every diagram they are traced by the rows above.
* For every diagram the product of all pieces, the marked minimum included, is an iterated product
  and gives the complex over `F[v]` at `v = 1`; for the plat it has one arrow, which lowers the
  Alexander grading.
* For every diagram: the product is a defined type D structure on a line of two points, one of
  them upward, so that the fallback of closing up is never used; the coefficients over `F[v]` are
  even and homogeneous; both complexes are complexes; the corner lists are exactly the Kauffman
  states, each once.
* The product formed with `minimum`, the iterated product of p.95, at every local minimum is
  equivalent to the product of the diagram, and closes up to the same bigraded homology.
* A zigzag is the identity, a curl turns a maximum round, and a crossing above the terminal
  module keeps what is closed up.
* At `v = 0` only idempotents act; the signed count of the basis is the Alexander polynomial.
-/

namespace BorderedKnot

namespace ComplexSanity

open Diagram SliceAlgebra DAOperations
open scoped Manifold LaurentPolynomial

set_option maxSynthPendingDepth 3

/-! ### Closing up -/

open Classical in
/-- Three generators over `B(2, 1, {2})`, with an arrow weighted `U_1` between the first two; the
third sits at the interval `2`, which no generator of the terminal module meets. -/
noncomputable def arrowD : DAOperations 2 1 {2} 0 0 ∅ where
  Gen := Fin 3
  fintype := inferInstance
  left g := if g = 2 then TerminalSanity.p2 else TerminalSanity.p1
  right _ := ⟨∅, by decide⟩
  maslov g := if g = 0 then 1 else 0
  alexander g := if g = 0 then 1 else 0
  op g as h :=
    if g = 0 ∧ h = 1 ∧ as = [] then basisElem TerminalSanity.u1 else 0

/-- The first generator with its partner. -/
noncomputable def first : (closeUp TerminalSanity.rightUp arrowD).Gen :=
  ⟨(TerminalSanity.genX, (0 : Fin 3)), rfl⟩

/-- The second generator with its partner. -/
noncomputable def second : (closeUp TerminalSanity.rightUp arrowD).Gen :=
  ⟨(TerminalSanity.genX, (1 : Fin 3)), rfl⟩

/-- The third generator drops out. -/
theorem closeUp_gen_cases (p : (closeUp TerminalSanity.rightUp arrowD).Gen) :
    p = first ∨ p = second := by
  obtain ⟨⟨t, g⟩, h⟩ := p
  rcases TerminalSanity.gen_cases.1 t with rfl | rfl <;> revert h <;> revert g <;>
    intro (g : Fin 3) h <;> fin_cases g
  · exact .inl rfl
  · exact .inr rfl
  all_goals exact absurd (congrArg (fun s : IdemState 2 1 => s.1) h) (by decide)

/-- The gradings add. -/
theorem closeUp_gradings :
    (closeUp TerminalSanity.rightUp arrowD).maslov first = 1 ∧
      (closeUp TerminalSanity.rightUp arrowD).alexander first = 1 ∧
      (closeUp TerminalSanity.rightUp arrowD).maslov second = 0 ∧
      (closeUp TerminalSanity.rightUp arrowD).alexander second = 0 := by
  simp [closeUp, first, second, arrowD, terminalModule, TerminalSanity.genX, TerminalSanity.p1]

open Classical in
theorem arrowD_op (g h : arrowD.Gen) :
    arrowD.op g [] h = if g = (0 : Fin 3) ∧ h = (1 : Fin 3) then basisElem TerminalSanity.u1
      else 0 := by
  classical
  by_cases h' : g = (0 : Fin 3) ∧ h = (1 : Fin 3)
  · exact (if_pos ⟨h'.1, h'.2, rfl⟩).trans (if_pos h').symm
  · exact (if_neg fun e => h' ⟨e.1, e.2.1⟩).trans (if_neg h').symm

/-- The arrow weighted `U_1` becomes multiplication by `v ^ 2`. -/
theorem closeUp_differential :
    (closeUp TerminalSanity.rightUp arrowD).coefficient first second = Polynomial.X ^ 2 ∧
      ∀ q, (closeUp TerminalSanity.rightUp arrowD).coefficient second q = 0 := by
  classical
  refine ⟨?_, fun q => ?_⟩
  · change (terminalModule {2} TerminalSanity.rightUp).actOn first.1.1
      (arrowD.op first.1.2 [] second.1.2) second.1.1 = _
    rw [show arrowD.op first.1.2 [] second.1.2 = basisElem TerminalSanity.u1 from
      (arrowD_op _ _).trans (if_pos ⟨rfl, rfl⟩), DifferentialModule.actOn_basisElem,
      show first.1.1 = TerminalSanity.genX from rfl, show second.1.1 = TerminalSanity.genX from rfl,
      TerminalSanity.act_values.2.2.1, Finsupp.single_eq_same]
  · change (terminalModule {2} TerminalSanity.rightUp).actOn second.1.1
      (arrowD.op second.1.2 [] q.1.2) q.1.1 = _
    rw [arrowD_op, if_neg fun h => absurd (show (1 : Fin 3) = 0 from h.1) Fin.zero_ne_one.symm,
      map_zero, Finsupp.zero_apply]

/-- Closing up a type D structure gives a complex. -/
theorem closeUp_complex :
    ∀ {S : Finset ℕ} (hS : S = {1} ∨ S = {2}) (X : DAOperations 2 1 S 0 0 ∅),
      X.IsDABimodule → (closeUp hS X).IsComplex :=
  fun hS X hX => closeUp_isComplex hS X hX

/-- An arrow weighted `L_1` leads from `X` to `Y`, with the coefficient `v`. -/
theorem closeUp_half_arrow :
    ∀ (hS : ({2} : Finset ℕ) = {1} ∨ ({2} : Finset ℕ) = {2}) (X : DAOperations 2 1 {2} 0 0 ∅)
      (p q : (closeUp hS X).Gen) (a : PureElement 2 1 {2}),
      a.left.1 = {1} → a.right.1 = {0} → (∀ t, a.weight t = if t = 1 then 1 else 0) → a.gens = ∅ →
      X.left p.1.2 = a.left → X.left q.1.2 = a.right → X.op p.1.2 [] q.1.2 = basisElem a →
        (closeUp hS X).coefficient p q = Polynomial.X := by
  intro hS X p q a hl hr hw hg hp hq h
  change (terminalModule {2} hS).actOn p.1.1 (X.op p.1.2 [] q.1.2) q.1.1 = _
  have ha : a = TerminalSanity.l1 := PureElement.toPure_injective (by
    simp only [PureElement.toPure, SlicePure.mk.injEq]
    refine ⟨hl, hr, funext fun t => ?_, hg⟩
    rw [hw t]
    simp only [TerminalSanity.l1, TerminalSanity.elem, TerminalSanity.w12]
    split <;> simp)
  have hpX : p.1.1 = TerminalSanity.genX := Subtype.ext (p.2.trans (hp.trans (Subtype.ext hl)))
  have hqY : q.1.1 = TerminalSanity.genY := Subtype.ext (q.2.trans (hq.trans (Subtype.ext hr)))
  rw [h, DifferentialModule.actOn_basisElem, ha, hpX, hqY]
  rw [TerminalSanity.act_values.1, Finsupp.single_eq_same]

/-- Over `F[v ^ 2]` the arrow becomes multiplication by the new variable, in the same
bidegrees. -/
theorem restrictToSquare_values :
    (closeUp TerminalSanity.rightUp arrowD).restrictToSquare.coefficient first second =
        Polynomial.X ∧
      (closeUp TerminalSanity.rightUp arrowD).restrictToSquare.alexander first = 1 := by
  refine ⟨?_, closeUp_gradings.2.1⟩
  change Polynomial.contract 2 _ = _
  rw [closeUp_differential.1, ← Polynomial.expand_X (R := ZMod 2) 2,
    Polynomial.contract_expand (p := 2) two_ne_zero]

/-- An arrow weighted `v ^ 2` becomes one weighted by the variable of `F[v ^ 2]`. -/
theorem restrictToSquare_square :
    ∀ (C : BigradedVComplex (1 / 2)) (g h : C.Gen), C.coefficient g h = Polynomial.X ^ 2 →
      C.restrictToSquare.coefficient g h = Polynomial.X := by
  intro C g h e
  change Polynomial.contract 2 _ = _
  rw [e, ← Polynomial.expand_X (R := ZMod 2) 2, Polynomial.contract_expand (p := 2) two_ne_zero]

/-- Over a line without points closing up gives nothing. -/
theorem close_start : IsEmpty PartialProduct.start.close.1.Gen :=
  inferInstanceAs (IsEmpty Empty)

/-- **A defined stage on a line with points is an adapted type D structure.** -/
theorem isTypeD_of_defined :
    ∀ A : PartialProduct, A.points ≠ 0 → A.defined → IsTypeDOnLine A.module :=
  fun A hA hd => A.iterated.isTypeDOnLine hd hA

/-- A defined product stands below a stage that is itself a type D structure on its line. -/
theorem isTypeD_above :
    ∀ (A : PartialProduct) (s : List Elementary) (below : List Bool),
      pieceKind s ≠ .id → A.points ≠ 0 → (A.boxRow s below).defined → IsTypeDOnLine A.module := by
  intro A s below hs hA h
  rw [PartialProduct.boxRow_eq_addRow] at h
  unfold PartialProduct.addRow at h
  cases hk : pieceKind s <;> simp only [hk] at h hs
  all_goals first | exact absurd rfl hs | exact isTypeD_of_defined A hA h.1

/-! ### One row -/

/-- Operations that are all zero on a generator form no type DA bimodule, as the unit does not
act, so no stage with them is defined. -/
theorem silent_not_defined :
    ∀ A : PartialProduct, A.points ≠ 0 →
      ∀ g : A.module.Gen, (∀ as h, A.module.op g as h = 0) → ¬ A.defined :=
  fun A hA g h0 hd => SliceAlgebraSanity.basisElem_ne_zero _
    (((isTypeD_of_defined A hA hd).1.unit_self g).symm.trans (h0 _ _))

/-- A type D structure without generators over a line of two points and one occupied interval. -/
noncomputable def emptyD (S : Finset ℕ) : DAOperations 2 1 S 0 0 ∅ where
  Gen := Empty
  fintype := inferInstance
  left := Empty.elim
  right := Empty.elim
  maslov := Empty.elim
  alexander := Empty.elim
  op := fun x => x.elim

/-- A line of two points with one occupied interval carries type D structures. -/
theorem exists_typeD_on_line :
    ∃ X : DAOperations 2 1 {1} 0 0 ∅, IsTypeDOnLine X := by
  refine ⟨emptyD {1}, ?_, rfl, by decide, Equiv.swap 1 2, ⟨?_, fun x => x.elim,
    Empty.elim, fun x => x.elim, fun x => x.elim, fun x => x.elim⟩, fun ⟨x⟩ => x.elim⟩
  · constructor <;> intro x <;> exact x.elim
  · intro p hp
    rcases p with t | t <;> simp [boundaryPoints] at hp ⊢
    obtain ⟨h₁, h₂⟩ := hp
    interval_cases t <;> simp [IsUpward, Equiv.swap_apply_def]

/-- An upward point off the line is no part of a type D structure on it. -/
theorem no_typeD_off_line :
    ¬ ∃ X : DAOperations 2 1 {1, 3} 0 0 ∅, IsTypeDOnLine X :=
  fun ⟨_, _, _, h, _⟩ => absurd (h (by decide : (3 : ℕ) ∈ ({1, 3} : Finset ℕ))) (by decide)

/-- Two strands that both point up are the two ends of no arc above the line, so there is no type
D structure on it. -/
theorem no_typeD_both_upward :
    ¬ ∃ X : DAOperations 2 1 {1, 2} 0 0 ∅, IsTypeDOnLine X := by
  rintro ⟨X, -, -, -, f, ⟨hW, -⟩, -⟩
  obtain ⟨hmem, -, hne, hiff⟩ := hW (.inl 1) (by simp [boundaryPoints])
  simp [boundaryPoints] at hmem hne
  obtain ⟨h₁, h₂⟩ := hmem
  have hf : f 1 = 2 := by omega
  simp [IsUpward, hf] at hiff

/-- In an iterated product a generator that chose no corner comes from maxima and minima alone, the
marked ones among them, whose generators all have bidegree zero. -/
theorem iterated_bidegree {m k : ℕ} {S : Finset ℕ} {X : DAOperations m k S 0 0 ∅}
    {cX : X.Gen → List Corner} {d : Prop} (hX : IsIteratedProduct X cX d) :
    ∀ g, cX g = [] → X.maslov g = 0 ∧ X.alexander g = 0 := by
  induction hX with
  | empty => exact fun g _ => ⟨rfl, rfl⟩
  | crossPos => exact fun g hg => by simp at hg
  | crossNeg => exact fun g hg => by simp at hg
  | max c up _ ih =>
    exact fun g hg => ⟨by simp [DAOperations.box, maximum, (ih g.1.2 hg).1],
      by simp [DAOperations.box, maximum, (ih g.1.2 hg).2]⟩
  | terminal hS _ ih =>
    exact fun g hg => ⟨by simp [DAOperations.box, (ih g.1.2 hg).1],
      by simp [DAOperations.box, (ih g.1.2 hg).2]⟩
  | min c _ ih =>
    intro g hg
    obtain ⟨h₁, h₂⟩ := ih g.1.2 hg
    constructor
    · simp only [DAOperations.box, h₁, add_zero]
      rfl
    · simp only [DAOperations.box, h₂, add_zero]
      rfl

/-- **A product of rows that passes no crossing has bidegree zero**. -/
theorem crossingless_bidegree :
    ∀ (A : PartialProduct), ∀ g, A.corners g = [] →
      A.module.maslov g = 0 ∧ A.module.alexander g = 0 :=
  fun A => iterated_bidegree A.iterated

/-- A generator in Maslov grading one that passed no crossing is in no iterated product. -/
theorem arrowD_not_iterated : ∀ d, ¬ IsIteratedProduct arrowD (fun _ => []) d := fun _ h =>
  absurd (iterated_bidegree h (0 : Fin 3) rfl).1 (by simp [arrowD])

/-- The product above the marked minimum of every diagram is an iterated product of its rows,
carrying its corners, in which every product can be taken. -/
theorem partialProduct_iterated :
    ∀ D : MarkedSlicedDiagram,
      ∃ d, d ∧ IsIteratedProduct D.partialProduct.module D.partialProduct.corners d :=
  fun D => ⟨_, D.defined_partialProduct fun _ _ _ _ _ _ => positiveCrossing_isDABimodule,
    D.partialProduct.iterated⟩

/-- No stage has generators that choose different numbers of corners: they would have passed
different numbers of crossings. -/
theorem no_uneven_corners :
    ¬ ∃ (A : PartialProduct) (g h : A.module.Gen), A.corners g = [] ∧ A.corners h = [.west] :=
  fun ⟨A, g, h, e, e'⟩ => by simpa [e, e'] using A.length_corners g h

/-- A crossing passes no more than two inputs on to one operation, and two crossings no more than
four. -/
theorem crossing_inputs {m k i j : ℕ} {S : Finset ℕ} (p q : Bool) :
    (∀ (g g' : (crossingOf q m k S j).Gen) (as : List (PureElement m k S)),
        2 < as.length → (crossingOf q m k S j).op g as g' = 0) ∧
      ∀ (g g' : ((crossingOf p m k (S.image (Equiv.swap j (j + 1))) i).box
          (crossingOf q m k S j)).Gen) (as : List (PureElement m k S)), 4 < as.length →
        ((crossingOf p m k (S.image (Equiv.swap j (j + 1))) i).box (crossingOf q m k S j)).op g as
          g' = 0 :=
  ⟨fun g g' as h => crossingOf_length q g as g' h,
    fun g g' as h => crossing_box_crossing_length p q g as g' h⟩

/-- Two rows of crossings below a type D structure give the same product in both bracketings. -/
theorem crossing_assoc {m k i j : ℕ} {S : Finset ℕ} (p q : Bool)
    {A : DAOperations m k S 0 0 ∅} (hA : A.IsDABimodule) :
    (((crossingOf p m k (S.image (Equiv.swap j (j + 1))) i).box
        (crossingOf q m k S j)).box A).IsRelabelledTo
      ((crossingOf p m k (S.image (Equiv.swap j (j + 1))) i).box
        ((crossingOf q m k S j).box A)) :=
  crossing_box_assoc p q hA

/-! ### The strands above a line -/

/-- The points 1 and 2 are joined, and the points 3 and 4. -/
def twoPairs (t : ℕ) : ℕ := if t = 1 then 2 else if t = 2 then 1 else if t = 3 then 4 else 3

/-- A strand has one end: the row and the pairs above it determine the pairs below it. -/
theorem strand_end_unique :
    ∀ (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) (f : ℕ → ℕ) (t u v : ℕ),
      IsStrandBelow W f t u → IsStrandBelow W f t v → u = v := by
  intro W f t u v hu hv
  have hr : Relator.RightUnique fun p q : ℕ ⊕ ℕ => ∃ s, p = .inr s ∧ q = W (.inr (f s)) := by
    rintro p q q' ⟨s, rfl, rfl⟩ ⟨s', h, rfl⟩
    rw [Sum.inr.inj h]
  have hend : ∀ u v : ℕ, Relation.ReflTransGen
      (fun p q : ℕ ⊕ ℕ => ∃ s, p = .inr s ∧ q = W (.inr (f s))) (.inl u) (.inl v) → u = v := by
    intro u v h
    rcases h.cases_head with h | ⟨q, ⟨s, h, -⟩, -⟩
    · exact Sum.inl.inj h
    · cases h
  rcases Relation.ReflTransGen.total_of_right_unique hr hu hv with h | h
  · exact hend u v h
  · exact (hend v u h).symm

/-- Strands below a row, if 1 and 2 are joined above it, and 3 and 4: a crossing of 2 and 3 leaves
1 joined with 3 and 2 with 4, a minimum of 2 and 3 leaves the two outer ends joined, and below a
maximum at 3 its ends are joined. -/
theorem strand_values :
    (IsStrandBelow (crossingArcs 2) twoPairs 1 3 ∧ IsStrandBelow (crossingArcs 2) twoPairs 2 4) ∧
      IsStrandBelow (minimumArcs 2) twoPairs 1 2 ∧
      IsStrandBelow (maximumArcs 3) twoPairs 3 4 ∧ IsStrandBelow (maximumArcs 3) twoPairs 5 6 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact .single ⟨1, by decide, by decide⟩
  · exact .single ⟨3, by decide, by decide⟩
  · exact .head ⟨1, by decide, rfl⟩ (.single ⟨3, by decide, by decide⟩)
  · exact .refl
  · exact .single ⟨3, by decide, by decide⟩

/-- The one-manifold of a row. -/
def rowArcs (s : List Elementary) : ℕ ⊕ ℕ → ℕ ⊕ ℕ :=
  match pieceKind s with
  | .max => maximumArcs (pieceIndex s)
  | .min => minimumArcs (pieceIndex s)
  | _ => crossingArcs (pieceIndex s)

/-- **The pairs that a defined product is adapted to are those of the strands**: if the product
above a row is adapted to the pairs `f`, the product with the row is adapted to the pairs that the
strands through the row make of them. -/
theorem defined_strands :
    ∀ (A : PartialProduct) (s : List Elementary) (below : List Bool) (f : ℕ → ℕ),
      pieceKind s ≠ .id → (A.boxRow s below).defined → A.module.IsAdapted (Sum.map f id) →
      IsOrientedMatching (A.boxRow s below).points (A.boxRow s below).upward A.points A.upward
        (rowArcs s) →
      ∃ g : ℕ → ℕ, (A.boxRow s below).module.IsAdapted (Sum.map g id) ∧
        ∀ t ∈ Finset.Icc 1 (A.boxRow s below).points, IsStrandBelow (rowArcs s) f t (g t) := by
  rintro ⟨m, k, S, X, cX, d, hcX, h⟩ s below f hs hd hf hW
  unfold rowArcs at hW ⊢
  simp only [PartialProduct.boxRow] at hd hW ⊢
  cases hk : pieceKind s <;> simp only [hk] at hs hd hW ⊢
  · exact absurd rfl hs
  all_goals exact (hd.2.2.2 f hf).imp fun _ h => h.imp_right fun h => h hW

/-- The conditions may be stated on the lines alone. -/
theorem foldl_boxRow (w : List (List Elementary × List Bool)) :
    w.foldl (fun A r => A.boxRow r.1 r.2) PartialProduct.start =
      w.foldl (fun A r => A.addRow r.1 r.2) PartialProduct.start := by
  simp only [PartialProduct.boxRow_eq_addRow]

/-- **Every stage of a diagram is adapted to the one-manifold of the rows above it**: `f` pairs the
points of the line, and the two points of a pair are all that the line has of a set of points
closed under the strands of these rows. -/
theorem stage_strands :
    ∀ (D : MarkedSlicedDiagram) (j : ℕ), j ≤ D.word.length - 1 →
      ∃ f : ℕ → ℕ, StateSum.IsPairing D.word j f ∧
        (((D.word.zip D.dir.tail).take j).foldl (fun A r => A.boxRow r.1 r.2)
          PartialProduct.start).module.IsAdapted (Sum.map f id) := by
  intro D j hj
  rw [foldl_boxRow]
  have hlen := D.isRowDiagram.two_le
  obtain ⟨f, hf, h⟩ := (D.isAssembled (fun _ _ _ _ _ _ => positiveCrossing_isDABimodule) j
    (by omega)).paired
  exact ⟨f, h, hf.isAdapted_pairs fun _ => (D.isPartialOf j (by omega)).occupied⟩

/-! ### The circle -/

open KauffmanStateSanity (circle circleReverse)

/-- The type D structure of the maximum of the circle. -/
noncomputable abbrev circleTop : DAOperations 2 1 (maximumPoints 1 true ∅) 0 0 ∅ :=
  (maximum 0 0 ∅ 1 true).box DAOperations.empty

/-- The line below the maximum of the circle has one upward point. -/
theorem circleTop_upward : maximumPoints 1 true ∅ = {1} ∨ maximumPoints 1 true ∅ = {2} := by
  decide

/-- The complex of the circle closes up the maximum. -/
theorem circle_complex :
    circle.complex = (closeUp circleTop_upward circleTop).restrictToSquare := by
  rw [MarkedSlicedDiagram.complex, MarkedSlicedDiagram.vComplex]
  exact congrArg (fun x : (C : BigradedVComplex (1 / 2)) × (C.Gen → List Corner) =>
      x.1.restrictToSquare)
    (PartialProduct.close_eq circleTop_upward circleTop (fun _ => [])
      circle.partialProduct.defined (hlen := fun _ _ => rfl)
      (hd := circle.partialProduct.iterated))

theorem top_state (y : (maximum 0 0 ∅ 1 true).Gen) : y.1.1 = {1} := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 y.1.card
  have := y.2.2.1
  rw [ha, Finset.mem_singleton] at this
  rw [ha, ← this]

/-- The circle has one generator, of bidegree `(0, 0)`, choosing no corner. -/
theorem circle_gen :
    (Nonempty circle.complex.Gen ∧ Subsingleton circle.complex.Gen) ∧
      ∀ g : circle.complex.Gen, circle.complex.maslov g = 0 ∧ circle.complex.alexander g = 0 ∧
        circle.stateOfGen g = [] := by
  have hT : ∀ t : (terminalModule (maximumPoints 1 true ∅) circleTop_upward).Gen,
      ∀ y : (maximum 0 0 ∅ 1 true).Gen, t.1 = y.1 → t.1.1 = {1} :=
    fun t y h => (congrArg (fun s : IdemState 2 1 => s.1) h).trans (top_state y)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show Nonempty (closeUp circleTop_upward circleTop).Gen
    let y : (maximum 0 0 ∅ 1 true).Gen :=
      ⟨⟨{1}, by decide⟩, by refine ⟨⟨le_rfl, le_rfl⟩, by decide, ?_⟩; decide⟩
    exact ⟨⟨(⟨⟨{1}, by decide⟩, .inl rfl⟩, ⟨(y, ⟨∅, by decide⟩), Subtype.ext (by decide)⟩), rfl⟩⟩
  · show Subsingleton (closeUp circleTop_upward circleTop).Gen
    refine ⟨fun p q => Subtype.ext (Prod.ext (Subtype.ext (Subtype.ext ?_))
      (Subtype.ext (Prod.ext (Subtype.ext (Subtype.ext ?_)) ?_)))⟩
    · exact (hT _ _ p.2).trans (hT _ _ q.2).symm
    · exact (top_state _).trans (top_state _).symm
    · exact Subtype.ext ((Finset.card_eq_zero.1 p.1.2.1.2.card).trans
        (Finset.card_eq_zero.1 q.1.2.1.2.card).symm)
  · intro (g : (closeUp circleTop_upward circleTop).Gen)
    refine ⟨rfl, ?_, rfl⟩
    show (0 : ℚ) + (0 + 0) = 0
    norm_num

/-- The product for the circle is defined and its differential vanishes, as it lowers the
Maslov grading. -/
theorem circle_differential :
    circle.partialProduct.defined ∧ ∀ g h, circle.complex.coefficient g h = 0 := by
  refine ⟨circle.defined_partialProduct fun _ _ _ _ _ _ => positiveCrossing_isDABimodule,
    fun g h => Polynomial.ext fun n => by_contra fun hn => ?_⟩
  have hC := circle.isComplex_complex_of_crossing fun _ _ _ _ _ _ => positiveCrossing_isDABimodule
  have := (hC.2 g h n (by simpa using hn)).1
  rw [(circle_gen.2 g).1, (circle_gen.2 h).1] at this
  omega

/-! ### The curl -/

/-- The closure of `σ₁`, both strands upwards. -/
def curl : MarkedSlicedDiagram :=
  ⟨[[.max], [.id, .max, .id], [.crossPos, .id, .id], [.id, .min, .id], [.min]],
    [[], [true, false], [true, true, false, false], [true, true, false, false], [true, false], []],
    by decide, by decide, by decide⟩

/-- The states below the second maximum of the curl. -/
theorem second_max_states :
    ∀ y : IdemState 4 2, 2 ∈ y.1 → ¬ (2 - 1 ∈ y.1 ∧ 2 + 1 ∈ y.1) →
      (y.1.erase 2).image (mergeInterval 2) = {1} → y.1 = {1, 2} ∨ y.1 = {2, 3} := by
  decide +kernel

/-- The crossing of the curl leaves a preferred state only at the east corner. -/
theorem curl_crossing :
    ∀ (q : Corner) (y : IdemState 4 2), (y.1 = {1, 2} ∨ y.1 = {2, 3}) →
      Corner.Fits 1 y.1 q → IsPreferred 4 2 (q.lowerState 1 y.1) →
      q = .east ∧ y.1 = {2, 3} := by
  intro q y hy hf hp
  rcases hy with e | e <;> rw [e] at hf hp ⊢ <;> cases q <;>
    simp +decide [Corner.Fits, IsPreferred] at hf hp ⊢

/-- The curl has one generator; it chooses the corner east and has bidegree `(0, 0)`. -/
theorem curl_gen :
    Nonempty curl.complex.Gen ∧ Subsingleton curl.complex.Gen ∧
      ∀ g : curl.complex.Gen, curl.stateOfGen g = [.east] ∧
        curl.complex.maslov g = 0 ∧ curl.complex.alexander g = 0 := by
  let S₁ := maximumPoints 1 true ∅
  let X₁ := (maximum 0 0 ∅ 1 true).box DAOperations.empty
  let S₂ := maximumPoints 2 true S₁
  let X₂ := (maximum 2 1 S₁ 2 true).box X₁
  let S₃ := S₂.image (Equiv.swap 1 (1 + 1))
  let X₃ := (positiveCrossing 4 2 S₂ 1).box X₂
  have hS : minimumPoints 2 S₃ = {1} ∨ minimumPoints 2 S₃ = {2} := by decide
  let X₄ := (reducedMinimumOver 4 2 (minimumPoints 2 S₃) 2 S₃).box X₃
  have key : ∀ g : (closeUp hS X₄).Gen,
      g.1.1.1.1 = {1} ∧ g.1.2.1.1.1.1 = {1, 3} ∧
        (g.1.2.1.2.1.1.corner = .east ∧ g.1.2.1.2.1.1.upper.1 = {2, 3}) ∧
        g.1.2.1.2.1.2.1.1.1.1 = {2, 3} ∧ g.1.2.1.2.1.2.1.2.1.1.1.1 = {1} := by
    rintro ⟨⟨t, ⟨⟨z, ⟨⟨cr, ⟨⟨y₂, ⟨⟨y₁, u⟩, hu⟩⟩, h₂⟩⟩, h₃⟩⟩, h₄⟩⟩, ht⟩
    have e₁ : y₁.1.1 = {1} := top_state y₁
    have e₂ : (y₂.1.1.erase 2).image (mergeInterval 2) = {1} :=
      (congrArg (fun s : IdemState 2 1 => s.1) h₂).trans e₁
    have hy := second_max_states y₂.1 y₂.2.2.1 y₂.2.2.2 e₂
    have e₃ : cr.upper = y₂.1 := h₃
    have e₄ : z.1 = cr.lower := h₄
    have hz : IsPreferred 4 2 (cr.corner.lowerState 1 cr.upper.1) := by
      have := z.2
      rwa [e₄] at this
    obtain ⟨hq, hy'⟩ := curl_crossing cr.corner cr.upper (e₃ ▸ hy) cr.2.2 hz
    have hz' : z.1.1 = {1, 3} := by
      rw [e₄]
      show cr.corner.lowerState 1 cr.upper.1 = _
      rw [hq, hy']
      decide
    have hzz : z.1 = ⟨{1, 3}, by decide⟩ := Subtype.ext hz'
    refine ⟨?_, hz', ⟨hq, hy'⟩, e₃ ▸ hy', e₁⟩
    refine (congrArg (fun s : IdemState 2 1 => s.1) ht).trans ?_
    show (belowMinimum (c := 2) z.1 z.2).1 = _
    show (z.1.1.erase (if 2 + 1 ∈ z.1.1 then 2 + 1 else 2 - 1)).image (mergeInterval 2) = _
    rw [hz']
    decide
  refine ⟨?_, ?_, ?_⟩
  · show Nonempty (closeUp hS X₄).Gen
    let y₁ : (maximum 0 0 ∅ 1 true).Gen :=
      ⟨⟨{1}, by decide⟩, by refine ⟨⟨le_rfl, le_rfl⟩, by decide, ?_⟩; decide⟩
    let x₁ : X₁.Gen := ⟨(y₁, ⟨∅, by decide⟩), Subtype.ext (by decide)⟩
    let y₂ : (maximum 2 1 S₁ 2 true).Gen :=
      ⟨⟨{2, 3}, by decide⟩, by refine ⟨⟨by omega, by omega⟩, by decide, ?_⟩; decide⟩
    let x₂ : X₂.Gen := ⟨(y₂, x₁), Subtype.ext (by decide)⟩
    let cr : CrossingState 4 2 1 :=
      ⟨(.east, ⟨{2, 3}, by decide⟩), by decide, by simp +decide [Corner.Fits]⟩
    let x₃ : X₃.Gen := ⟨(cr, x₂), rfl⟩
    let z : (reducedMinimumOver 4 2 (minimumPoints 2 S₃) 2 S₃).Gen :=
      ⟨⟨{1, 3}, by decide⟩, by simp +decide [IsPreferred]⟩
    let x₄ : X₄.Gen := ⟨(z, x₃), Subtype.ext (by decide)⟩
    exact ⟨⟨(⟨⟨{1}, by decide⟩, .inl rfl⟩, x₄),
      Subtype.ext (show ({1} : Finset ℕ) = (belowMinimum z.1 z.2).1 by decide)⟩⟩
  · show Subsingleton (closeUp hS X₄).Gen
    refine ⟨fun p q => ?_⟩
    obtain ⟨p₁, p₂, ⟨p₃, p₃'⟩, p₄, p₅⟩ := key p
    obtain ⟨q₁, q₂, ⟨q₃, q₃'⟩, q₄, q₅⟩ := key q
    refine Subtype.ext (Prod.ext (Subtype.ext (Subtype.ext (p₁.trans q₁.symm))) ?_)
    refine Subtype.ext (Prod.ext (Subtype.ext (Subtype.ext (p₂.trans q₂.symm))) ?_)
    refine Subtype.ext (Prod.ext
      (Subtype.ext (Prod.ext (p₃.trans q₃.symm) (Subtype.ext (p₃'.trans q₃'.symm)))) ?_)
    refine Subtype.ext (Prod.ext (Subtype.ext (Subtype.ext (p₄.trans q₄.symm))) ?_)
    refine Subtype.ext (Prod.ext (Subtype.ext (Subtype.ext (p₅.trans q₅.symm))) ?_)
    exact Subtype.ext ((Finset.card_eq_zero.1 p.1.2.1.2.1.2.1.2.1.2.card).trans
      (Finset.card_eq_zero.1 q.1.2.1.2.1.2.1.2.1.2.card).symm)
  · intro (g : (closeUp hS X₄).Gen)
    obtain ⟨ht, -, ⟨hq, -⟩, -, -⟩ := key g
    refine ⟨congrArg (fun c => [c]) hq, ?_, ?_⟩
    · show 0 + (0 + (g.1.2.1.2.1.1.corner.maslov _ 1 + (0 + (0 + 0)))) = (0 : ℤ)
      rw [hq]
      decide
    · show (0 : ℚ) + (0 + (g.1.2.1.2.1.1.corner.alexander _ 1 + (0 + (0 + 0)))) = 0
      rw [hq]
      decide +kernel

/-- The basis elements of the curl choose a corner. -/
theorem curl_corner :
    ∀ D : MarkedSlicedDiagram,
      D.word = [[.max], [.id, .max, .id], [.crossPos, .id, .id], [.id, .min, .id], [.min]] →
      D.dir = [[], [true, false], [true, true, false, false], [true, true, false, false],
        [true, false], []] →
      ∀ g : D.complex.Gen, D.stateOfGen g ≠ [] := by
  rintro ⟨w, o, _, _, _⟩ rfl rfl g h
  exact absurd ((curl_gen.2.2 g).1.symm.trans h) (by decide)

/-- The curl has no state with the corner south at its crossing: the loop's region lies east. -/
theorem curl_not_south :
    ∀ D : MarkedSlicedDiagram,
      D.word = [[.max], [.id, .max, .id], [.crossPos, .id, .id], [.id, .min, .id], [.min]] →
      D.dir = [[], [true, false], [true, true, false, false], [true, true, false, false],
        [true, false], []] →
      ∀ g : D.complex.Gen, D.stateOfGen g ≠ [.south] := by
  rintro ⟨w, o, _, _, _⟩ rfl rfl g h
  exact absurd ((curl_gen.2.2 g).1.symm.trans h) (by decide)

/-! ### The trefoils -/

open KauffmanStateSanity (trefoil trefoilNeg)

set_option maxHeartbeats 800000 in
/-- In the closure of `σ₁³` the corners east, north, north make a basis element. -/
theorem trefoil_gen :
    ∃ g : trefoil.complex.Gen, trefoil.stateOfGen g = [.east, .north, .north] ∧
      trefoil.complex.maslov g = -2 ∧ trefoil.complex.alexander g = -1 := by
  let S₁ := maximumPoints 1 true ∅
  let X₁ := (maximum 0 0 ∅ 1 true).box DAOperations.empty
  let S₂ := maximumPoints 2 true S₁
  let X₂ := (maximum 2 1 S₁ 2 true).box X₁
  let S₃ := S₂.image (Equiv.swap 1 (1 + 1))
  let X₃ := (positiveCrossing 4 2 S₂ 1).box X₂
  let S₄ := S₃.image (Equiv.swap 1 (1 + 1))
  let X₄ := (positiveCrossing 4 2 S₃ 1).box X₃
  let S₅ := S₄.image (Equiv.swap 1 (1 + 1))
  let X₅ := (positiveCrossing 4 2 S₄ 1).box X₄
  have hS : minimumPoints 2 S₅ = {1} ∨ minimumPoints 2 S₅ = {2} := by decide
  let X₆ := (reducedMinimumOver 4 2 (minimumPoints 2 S₅) 2 S₅).box X₅
  let y₁ : (maximum 0 0 ∅ 1 true).Gen :=
    ⟨⟨{1}, by decide⟩, by refine ⟨⟨le_rfl, le_rfl⟩, by decide, ?_⟩; decide⟩
  let x₁ : X₁.Gen := ⟨(y₁, ⟨∅, by decide⟩), Subtype.ext (by decide)⟩
  let y₂ : (maximum 2 1 S₁ 2 true).Gen :=
    ⟨⟨{2, 3}, by decide⟩, by refine ⟨⟨by omega, by omega⟩, by decide, ?_⟩; decide⟩
  let x₂ : X₂.Gen := ⟨(y₂, x₁), Subtype.ext (by decide)⟩
  let east : CrossingState 4 2 1 :=
    ⟨(.east, ⟨{2, 3}, by decide⟩), by decide, by simp +decide [Corner.Fits]⟩
  let north : CrossingState 4 2 1 :=
    ⟨(.north, ⟨{1, 3}, by decide⟩), by decide, by simp +decide [Corner.Fits]⟩
  let x₃ : X₃.Gen := ⟨(east, x₂), rfl⟩
  let x₄ : X₄.Gen := ⟨(north, x₃), Subtype.ext (by decide)⟩
  let x₅ : X₅.Gen := ⟨(north, x₄), Subtype.ext (by decide)⟩
  let z : (reducedMinimumOver 4 2 (minimumPoints 2 S₅) 2 S₅).Gen :=
    ⟨⟨{1, 3}, by decide⟩, by simp +decide [IsPreferred]⟩
  let x₆ : X₆.Gen := ⟨(z, x₅), Subtype.ext (by decide)⟩
  let g : (closeUp hS X₆).Gen := ⟨(⟨⟨{1}, by decide⟩, .inl rfl⟩, x₆),
    Subtype.ext (show ({1} : Finset ℕ) = (belowMinimum z.1 z.2).1 by decide)⟩
  refine ⟨g, rfl, ?_, ?_⟩
  · show 0 + (0 +
      ((positiveCrossing 4 2 S₄ 1).maslov north + ((positiveCrossing 4 2 S₃ 1).maslov north +
        ((positiveCrossing 4 2 S₂ 1).maslov east + (0 + (0 + 0)))))) = (-2 : ℤ)
    decide
  · show (0 : ℚ) + (0 +
      ((positiveCrossing 4 2 S₄ 1).alexander north + ((positiveCrossing 4 2 S₃ 1).alexander north +
        ((positiveCrossing 4 2 S₂ 1).alexander east + (0 + (0 + 0)))))) = -1
    decide +kernel

set_option maxHeartbeats 800000 in
/-- In its mirror image the same corners have the opposite bidegree. -/
theorem trefoilNeg_gen :
    ∃ g : trefoilNeg.complex.Gen, trefoilNeg.stateOfGen g = [.east, .north, .north] ∧
      trefoilNeg.complex.maslov g = 2 ∧ trefoilNeg.complex.alexander g = 1 := by
  let S₁ := maximumPoints 1 true ∅
  let X₁ := (maximum 0 0 ∅ 1 true).box DAOperations.empty
  let S₂ := maximumPoints 2 true S₁
  let X₂ := (maximum 2 1 S₁ 2 true).box X₁
  let S₃ := S₂.image (Equiv.swap 1 (1 + 1))
  let X₃ := (negativeCrossing 4 2 S₂ 1).box X₂
  let S₄ := S₃.image (Equiv.swap 1 (1 + 1))
  let X₄ := (negativeCrossing 4 2 S₃ 1).box X₃
  let S₅ := S₄.image (Equiv.swap 1 (1 + 1))
  let X₅ := (negativeCrossing 4 2 S₄ 1).box X₄
  have hS : minimumPoints 2 S₅ = {1} ∨ minimumPoints 2 S₅ = {2} := by decide
  let X₆ := (reducedMinimumOver 4 2 (minimumPoints 2 S₅) 2 S₅).box X₅
  let y₁ : (maximum 0 0 ∅ 1 true).Gen :=
    ⟨⟨{1}, by decide⟩, by refine ⟨⟨le_rfl, le_rfl⟩, by decide, ?_⟩; decide⟩
  let x₁ : X₁.Gen := ⟨(y₁, ⟨∅, by decide⟩), Subtype.ext (by decide)⟩
  let y₂ : (maximum 2 1 S₁ 2 true).Gen :=
    ⟨⟨{2, 3}, by decide⟩, by refine ⟨⟨by omega, by omega⟩, by decide, ?_⟩; decide⟩
  let x₂ : X₂.Gen := ⟨(y₂, x₁), Subtype.ext (by decide)⟩
  let east : CrossingState 4 2 1 :=
    ⟨(.east, ⟨{2, 3}, by decide⟩), by decide, by simp +decide [Corner.Fits]⟩
  let north : CrossingState 4 2 1 :=
    ⟨(.north, ⟨{1, 3}, by decide⟩), by decide, by simp +decide [Corner.Fits]⟩
  let x₃ : X₃.Gen := ⟨(east, x₂), rfl⟩
  let x₄ : X₄.Gen := ⟨(north, x₃), Subtype.ext (by decide)⟩
  let x₅ : X₅.Gen := ⟨(north, x₄), Subtype.ext (by decide)⟩
  let z : (reducedMinimumOver 4 2 (minimumPoints 2 S₅) 2 S₅).Gen :=
    ⟨⟨{1, 3}, by decide⟩, by simp +decide [IsPreferred]⟩
  let x₆ : X₆.Gen := ⟨(z, x₅), Subtype.ext (by decide)⟩
  let g : (closeUp hS X₆).Gen := ⟨(⟨⟨{1}, by decide⟩, .inl rfl⟩, x₆),
    Subtype.ext (show ({1} : Finset ℕ) = (belowMinimum z.1 z.2).1 by decide)⟩
  refine ⟨g, rfl, ?_, ?_⟩
  · show 0 + (0 +
      ((negativeCrossing 4 2 S₄ 1).maslov north + ((negativeCrossing 4 2 S₃ 1).maslov north +
        ((negativeCrossing 4 2 S₂ 1).maslov east + (0 + (0 + 0)))))) = (2 : ℤ)
    decide
  · show (0 : ℚ) + (0 +
      ((negativeCrossing 4 2 S₄ 1).alexander north + ((negativeCrossing 4 2 S₃ 1).alexander north +
        ((negativeCrossing 4 2 S₂ 1).alexander east + (0 + (0 + 0)))))) = 1
    decide +kernel

/-- A basis element of the trefoil reads off as a Kauffman state, in the sense of regions, and
its bidegree is the sum of the local gradings of that state. -/
theorem trefoil_gen_isKauffmanState :
    ∃ g : trefoil.complex.Gen, trefoil.IsKauffmanState (trefoil.stateOfGen g) ∧
      trefoil.complex.maslov g = trefoil.stateMaslov (trefoil.stateOfGen g) ∧
      trefoil.complex.alexander g = trefoil.stateAlexander (trefoil.stateOfGen g) := by
  obtain ⟨g, hq, hm, ha⟩ := trefoil_gen
  refine ⟨g, ?_, ?_, ?_⟩
  · exact (KauffmanStateSanity.isKauffmanState_iff _).2 (.inl hq)
  · rw [hm, hq]
    exact KauffmanStateSanity.grading_values.1.symm
  · rw [ha, hq]
    simp [KauffmanStateSanity.grading_values]

/-- The Alexander grading of the type D structure counts. -/
theorem exists_alexander_one :
    ∃ (X : DAOperations 2 1 {2} 0 0 ∅) (p : (closeUp TerminalSanity.rightUp X).Gen),
      (closeUp TerminalSanity.rightUp X).alexander p = 1 :=
  ⟨arrowD, first, closeUp_gradings.2.1⟩

/-- A basis element without arrows out of it is a cycle. -/
theorem no_arrow_out :
    ∀ (X : DAOperations 2 1 {2} 0 0 ∅) (p : (closeUp TerminalSanity.rightUp X).Gen),
      (∀ z, X.op p.1.2 [] z = 0) →
        ∀ q, (closeUp TerminalSanity.rightUp X).coefficient p q = 0 := by
  intro X p h q
  change (terminalModule {2} TerminalSanity.rightUp).actOn p.1.1 (X.op p.1.2 [] q.1.2) q.1.1 = 0
  rw [h, map_zero, Finsupp.zero_apply]

/-- The corner lists of the basis elements of any diagram are exactly its Kauffman states, each
once, and the product is defined. -/
theorem stateOfGen_kauffman (D : MarkedSlicedDiagram) :
    D.partialProduct.defined ∧ Function.Injective D.stateOfGen ∧
      (∀ g, D.IsKauffmanState (D.stateOfGen g)) ∧
      ∀ q, D.IsKauffmanState q → ∃ g, D.stateOfGen g = q := by
  have h := D.bijOn_stateOfGen
  exact ⟨D.defined_partialProduct fun _ _ _ _ _ _ => positiveCrossing_isDABimodule,
    Set.injOn_univ.1 h.injOn, fun g => h.mapsTo (Set.mem_univ g),
    fun q hq => (h.surjOn hq).imp fun _ hg => hg.2⟩

/-- The product of every diagram is a defined type D structure on a line of two points, one of
them upward, and one occupied interval: the case in which closing up does not fall back. -/
theorem partialProduct_laws :
    ∀ D : MarkedSlicedDiagram, D.partialProduct.defined ∧ D.partialProduct.module.IsDABimodule ∧
      D.partialProduct.points = 2 ∧ D.partialProduct.occupied = 1 ∧
      (D.partialProduct.upward = {1} ∨ D.partialProduct.upward = {2}) := by
  intro D
  have hlen := D.isRowDiagram.two_le
  rw [D.partialProduct_eq_productUpTo]
  have h := D.isAssembled (fun _ _ _ _ _ _ => positiveCrossing_isDABimodule) (D.word.length - 1)
    (by omega)
  exact ⟨h.defined, h.bimodule, D.productUpTo_last.1, D.productUpTo_last.2,
    D.upward_productUpTo_last⟩

/-- **Every stage** of the product of a diagram is a type D structure that is defined, on a line
with twice as many points as occupied intervals, and each generator chooses one corner for each
crossing passed. -/
theorem stage_laws :
    ∀ (D : MarkedSlicedDiagram) (j : ℕ), j ≤ D.word.length - 1 →
      let A := ((D.word.zip D.dir.tail).take j).foldl (fun A r => A.boxRow r.1 r.2)
        PartialProduct.start
      A.defined ∧ A.module.IsDABimodule ∧ 2 * A.occupied = A.points ∧
        A.upward ⊆ Finset.Icc 1 A.points ∧
        ∀ g, (A.corners g).length =
          ((List.range j).filter fun i => (pieceKind (Sliced.layer D.word i)).isCross).length := by
  intro D j hj
  rw [foldl_boxRow]
  have hlen := D.isRowDiagram.two_le
  have h := D.isAssembled (fun _ _ _ _ _ _ => positiveCrossing_isDABimodule) j (by omega)
  obtain ⟨τ, hτ, -⟩ := D.isTracked_productUpTo j (by omega)
  exact ⟨h.defined, h.bimodule, (D.isPartialOf j (by omega)).occupied, h.subset,
    fun g => (hτ g).1.length⟩

/-- The states of the product above the marked minimum, and both ends of all its outputs, lie in
the subalgebra of states without an outer interval. -/
theorem partialProduct_outputs_inner :
    ∀ D : MarkedSlicedDiagram,
      (∀ g, 0 ∉ (D.partialProduct.module.left g).1 ∧
          D.partialProduct.points ∉ (D.partialProduct.module.left g).1) ∧
        ∀ g as h b, coeff (D.partialProduct.module.op g as h) b ≠ 0 →
          (0 ∉ b.left.1 ∧ D.partialProduct.points ∉ b.left.1) ∧
            (0 ∉ b.right.1 ∧ D.partialProduct.points ∉ b.right.1) := by
  intro D
  have havoid : AvoidsOuter D.partialProduct := by
    rw [D.partialProduct_eq_foldl_pieces]
    exact avoidsOuter_foldl D.pieces
  refine ⟨havoid, fun g as h b hb => ?_⟩
  obtain ⟨e₁, e₂⟩ := (partialProduct_laws D).2.1.outgoing g as h b hb
  exact ⟨e₁ ▸ havoid g, e₂ ▸ havoid h⟩

/-- Every coefficient over `F[v]` is even, so the complex over `F[v ^ 2]` gives it back, and both
are complexes. -/
theorem complex_even :
    ∀ D : MarkedSlicedDiagram, D.complex.IsComplex ∧ D.vComplex.IsComplex ∧
      ∀ g h, Polynomial.expand (ZMod 2) 2 (D.complex.coefficient g h) =
        D.vComplex.coefficient g h := by
  intro D
  exact ⟨D.isComplex_complex_of_crossing fun _ _ _ _ _ _ => positiveCrossing_isDABimodule,
    D.vComplex_isComplex_and_expand fun _ _ _ _ _ _ => positiveCrossing_isDABimodule⟩

/-- **The differential over `F[v]` has bidegree `(-1, 0)`** for `v` in Maslov degree zero and
Alexander degree one half: a term `v ^ n h` of the differential of `g` has the Maslov grading of
`g` less one and the Alexander grading of `g`.  It squares to zero. -/
theorem vComplex_homogeneous :
    ∀ D : MarkedSlicedDiagram,
      (∀ (g h : D.vComplex.Gen) (n : ℕ), (D.vComplex.coefficient g h).coeff n ≠ 0 →
        D.vComplex.maslov h = D.vComplex.maslov g - 1 ∧
          D.vComplex.alexander h + n * (1 / 2) = D.vComplex.alexander g) ∧
      ∀ g k : D.vComplex.Gen, ∑ h, D.vComplex.coefficient g h * D.vComplex.coefficient h k = 0 :=
  fun D => (complex_even D).2.1.symm

/-- The default of closing up is used by no diagram: the product lies on a line of two points, one
upward, with one occupied interval, and the complex over `F[v]` is its closing up. -/
theorem vComplex_eq_closeUp :
    ∀ D : MarkedSlicedDiagram, ∃ (S : Finset ℕ) (hS : S = {1} ∨ S = {2})
      (X : DAOperations 2 1 S 0 0 ∅) (c : X.Gen → List Corner) (d : Prop) (l t : _),
      D.partialProduct = ⟨2, 1, S, X, c, d, l, t⟩ ∧ D.vComplex = closeUp hS X := by
  intro D
  obtain ⟨-, -, hm, hk, hS⟩ := partialProduct_laws D
  unfold MarkedSlicedDiagram.vComplex
  generalize D.partialProduct = A at hm hk hS
  obtain ⟨m, k, S, X, c, d, l, t⟩ := A
  dsimp only at hm hk hS
  subst hm hk
  exact ⟨S, hS, X, c, d, l, t, rfl, by rw [PartialProduct.close_eq hS]⟩

/-- The type D structure of the maximum of the circle: `δ¹` of its generator is `C_1 U_2`
times the generator. -/
theorem circleTop_op :
    ∀ p q : circleTop.Gen, circleTop.op p [] q =
      genC 1 * (idempotent (circleTop.left p) * varU 2) :=
  maximum_box_empty_op true

/-- **The trefoil as a plat**: three basis elements, and one arrow, with coefficient the variable
of Alexander degree one. -/
theorem platTrefoil_complex :
    ∃ a b c : PlatTrefoil.diagram.complex.Gen,
      (∀ g, g = a ∨ g = b ∨ g = c) ∧
      PlatTrefoil.diagram.complex.maslov a = 0 ∧ PlatTrefoil.diagram.complex.alexander a = 1 ∧
      PlatTrefoil.diagram.complex.maslov c = -2 ∧ PlatTrefoil.diagram.complex.alexander c = -1 ∧
      PlatTrefoil.diagram.complex.coefficient b c = Polynomial.X ∧
      (∀ g, PlatTrefoil.diagram.complex.coefficient a g = 0) ∧
      ∀ g, PlatTrefoil.diagram.complex.coefficient c g = 0 := by
  classical
  obtain ⟨a, b, c, hall, ⟨-, ma, aa⟩, -, ⟨-, mc, ac⟩, ha, hb, hc⟩ := PlatTrefoil.complex_values
  exact ⟨a, b, c, hall, ma, aa, mc, ac, by rw [hb, if_pos rfl], ha, hc⟩

/-- **The complex over `F[v]` of the trefoil plat**: its three Kauffman states in bidegrees
`(0, 1)`, `(-1, 0)` and `(-2, -1)`, and one arrow, from the second to the third with coefficient
`v ^ 2`. -/
theorem platTrefoil_vComplex :
    ∃ a b c : PlatTrefoil.diagram.vComplex.Gen,
      (∀ g, g = a ∨ g = b ∨ g = c) ∧
      (PlatTrefoil.diagram.stateOfGen a = [.west, .north, .north] ∧
        PlatTrefoil.diagram.vComplex.maslov a = 0 ∧
        PlatTrefoil.diagram.vComplex.alexander a = 1) ∧
      (PlatTrefoil.diagram.stateOfGen b = [.south, .west, .north] ∧
        PlatTrefoil.diagram.vComplex.maslov b = -1 ∧
        PlatTrefoil.diagram.vComplex.alexander b = 0) ∧
      (PlatTrefoil.diagram.stateOfGen c = [.south, .south, .west] ∧
        PlatTrefoil.diagram.vComplex.maslov c = -2 ∧
        PlatTrefoil.diagram.vComplex.alexander c = -1) ∧
      PlatTrefoil.diagram.vComplex.coefficient b c = Polynomial.X ^ 2 ∧
      ∀ g h, PlatTrefoil.diagram.vComplex.coefficient g h ≠ 0 → g = b ∧ h = c := by
  obtain ⟨a, b, c, hall, ha, hb, hc, da, db, dc⟩ := PlatTrefoil.complex_values
  have he := (complex_even PlatTrefoil.diagram).2.2
  refine ⟨a, b, c, hall, ha, hb, hc, ?_, fun g h hne => ?_⟩
  · refine (he b c).symm.trans ?_
    rw [db, if_pos rfl, Polynomial.expand_X]
  · have hne' : PlatTrefoil.diagram.complex.coefficient g h ≠ 0 := fun e =>
      hne ((he g h).symm.trans (by rw [e, map_zero]))
    rcases hall g with e | e | e <;> rw [e] at hne' ⊢
    · exact absurd (da h) hne'
    · exact ⟨rfl, by_contra fun hh => hne' ((db h).trans (if_neg hh))⟩
    · exact absurd (dc h) hne'

/-- The product above the marked minimum of the trefoil plat lies on a line whose two points run
down and up. -/
theorem platTrefoil_line :
    PlatTrefoil.diagram.partialProduct.points = 2 ∧
      PlatTrefoil.diagram.partialProduct.occupied = 1 ∧
      PlatTrefoil.diagram.partialProduct.upward = {2} := by
  obtain ⟨P, hl, ht, h⟩ := PlatTrefoil.exists_partialProduct_eq
  rw [h]
  exact ⟨rfl, rfl, show minimumPoints 1 PlatTrefoil.points₃ = {2} by decide⟩

/-- The upper diagram of two maxima and the first crossing of the trefoil plat. -/
noncomputable abbrev upperTrefoil : PartialProduct :=
  ((PlatTrefoil.diagram.word.zip PlatTrefoil.diagram.dir.tail).take 3).foldl
    (fun A r => A.boxRow r.1 r.2) PartialProduct.start

/-- **The three upper Kauffman states** of two maxima and a crossing of their inner strands:
south with the outer two of the three inner intervals occupied, west with the right two, east with
the left two. -/
theorem upperTrefoil_states :
    ∃ a b c : upperTrefoil.module.Gen,
      (∀ g, g = a ∨ g = b ∨ g = c) ∧
      (upperTrefoil.corners a = [.south] ∧ (upperTrefoil.module.left a).1 = {1, 3}) ∧
      (upperTrefoil.corners b = [.west] ∧ (upperTrefoil.module.left b).1 = {2, 3}) ∧
      (upperTrefoil.corners c = [.east] ∧ (upperTrefoil.module.left c).1 = {1, 2}) := by
  let east : CrossingState 4 2 2 :=
    ⟨(.east, PlatTrefoil.state₁₃), by decide, by simp +decide [Corner.Fits]⟩
  let mk : ∀ cr : CrossingState 4 2 2, cr.upper = PlatTrefoil.state₁₃ → PlatTrefoil.level₁.Gen :=
    fun cr h => ⟨(cr, PlatTrefoil.top), h⟩
  refine ⟨mk PlatTrefoil.south rfl, mk PlatTrefoil.west rfl, mk east rfl,
    fun (g : PlatTrefoil.level₁.Gen) => ?_, ⟨rfl, by decide⟩, ⟨rfl, by decide⟩, rfl, by decide⟩
  obtain ⟨⟨cr, ⟨⟨y, ⟨⟨y₁, u⟩, hu⟩⟩, hy⟩⟩, hcr⟩ := g
  have e₁ : y₁.1.1 = {1} := top_state y₁
  have ey : y.1.1 = {1, 3} := PlatTrefoil.maxima_state y.1 y.2.2.1 y.2.2.2
    ((congrArg (fun s : IdemState 2 1 => s.1) hy).trans e₁)
  have eu : cr.upper.1 = {1, 3} := (congrArg (fun s : IdemState 4 2 => s.1) hcr).trans ey
  have hfit : cr.corner.Fits 2 {1, 3} := eu ▸ cr.2.2
  have htop : ∀ x : PlatTrefoil.caps.Gen, x = PlatTrefoil.top := by
    rintro ⟨⟨z, ⟨⟨z₁, v⟩, hv⟩⟩, hz⟩
    have f₁ : z₁.1.1 = {1} := top_state z₁
    have fz : z.1.1 = {1, 3} := PlatTrefoil.maxima_state z.1 z.2.2.1 z.2.2.2
      ((congrArg (fun s : IdemState 2 1 => s.1) hz).trans f₁)
    exact Subtype.ext (Prod.ext (Subtype.ext (Subtype.ext fz))
      (Subtype.ext (Prod.ext (Subtype.ext (Subtype.ext f₁))
        (Subtype.ext (Finset.card_eq_zero.1 v.card)))))
  have key : ∀ q : Corner, q.Fits 2 {1, 3} → q = .south ∨ q = .west ∨ q = .east := by
    intro q hq
    cases q <;> simp +decide [Corner.Fits] at hq ⊢
  rcases key cr.corner hfit with e | e | e
  · exact .inl (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext e (Subtype.ext eu))) (htop _)))
  · exact .inr (.inl (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext e (Subtype.ext eu))) (htop _))))
  · exact .inr (.inr (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext e (Subtype.ext eu))) (htop _))))

/-- **The generators of every stage are the upper Kauffman states**: a generator gives states of
the lines above and corners that fit row by row, is determined by them, and every such choice
comes from a generator with the same corners and the same state of the last line. -/
theorem stage_upper_states :
    ∀ (D : MarkedSlicedDiagram) (j : ℕ), j ≤ D.word.length →
      let A := ((D.word.zip D.dir.tail).take j).foldl (fun A r => A.boxRow r.1 r.2)
        PartialProduct.start
      ∃ τ : A.module.Gen → ℕ → Finset ℕ,
        (∀ g, D.IsFamily j (A.corners g) (τ g) ∧ τ g j = (A.module.left g).1) ∧
        Function.Injective (fun g => (τ g, A.corners g)) ∧
        ∀ q x, D.IsFamily j q x → ∃ g, A.corners g = q ∧ (A.module.left g).1 = x j := by
  intro D j hj
  rw [foldl_boxRow]
  obtain ⟨τ, hτ, hinj, hsurj, -⟩ := D.isTracked_productUpTo j hj
  refine ⟨τ, fun g => ⟨(hτ g).1, (hτ g).2.1⟩, hinj, fun q x hx => ?_⟩
  obtain ⟨g, hg, hgx⟩ := hsurj q x hx
  exact ⟨g, hg, (hτ g).2.1.symm.trans (hgx j le_rfl)⟩

/-- Two far crossings next to each other may change their heights without changing the product up
to equivalence. -/
theorem far_crossings_commute (D : MarkedSlicedDiagram) {before after : List Piece}
    {p q : Bool} {c d : ℕ} (hd : c + 2 ≤ d)
    (hw : D.pieces = before ++ [Piece.crossing p c, Piece.crossing q d] ++ after)
    (hfit : ∀ l, lineAfter before [] = some l →
      lineAfter [Piece.crossing q d, Piece.crossing p c] l ≠ none) :
    PartialProduct.EquivalentAlong (pairingBelow D.pieces id) D.partialProduct
      ((before ++ [Piece.crossing q d, Piece.crossing p c] ++ after).foldl
        PartialProduct.addPiece PartialProduct.start) :=
  D.partialProduct_crossings_far hd hw hfit

/-- The product for the circle is the source's type D structure of a maximum without incoming
strands: two points, the left one upward, one occupied interval, no corners, and `δ¹` of the
generator `C_1 U_2` times it. -/
theorem circle_product :
    circle.partialProduct.points = 2 ∧ circle.partialProduct.occupied = 1 ∧
      circle.partialProduct.upward = {1} ∧
      (∀ g, circle.partialProduct.corners g = []) ∧
      ∀ p q : circle.partialProduct.module.Gen, circle.partialProduct.module.op p [] q =
        genC 1 * (idempotent (circle.partialProduct.module.left p) * varU 2) :=
  ⟨rfl, rfl, by decide, fun _ => rfl, circleTop_op⟩

/-- Run through in the other sense, the circle has the right one of its two points upward. -/
theorem circleReverse_line :
    circleReverse.partialProduct.points = 2 ∧ circleReverse.partialProduct.occupied = 1 ∧
      circleReverse.partialProduct.upward = {2} :=
  ⟨rfl, rfl, by decide⟩

/-! ### The marked minimum -/

/-- The operations of a differential module at `v = 1` are those of the tests of the terminal
module, with the gradings of the module. -/
theorem atOne_eq {S : Finset ℕ} (T : DifferentialModule 2 1 S) [Fintype T.Gen] :
    T.atOne = TerminalSanity.atOne T T.maslov T.alexander := by
  unfold DifferentialModule.atOne TerminalSanity.atOne
  congr 1
  funext x as y
  match as with
  | [] | [_] => rfl
  | _ :: _ :: _ => simp [DifferentialModule.op]

open TerminalSanity (genX genY l1 r1 u1 u2 c2 rightUp atZero) in
/-- The module of a marked minimum has the products of p.96: `X L_1 = Y`, `Y R_1 = X` and
`X U_1 = X`, while `U_2` and `C_2` act by zero. -/
theorem terminal_products :
    (terminalModule {2} rightUp).atOne.op genX [l1] genY = 1 ∧
      (terminalModule {2} rightUp).atOne.op genY [r1] genX = 1 ∧
      (terminalModule {2} rightUp).atOne.op genX [u1] genX = 1 ∧
      (∀ y, (terminalModule {2} rightUp).atOne.op genX [u2] y = 0) ∧
      ∀ y, (terminalModule {2} rightUp).atOne.op genX [c2] y = 0 := by
  obtain ⟨h₁, h₂, h₃, -⟩ := TerminalSanity.specialisations
  obtain ⟨h₄, h₅, -⟩ := TerminalSanity.act_zero
  refine ⟨?_, ?_, ?_, fun y => ?_, fun y => ?_⟩
  · exact (congrArg (· • (1 : SliceAlgebra 0 0 ∅)) h₁).trans (one_smul _ _)
  · exact (congrArg (· • (1 : SliceAlgebra 0 0 ∅)) h₂).trans (one_smul _ _)
  · exact (congrArg (· • (1 : SliceAlgebra 0 0 ∅)) h₃).trans (one_smul _ _)
  · change Polynomial.eval 1 ((terminalModule {2} rightUp).act genX u2 y) • _ = _
    rw [h₄, Finsupp.zero_apply, Polynomial.eval_zero, zero_smul]
  · change Polynomial.eval 1 ((terminalModule {2} rightUp).act genX c2 y) • _ = _
    rw [h₅, Finsupp.zero_apply, Polynomial.eval_zero, zero_smul]

/-- Values of the coefficients in `F[v]` pass through the product with a type D structure. -/
theorem extend_value {m k : ℕ} {S : Finset ℕ} (T : DifferentialModule m k S)
    (φ : Polynomial (ZMod 2) →+ ZMod 2) (x y : T.Gen) (u : SliceAlgebra m k S) :
    extend (fun a => φ (T.act x a y) • (1 : SliceAlgebra 0 0 ∅)) u = φ (T.actOn x u y) • 1 := by
  induction u using SliceAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv, Finsupp.add_apply, add_smul]
  | single a r =>
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) r with rfl | rfl
    · simp
    · rw [one_smul, extend_basisElem, DifferentialModule.actOn_basisElem]

/-- The product with the terminal module is the complex over `F[v]` at `v = 1`. -/
theorem terminal_box_op {S : Finset ℕ} (hS : S = {1} ∨ S = {2}) (X : DAOperations 2 1 S 0 0 ∅)
    (p q : (closeUp hS X).Gen) :
    ((terminalModule S hS).atOne.box X).op p [] q =
      ((closeUp hS X).coefficient p q).eval 1 • 1 :=
  (box_op_nil_of_single (X := (terminalModule S hS).atOne) p q fun l hl => by
    match l, hl with
    | [], _ | _ :: _ :: _, _ =>
      exact (congrArg (· • _) Polynomial.eval_zero).trans (zero_smul _ _)).trans
  (extend_value (terminalModule S hS) (Polynomial.evalRingHom 1).toAddMonoidHom _ _ _)

/-- The terminal module is bounded, so its product with every type D structure can be taken. -/
theorem terminal_isBoxDefined {S : Finset ℕ} (hS : S = {1} ∨ S = {2})
    (X : DAOperations 2 1 S 0 0 ∅) : (terminalModule S hS).atOne.IsBoxDefined X := by
  refine fun p as => ⟨2, fun bs hbs z _ x' => ?_⟩
  match bs, hbs with
  | _ :: _ :: _, _ => exact (congrArg (· • _) Polynomial.eval_zero).trans (zero_smul _ _)

/-- **The product with the terminal module is a complex filtered by the Alexander grading**: its
differential squares to zero, lowers the Maslov grading by one and does not raise the Alexander
grading. -/
theorem terminal_filtered {S : Finset ℕ} (hS : S = {1} ∨ S = {2}) (X : DAOperations 2 1 S 0 0 ∅)
    (hX : X.IsDABimodule) :
    let C := (terminalModule S hS).atOne.box X
    (∀ p r, ∑ q, C.op p [] q * C.op q [] r = 0) ∧
      ∀ p q, C.op p [] q ≠ 0 → C.maslov q = C.maslov p - 1 ∧ C.alexander q ≤ C.alexander p := by
  intro C
  obtain ⟨h₁, h₂⟩ := closeUp_complex hS X hX
  let w : C.Gen → C.Gen → ZMod 2 := fun p q => ((closeUp hS X).coefficient p q).eval 1
  have hw : ∀ p q, C.op p [] q = w p q • 1 := terminal_box_op hS X
  refine ⟨fun p r => ?_, fun p q h => ?_⟩
  · have h0 : ∑ q, w p q * w q r = 0 := by
      have := congrArg (Polynomial.eval 1) (h₁ p r)
      rwa [Polynomial.eval_finsetSum, Polynomial.eval_zero,
        Finset.sum_congr rfl fun q _ => Polynomial.eval_mul] at this
    simp only [hw, smul_mul_smul_comm, one_mul]
    rw [← Finset.sum_smul, h0, zero_smul]
  · have h' : w p q ≠ 0 := fun e => h (by rw [hw, e, zero_smul])
    obtain ⟨n, hn⟩ : ∃ n, ((closeUp hS X).coefficient p q).coeff n ≠ 0 := by
      by_contra! h0
      exact h' ((congrArg (Polynomial.eval 1) (Polynomial.ext h0)).trans Polynomial.eval_zero)
    obtain ⟨hM, hA⟩ := h₂ p q n hn
    exact ⟨hM, (le_add_of_nonneg_right (by positivity)).trans_eq hA⟩

/-- **Its associated graded complex is the product with the simpler terminal module**, that at
`v = 0`. -/
theorem terminal_graded {S : Finset ℕ} (hS : S = {1} ∨ S = {2}) (X : DAOperations 2 1 S 0 0 ∅)
    (hX : X.IsDABimodule) :
    let C := (terminalModule S hS).atOne.box X
    ∀ p q, ((TerminalSanity.atZero (terminalModule S hS)).box X).op p [] q =
      if C.alexander p = C.alexander q then C.op p [] q else 0 := by
  intro C p q
  have h₂ := (closeUp_complex hS X hX).2 p q
  have h0 : ((TerminalSanity.atZero (terminalModule S hS)).box X).op p [] q =
      ((closeUp hS X).coefficient p q).coeff 0 • 1 :=
    (box_op_nil_of_single (X := TerminalSanity.atZero (terminalModule S hS)) p q fun l hl => by
      match l, hl with
      | [], _ => exact (congrArg (· • _) (Polynomial.coeff_zero 0)).trans (zero_smul _ _)
      | _ :: _ :: _, _ => rfl).trans
    (extend_value (terminalModule S hS) (Polynomial.lcoeff _ 0).toAddMonoidHom _ _ _)
  rw [h0]
  split_ifs with hA
  · replace hA : (closeUp hS X).alexander p = (closeUp hS X).alexander q := hA
    refine Eq.trans ?_ (terminal_box_op hS X p q).symm
    have : (closeUp hS X).coefficient p q =
        Polynomial.C (((closeUp hS X).coefficient p q).coeff 0) := by
      refine Polynomial.ext fun n => ?_
      rw [Polynomial.coeff_C]
      split_ifs with hn
      · rw [hn]
      · by_contra h
        have hn' : (n : ℚ) = 0 := by linarith [(h₂ n h).2]
        exact hn (by exact_mod_cast hn')
    rw [this, Polynomial.eval_C, Polynomial.coeff_C_zero]
  · have : ((closeUp hS X).coefficient p q).coeff 0 = 0 := by
      by_contra h
      have := (h₂ 0 h).2
      rw [Nat.cast_zero, zero_mul, add_zero] at this
      exact hA this.symm
    rw [this, zero_smul]

/-- **The product of all pieces of a diagram, the marked minimum included, is an iterated product
in which every product can be taken**, and it is the complex over `F[v]` at `v = 1`: the same basis,
corners and gradings, and the same differential. -/
theorem diagram_iterated : ∀ D : MarkedSlicedDiagram,
    ∃ (C : DAOperations 0 0 ∅ 0 0 ∅) (c : C.Gen → List Corner) (d : Prop)
      (e : C.Gen ≃ D.vComplex.Gen), IsIteratedProduct C c d ∧ d ∧
        (∀ g, c g = D.stateOfGen (e g) ∧ C.maslov g = D.vComplex.maslov (e g) ∧
          C.alexander g = D.vComplex.alexander (e g)) ∧
        ∀ g h, C.op g [] h = (D.vComplex.coefficient (e g) (e h)).eval 1 • 1 := by
  intro D
  obtain ⟨hd, -, hm, hk, hS⟩ := partialProduct_laws D
  unfold MarkedSlicedDiagram.stateOfGen MarkedSlicedDiagram.vComplex
  generalize D.partialProduct = A at hd hm hk hS
  obtain ⟨m, k, S, X, c, d, l, t⟩ := A
  dsimp only at hm hk hS hd
  subst hm hk
  rw [PartialProduct.close_eq hS]
  exact ⟨(terminalModule S hS).atOne.box X, fun p => c p.1.2, _, .refl _, .terminal hS t,
    ⟨hd, terminal_isBoxDefined hS X⟩, fun g => ⟨rfl, rfl, rfl⟩, terminal_box_op hS X⟩

/-- **The filtered complex of the trefoil plat**: its three Kauffman states and one arrow, from the
second to the third, which lowers the Alexander grading by one.  So the product is filtered, not
graded, by it, and its homology is one-dimensional. -/
theorem platTrefoil_filtered :
    ∃ (C : DAOperations 0 0 ∅ 0 0 ∅) (c : C.Gen → List Corner) (d : Prop) (x y z : C.Gen),
      IsIteratedProduct C c d ∧ d ∧ (∀ g, g = x ∨ g = y ∨ g = z) ∧
        (c x = [.west, .north, .north] ∧ C.maslov x = 0 ∧ C.alexander x = 1) ∧
        (c y = [.south, .west, .north] ∧ C.maslov y = -1 ∧ C.alexander y = 0) ∧
        (c z = [.south, .south, .west] ∧ C.maslov z = -2 ∧ C.alexander z = -1) ∧
        C.op y [] z = 1 ∧ (∀ g h, C.op g [] h ≠ 0 → g = y ∧ h = z) ∧ ¬ C.IsDABimodule := by
  obtain ⟨C, c, d, e, hC, hd, hg, ho⟩ := diagram_iterated PlatTrefoil.diagram
  obtain ⟨x, y, z, hall, hx, hy, hz, hyz, hne⟩ := platTrefoil_vComplex
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  obtain ⟨z, rfl⟩ := e.surjective z
  have h1 : C.op y [] z = 1 := by simp [ho, hyz]
  simp only [← (hg _).1, ← (hg _).2.1, ← (hg _).2.2] at hx hy hz
  refine ⟨C, c, d, x, y, z, hC, hd, fun g => by simpa using hall (e g), hx, hy, hz, h1,
    fun g h hgh => ?_, fun hB => ?_⟩
  · obtain ⟨h₁, h₂⟩ := hne (e g) (e h) fun h0 =>
      hgh (by rw [ho, h0, Polynomial.eval_zero, zero_smul])
    exact ⟨e.injective h₁, e.injective h₂⟩
  · have := hB.alexander_op y [] z (PureElement.idem ⟨∅, by decide⟩) (by
      rw [h1, FurtherTheory.EmptyLine.one_eq ⟨∅, by decide⟩]
      exact (Finsupp.single_eq_same (a := PureElement.idem _) (b := (1 : ZMod 2))).trans_ne
        one_ne_zero)
    simp [hy, hz, PureElement.alexander] at this

/-! ### The minimum of the source in every row -/

/-- One row below a type D structure on some line, as in `PartialProduct.boxRow`, but with the
bimodule `minimum` for a minimum. -/
noncomputable def sourceRow (A : Σ (m k : ℕ) (S : Finset ℕ), DAOperations m k S 0 0 ∅)
    (s : List Elementary) (below : List Bool) :
    Σ (m k : ℕ) (S : Finset ℕ), DAOperations m k S 0 0 ∅ :=
  let c := pieceIndex s
  match pieceKind s with
  | .id => A
  | .crossPos => ⟨_, _, _, (positiveCrossing A.1 A.2.1 A.2.2.1 c).box A.2.2.2⟩
  | .crossNeg => ⟨_, _, _, (negativeCrossing A.1 A.2.1 A.2.2.1 c).box A.2.2.2⟩
  | .max => ⟨_, _, _, (maximum A.1 A.2.1 A.2.2.1 c (below.getD (c - 1) false)).box A.2.2.2⟩
  | .min => ⟨_, _, _, (minimum A.1 A.2.1 c A.2.2.1).box A.2.2.2⟩

/-- The product of the rows of a diagram with the bimodule `minimum` at every local minimum. -/
noncomputable def sourceProduct (D : MarkedSlicedDiagram) :
    Σ (m k : ℕ) (S : Finset ℕ), DAOperations m k S 0 0 ∅ :=
  (D.word.dropLast.zip D.dir.tail).foldl (fun A r => sourceRow A r.1 r.2)
    ⟨0, 0, ∅, DAOperations.empty⟩

/-- The product is read off the word of pieces. -/
theorem sourceProduct_eq_foldl (D : MarkedSlicedDiagram) :
    sourceProduct D = D.pieces.foldl (fun A x => sourceRow A x.row x.below)
      ⟨0, 0, ∅, DAOperations.empty⟩ := by
  have key : ∀ (A : Σ (m k : ℕ) (S : Finset ℕ), DAOperations m k S 0 0 ∅) (s : List Elementary)
      (below : List Bool),
      sourceRow A (pieceOfRow s below).row (pieceOfRow s below).below = sourceRow A s below := by
    intro A s below
    by_cases he : pieceKind s = .id
    · have hk : pieceKind (pieceOfRow s below).row = .id := by
        simp only [pieceOfRow, Piece.row, he]
        simp [pieceKind, List.find?_append]
      simp only [sourceRow, he, hk]
    · have hk : pieceKind (pieceOfRow s below).row = pieceKind s :=
        MarkedSlicedDiagram.pieceKind_row he _ _
      have hi : pieceIndex (pieceOfRow s below).row = pieceIndex s :=
        MarkedSlicedDiagram.pieceIndex_row he (Nat.le_add_left 1 _) _
      have hu : (pieceOfRow s below).below.getD (pieceIndex s - 1) false =
          (pieceOfRow s below).2.2 := MarkedSlicedDiagram.getD_below (pieceOfRow s below)
      simp only [sourceRow]
      rw [hk, hi, hu]
      have hmax : pieceKind s = .max →
          (pieceOfRow s below).2.2 = below.getD (pieceIndex s - 1) false := fun h => if_pos h
      cases h : pieceKind s
      case max => rw [hmax h]
      all_goals rfl
  rw [sourceProduct, MarkedSlicedDiagram.pieces, List.foldl_map]
  simp only [key]

/-- Below states without outer intervals, those of `minimum` are without them. -/
theorem minimumOver_avoids {m k : ℕ} {S₂ : Finset ℕ} : ∀ (c : ℕ) (S : Finset ℕ)
    (g : (minimumOver m k S₂ c S).Gen),
    (0 ∉ ((minimumOver m k S₂ c S).right g).1 ∧ m ∉ ((minimumOver m k S₂ c S).right g).1) →
      0 ∉ ((minimumOver m k S₂ c S).left g).1 ∧ m - 2 ∉ ((minimumOver m k S₂ c S).left g).1
  | 0, _, g, h => avoidsOuter_belowMinimum g.2 h
  | 1, _, g, h => avoidsOuter_belowMinimum g.2 h
  | i + 2, S, g, h => by
    obtain ⟨⟨⟨⟨g, A⟩, hA⟩, B⟩, hB⟩ := g
    have hB' : (positiveCrossing m k (S.image (Equiv.swap (i + 1) (i + 2))) (i + 2)).right A =
        (positiveCrossing m k S (i + 1)).left B := hB
    have h1 := avoidsOuter_lowerState B.2.1.1 B.2.1.2 h B.corner
    have h2 := avoidsOuter_lowerState A.2.1.1 A.2.1.2
      ((congrArg (fun s : IdemState m k => 0 ∉ s.1 ∧ m ∉ s.1) hB').mpr h1) A.corner
    exact minimumOver_avoids (i + 1) _ g
      ((congrArg (fun s : IdemState m k => 0 ∉ s.1 ∧ m ∉ s.1) hA).mpr h2)

/-- A minimum of p.95 below a type D structure whose pairing does not join its ends. -/
theorem sourceMinimum_box {m k c : ℕ} {S : Finset ℕ} {f : ℕ → ℕ}
    {X : DAOperations m k S 0 0 ∅} (hc : 1 ≤ c) (hcm : c + 1 ≤ m)
    {T : DAOperations (m - 2) (k - 1) (minimumPoints c S) m k S}
    (hT : T.IsDABimodule) (hTA : T.IsGradedBy (minimumArcs c))
    (hX : X.IsDABimodule) (hXA : X.IsGradedBy (Sum.map f id)) (hf : f c ≠ c + 1) :
    T.IsBoxDefined X ∧ (T.box X).IsDABimodule ∧
      (T.box X).IsGradedBy (Sum.map (minimumPairing c f) id) := by
  have hs := settled_minimum hc hcm hTA hXA hf hX
  have hB := hs.isDABimodule_box hT hX
  exact ⟨hs.isBoxDefined, hB, isGradedBy_box_minimum hc hcm hTA hXA hf hB⟩

/-- **In a row of the product the model of a minimum may be replaced by the minimum of the
source.** -/
theorem minimum_row_equivalent {m k c : ℕ} {S : Finset ℕ} {f : ℕ → ℕ}
    {X : DAOperations m k S 0 0 ∅} (hS : S ⊆ Finset.Icc 1 m) (hc : 1 ≤ c) (hcm : c + 1 ≤ m)
    (hone : c ∈ S ↔ c + 1 ∉ S) (hX : X.IsDABimodule) (hXA : X.IsGradedBy (Sum.map f id))
    (hf : f c ≠ c + 1) :
    (minimum m k c S).IsBoxDefined X ∧
      IsEquivalentD (minimumPairing c f) ((reducedMinimum m k c S).box X)
        ((minimum m k c S).box X) := by
  obtain ⟨h1, h2, h3⟩ := minimum_laws_of_product (k := k) hc hcm hS hone
  exact ⟨(sourceMinimum_box hc hcm h1 h2.1 hX hXA hf).1,
    isEquivalentChain_iff.1 (h3.box_outer X fun T hT hTA =>
      (sourceMinimum_box hc hcm hT hTA hX hXA hf).2)⟩

/-- In every defined iterated product the row of a minimum, formed with the model, is equivalent
to the one formed with the minimum of p.95, so the choice changes nothing up to equivalence. -/
theorem iterated_minimum_choice {m k c : ℕ} {S : Finset ℕ} {f : ℕ → ℕ}
    {X : DAOperations m k S 0 0 ∅} {cX : X.Gen → List Corner} {d : Prop}
    (h : IsIteratedProduct X cX d) (hd : d) (hS : S ⊆ Finset.Icc 1 m) (hc : 1 ≤ c)
    (hcm : c + 1 ≤ m) (hone : c ∈ S ↔ c + 1 ∉ S) (hXA : X.IsAdapted (Sum.map f id))
    (hf : f c ≠ c + 1) :
    IsIteratedProduct ((reducedMinimum m k c S).box X) (fun p => cX p.1.2)
        (d ∧ (reducedMinimum m k c S).IsBoxDefined X ∧
          IsTypeDBelow (reducedMinimum m k c S) (minimumArcs c) X) ∧
      (minimum m k c S).IsBoxDefined X ∧
        IsEquivalentD (minimumPairing c f) ((reducedMinimum m k c S).box X)
          ((minimum m k c S).box X) :=
  ⟨.min c h, minimum_row_equivalent hS hc hcm hone (h.isTypeDOnLine hd (by omega)).1 hXA.1 hf⟩

/-- A stage of the product beside the one with `minimum` at every local minimum. -/
def BesideSource (l : List Bool) (f : ℕ → ℕ) (A : PartialProduct)
    (B : Σ (m k : ℕ) (S : Finset ℕ), DAOperations m k S 0 0 ∅) : Prop :=
  WordAssembled l A f ∧ PartialProduct.EquivalentTo f A B.2.2.2 ∧ B.2.2.2.IsDABimodule ∧
    B.2.2.2.IsGradedBy (Sum.map f id) ∧
      ∀ g, 0 ∉ (B.2.2.2.left g).1 ∧ B.1 ∉ (B.2.2.2.left g).1

/-- One more piece keeps the two products side by side. -/
theorem BesideSource.piece {l l' : List Bool} {f : ℕ → ℕ} {A : PartialProduct}
    {B : Σ (m k : ℕ) (S : Finset ℕ), DAOperations m k S 0 0 ∅} (h : BesideSource l f A B)
    {x : Piece} (hx : x.nextLine l = some l') (hne : x.1 = .min → f x.2.1 ≠ x.2.1 + 1) :
    BesideSource l' (x.pairingBelow f) (A.addPiece x) (sourceRow B x.row x.below) := by
  obtain ⟨hA, hAB, hY, hYA, hout⟩ := h
  have hA' := hA.addPiece hx hne
  obtain ⟨m, k, S, Y⟩ := B
  dsimp only at hAB hY hYA hout
  cases hAB with
  | mk X Y cX dX hXY =>
    obtain ⟨-, hn, hS, -, -, -⟩ := hA
    dsimp only at hn hS
    subst hn hS
    obtain ⟨hid, hc, hcl, hlen, -, -⟩ := Piece.nextLine_spec hx
    obtain ⟨e, c, u⟩ := x
    dsimp only at hid hc hne
    simp only [PartialProduct.addPiece, PartialProduct.addRow, sourceRow,
      MarkedSlicedDiagram.pieceKind_row hid] at hA' ⊢
    have hu : (Piece.below (e, c, u)).getD (c - 1) false = u :=
      MarkedSlicedDiagram.getD_below (e, c, u)
    have hi := MarkedSlicedDiagram.pieceIndex_row hid hc u
    generalize pieceIndex (Piece.row (e, c, u)) = i at hi hA' ⊢
    subst hi
    generalize (Piece.below (e, i, u)).getD (i - 1) false = v at hu hA' ⊢
    subst hu
    have keep : ∀ (g : IdemState l.length k) (y : Y.Gen), g = Y.left y →
        0 ∉ g.1 ∧ l.length ∉ g.1 := fun g y e => e ▸ hout y
    cases e <;> simp only [Elementary.ends, ne_eq, not_true] at hid hcl hlen
    case crossPos =>
      obtain ⟨-, h2, h3⟩ := positiveCrossing_box hc (by omega) positiveCrossing_isDABimodule hY hYA
      exact ⟨hA', .mk _ _ _ _ (hXY.box_inner positiveCrossing_isDABimodule fun T hT hTA =>
        (positiveCrossing_box hc (by omega) positiveCrossing_isDABimodule hT hTA).2), h2, h3,
        fun p => avoidsOuter_lowerState hc (by omega) (keep _ p.1.2 p.2) _⟩
    case crossNeg =>
      obtain ⟨-, h2, h3⟩ := negativeCrossing_box hc (by omega) negativeCrossing_isDABimodule hY hYA
      exact ⟨hA', .mk _ _ _ _ (hXY.box_inner negativeCrossing_isDABimodule fun T hT hTA =>
        (negativeCrossing_box hc (by omega) negativeCrossing_isDABimodule hT hTA).2), h2, h3,
        fun p => avoidsOuter_lowerState hc (by omega) (keep _ p.1.2 p.2) _⟩
    case max =>
      obtain ⟨-, h2, h3⟩ := maximum_box (upwardPoints_subset l) hc (by omega) v hY hYA
      exact ⟨hA', .mk _ _ _ _ (hXY.box_inner
        (maximum_isDABimodule (upwardPoints_subset l) hc (by omega))
        fun T hT hTA => (maximum_box (upwardPoints_subset l) hc (by omega) v hT hTA).2), h2, h3,
        fun p => avoidsOuter_below_maximum p.1.1.2 (keep _ p.1.2 p.2)⟩
    case min =>
      obtain ⟨-, hone⟩ := minimumPoints_of_nextLine hx
      have hS := upwardPoints_subset l
      have hcm : i + 1 ≤ l.length := by omega
      obtain ⟨l1, l2, -⟩ := minimum_laws_of_product (k := k) hc hcm hS hone
      obtain ⟨-, h2, h3⟩ := sourceMinimum_box hc hcm l1 l2.1 hY hYA (hne rfl)
      exact ⟨hA', .mk _ _ _ _ (.trans _ _ _ (hXY.box_inner (minimum_isDABimodule
        (fun _ _ _ _ => positiveCrossing_isDABimodule) hc hcm hS hone)
        fun T hT hTA => (minimum_box (fun _ _ _ _ => positiveCrossing_isDABimodule)
          hS hc hcm hone hT hTA (hne rfl)).2)
        (minimum_row_equivalent hS hc hcm hone hY hYA (hne rfl)).2), h2, h3,
        fun p => minimumOver_avoids i _ p.1.1 (keep _ p.1.2 p.2)⟩

/-- A word keeps the two products side by side. -/
theorem BesideSource.word {l' : List Bool} : ∀ {w : List Piece} {l : List Bool} {f : ℕ → ℕ}
    {A : PartialProduct} {B : Σ (m k : ℕ) (S : Finset ℕ), DAOperations m k S 0 0 ∅},
    BesideSource l f A B → lineAfter w l = some l' → IsCircleFree f w →
      BesideSource l' (pairingBelow w f) (w.foldl PartialProduct.addPiece A)
        (w.foldl (fun B x => sourceRow B x.row x.below) B)
  | [], _, _, _, _, h, hw, _ => by obtain rfl := Option.some.inj hw; exact h
  | x :: w, _, _, _, _, h, hw, hc => by
    rw [lineAfter_cons, Option.bind_eq_some_iff] at hw
    obtain ⟨n, hn, hw⟩ := hw
    exact (h.piece hn hc.1).word hw hc.2

/-- **The choice of the model of a minimum does not matter.**  The product of the rows of any
diagram with `minimum`, the iterated product of p.95, at every local minimum is a type D
structure, equivalent to the product formed with the models, and its complex closed up by the
terminal module has the bigraded homology of the complex of the diagram. -/
theorem complex_minimum_choice (D : MarkedSlicedDiagram) :
    ∃ (S : Finset ℕ) (hS : S = {1} ∨ S = {2}) (X : DAOperations 2 1 S 0 0 ∅) (f : ℕ → ℕ),
      sourceProduct D = ⟨2, 1, S, X⟩ ∧ X.IsDABimodule ∧
        PartialProduct.EquivalentTo f D.partialProduct X ∧
        ∃ e : D.complex.extendScalars.homology ≃ₗ[UVRing]
            (closeUp hS X).restrictToSquare.extendScalars.homology,
          BigradedUVComplex.IsHomologyIso e := by
  obtain ⟨a, ha⟩ := D.isMarkedWord_pieces
  have hstart : BesideSource [] id PartialProduct.start
      ⟨0, 0, ∅, DAOperations.empty⟩ := by
    refine ⟨wordAssembled_start id, .mk _ _ _ _ (Relation.EqvGen.refl _),
      (start_laws (Sum.map id id)).1,
      (start_laws (Sum.map id id)).2, fun g => ?_⟩
    have h : ∀ x : IdemState 0 0, x.1 = ∅ := fun x => Finset.card_eq_zero.1 x.card
    constructor <;>
      exact fun e => Finset.notMem_empty 0 ((congrArg (0 ∈ ·) (h g)).mp e)
  obtain ⟨hA, hAB, hB, -, hout⟩ := hstart.word ha D.isCircleFree_pieces
  have havoid := avoidsOuter_foldl D.pieces
  rw [← D.partialProduct_eq_foldl_pieces] at hA hAB havoid
  rw [← sourceProduct_eq_foldl] at hAB hB hout
  unfold MarkedSlicedDiagram.complex MarkedSlicedDiagram.vComplex
  generalize sourceProduct D = B at hAB hB hout ⊢
  generalize D.partialProduct = A at hA hAB havoid ⊢
  obtain ⟨m, k, S, Y⟩ := B
  cases hAB with
  | mk X Y cX dX hXY =>
    obtain ⟨-, hn, hS, hk, -, -⟩ := hA
    dsimp only at hn hS hk hB hout
    simp only [List.length_cons, List.length_nil] at hn hk
    subst hn
    obtain rfl : k = 1 := by omega
    have hS' : S = {1} ∨ S = {2} := by
      rw [hS]
      cases a <;> decide
    refine ⟨S, hS', Y, _, rfl, hB, .mk X Y cX dX hXY, ?_⟩
    erw [PartialProduct.close_eq hS']
    rw [closeUpUV_eq hS' X fun g => congrArg Subtype.val (eq_middleState _ (havoid g)),
      closeUpUV_eq hS' Y fun g => congrArg Subtype.val (eq_middleState _ (hout g))]
    exact exists_homologyIso_closeUp hS' hXY

/-! ### Identities of pieces and setting `v` to zero -/

/-- **`Min^1 ⊠ Max^2` is the identity up to equivalence.**  A maximum at `2` with the minimum at
`1` below it has the points of the line above it and is equivalent, along the strands that go
straight through, to the identity bimodule. -/
theorem zigzag_identity {m k : ℕ} {S : Finset ℕ} {u : Bool} (hS : S ⊆ Finset.Icc 1 m)
    (hm : 1 ≤ m) (hu : u = true ↔ 1 ∉ S) :
    minimumPoints 1 (maximumPoints 2 u S) = S ∧
      IsEquivalentChain Sum.swap
        ((reducedMinimumOver (m + 2) (k + 1) S 1 (maximumPoints 2 u S)).box (maximum m k S 2 u))
        (straight m k S) := by
  refine ⟨minimumPoints_maximumPoints_two hS hu, ?_⟩
  cases u with
  | true => exact .rel _ _ (.inr (zigzagFirst_isRelabelledTo_straight hS hm (hu.1 rfl)))
  | false =>
    obtain ⟨P, hP, hE⟩ := exists_zigzagFirst_equivalent_straight (k := k) hS hm (by simpa using hu)
    exact .trans _ P _ (.rel _ _ (.inr hP)) (.rel _ _ (.inl hE))

/-- `Min^1 ⊠ Max^2` is the identity also for the model of a minimum. -/
theorem zigzag_reducedMinimum {m k : ℕ} {S : Finset ℕ} {u : Bool} (hS : S ⊆ Finset.Icc 1 m)
    (hm : 1 ≤ m) (hu : u = true ↔ 1 ∉ S) :
    ∃ h : minimumPoints 1 (maximumPoints 2 u S) = S,
      IsEquivalentChain Sum.swap
        (((reducedMinimum (m + 2) (k + 1) 1 (maximumPoints 2 u S)).retarget h).box
          (maximum m k S 2 u))
        (straight m k S) := by
  obtain ⟨h, e⟩ := zigzag_identity (k := k) hS hm hu
  refine ⟨h, ?_⟩
  have key : ∀ (S₂ : Finset ℕ) (h' : S₂ = S),
      IsEquivalentChain Sum.swap
        (((reducedMinimumOver (m + 2) (k + 1) S₂ 1 (maximumPoints 2 u S)).retarget h').box
          (maximum m k S 2 u))
        (straight m k S) := by
    rintro S₂ rfl
    exact e
  exact key _ h

/-- **A crossing of the ends of a maximum below it gives the maximum of the other direction**,
`Pos ⊠ Max_r` and `Max_ℓ` differing only in the names of their generators; likewise `Neg`. -/
theorem curl_identity {m k c : ℕ} {S : Finset ℕ} {u : Bool} (hc : 1 ≤ c) (hcm : c ≤ m + 1) :
    (((positiveCrossing (m + 2) (k + 1) (maximumPoints c u S) c).box
        (maximum m k S c u)).retarget (image_swap_maximumPoints c u S)).IsRelabelledTo
          (maximum m k S c (!u)) ∧
      (((negativeCrossing (m + 2) (k + 1) (maximumPoints c u S) c).box
        (maximum m k S c u)).retarget (image_swap_maximumPoints c u S)).IsRelabelledTo
          (maximum m k S c (!u)) :=
  ⟨curl_relabelled true hc hcm, curl_relabelled false hc hcm⟩

/-- **`TerMin_{2} = TerMin_{1} ⊠ Pos^1` on what a diagram closes up.**  For a type D structure
over the middle interval, closing up below a positive crossing has the homology of closing up. -/
theorem terminal_crossing {S : Finset ℕ} (hS : S = {1} ∨ S = {2})
    (hS' : S.image (Equiv.swap 1 2) = {1} ∨ S.image (Equiv.swap 1 2) = {2})
    (X : DAOperations 2 1 S 0 0 ∅) (hX : X.IsDABimodule) (hmid : ∀ x, (X.left x).1 = {1}) :
    ∃ e : (closeUp hS X).restrictToSquare.extendScalars.homology ≃ₗ[UVRing]
        (closeUp hS' ((positiveCrossing 2 1 S 1).box X)).restrictToSquare.extendScalars.homology,
      BigradedUVComplex.IsHomologyIso e := by
  refine hasIsoHomology_restrict_box hS (positiveCrossing 2 1 S 1) northMiddle rfl rfl
    (fun g h => eq_northMiddle g h) ?_ ?_ (fun g as g' h => positiveCrossing_op_long g g' as h)
    ?_ (fun b b' => ?_) positiveCrossing_north X hX (fun x => Subtype.ext (hmid x)) hS'
  · rcases hS with rfl | rfl <;> simp [positiveCrossing, Corner.maslov,
      Corner.betweenOutgoing, northMiddle, CrossingState.corner]
  · rcases hS with rfl | rfl <;> simp [positiveCrossing, Corner.alexander, Corner.grading,
      northMiddle, CrossingState.corner]
  · simp [positiveCrossing, northMiddle, CrossingState.corner]
  · simp [positiveCrossing, crossingTwo, northMiddle, CrossingState.corner]

/-- **Setting `v = 0`.**  The part of the differential without `v` is that of the associated
graded terminal module, on which only the idempotents act: the coefficient of the idempotent in
`δ¹`. -/
theorem closeUp_at_zero {S : Finset ℕ} (hS : S = {1} ∨ S = {2})
    (X : DAOperations 2 1 S 0 0 ∅) (hX : X.IsDABimodule) :
    ∀ p q : (closeUp hS X).Gen,
      Polynomial.eval 0 ((closeUp hS X).coefficient p q) =
        coeff (X.op p.1.2 [] q.1.2) (PureElement.idem (X.left p.1.2)) := by
  classical
  intro p q
  have hpure : ∀ b : PureElement 2 1 S, Polynomial.eval 0 (terminalAct S p.1.1 b q.1.1) =
      if b = PureElement.idem p.1.1.1 ∧ p.1.1 = q.1.1 then 1 else 0 := by
    intro b
    by_cases hb : b = PureElement.idem p.1.1.1 ∧ p.1.1 = q.1.1
    · obtain ⟨rfl, hpq⟩ := hb
      rw [if_pos ⟨rfl, hpq⟩, terminalAct, dif_pos ⟨rfl, p.1.1.2, rfl, rfl⟩, ← hpq]
      simp [PureElement.idem]
    · rw [if_neg hb, terminalAct]
      split
      · rename_i hc
        rw [Finsupp.single_apply]
        split
        · rename_i hq
          by_contra hne
          have hd : b.weight (terminalDown S) = 0 := by
            by_contra hd
            exact hne (by simp [hd])
          have hzero : ∀ t, b.weight t = 0 := fun t => by
            by_cases ht : t = 0 ∨ 2 < t
            · exact b.support t ht
            · obtain rfl | rfl : t = 1 ∨ t = 2 := by omega
              all_goals
                obtain ⟨-, -, -, hup⟩ := hc
                rcases hS with rfl | rfl <;>
                  simp [terminalUp, terminalDown] at hup hd ⊢ <;> assumption
          have hlr : b.left = b.right := by
            refine Subtype.ext (SliceState.eq_of_countFrom_eq fun t => ?_)
            have := b.min_le t
            rw [hzero t] at this
            simpa [sub_eq_zero] using this
          refine hb ⟨?_, Subtype.ext ?_⟩
          · obtain ⟨hl, -, hg, -⟩ := hc
            refine PureElement.ext hl (hlr.symm.trans hl) (funext hzero) hg
          · rw [← hq]
            exact hc.1.symm.trans hlr
        · simp
      · simp
  have hlin : ∀ w : SliceAlgebra 2 1 S,
      Polynomial.eval 0 ((terminalModule S hS).actOn p.1.1 w q.1.1) =
        if p.1.1 = q.1.1 then coeff w (PureElement.idem p.1.1.1) else 0 := by
    intro w
    induction w using SliceAlgebra.induction_linear with
    | zero =>
      rw [map_zero, Finsupp.zero_apply, Polynomial.eval_zero]
      split <;> rfl
    | add u u' hu hu' =>
      rw [map_add, Finsupp.add_apply, Polynomial.eval_add, hu, hu']
      split
      · rfl
      · rw [add_zero]
    | single b r =>
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) r with rfl | rfl
      · rw [zero_smul, map_zero, Finsupp.zero_apply, Polynomial.eval_zero]
        split <;> rfl
      · rw [one_smul, DifferentialModule.actOn_basisElem]
        refine (hpure b).trans ?_
        by_cases e : p.1.1 = q.1.1
        · rw [if_pos e]
          change _ = (Finsupp.single b (1 : ZMod 2)) _
          rw [Finsupp.single_apply]
          simp [e]
        · rw [if_neg e, if_neg fun h => e h.2]
  refine (hlin _).trans ?_
  rw [show p.1.1.1 = X.left p.1.2 from p.2]
  split
  · rfl
  · rename_i e
    by_contra hne
    obtain ⟨-, hr⟩ := hX.outgoing _ _ _ _ (Ne.symm hne)
    exact e (Subtype.ext (p.2.trans (hr.trans q.2.symm)))

/-- At `v = 0` the complex of a diagram is the product closed up by the associated graded terminal
module, on which only the idempotents act. -/
theorem vComplex_at_zero :
    ∀ D : MarkedSlicedDiagram, ∃ (S : Finset ℕ) (hS : S = {1} ∨ S = {2})
      (X : DAOperations 2 1 S 0 0 ∅), D.vComplex = closeUp hS X ∧
        ∀ p q : (closeUp hS X).Gen, Polynomial.eval 0 ((closeUp hS X).coefficient p q) =
          coeff (X.op p.1.2 [] q.1.2) (PureElement.idem (X.left p.1.2)) := by
  intro D
  obtain ⟨S, hS, X, c, d, l, t, he, hv⟩ := vComplex_eq_closeUp D
  have hX := (partialProduct_laws D).2.1
  rw [he] at hX
  exact ⟨S, hS, X, hv, closeUp_at_zero hS X hX⟩

/-- **The signed count of the basis over `F[v]` is the Alexander polynomial.** -/
theorem vComplex_eulerCharacteristic :
    ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D : MarkedSlicedDiagram), D.IsDiagramOf K → ∀ Δ : ℤ[T;T⁻¹],
      Alexander.IsNormalizedAlexanderPolynomial K.complement Δ →
        (∑ g : D.vComplex.Gen, AddMonoidAlgebra.single (D.vComplex.alexander g)
          ((D.vComplex.maslov g).negOnePow : ℤ)) =
            AddMonoidAlgebra.mapDomain (fun z : ℤ => (z : ℚ)) Δ :=
  fun _ _ hD _ hΔ => MarkedSlicedDiagram.sum_signedMonomial_eq_alexander hD hΔ

end ComplexSanity

end BorderedKnot
