/-
Tests for the combinatorial Kontsevich integral of decomposed parenthesised diagrams.
-/
import Canon.Kontsevich.Combinatorial.Diagram.Sanity
import Canon.Kontsevich.Combinatorial.Integral
import Canon.Lemmas.Checks.KZCoefficients.Formula
import Canon.Lemmas.ChordDiagram.Completion
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.Lemmas.FurtherTheory.LevelSlices.Diagram
import Canon.Lemmas.FurtherTheory.ReverseDiagram
import Canon.Lemmas.FurtherTheory.TurnedChords
import Canon.Lemmas.FurtherTheory.UpwardStrands
import Canon.Lemmas.FiniteTypeFoundations.QTangle.LowDegree
import Canon.Lemmas.Kontsevich.Combinatorial.Assembly
import Canon.Lemmas.Kontsevich.Combinatorial.BaseChange
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramEdges
import Canon.Lemmas.Kontsevich.Combinatorial.Stack
import Canon.Lemmas.Kontsevich.Combinatorial.TangleNormalized
import Canon.Lemmas.Kontsevich.HopfPairing
import Canon.Lemmas.Kontsevich.TrefoilDegreeTwo
import Canon.Lemmas.FurtherNotions.DirectedClosure
import Canon.Lemmas.FurtherNotions.KontsevichLevels
import Canon.Lemmas.SkeinStructure.LoopExpansion.Framing
import Canon.Lemmas.StandardForms.AssociatorIndependence.Links
import Canon.Lemmas.StatementNotions.Kontsevich.Maxima
import Canon.Lemmas.StrandChord.ClosureIsolatedFactor
import Canon.Lemmas.StrandChord.ClosuresCap
import Canon.Lemmas.StrandChord.ClosuresChords
import Canon.Lemmas.StrandChord.Completed
import Canon.Lemmas.StrandChord.EvenAssociatorExists
import Canon.Lemmas.StrandChord.KZAssociatorAxioms
import Canon.Lemmas.StrandChord.PullComp
import Canon.Lemmas.StrandChord.TurnLine
import Canon.Lemmas.StrandChord.TwistInduction
import Canon.StandardForms.AssociatorIndependence
import Canon.StrandChord.CombinatorialKontsevich.Sanity
import Canon.StrandChord.KZAssociator.Sanity

/-!
# Tests for the combinatorial Kontsevich integral

The elements of single levels: the associator and its inverse at a move, doubled over longer
words and shifted past strands on the left, the exponentials of half a chord at crossings.  The
integral begins with the diagram without chords; it is `1` for the round circle and for the empty
link; its term of degree one is half the self-writhe times the isolated chord for the kinks and the
linking number times the chord between the circles for the Hopf link, where in degree two the values
of the two crossings multiply; for the hump and the Knizhnik–Zamolodchikov associator its term of
degree two is a twenty-fourth of the difference of the two diagrams with two chords, with a definite
sign, and the same for the hump upside down, whose brackets move the other way.  For the left
trefoil that term is twenty-five twenty-fourths of the two crossed chords modulo isolated chords.
The normalised integrals of the circle and of the hump agree, and on the Hopf link the normalisation
acts on both circles.  The integral is the same when the strands of a component are closed from
another of its points, and when a component runs backwards so does its circle, with a sign for every
end of a chord on it.  The signs are those of the book, on the strands directed downwards, and the
strands of all levels may be taken upwards instead of downwards.

With the Knizhnik–Zamolodchikov associator, and modulo isolated chords, the integral is the
combinatorial Kontsevich integral of links cut into tensor products of elementary tangles, for every
diagram whose crossings join upward strands.  Modulo isolated chords all associators give the same
integral, which is rational, the value at the hump is the Kontsevich integral of the hump, and the
normalised integral is the final Kontsevich integral of the link.  For framed links the normalised
integral is invariant under isotopy, so a hump put into a diagram multiplies its integral by the
value at the hump, and a change of framing multiplies it by an exponential of the isolated chord.

Every diagram of a link is a parenthesised tangle without end points, and both integrals are the
closed case of integrals of those tangles.
-/

noncomputable section

namespace Kontsevich.CombinatorialIntegralSanity

open StrandChord ChordDiagram FurtherTheory
open StrandChord.CompletedChordAlgebra (rMatrix pull glue double addStrand)
open StrandChord.Diagram (chord glueSign)

open ParenthesizedDiagram
open ParenthesizedDiagramSanity (x circle kink hopf trefoil)

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-! ### The elements of levels -/

/-- At a crossing alone: `exp(u / 2)` for positive type and `exp(-u / 2)` for negative type. -/
theorem value_crossing (Φ : CompletedChordAlgebra R (Fin 3)) :
    (Level.Shape.value Φ (Level.Shape.crossing true x 0 (hi := by decide)) :
          CompletedChordAlgebra R (Fin 2)) =
        (rMatrix R (0 : Fin 2) 1).val ∧
      (Level.Shape.value Φ (Level.Shape.crossing false x 0 (hi := by decide)) :
          CompletedChordAlgebra R (Fin 2)) =
        (rMatrix R (0 : Fin 2) 1)⁻¹.val :=
  ⟨rfl, rfl⟩

/-- Between other strands the chord of a crossing joins its two strands. -/
theorem value_crossing_inner (Φ : CompletedChordAlgebra R (Fin 3)) :
    (Level.Shape.value Φ (Level.Shape.crossing true (x * x * x) 1 (hi := by decide)) :
        CompletedChordAlgebra R (Fin 4)) =
      (rMatrix R (1 : Fin 4) 2).val :=
  rfl

/-- There is no chord at a maximum or a minimum. -/
theorem value_extrema (Φ : CompletedChordAlgebra R (Fin 3)) :
    Level.Shape.value Φ (Level.Shape.cap (x * x) 1 (hi := by decide)) = 1 ∧
      Level.Shape.value Φ (Level.Shape.cup (x * x) 1 (hi := by decide)) = 1 :=
  ⟨rfl, rfl⟩

/-- A move from `(x x) x` below to `x (x x)` above has the value `Φ`, the reverse move its
inverse. -/
theorem value_move (Φ : CompletedChordAlgebra R (Fin 3)) :
    (Level.Shape.value Φ (Level.Shape.move false x 0 x x x (hi := by decide)) :
        CompletedChordAlgebra R (Fin 3)) = Φ ∧
      (Level.Shape.value Φ (Level.Shape.move true x 0 x x x (hi := by decide)) :
          CompletedChordAlgebra R (Fin 3)) =
        Ring.inverse Φ := by
  have h : (Level.Shape.cabling 0 1 1 1 : Fin 3 → Option (Fin 3)) = some := by
    funext p
    revert p
    decide
  constructor
  · show pull R (Level.Shape.cabling 0 1 1 1 : Fin 3 → Option (Fin 3)) Φ = Φ
    rw [h, CompletedChordAlgebra.pull_some]
  · show pull R (Level.Shape.cabling 0 1 1 1 : Fin 3 → Option (Fin 3)) (Ring.inverse Φ) = _
    rw [h, CompletedChordAlgebra.pull_some]

open Finset in
/-- With the Knizhnik–Zamolodchikov associator the value at a move has in every degree the series of
Le and Murakami in the chords `a` and `b` between neighbouring strands: multiple zeta values and
binomial coefficients times words in `a` and `b`. -/
theorem component_value_move_kz (d : ℕ) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) d
        (Level.Shape.value kzAssociator (Level.Shape.move false x 0 x x x (hi := by decide))) =
      let a := ChordAlgebra.of ℂ (Fin 3) (chord 0 1)
      let b := ChordAlgebra.of ℂ (Fin 3) (chord 1 2)
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ^ d • ∑ l ∈ range (d + 1),
        ∑ p ∈ Fintype.piFinset fun _ : Fin l => Icc 1 d,
          ∑ q ∈ Fintype.piFinset fun _ : Fin l => Icc 1 d,
            if ∑ i, (p i + q i) = d then
              (multipleZeta (List.ofFn fun i =>
                List.replicate (q i - 1) 1 ++ [p i + 1]).reverse.flatten : ℂ) •
                ∑ r ∈ Fintype.piFinset fun i => range (p i + 1),
                  ∑ s ∈ Fintype.piFinset fun i => range (q i + 1),
                    ((-1) ^ (∑ i, (r i + (q i - s i))) *
                      ∏ i, ((p i).choose (r i) * (q i).choose (s i) : ℂ)) •
                      (b ^ (∑ i, s i) *
                        (List.ofFn fun i => a ^ (p i - r i) * b ^ (q i - s i)).prod *
                          a ^ ∑ i, r i)
            else 0 := by
  refine (congrArg _ (value_move kzAssociator).1).trans ?_
  exact Checks.KZCoefficients.component_kzAssociator d

/-- A word of two points is the doubling of a strand, the first strand for `A` and the last for
`C`. -/
theorem value_move_double (Φ : CompletedChordAlgebra R (Fin 3)) :
    (Level.Shape.value Φ (Level.Shape.move false x 0 (x * x) x x (hi := by decide)) :
        CompletedChordAlgebra R (Fin 4)) =
        double R 0 Φ ∧
      (Level.Shape.value Φ (Level.Shape.move false x 0 x x (x * x) (hi := by decide)) :
          CompletedChordAlgebra R (Fin 4)) =
        double R 2 Φ := by
  have h0 : (Level.Shape.cabling 0 2 1 1 : Fin 4 → Option (Fin 3)) =
      fun a => some ((0 : Fin 3).predAbove a) := by
    funext p
    revert p
    decide
  have h2 : (Level.Shape.cabling 0 1 1 2 : Fin 4 → Option (Fin 3)) =
      fun a => some ((2 : Fin 3).predAbove a) := by
    funext p
    revert p
    decide
  constructor
  · show pull R (Level.Shape.cabling 0 2 1 1 : Fin 4 → Option (Fin 3)) Φ = _
    rw [h0]
    rfl
  · show pull R (Level.Shape.cabling 0 1 1 2 : Fin 4 → Option (Fin 3)) Φ = _
    rw [h2]
    rfl

/-- The strands over three words of one, two and one points that begin at the second place: the
first point and the last one have none, the point of `A` has the first strand. -/
theorem cabling_values :
    (Level.Shape.cabling 1 1 2 1 : Fin 6 → Option (Fin 3)) =
      ![none, some 0, some 1, some 1, some 2, none] := by
  decide

/-- A move at an inner place leaves the strands on its left without chords. -/
theorem value_move_inner (Φ : CompletedChordAlgebra R (Fin 3)) :
    (Level.Shape.value Φ (Level.Shape.move false (x * x) 1 x x x (hi := by decide)) :
        CompletedChordAlgebra R (Fin 4)) =
      addStrand R 0 Φ := by
  have h : (Level.Shape.cabling 1 1 1 1 : Fin 4 → Option (Fin 3)) =
      Fin.insertNth (α := fun _ => Option (Fin 3)) 0 none (fun a => some a) := by
    funext p
    revert p
    decide
  show pull R (Level.Shape.cabling 1 1 1 1 : Fin 4 → Option (Fin 3)) Φ = _
  rw [h]
  rfl

/-! ### The strands and their circles -/

variable {k : ℕ} (D : ParenthesizedDiagram k)

/-- The points of the cuts are listed without repetition. -/
theorem nodup_cutPoints : (Level.cutPoints D.dirs D.levels.length).Nodup := by
  unfold Level.cutPoints
  rw [List.nodup_flatMap]
  refine ⟨fun j _ => List.nodup_range.map fun a b h => (Prod.mk.inj h).2, ?_⟩
  refine List.Pairwise.imp (fun {a b} hab => ?_) (List.nodup_range (n := D.levels.length))
  intro z hz hz'
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hz
  obtain ⟨p', -, e⟩ := List.mem_map.mp hz'
  exact hab (Prod.mk.inj e).1.symm

/-- The strands of a component are those whose component it is, each listed once. -/
theorem mem_strandsAlong :
    (∀ (s : D.Strand) (c : Fin k), s ∈ D.strandsAlong c ↔ D.componentOf s = c) ∧
      ∀ c, (D.strandsAlong c).Nodup := by
  have hnd : (List.ofFn D.walk).flatten.Nodup :=
    D.covers.nodup_iff.mpr (nodup_cutPoints D)
  obtain ⟨hnd1, hnd2⟩ := List.nodup_flatten.mp hnd
  have hmem : ∀ s : D.Strand, s.1 ∈ D.walk (D.componentOf s) := by
    intro s
    have hlt : (List.ofFn D.walk).findIdx (fun l => decide (s.1 ∈ l)) <
        (List.ofFn D.walk).length := by
      rw [List.length_ofFn]
      exact D.findIdx_walk_lt s
    have h := List.findIdx_getElem (w := hlt)
    rw [List.getElem_ofFn] at h
    exact of_decide_eq_true h
  have huniq : ∀ (s : D.Strand) (c c' : Fin k), s.1 ∈ D.walk c → s.1 ∈ D.walk c' → c = c' := by
    intro s c c' hc hc'
    by_contra hne
    rw [List.pairwise_ofFn] at hnd2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hnd2 hlt hc hc'
    · exact hnd2 hlt hc' hc
  refine ⟨fun s c => ?_, fun c => ?_⟩
  · unfold strandsAlong
    rw [List.mem_pmap]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact huniq _ _ _ (hmem _) ha
    · rintro rfl
      exact ⟨s.1, hmem s, rfl⟩
  · exact (hnd1 _ ((List.mem_ofFn' _ _).mpr ⟨c, rfl⟩)).pmap fun a _ b _ e =>
      congrArg Subtype.val e

/-! ### Series that begin with one -/

omit [Algebra ℚ R] in
/-- A series that begins with `1` has an inverse that begins with `1`; without a term of degree
one the inverse has none either and its term of degree two is the negative. -/
theorem component_inverse {ι : Type*} [DecidableEq ι] {y : CompletedChordAlgebra R ι}
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R ι) 0 y = 1) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) 0 (Ring.inverse y) = 1 ∧
      (GradedCompletion.component (ChordAlgebra.degreePart R ι) 1 y = 0 →
        GradedCompletion.component (ChordAlgebra.degreePart R ι) 1 (Ring.inverse y) = 0 ∧
          GradedCompletion.component (ChordAlgebra.degreePart R ι) 2 (Ring.inverse y) =
            -GradedCompletion.component (ChordAlgebra.degreePart R ι) 2 y) := by
  have hu : IsUnit y := GradedCompletion.isUnit_of_component_zero_eq_one _ h0
  have e := congrArg (GradedCompletion.component (ChordAlgebra.degreePart R ι) 0)
    (Ring.mul_inverse_cancel y hu)
  rw [GradedCompletion.component_zero_mul, h0, one_mul, GradedCompletion.component_zero_one] at e
  refine ⟨e, fun h1 => ?_⟩
  have e1 := congrArg (GradedCompletion.component (ChordAlgebra.degreePart R ι) 1)
    (Ring.mul_inverse_cancel y hu)
  rw [GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one, GradedCompletion.component_one,
    if_neg (by decide)] at e1
  simp only [Nat.sub_zero, Nat.sub_self, h0, h1, one_mul, zero_mul, add_zero] at e1
  refine ⟨e1, ?_⟩
  have e2 := congrArg (GradedCompletion.component (ChordAlgebra.degreePart R ι) 2)
    (Ring.mul_inverse_cancel y hu)
  rw [GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    GradedCompletion.component_one, if_neg (by decide)] at e2
  simp only [Nat.sub_zero, Nat.sub_self, h0, h1, e, one_mul, zero_mul, add_zero, mul_one] at e2
  exact eq_neg_of_add_eq_zero_left e2

omit [Algebra ℚ R] in
/-- A product of series that begin with `1` begins with `1`; its term of degree one is the sum of
their terms of degree one, and when these vanish its term of degree two is the sum of theirs. -/
theorem component_prod {ι : Type*} [DecidableEq ι] (L : List (CompletedChordAlgebra R ι))
    (h0 : ∀ y ∈ L, GradedCompletion.component (ChordAlgebra.degreePart R ι) 0 y = 1) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) 0 L.prod = 1 ∧
      GradedCompletion.component (ChordAlgebra.degreePart R ι) 1 L.prod =
        (L.map (GradedCompletion.component (ChordAlgebra.degreePart R ι) 1)).sum ∧
      ((∀ y ∈ L, GradedCompletion.component (ChordAlgebra.degreePart R ι) 1 y = 0) →
        GradedCompletion.component (ChordAlgebra.degreePart R ι) 2 L.prod =
          (L.map (GradedCompletion.component (ChordAlgebra.degreePart R ι) 2)).sum) := by
  induction L with
  | nil =>
    refine ⟨GradedCompletion.component_zero_one, ?_, fun _ => ?_⟩ <;>
      rw [List.prod_nil, GradedCompletion.component_one, if_neg (by decide)] <;> rfl
  | cons y L ih =>
    obtain ⟨i0, i1, i2⟩ := ih fun z hz => h0 z (List.mem_cons_of_mem _ hz)
    have hy := h0 y List.mem_cons_self
    rw [List.prod_cons]
    refine ⟨by rw [GradedCompletion.component_zero_mul, hy, i0, mul_one], ?_, fun h1 => ?_⟩
    · rw [GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.sub_zero, Nat.sub_self, hy, i0, i1, one_mul, mul_one, List.map_cons,
        List.sum_cons]
      rw [add_comm]
    · rw [GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.sub_zero, Nat.sub_self, hy, i0, h1 y List.mem_cons_self,
        i2 fun z hz => h1 z (List.mem_cons_of_mem _ hz), one_mul, mul_one, zero_mul,
        List.map_cons, List.sum_cons, add_zero]
      rw [add_comm]

/-- The levels may be multiplied in any order. -/
theorem commute_levelValue (Φ : CompletedChordAlgebra R (Fin 3)) (i j : Fin D.levels.length) :
    Commute (D.levelValue Φ i) (D.levelValue Φ j) :=
  FurtherNotions.commute_levelValue D Φ i j

/-- A crossing, a maximum, a minimum and, for `Φ` beginning with `1`, a move begin with `1`. -/
theorem component_zero_levelValue (Φ : CompletedChordAlgebra R (Fin 3))
    (hΦ : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (j : Fin D.levels.length) :
    GradedCompletion.component (ChordAlgebra.degreePart R D.Strand) 0 (D.levelValue Φ j) = 1 := by
  have h : ∀ l : Level.Shape,
      GradedCompletion.component (ChordAlgebra.degreePart R (Fin l.width)) 0
        (Level.Shape.value Φ l) = 1 := by
    intro l
    cases l with
    | crossing pos t i =>
      simp only [Level.Shape.value]
      split_ifs
      · simp only [CompletedChordAlgebra.component_zero_rMatrix]
      · simp only [CompletedChordAlgebra.component_zero_rMatrix_inv]
      · exact GradedCompletion.component_zero_one
    | cap t i => simp only [Level.Shape.value, GradedCompletion.component_zero_one]
    | cup t i => simp only [Level.Shape.value, GradedCompletion.component_zero_one]
    | move rev t i A B C =>
      simp only [Level.Shape.value]
      rw [CompletedChordAlgebra.component_pull]
      cases rev
      · simp only [Bool.false_eq_true, if_false, hΦ, map_one]
      · simp only [if_true, (component_inverse hΦ).1, map_one]
  unfold levelValue
  rw [CompletedChordAlgebra.component_pull, h, map_one]

/-- The term of a degree of the integral is the closure of the composed levels in that degree,
the strands directed upwards turned. -/
theorem integral_apply (Φ : CompletedChordAlgebra R (Fin 3)) (d : ℕ) :
    (D.combinatorialIntegral Φ d : Space R k) =
      ChordAlgebra.closures R D.componentOf D.strandsAlong
        (ChordAlgebra.glue R (fun s : D.Strand => (s, 0)) (fun s => D.isUp s.1)
          (GradedCompletion.component (ChordAlgebra.degreePart R D.Strand) d
            (List.ofFn (D.levelValue Φ)).prod)) := by
  show ChordAlgebra.closures R _ _ _ = _
  unfold composite
  rw [CompletedChordAlgebra.component_glue]

omit [Algebra ℚ R] in
/-- Turning strands does nothing to the element without chords, and its closure is the diagram
without chords. -/
theorem closures_glue_one :
    ChordAlgebra.closures R D.componentOf D.strandsAlong
        (ChordAlgebra.glue R (fun s : D.Strand => (s, 0)) (fun s => D.isUp s.1) 1) =
      Space.of R (OnCircles.mk (fun _ : Fin k => []) isCode_empty) := by
  have ho := (mem_strandsAlong D).1
  rw [ChordAlgebra.glue_one fun _ _ h => (Prod.mk.inj h).1,
    show (1 : ChordAlgebra R D.Strand) = ChordAlgebra.of R D.Strand 1 from (map_one _).symm,
    ChordAlgebra.closures_of R fun s => (ho s _).mpr rfl]
  unfold Diagram.closuresClass Space.ofLines
  classical
  simp only [Diagram.chords_one, Finset.image_empty, linesWord_empty]
  rw [Space.ofWords_of_isCode R isCode_empty]

omit [Algebra ℚ R] in
/-- Turning the strands directed upwards has the signs of the operations `S_k` on the strands
directed downwards: `-1` for each end of a chord on one of these.  So every diagram of chords is
closed up along the directions of the strands with the signs of the book, whatever `Φ` is. -/
theorem closures_turn_eq (E : Diagram D.Strand) :
    ChordAlgebra.closures R D.componentOf D.strandsAlong
        (ChordAlgebra.glue R (fun s => (s, 0)) (fun s => D.isUp s.1) (ChordAlgebra.of R _ E)) =
      (-1 : ℤ) ^ ((Raw.points E.chords).filter fun z => D.isUp z.1.1 = false).card •
        (E.glue (fun s => (s, 0)) fun s => D.isUp s.1).closuresClass R D.componentOf
          D.strandsAlong := by
  have ho := (mem_strandsAlong D).1
  rw [ChordAlgebra.glue_of R (fun _ _ h => (Prod.mk.inj h).1), map_zsmul,
    ChordAlgebra.closures_of R fun s => (ho s _).mpr rfl, ← E.glueSign_not]
  unfold glueSign
  simp only [Bool.not_eq_true']

/-- **The strands may as well be taken upwards**, as in the book: with the operations `S_k` on the
strands directed downwards, level by level, and every strand followed from the bottom to the top,
the integral is the same, for every diagram and every `Φ`. -/
theorem integral_eq_upward (Φ : CompletedChordAlgebra R (Fin 3)) (d : ℕ) :
    (D.combinatorialIntegral Φ d : Space R k) =
      ChordAlgebra.closures R D.componentOf D.strandsAlong
        (GradedCompletion.component (ChordAlgebra.degreePart R D.Strand) d
          (glue R (fun s => (s, 0)) (fun _ => true)
            (List.ofFn fun j => glue R (fun s => (s, 0)) (fun s => !D.isUp s.1)
              (D.levelValue Φ j)).prod)) := by
  rw [← composite_eq_glue_upward]
  rfl

/-- The integral begins with the diagram without chords, for every diagram. -/
theorem integral_zero (Φ : CompletedChordAlgebra R (Fin 3))
    (hΦ : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    (D.combinatorialIntegral Φ 0 : Space R k) =
      Space.of R (OnCircles.mk (fun _ : Fin k => []) isCode_empty) := by
  rw [integral_apply, (component_prod (List.ofFn (D.levelValue Φ)) (by
    intro y hy
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hy
    exact component_zero_levelValue D Φ hΦ j)).1, closures_glue_one]

/-- So the value at the hump is invertible. -/
theorem isUnit_humpValue (Φ : CompletedChordAlgebra R (Fin 3))
    (hΦ : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    IsUnit (humpValue Φ) := by
  refine Space.Completed.isUnit_of_apply_zero _ ?_
  rw [Space.one_eq_of]
  exact integral_zero ParenthesizedDiagram.hump Φ hΦ

/-! ### Chords on turned strands -/

omit [Algebra ℚ R] in
/-- Turning strands leaves a chord between two different strands in place, with a sign for each
turned one. -/
theorem glue_chord_turn {ι : Type*} [DecidableEq ι] (r : ι → Bool) {a b : ι} (h : a ≠ b) :
    ChordAlgebra.glue R (fun s : ι => (s, 0)) r (ChordAlgebra.of R ι (chord a b)) =
      ((if r a then -1 else 1) * (if r b then -1 else 1) : ℤ) •
        ChordAlgebra.of R ι (chord a b) := by
  have hp : Function.Injective (fun s : ι => (s, 0)) := fun _ _ e => (Prod.mk.inj e).1
  rw [ChordAlgebra.glue_of R hp]
  congr 1
  · unfold glueSign
    rw [StrandChord.Diagram.chords_chord h, Raw.points_singleton]
    have hne : ((a, 0) : ι × ℕ) ≠ (b, 0) := fun e => h (Prod.mk.inj e).1
    cases ha : r a <;> cases hb : r b <;>
      simp [Finset.filter_insert, Finset.filter_singleton, ha, hb, hne]
  · congr 1
    have he : Function.Injective fun s : ι => ((s, 0) : ι × ℕ).1 := fun _ _ e => e
    conv_rhs => rw [← StrandChord.Diagram.glue_chord_of_injective_fst (p := fun s : ι => (s, 0))
      he h]
    unfold StrandChord.Diagram.glue
    have hpts : ∀ z ∈ Raw.points (chord a b).chords, z = (a, 0) ∨ z = (b, 0) := by
      intro z hz
      rw [StrandChord.Diagram.chords_chord h, Raw.points_singleton] at hz
      simpa using hz
    refine StrandChord.Diagram.ofRaw_image_eq_of_order
      (StrandChord.Diagram.isValid_chords _) ?_ (fun _ _ => rfl) ?_
    · intro z hz z' hz' e
      rcases hpts z hz with rfl | rfl <;> rcases hpts z' hz' with rfl | rfl <;>
        simp_all [StrandChord.Diagram.gluePt]
    · intro z hz z' hz' e hlt
      rcases hpts z hz with rfl | rfl <;> rcases hpts z' hz' with rfl | rfl <;>
        simp_all [StrandChord.Diagram.gluePt]

omit [Algebra ℚ R] in
/-- The closure of one chord between two strands. -/
theorem closures_chord {a b : D.Strand} (h : a ≠ b) {w : Fin k → List ℕ} (hw : IsCode w)
    (hcode : ∀ i, ((D.strandsAlong i).flatMap fun s =>
      if a = s ∨ b = s then [0] else []) = w i) :
    ChordAlgebra.closures R D.componentOf D.strandsAlong
        (ChordAlgebra.of R D.Strand (chord a b)) = Space.of R (OnCircles.mk w hw) := by
  obtain ⟨ho, hnd⟩ := mem_strandsAlong D
  have key := ChordAlgebra.closures_glue_const_prod_chord R ho hnd [(0, a, b)]
    (by simpa using h) (by simp) id (fun _ _ _ _ e => e) false
  rw [ChordAlgebra.glue_self R (fun _ => 0)] at key
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Bool.false_eq_true, if_false, id] at key
  rw [key, ← Space.ofWords_of_isCode R hw]
  congr 1
  funext i
  rw [← hcode i]
  refine List.flatMap_congr fun s _ => ?_
  by_cases hs : a = s ∨ b = s <;> simp [hs]

omit [Algebra ℚ R] in
/-- The closure of a product of named chords, the strands directed upwards turned. -/
private theorem closures_turn_prod (cs : List (ℕ × D.Strand × D.Strand))
    (hcs : ∀ c ∈ cs, c.2.1 ≠ c.2.2) (hT : (cs.map Prod.fst).Nodup) {w : Fin k → List ℕ}
    (hw : IsCode w) (hcode : ∀ i, ((D.strandsAlong i).flatMap fun s =>
      if D.isUp s.1 then ((cs.filter fun c => c.2.1 = s ∨ c.2.2 = s).map Prod.fst).reverse
      else (cs.filter fun c => c.2.1 = s ∨ c.2.2 = s).map Prod.fst) = w i) :
    ChordAlgebra.closures R D.componentOf D.strandsAlong
        (ChordAlgebra.glue R (fun s : D.Strand => (s, 0)) (fun s => D.isUp s.1)
          ((cs.map fun c => ChordAlgebra.of R D.Strand (chord c.2.1 c.2.2)).prod)) =
      glueSign (fun s : D.Strand => D.isUp s.1) ((cs.map fun c => chord c.2.1 c.2.2).prod) •
        Space.of R (OnCircles.mk w hw) := by
  obtain ⟨ho, hnd⟩ := mem_strandsAlong D
  exact TurnedChords.closures_turn_prod ho hnd _ cs hcs hT hw hcode

/-! ### The circle, the kinks, the Hopf link, the hump -/

/-- The diagram of one chord with both ends on one circle. -/
def isolatedChord : OnCircles 1 := OnCircles.mk ![[0, 0]] (by decide)

/-- The diagram of one chord joining two circles. -/
def mixedChord : OnCircles 2 := OnCircles.mk ![[0], [0]] (by decide)

/-- The diagram of two chords that cross. -/
def crossedChords : OnCircles 1 := OnCircles.mk ![[0, 1, 0, 1]] (by decide)

/-- The diagram of two chords that do not cross. -/
def parallelChords : OnCircles 1 := OnCircles.mk ![[0, 0, 1, 1]] (by decide)

/-- **The round circle has the value `1`**, whatever `Φ` is. -/
theorem integral_circle (Φ : CompletedChordAlgebra R (Fin 3)) :
    circle.combinatorialIntegral Φ = 1 := by
  have h : ∀ j : Fin circle.levels.length, circle.levelValue Φ j = 1 := by
    rintro ⟨j, hj⟩
    have hj' : j < 2 := hj
    unfold levelValue
    interval_cases j <;> exact map_one _
  have hprod : (List.ofFn (circle.levelValue Φ)).prod = 1 := by
    refine List.prod_eq_one fun y hy => ?_
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hy
    exact h j
  funext d
  apply Subtype.ext
  rw [integral_apply, hprod, Space.Completed.one_apply, GradedCompletion.component_one,
    Space.one_eq_of]
  split_ifs with hd
  · exact closures_glue_one circle
  · rw [map_zero, map_zero]

/-- **The empty link has the value `1`**, the chord diagram without circles, also when it is
normalised. -/
theorem integral_of_levels_eq_nil (D : ParenthesizedDiagram 0) (hD : D.levels = [])
    (Φ : CompletedChordAlgebra R (Fin 3)) :
    D.normalizedCombinatorialIntegral Φ = D.combinatorialIntegral Φ ∧
      ∀ d, (D.combinatorialIntegral Φ d : Space R 0) =
        if d = 0 then Space.of R (OnCircles.mk (fun _ => []) isCode_empty) else 0 := by
  refine ⟨rfl, fun d => ?_⟩
  have hprod : (List.ofFn (D.levelValue Φ)).prod = 1 := by
    refine List.prod_eq_one fun y hy => ?_
    obtain ⟨j, -⟩ := (List.mem_ofFn' _ _).mp hy
    exact absurd j.2 (by simp [hD])
  rw [integral_apply, hprod, GradedCompletion.component_one]
  split_ifs with hd
  · exact closures_glue_one D
  · rw [map_zero, map_zero]

/-- The numbers of maxima. -/
theorem numMaxima_values :
    ParenthesizedDiagram.hump.numMaxima 0 = 2 ∧ circle.numMaxima 0 = 1 ∧
      (kink true).numMaxima 0 = 1 ∧
      (hopf true).numMaxima 0 = 1 ∧ (hopf true).numMaxima 1 = 1 := by
  decide

/-- Both diagrams of the trefoil have two maxima. -/
theorem numMaxima_trefoil (b : Bool) : (trefoil b).numMaxima 0 = 2 := by
  cases b <;> decide +kernel

/-- **The maxima of all components together are the levels with a maximum**, and every component
has one. -/
theorem sum_numMaxima :
    ∑ c, D.numMaxima c = D.levels.countP (fun l => match l with
      | .cap _ _ => true
      | _ => false) ∧
      ∀ c, 0 < D.numMaxima c :=
  ⟨StatementNotions.CombinatorialKontsevich.sum_numMaxima D,
    StatementNotions.CombinatorialKontsevich.numMaxima_pos D⟩

/-- Every component has as many minima as maxima. -/
theorem countP_minima_eq (c : Fin k) :
    ((List.finRange D.levels.length).countP fun j => match D.levels[j] with
      | .cup _ i => decide (((j : ℕ), i) ∈ D.walk c)
      | _ => false) = D.numMaxima c :=
  FurtherNotions.countP_minima_eq_numMaxima D c

/-- **Every component has its own number of maxima**: when the hump is put above the circle, they
keep their two maxima and their one. -/
theorem numMaxima_hump_above_circle : ∃ E : ParenthesizedDiagram 2,
    E.slices = ParenthesizedDiagram.hump.slices ++ circle.slices ∧
      E.numMaxima 0 = 2 ∧ E.numMaxima 1 = 1 := by
  obtain ⟨E, hs, hl, hr⟩ := ParenthesizedDiagram.hump.exists_product circle
  obtain ⟨h, h'⟩ := StatementNotions.CombinatorialKontsevich.numMaxima_product _ _ hs hl hr
  exact ⟨E, hs, (h 0).trans numMaxima_values.1, (h' 0).trans numMaxima_values.2.1⟩

/-- The value `Z_Φ(H)` is the integral of the hump. -/
theorem humpValue_eq (Φ : CompletedChordAlgebra R (Fin 3)) :
    humpValue Φ = ParenthesizedDiagram.hump.combinatorialIntegral Φ := rfl

/-- **The circle and the hump, both unknots with framing `0`, have the same normalised
integral**, the inverse of `Z_Φ(H)`. -/
theorem normalized_circle_hump (Φ : CompletedChordAlgebra R (Fin 3))
    (hΦ : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    circle.normalizedCombinatorialIntegral Φ = Ring.inverse (humpValue Φ) ∧
      ParenthesizedDiagram.hump.normalizedCombinatorialIntegral Φ = Ring.inverse (humpValue Φ) := by
  constructor
  · show Space.Completed.connectedSum 0 (Ring.inverse (humpValue Φ) ^ circle.numMaxima 0)
      (circle.combinatorialIntegral Φ) = _
    rw [integral_circle, numMaxima_values.2.1, pow_one, ← Space.Completed.mul_eq_connectedSum,
      mul_one]
  · show Space.Completed.connectedSum 0 (Ring.inverse (humpValue Φ) ^
        ParenthesizedDiagram.hump.numMaxima 0) (humpValue Φ) = _
    rw [numMaxima_values.1, ← Space.Completed.mul_eq_connectedSum, pow_two, mul_assoc,
      Ring.inverse_mul_cancel _ (isUnit_humpValue Φ hΦ), mul_one]

/-- **On the Hopf link each circle is normalised**: both have one maximum, and the value at the
hump joined to each of them turns the normalised integral back into the integral. -/
theorem normalized_hopf (Φ : CompletedChordAlgebra R (Fin 3))
    (hΦ : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    Space.Completed.connectedSum 0 (humpValue Φ)
        (Space.Completed.connectedSum 1 (humpValue Φ)
          ((hopf true).normalizedCombinatorialIntegral Φ)) =
      (hopf true).combinatorialIntegral Φ := by
  have hi := Ring.mul_inverse_cancel _ (isUnit_humpValue Φ hΦ)
  show Space.Completed.connectedSum 0 _ (Space.Completed.connectedSum 1 _
    (Space.Completed.connectedSum 0 (Ring.inverse (humpValue Φ) ^ (hopf true).numMaxima 0)
      (Space.Completed.connectedSum 1 (Ring.inverse (humpValue Φ) ^ (hopf true).numMaxima 1)
        ((hopf true).combinatorialIntegral Φ)))) = _
  rw [numMaxima_values.2.2.2.1, numMaxima_values.2.2.2.2, pow_one,
    Space.Completed.connectedSum_connectedSum_comm 1 0, ← Space.Completed.connectedSum_mul, hi,
    Space.Completed.connectedSum_one, ← Space.Completed.connectedSum_mul, hi,
    Space.Completed.connectedSum_one]

/-- The term of degree one of the composed levels: the turned sum of the terms of the levels. -/
theorem integral_one (Φ : CompletedChordAlgebra R (Fin 3))
    (hΦ : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (g : ℕ → ChordAlgebra R D.Strand)
    (hg : ∀ j : Fin D.levels.length,
      GradedCompletion.component (ChordAlgebra.degreePart R D.Strand) 1 (D.levelValue Φ j) =
        g j) :
    (D.combinatorialIntegral Φ 1 : Space R k) =
      ChordAlgebra.closures R D.componentOf D.strandsAlong
        (ChordAlgebra.glue R (fun s : D.Strand => (s, 0)) (fun s => D.isUp s.1)
          ((List.range D.levels.length).map g).sum) := by
  rw [integral_apply, (component_prod (List.ofFn (D.levelValue Φ)) (by
    intro y hy
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hy
    exact component_zero_levelValue D Φ hΦ j)).2.1, List.map_ofFn,
    show (GradedCompletion.component (ChordAlgebra.degreePart R D.Strand) 1 ∘ D.levelValue Φ) =
      fun j : Fin D.levels.length => g j from funext hg]
  congr 3
  rw [← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
  rfl

/-- A level without chords has no term of degree one. -/
theorem component_one_levelValue_eq_zero (Φ : CompletedChordAlgebra R (Fin 3))
    (j : Fin D.levels.length) (h : Level.Shape.value Φ D.levels[j] = 1) :
    GradedCompletion.component (ChordAlgebra.degreePart R D.Strand) 1 (D.levelValue Φ j) = 0 := by
  unfold levelValue
  rw [h, map_one, GradedCompletion.component_one, if_neg (by decide)]

/-- A move has no term of degree one when `Φ` has none. -/
theorem component_one_levelValue_move (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (h1 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0)
    (j : Fin D.levels.length) {rev : Bool} {t : FreeMagma Unit} {i : ℕ}
    {A B C : FreeMagma Unit} {hi : i < t.length}
    (h : D.levels[j] = Level.Shape.move rev t i A B C (hi := hi)) :
    GradedCompletion.component (ChordAlgebra.degreePart R D.Strand) 1 (D.levelValue Φ j) = 0 := by
  have : ∀ l : Level.Shape, l = Level.Shape.move rev t i A B C (hi := hi) →
      GradedCompletion.component (ChordAlgebra.degreePart R (Fin l.width)) 1
        (Level.Shape.value Φ l) = 0 := by
    rintro l rfl
    simp only [Level.Shape.value]
    rw [CompletedChordAlgebra.component_pull]
    cases rev
    · simp only [Bool.false_eq_true, if_false, h1, map_zero]
    · simp only [if_true, ((component_inverse h0).2 h1).1, map_zero]
  unfold levelValue
  rw [CompletedChordAlgebra.component_pull, this _ h, map_zero]

/-- The term of degree one of `exp(-u / 2)`. -/
theorem component_one_rMatrix_inv {ι : Type*} [DecidableEq ι] (a b : ι) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) 1 (rMatrix R a b)⁻¹.val =
      -(algebraMap ℚ R 2⁻¹ • ChordAlgebra.of R ι (chord a b)) := by
  show GradedCompletion.component _ 1
    (GradedCompletion.exp (-CompletedChordAlgebra.halfChord R a b)) = _
  rw [GradedCompletion.component_one_exp, map_neg, CompletedChordAlgebra.component_halfChord,
    if_pos rfl]

omit [Algebra ℚ R] in
/-- The placing of a chord between two strands over which one strand lies each. -/
theorem pull_chord {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]
    {f : κ → Option ι} {i j : ι} (h : i ≠ j) {a b : κ}
    (ha : Finset.univ.filter (fun x => f x = some i) = {a})
    (hb : Finset.univ.filter (fun x => f x = some j) = {b}) :
    ChordAlgebra.pull R f (ChordAlgebra.of R ι (chord i j)) =
      ChordAlgebra.of R κ (chord a b) := by
  rw [ChordAlgebra.pull_of_chord R f h, ha, hb, Finset.sum_singleton, Finset.sum_singleton]

/-- The kink of positive type, one strand directed upwards, is a negative kink: **its term of
degree one is minus half the isolated chord**, and the other kink has plus half of it; in both
cases half the self-writhe times the isolated chord. -/
theorem integral_one_kink (Φ : CompletedChordAlgebra R (Fin 3))
    (hΦ : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    ((kink true).combinatorialIntegral Φ 1 : Space R 1) =
        -(algebraMap ℚ R 2⁻¹ • Space.of R isolatedChord) ∧
      ((kink false).combinatorialIntegral Φ 1 : Space R 1) =
        algebraMap ℚ R 2⁻¹ • Space.of R isolatedChord := by
  constructor
  · rw [integral_one (kink true) Φ hΦ (fun j => if j = 1 then algebraMap ℚ R 2⁻¹ •
      ChordAlgebra.of R (kink true).Strand
        (chord ⟨(1, 0), by decide⟩ ⟨(1, 1), by decide⟩) else 0)]
    · show ChordAlgebra.closures R _ _ (ChordAlgebra.glue R _ _ (((List.range 3).map _).sum)) = _
      simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_ne_one, if_false, if_true,
        OfNat.ofNat_ne_one, add_zero, zero_add]
      rw [map_smul, glue_chord_turn _ (by decide), map_smul, map_zsmul,
        closures_chord (kink true) (w := ![[0, 0]]) (by decide) (by decide) (by decide)]
      show algebraMap ℚ R 2⁻¹ • (-1 : ℤ) • Space.of R isolatedChord = _
      rw [neg_one_zsmul, smul_neg]
    · rintro ⟨j, hj⟩
      have hj' : j < 3 := hj
      interval_cases j
      · exact component_one_levelValue_eq_zero _ _ _ rfl
      · unfold levelValue
        rw [CompletedChordAlgebra.component_pull, if_pos rfl]
        show ChordAlgebra.pull R (fun s : (kink true).Strand =>
            if h : s.1.1 = 1 ∧ s.1.2 < 2 then some (⟨s.1.2, h.2⟩ : Fin 2) else none)
          (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) 1
            (rMatrix R (0 : Fin 2) 1).val) = _
        rw [CompletedChordAlgebra.component_one_rMatrix, map_smul]
        exact congrArg _ (pull_chord (by decide) (by decide) (by decide))
      · exact component_one_levelValue_eq_zero _ _ _ rfl
  · rw [integral_one (kink false) Φ hΦ (fun j => if j = 1 then -(algebraMap ℚ R 2⁻¹ •
      ChordAlgebra.of R (kink false).Strand
        (chord ⟨(1, 0), by decide⟩ ⟨(1, 1), by decide⟩)) else 0)]
    · show ChordAlgebra.closures R _ _ (ChordAlgebra.glue R _ _ (((List.range 3).map _).sum)) = _
      simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_ne_one, if_false, if_true,
        OfNat.ofNat_ne_one, add_zero, zero_add]
      rw [map_neg, map_smul, glue_chord_turn _ (by decide), map_neg, map_smul, map_zsmul,
        closures_chord (kink false) (w := ![[0, 0]]) (by decide) (by decide) (by decide)]
      show -(algebraMap ℚ R 2⁻¹ • (-1 : ℤ) • Space.of R isolatedChord) = _
      rw [neg_one_zsmul, smul_neg, neg_neg]
    · rintro ⟨j, hj⟩
      have hj' : j < 3 := hj
      interval_cases j
      · exact component_one_levelValue_eq_zero _ _ _ rfl
      · unfold levelValue
        rw [CompletedChordAlgebra.component_pull, if_pos rfl]
        show ChordAlgebra.pull R (fun s : (kink false).Strand =>
            if h : s.1.1 = 1 ∧ s.1.2 < 2 then some (⟨s.1.2, h.2⟩ : Fin 2) else none)
          (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) 1
            (rMatrix R (0 : Fin 2) 1)⁻¹.val) = _
        rw [component_one_rMatrix_inv, map_neg, map_smul]
        exact congrArg (fun y => -(algebraMap ℚ R 2⁻¹ • y))
          (pull_chord (by decide) (by decide) (by decide))
      · exact component_one_levelValue_eq_zero _ _ _ rfl

/-- The level of positive type at the crossing `j` of the Hopf link, in degree one. -/
theorem component_one_levelValue_hopf (Φ : CompletedChordAlgebra R (Fin 3)) :
    (GradedCompletion.component (ChordAlgebra.degreePart R (hopf true).Strand) 1
        ((hopf true).levelValue Φ ⟨4, show 4 < 10 by decide⟩) =
      algebraMap ℚ R 2⁻¹ • ChordAlgebra.of R (hopf true).Strand
        (chord ⟨(4, 1), by decide⟩ ⟨(4, 2), by decide⟩)) ∧
    GradedCompletion.component (ChordAlgebra.degreePart R (hopf true).Strand) 1
        ((hopf true).levelValue Φ ⟨5, show 5 < 10 by decide⟩) =
      algebraMap ℚ R 2⁻¹ • ChordAlgebra.of R (hopf true).Strand
        (chord ⟨(5, 1), by decide⟩ ⟨(5, 2), by decide⟩) := by
  constructor
  · unfold levelValue
    rw [CompletedChordAlgebra.component_pull]
    show ChordAlgebra.pull R (fun s : (hopf true).Strand =>
        if h : s.1.1 = 4 ∧ s.1.2 < 4 then some (⟨s.1.2, h.2⟩ : Fin 4) else none)
      (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 4)) 1
        (rMatrix R (1 : Fin 4) 2).val) = _
    rw [CompletedChordAlgebra.component_one_rMatrix, map_smul]
    exact congrArg _ (pull_chord (by decide) (by decide) (by decide))
  · unfold levelValue
    rw [CompletedChordAlgebra.component_pull]
    show ChordAlgebra.pull R (fun s : (hopf true).Strand =>
        if h : s.1.1 = 5 ∧ s.1.2 < 4 then some (⟨s.1.2, h.2⟩ : Fin 4) else none)
      (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 4)) 1
        (rMatrix R (1 : Fin 4) 2).val) = _
    rw [CompletedChordAlgebra.component_one_rMatrix, map_smul]
    exact congrArg _ (pull_chord (by decide) (by decide) (by decide))

/-- **The Hopf link with linking number `-1` has minus the chord between its circles as term of
degree one**, for every `Φ` without such a term. -/
theorem integral_one_hopf (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (h1 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0) :
    ((hopf true).combinatorialIntegral Φ 1 : Space R 2) = -Space.of R mixedChord := by
  rw [integral_one (hopf true) Φ h0 (fun j =>
    if j = 4 then algebraMap ℚ R 2⁻¹ • ChordAlgebra.of R (hopf true).Strand
        (chord ⟨(4, 1), by decide⟩ ⟨(4, 2), by decide⟩)
    else if j = 5 then algebraMap ℚ R 2⁻¹ • ChordAlgebra.of R (hopf true).Strand
        (chord ⟨(5, 1), by decide⟩ ⟨(5, 2), by decide⟩)
    else 0)]
  · show ChordAlgebra.closures R _ _ (ChordAlgebra.glue R _ _ (((List.range 10).map _).sum)) = _
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, if_true,
      Nat.reduceEqDiff, if_false, add_zero, zero_add]
    rw [map_add, map_smul, map_smul, glue_chord_turn _ (by decide), glue_chord_turn _ (by decide)]
    simp only [map_add, map_smul, map_zsmul]
    rw [closures_chord (hopf true) (w := ![[0], [0]]) (by decide) (by decide) (by decide),
      closures_chord (hopf true) (w := ![[0], [0]]) (by decide) (by decide) (by decide)]
    show algebraMap ℚ R 2⁻¹ • (-1 : ℤ) • Space.of R mixedChord +
      algebraMap ℚ R 2⁻¹ • (-1 : ℤ) • Space.of R mixedChord = _
    rw [← add_smul, ← map_add, neg_one_zsmul]
    norm_num
  · rintro ⟨j, hj⟩
    have hj' : j < 10 := hj
    interval_cases j <;> simp only [Nat.reduceEqDiff, if_false, if_true]
    · exact component_one_levelValue_eq_zero _ _ _ rfl
    · exact component_one_levelValue_eq_zero _ _ _ rfl
    · exact component_one_levelValue_move _ _ h0 h1 _ rfl
    · exact component_one_levelValue_move _ _ h0 h1 _ rfl
    · exact (component_one_levelValue_hopf Φ).1
    · exact (component_one_levelValue_hopf Φ).2
    · exact component_one_levelValue_move _ _ h0 h1 _ rfl
    · exact component_one_levelValue_move _ _ h0 h1 _ rfl
    · exact component_one_levelValue_eq_zero _ _ _ rfl
    · exact component_one_levelValue_eq_zero _ _ _ rfl

/-- The diagram of two chords that both join the two circles. -/
def doubleMixed : OnCircles 2 := OnCircles.mk ![[0, 1], [0, 1]] (by decide)

/-- A level of the Hopf link other than the crossings has the value `1` for the trivial `Φ`. -/
theorem levelValue_hopf_one (j : Fin 10) (h4 : (j : ℕ) ≠ 4) (h5 : (j : ℕ) ≠ 5) :
    (hopf true).levelValue (1 : CompletedChordAlgebra R (Fin 3)) j = 1 := by
  obtain ⟨j, hj⟩ := j
  unfold levelValue
  have h : Level.Shape.value (1 : CompletedChordAlgebra R (Fin 3)) (hopf true).levels[j] = 1 := by
    interval_cases j
    all_goals first
      | exact absurd rfl h4
      | exact absurd rfl h5
      | rfl
      | exact map_one _
      | exact (congrArg _ (Ring.inverse_one _)).trans (map_one _)
  exact (congrArg _ h).trans (map_one _)

/-- The levels of the two crossings of the Hopf link in degree two: an eighth of the square of
their chord. -/
private theorem component_two_levelValue_hopf (Φ : CompletedChordAlgebra R (Fin 3)) :
    (GradedCompletion.component (ChordAlgebra.degreePart R (hopf true).Strand) 2
        ((hopf true).levelValue Φ ⟨4, show 4 < 10 by decide⟩) =
      algebraMap ℚ R 8⁻¹ • (ChordAlgebra.of R (hopf true).Strand
        (chord ⟨(4, 1), by decide⟩ ⟨(4, 2), by decide⟩) * ChordAlgebra.of R (hopf true).Strand
        (chord ⟨(4, 1), by decide⟩ ⟨(4, 2), by decide⟩))) ∧
    GradedCompletion.component (ChordAlgebra.degreePart R (hopf true).Strand) 2
        ((hopf true).levelValue Φ ⟨5, show 5 < 10 by decide⟩) =
      algebraMap ℚ R 8⁻¹ • (ChordAlgebra.of R (hopf true).Strand
        (chord ⟨(5, 1), by decide⟩ ⟨(5, 2), by decide⟩) * ChordAlgebra.of R (hopf true).Strand
        (chord ⟨(5, 1), by decide⟩ ⟨(5, 2), by decide⟩)) := by
  constructor
  · unfold levelValue
    rw [CompletedChordAlgebra.component_pull]
    show ChordAlgebra.pull R (fun s : (hopf true).Strand =>
        if h : s.1.1 = 4 ∧ s.1.2 < 4 then some (⟨s.1.2, h.2⟩ : Fin 4) else none)
      (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 4)) 2
        (rMatrix R (1 : Fin 4) 2).val) = _
    rw [CompletedChordAlgebra.component_two_rMatrix, map_smul, map_mul,
      pull_chord (a := (⟨(4, 1), by decide⟩ : (hopf true).Strand)) (b := ⟨(4, 2), by decide⟩)
        (by decide) (by decide) (by decide)]
  · unfold levelValue
    rw [CompletedChordAlgebra.component_pull]
    show ChordAlgebra.pull R (fun s : (hopf true).Strand =>
        if h : s.1.1 = 5 ∧ s.1.2 < 4 then some (⟨s.1.2, h.2⟩ : Fin 4) else none)
      (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 4)) 2
        (rMatrix R (1 : Fin 4) 2).val) = _
    rw [CompletedChordAlgebra.component_two_rMatrix, map_smul, map_mul,
      pull_chord (a := (⟨(5, 1), by decide⟩ : (hopf true).Strand)) (b := ⟨(5, 2), by decide⟩)
        (by decide) (by decide) (by decide)]

/-- **The values of different levels multiply**: on the Hopf link, for the trivial `Φ`, the term
of degree two is a half of two chords between the circles, an eighth from each crossing and a
quarter from the product of their terms of degree one. -/
theorem integral_two_hopf :
    ((hopf true).combinatorialIntegral (1 : CompletedChordAlgebra R (Fin 3)) 2 : Space R 2) =
      algebraMap ℚ R 2⁻¹ • Space.of R doubleMixed := by
  have hL : (List.ofFn ((hopf true).levelValue (1 : CompletedChordAlgebra R (Fin 3)))).prod =
      (hopf true).levelValue 1 ⟨4, show 4 < 10 by decide⟩ *
        (hopf true).levelValue 1 ⟨5, show 5 < 10 by decide⟩ := by
    rw [show List.ofFn ((hopf true).levelValue (1 : CompletedChordAlgebra R (Fin 3))) =
        [1, 1, 1, 1, (hopf true).levelValue 1 ⟨4, show 4 < 10 by decide⟩,
          (hopf true).levelValue 1 ⟨5, show 5 < 10 by decide⟩, 1, 1, 1, 1] from
      List.ext_getElem rfl fun j h h' => by
        have hj : j < 10 := h'
        rw [List.getElem_ofFn]
        by_cases h4 : j = 4
        · subst h4
          rfl
        by_cases h5 : j = 5
        · subst h5
          rfl
        refine (levelValue_hopf_one ⟨j, hj⟩ h4 h5).trans ?_
        interval_cases j <;> first | rfl | omega]
    simp only [List.prod_cons, List.prod_nil, one_mul, mul_one]
  obtain ⟨e4, e5⟩ := component_one_levelValue_hopf (1 : CompletedChordAlgebra R (Fin 3))
  obtain ⟨f4, f5⟩ := component_two_levelValue_hopf (1 : CompletedChordAlgebra R (Fin 3))
  have h1 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0
      (1 : CompletedChordAlgebra R (Fin 3)) = 1 := GradedCompletion.component_zero_one
  rw [integral_apply, hL, GradedCompletion.component_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have z4 := component_zero_levelValue (hopf true) _ h1 ⟨4, show 4 < 10 by decide⟩
  have z5 := component_zero_levelValue (hopf true) _ h1 ⟨5, show 5 < 10 by decide⟩
  rw [Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 from rfl, z4, z5, e4, e5, f4, f5, one_mul,
    mul_one, smul_mul_smul_comm]
  have hpair : ∀ (a b c d : (hopf true).Strand) (hab : a ≠ b) (hcd : c ≠ d) {w : Fin 2 → List ℕ}
      (hw : IsCode w), (∀ i, (((hopf true).strandsAlong i).flatMap fun s =>
        if (hopf true).isUp s.1 then
          (([(0, a, b), (1, c, d)].filter fun p : ℕ × (hopf true).Strand × (hopf true).Strand =>
            p.2.1 = s ∨ p.2.2 = s).map Prod.fst).reverse
        else ([(0, a, b), (1, c, d)].filter fun p : ℕ × (hopf true).Strand × (hopf true).Strand =>
            p.2.1 = s ∨ p.2.2 = s).map Prod.fst) = w i) →
      ChordAlgebra.closures R (hopf true).componentOf (hopf true).strandsAlong
          (ChordAlgebra.glue R (fun s : (hopf true).Strand => (s, 0))
            (fun s => (hopf true).isUp s.1)
            (ChordAlgebra.of R (hopf true).Strand (chord a b) *
              ChordAlgebra.of R (hopf true).Strand (chord c d))) =
        (glueSign (fun s : (hopf true).Strand => (hopf true).isUp s.1) (chord a b) *
          glueSign (fun s : (hopf true).Strand => (hopf true).isUp s.1) (chord c d)) •
            Space.of R (OnCircles.mk w hw) := by
    intro a b c d hab hcd w hw hcode
    have key := closures_turn_prod (R := R) (hopf true) [(0, a, b), (1, c, d)]
      (by simp [hab, hcd]) (by simp) hw hcode
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at key
    rw [key, StrandChord.Diagram.glueSign_mul]
  have hsign : ∀ {u v : (hopf true).Strand}, u ≠ v →
      glueSign (fun s : (hopf true).Strand => (hopf true).isUp s.1) (chord u v) =
        (if (hopf true).isUp u.1 then -1 else 1) * (if (hopf true).isUp v.1 then -1 else 1) := by
    intro u v huv
    unfold glueSign
    rw [StrandChord.Diagram.chords_chord huv, Raw.points_singleton]
    have hne : ((u, 0) : (hopf true).Strand × ℕ) ≠ (v, 0) := fun e => huv (Prod.mk.inj e).1
    cases hu : (hopf true).isUp u.1 <;> cases hv : (hopf true).isUp v.1 <;>
      simp [Finset.filter_insert, Finset.filter_singleton, hu, hv, hne]
  have s4 : glueSign (fun s : (hopf true).Strand => (hopf true).isUp s.1)
      (chord (⟨(4, 1), by decide⟩ : (hopf true).Strand) ⟨(4, 2), by decide⟩) = -1 :=
    (hsign (by decide)).trans (by decide)
  have s5 : glueSign (fun s : (hopf true).Strand => (hopf true).isUp s.1)
      (chord (⟨(5, 1), by decide⟩ : (hopf true).Strand) ⟨(5, 2), by decide⟩) = -1 :=
    (hsign (by decide)).trans (by decide)
  simp only [map_add, map_smul]
  rw [hpair _ _ _ _ (by decide) (by decide) (w := ![[0, 1], [1, 0]]) (by decide) (by decide),
    hpair _ _ _ _ (by decide) (by decide) (w := ![[0, 1], [1, 0]]) (by decide) (by decide),
    hpair _ _ _ _ (by decide) (by decide) (w := ![[0, 1], [1, 0]]) (by decide) (by decide)]
  simp only [s4, s5]
  rw [show OnCircles.mk ![[0, 1], [1, 0]] (by decide) = doubleMixed by decide]
  simp only [neg_mul_neg, one_mul, one_zsmul, ← add_smul, ← map_mul, ← map_add]
  norm_num

/-- The strand through a point of a cut of the hump. -/
abbrev humpStrand (j i : ℕ) (h : (j, i) ∈ Level.cutPoints ParenthesizedDiagram.hump.dirs
    ParenthesizedDiagram.hump.levels.length := by decide) :
    ParenthesizedDiagram.hump.Strand :=
  ⟨(j, i), h⟩

omit [Algebra ℚ R] in
/-- The closure of a product of two chords on the strands of any diagram. -/
private theorem closures_pair {k : ℕ} (D : ParenthesizedDiagram k) (a b c d : D.Strand)
    (hab : a ≠ b) (hcd : c ≠ d) {w : Fin k → List ℕ} (hw : IsCode w)
    (hcode : ∀ i, ((D.strandsAlong i).flatMap fun s =>
      if D.isUp s.1 then
        (([(0, a, b), (1, c, d)].filter fun p : ℕ × D.Strand × D.Strand =>
          p.2.1 = s ∨ p.2.2 = s).map Prod.fst).reverse
      else ([(0, a, b), (1, c, d)].filter fun p : ℕ × D.Strand × D.Strand =>
          p.2.1 = s ∨ p.2.2 = s).map Prod.fst) = w i) :
    ChordAlgebra.closures R D.componentOf D.strandsAlong
        (ChordAlgebra.glue R (fun s : D.Strand => (s, 0)) (fun s => D.isUp s.1)
          (ChordAlgebra.of R D.Strand (chord a b) * ChordAlgebra.of R D.Strand (chord c d))) =
      (((if D.isUp a.1 then -1 else 1) * (if D.isUp b.1 then -1 else 1)) *
        ((if D.isUp c.1 then -1 else 1) * (if D.isUp d.1 then -1 else 1)) : ℤ) •
        Space.of R (OnCircles.mk w hw) := by
  obtain ⟨ho, hnd⟩ := mem_strandsAlong D
  exact TurnedChords.closures_turn_pair ho hnd _ hab hcd hw hcode

/-- **The term of degree two at the hump**: for `Φ = 1 + c [u₁₂, u₂₃] + ⋯` it is `c` times the
difference of the two crossed chords and the two chords that do not cross. -/
theorem humpValue_two (Φ : CompletedChordAlgebra R (Fin 3)) (c : R)
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (h1 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0)
    (h2 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 2 Φ =
      c • (ChordAlgebra.of R (Fin 3) (chord 0 1) * ChordAlgebra.of R (Fin 3) (chord 1 2) -
        ChordAlgebra.of R (Fin 3) (chord 1 2) * ChordAlgebra.of R (Fin 3) (chord 0 1))) :
    (humpValue Φ 2 : Space R 1) = c • (Space.of R crossedChords - Space.of R parallelChords) := by
  have hmove : GradedCompletion.component
        (ChordAlgebra.degreePart R ParenthesizedDiagram.hump.Strand) 2
        (ParenthesizedDiagram.hump.levelValue Φ ⟨2, show 2 < 5 by decide⟩) =
      c • (ChordAlgebra.of R _ (chord (humpStrand 2 1) (humpStrand 2 2)) *
          ChordAlgebra.of R _ (chord (humpStrand 2 2) (humpStrand 2 3)) -
        ChordAlgebra.of R _ (chord (humpStrand 2 2) (humpStrand 2 3)) *
          ChordAlgebra.of R _ (chord (humpStrand 2 1) (humpStrand 2 2))) := by
    unfold levelValue
    rw [CompletedChordAlgebra.component_pull]
    show ChordAlgebra.pull R (fun s : ParenthesizedDiagram.hump.Strand =>
        if h : s.1.1 = 2 ∧ s.1.2 < 4 then some (⟨s.1.2, h.2⟩ : Fin 4) else none)
      (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 4)) 2
        (pull R (Level.Shape.cabling 1 1 1 1 : Fin 4 → Option (Fin 3)) Φ)) = _
    rw [CompletedChordAlgebra.component_pull, ChordAlgebra.pull_pull, h2]
    simp only [map_smul, map_sub, map_mul]
    rw [pull_chord (a := humpStrand 2 1) (b := humpStrand 2 2)
        (show (0 : Fin 3) ≠ 1 by decide) (by decide) (by decide),
      pull_chord (a := humpStrand 2 2) (b := humpStrand 2 3)
        (show (1 : Fin 3) ≠ 2 by decide) (by decide) (by decide)]
  have hzero : ∀ j : Fin ParenthesizedDiagram.hump.levels.length, (j : ℕ) ≠ 2 →
      ParenthesizedDiagram.hump.levelValue Φ j = 1 := by
    rintro ⟨j, hj⟩ n2
    have hj' : j < 5 := hj
    unfold levelValue
    interval_cases j
    · exact map_one _
    · exact map_one _
    · exact absurd rfl n2
    · exact map_one _
    · exact map_one _
  show (ParenthesizedDiagram.hump.combinatorialIntegral Φ 2 : Space R 1) = _
  have hL : List.ofFn (ParenthesizedDiagram.hump.levelValue Φ) =
      [1, 1, ParenthesizedDiagram.hump.levelValue Φ ⟨2, show 2 < 5 by decide⟩, 1, 1] := by
    show List.ofFn (fun j : Fin 5 => ParenthesizedDiagram.hump.levelValue Φ j) = _
    simp only [List.ofFn_succ, List.ofFn_zero]
    rw [hzero (0 : Fin 5) (by decide),
      hzero (Fin.succ (0 : Fin 4)) (by decide),
      hzero (Fin.succ (Fin.succ (Fin.succ (0 : Fin 2)))) (by decide),
      hzero (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))))) (by decide)]
    rfl
  rw [integral_apply, (component_prod (List.ofFn (ParenthesizedDiagram.hump.levelValue Φ)) (by
    intro y hy
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hy
    exact component_zero_levelValue ParenthesizedDiagram.hump Φ h0 j)).2.2 (by
    intro y hy
    obtain ⟨⟨j, hj⟩, rfl⟩ := (List.mem_ofFn' _ _).mp hy
    have hj' : j < 5 := hj
    interval_cases j
    · exact component_one_levelValue_eq_zero _ _ _ rfl
    · exact component_one_levelValue_eq_zero _ _ _ rfl
    · exact component_one_levelValue_move _ _ h0 h1 _ rfl
    · exact component_one_levelValue_eq_zero _ _ _ rfl
    · exact component_one_levelValue_eq_zero _ _ _ rfl), hL]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmove,
    GradedCompletion.component_one, OfNat.ofNat_ne_zero, if_false, zero_add, add_zero]
  simp only [map_smul, map_sub]
  rw [closures_pair ParenthesizedDiagram.hump (humpStrand 2 1) (humpStrand 2 2) (humpStrand 2 2)
      (humpStrand 2 3) (by decide) (by decide) (w := ![[0, 1, 0, 1]]) (by decide) (by decide),
    closures_pair ParenthesizedDiagram.hump (humpStrand 2 2) (humpStrand 2 3) (humpStrand 2 1)
      (humpStrand 2 2) (by decide) (by decide) (w := ![[1, 1, 0, 0]]) (by decide) (by decide)]
  have eX : OnCircles.mk ![[0, 1, 0, 1]] (by decide) = crossedChords := by decide
  have eP : OnCircles.mk ![[1, 1, 0, 0]] (by decide) = parallelChords := by decide
  rw [eX, eP]
  show c • ((1 : ℤ) • Space.of R crossedChords - (1 : ℤ) • Space.of R parallelChords) = _
  simp only [one_zsmul]

/-- **For the Knizhnik–Zamolodchikov associator the term of degree two of `Z_Φ(H)` is a
twenty-fourth of that difference**, with the sign of the value of a hump. -/
theorem humpValue_two_kz :
    (humpValue kzAssociator 2 : Space ℂ 1) =
      (24⁻¹ : ℂ) • (Space.of ℂ crossedChords - Space.of ℂ parallelChords) :=
  humpValue_two kzAssociator 24⁻¹ StrandChord.component_zero_kzAssociator
    StrandChord.component_one_kzAssociator
    StrandChord.component_two_kzAssociator

/-- **The link with the integral of links cut into tensor products of elementary tangles**: on
the hump, with the Knizhnik–Zamolodchikov associator, both have the same term of degree two
modulo isolated chords. -/
theorem toReduced_humpValue_two_kz :
    Space.toReduced ℂ 1 (humpValue kzAssociator 2 : Space ℂ 1) =
      (StrandChord.combinatorialKontsevich StrandChord.CombinatorialKontsevichSanity.hump
        StrandChord.CombinatorialKontsevichSanity.humpWalk).term 2 := by
  rw [humpValue_two_kz,
    StrandChord.CombinatorialKontsevichSanity.term_two_combinatorialKontsevich_hump,
    map_smul, map_sub, Space.toReduced_of, Space.toReduced_of,
    ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ (D := parallelChords) (by decide), sub_zero]
  rfl

/-! ### Links cut into tensor products of elementary tangles -/

/-- The picture of an elementary tangle, without the directions of its strands. -/
def piece : ElementaryFactor → _root_.Diagram.Elementary
  | .strand _ => .id
  | .cross true => .crossPos
  | .cross false => .crossNeg
  | .cap _ => .max
  | .cup _ => .min

/-- **With the Knizhnik–Zamolodchikov associator and modulo isolated chords the integral is the
combinatorial Kontsevich integral**: when the crossings of a diagram join upward strands, its levels
are tensor products of elementary tangles, with the same pieces, directions and brackets, and the
combinatorial Kontsevich integral of the link cut into them is the integral of the diagram. -/
theorem toReduced_integral_kz {k : ℕ} (D : ParenthesizedDiagram k) (hD : D.slices ≠ [])
    (hup : ∀ l ∈ D.slices, ∀ pos t i hi, l.shape = .crossing pos t i (hi := hi) →
      (Level.signList l.top).getD i false = true ∧
        (Level.signList l.top).getD (i + 1) false = true) :
    ∃ P : List BracketedSlice,
      P.map (fun T => T.factors.map piece) = D.rows ∧
      P.map BracketedSlice.topDirs = D.slices.map (fun l => Level.signList l.top) ∧
      P.map BracketedSlice.bottomDirs = D.slices.map (fun l => Level.signList l.bottom) ∧
      P.map BracketedSlice.bottomWord = D.slices.map (fun l => Level.unsigned l.bottom) ∧
      Space.Completed.toReduced ℂ k (D.combinatorialIntegral kzAssociator) =
        combinatorialKontsevich P fun c => (D.walk c).map fun x => (x.1 - 1, x.2) := by
  have hpiece : piece = LevelSlices.forget := by
    funext g
    rcases g with _ | (_ | _) | _ | _ <;> rfl
  refine ⟨D.slices.map LevelSlices.slice, ?_, ?_, ?_, ?_,
    LevelSlices.toReduced_combinatorialIntegral hup hD⟩ <;> rw [List.map_map]
  · rw [rows, levels, Level.shapes, List.map_map]
    refine List.map_congr_left fun l _ => ?_
    rw [Function.comp_apply, LevelSlices.factors_slice, hpiece,
      LevelSlices.map_forget_pieces l.oriented]
    rfl
  · exact List.map_congr_left fun l hl => (LevelSlices.dirs_slice l (hup l hl)).1
  · exact List.map_congr_left fun l hl => (LevelSlices.dirs_slice l (hup l hl)).2
  · exact List.map_congr_left fun l _ =>
      (LevelSlices.words_slice _ _ _ l.oriented).1.trans l.unsigned_bottom.symm

/-- The trefoil with its three crossings run upwards. -/
def upTrefoil (b : Bool) : ParenthesizedDiagram 1 where
  slices :=
    let u : NonAssocWord Bool := .of true * .of false
    let d : NonAssocWord Bool := .of false * .of true
    let w : NonAssocWord Bool := d * .of true * .of false
    let m : NonAssocWord Bool := .of false * (.of true * .of true) * .of false
    [⟨.cap x 0 (hi := by decide), 1, d, rfl, rfl, by decide⟩,
      ⟨.cap (x * x * x) 2 (hi := by decide), d, d * u, rfl, rfl, by decide⟩,
      ⟨.move false x 0 (x * x) x x (hi := by decide), d * u, w, rfl, rfl, by decide⟩,
      ⟨.move true (x * x) 0 x x x (hi := by decide), w, m, rfl, rfl, by decide⟩,
      ⟨.crossing b (x * x * x) 1 (hi := by decide), m, m, rfl, rfl, by revert b; decide⟩,
      ⟨.crossing b (x * x * x) 1 (hi := by decide), m, m, rfl, rfl, by revert b; decide⟩,
      ⟨.crossing b (x * x * x) 1 (hi := by decide), m, m, rfl, rfl, by revert b; decide⟩,
      ⟨.move false (x * x) 0 x x x (hi := by decide), m, w, rfl, rfl, by decide⟩,
      ⟨.move true x 0 (x * x) x x (hi := by decide), w, d * u, rfl, rfl, by decide⟩,
      ⟨.cup (x * x * x) 2 (hi := by decide), d * u, d, rfl, rfl, by decide⟩,
      ⟨.cup x 0 (hi := by decide), d, 1, rfl, rfl, by decide⟩]
  walk := fun _ => ((trefoil b).walk 0).reverse
  joins := rfl
  walk_follows := fun _ => ⟨(1, true, 0), by revert b; decide, by revert b; decide +kernel⟩
  exhausts := by revert b; decide +kernel
  walk_ne_nil := by revert b; decide
  walk_start := fun _ => by revert b; decide +kernel

/-- This trefoil is such a diagram, with three crossings. -/
theorem toReduced_upTrefoil_kz (b : Bool) : ∃ P : List BracketedSlice,
    P.map (fun T => T.factors.map piece) = (upTrefoil b).rows ∧
      Space.Completed.toReduced ℂ 1 ((upTrefoil b).combinatorialIntegral kzAssociator) =
        combinatorialKontsevich P fun c => ((upTrefoil b).walk c).map fun x => (x.1 - 1, x.2) := by
  obtain ⟨P, h, -, -, -, hP⟩ := toReduced_integral_kz (upTrefoil b) (List.cons_ne_nil _ _) <| by
    intro l hl pos t i hi h
    simp only [upTrefoil, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases h <;>
      exact ⟨rfl, rfl⟩
  exact ⟨P, h, hP⟩

/-! ### The trefoil -/

omit [Algebra ℚ R] in
/-- The terms of degree zero, one and two of a product. -/
theorem component_mul_le_two {ι : Type*} [DecidableEq ι] (y z : CompletedChordAlgebra R ι) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) 0 (y * z) =
        GradedCompletion.component (ChordAlgebra.degreePart R ι) 0 y *
          GradedCompletion.component (ChordAlgebra.degreePart R ι) 0 z ∧
      GradedCompletion.component (ChordAlgebra.degreePart R ι) 1 (y * z) =
        GradedCompletion.component (ChordAlgebra.degreePart R ι) 0 y *
            GradedCompletion.component (ChordAlgebra.degreePart R ι) 1 z +
          GradedCompletion.component (ChordAlgebra.degreePart R ι) 1 y *
            GradedCompletion.component (ChordAlgebra.degreePart R ι) 0 z ∧
      GradedCompletion.component (ChordAlgebra.degreePart R ι) 2 (y * z) =
        GradedCompletion.component (ChordAlgebra.degreePart R ι) 0 y *
            GradedCompletion.component (ChordAlgebra.degreePart R ι) 2 z +
          GradedCompletion.component (ChordAlgebra.degreePart R ι) 1 y *
            GradedCompletion.component (ChordAlgebra.degreePart R ι) 1 z +
          GradedCompletion.component (ChordAlgebra.degreePart R ι) 2 y *
            GradedCompletion.component (ChordAlgebra.degreePart R ι) 0 z := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
      Nat.reduceSub]

/-- The term of degree two of `exp(-u / 2)`. -/
theorem component_inverse_rMatrix {ι : Type*} [DecidableEq ι] (a b : ι) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) 2 (rMatrix R a b)⁻¹.val =
      algebraMap ℚ R 8⁻¹ • (ChordAlgebra.of R ι (chord a b) * ChordAlgebra.of R ι (chord a b)) := by
  show GradedCompletion.component _ 2
    (GradedCompletion.exp (-CompletedChordAlgebra.halfChord R a b)) = _
  rw [GradedCompletion.component_two_exp (by
      rw [map_neg, CompletedChordAlgebra.component_zero_halfChord, neg_zero]),
    map_neg, map_neg, CompletedChordAlgebra.component_halfChord,
    CompletedChordAlgebra.component_halfChord, if_neg (by decide), if_pos rfl, neg_zero, zero_add,
    neg_mul_neg, smul_mul_smul_comm, smul_smul, ← map_mul, ← map_mul]
  norm_num

/-- The strand through a point of a cut of the negative trefoil. -/
abbrev trefoilStrand (j i : ℕ)
    (h : (j, i) ∈ Level.cutPoints (trefoil false).dirs (trefoil false).levels.length := by
      decide +kernel) :
    (trefoil false).Strand :=
  ⟨(j, i), h⟩

/-- The terms of degree one and two of a negative crossing of the trefoil. -/
private theorem component_trefoil_crossing (Φ : CompletedChordAlgebra R (Fin 3)) (j : ℕ)
    (hj : j = 4 ∨ j = 5 ∨ j = 6)
    (h1 : (j, 1) ∈ Level.cutPoints (trefoil false).dirs (trefoil false).levels.length)
    (h2 : (j, 2) ∈ Level.cutPoints (trefoil false).dirs (trefoil false).levels.length) :
    GradedCompletion.component (ChordAlgebra.degreePart R (trefoil false).Strand) 1
        ((trefoil false).levelValue Φ ⟨j, show j < 11 by omega⟩) =
      -(algebraMap ℚ R 2⁻¹ • ChordAlgebra.of R (trefoil false).Strand
        (chord ⟨(j, 1), h1⟩ ⟨(j, 2), h2⟩)) ∧
    GradedCompletion.component (ChordAlgebra.degreePart R (trefoil false).Strand) 2
        ((trefoil false).levelValue Φ ⟨j, show j < 11 by omega⟩) =
      algebraMap ℚ R 8⁻¹ • (ChordAlgebra.of R (trefoil false).Strand
        (chord ⟨(j, 1), h1⟩ ⟨(j, 2), h2⟩) * ChordAlgebra.of R (trefoil false).Strand
        (chord ⟨(j, 1), h1⟩ ⟨(j, 2), h2⟩)) := by
  rcases hj with rfl | rfl | rfl <;>
  · unfold levelValue
    rw [CompletedChordAlgebra.component_pull, CompletedChordAlgebra.component_pull]
    constructor
    · show ChordAlgebra.pull R _ (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 4)) 1
          (rMatrix R (1 : Fin 4) 2)⁻¹.val) = _
      rw [component_one_rMatrix_inv, map_neg, map_smul]
      exact congrArg (fun y => -(algebraMap ℚ R 2⁻¹ • y))
        (pull_chord (by decide) (by decide +kernel +revert) (by decide +kernel +revert))
    · show ChordAlgebra.pull R _ (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 4)) 2
          (rMatrix R (1 : Fin 4) 2)⁻¹.val) = _
      rw [(component_inverse_rMatrix (1 : Fin 4) 2), map_smul, map_mul]
      exact congrArg (algebraMap ℚ R 8⁻¹ • ·) (congrArg₂ (· * ·)
        (pull_chord (by decide) (by decide +kernel +revert) (by decide +kernel +revert))
        (pull_chord (by decide) (by decide +kernel +revert) (by decide +kernel +revert)))

omit [Algebra ℚ R] in
/-- The term of degree two of the associator of a move or of its inverse. -/
private theorem component_trefoil_move (Φ : CompletedChordAlgebra R (Fin 3)) (c : R)
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (h1 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0)
    (h2 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 2 Φ =
      c • (ChordAlgebra.of R (Fin 3) (chord 0 1) * ChordAlgebra.of R (Fin 3) (chord 1 2) -
        ChordAlgebra.of R (Fin 3) (chord 1 2) * ChordAlgebra.of R (Fin 3) (chord 0 1)))
    (rev : Bool) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 2
        (if rev then Ring.inverse Φ else Φ) =
      (if rev then -c else c) •
        (ChordAlgebra.of R (Fin 3) (chord 0 1) * ChordAlgebra.of R (Fin 3) (chord 1 2) -
          ChordAlgebra.of R (Fin 3) (chord 1 2) * ChordAlgebra.of R (Fin 3) (chord 0 1)) := by
  cases rev
  · exact h2
  · simp only [if_true]
    rw [((component_inverse h0).2 h1).2, h2, neg_smul]

omit [Algebra ℚ R] in
/-- The placing of a chord one of whose strands is doubled. -/
theorem pull_chord_double {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]
    {f : κ → Option ι} {i j : ι} (h : i ≠ j) {a a' b : κ} (hne : a ≠ a')
    (ha : Finset.univ.filter (fun x => f x = some i) = {a, a'})
    (hb : Finset.univ.filter (fun x => f x = some j) = {b}) :
    ChordAlgebra.pull R f (ChordAlgebra.of R ι (chord i j)) =
      ChordAlgebra.of R κ (chord a b) + ChordAlgebra.of R κ (chord a' b) := by
  rw [ChordAlgebra.pull_of_chord R f h, ha, hb, Finset.sum_pair hne, Finset.sum_singleton,
    Finset.sum_singleton]

/-- **The left trefoil in degree two**: with three negative crossings and four moves of brackets,
for `Φ = 1 + c [u₁₂, u₂₃] + ⋯` the term of degree two is nine eighths of the two crossed chords
less `2 c` times their difference with two chords that do not cross. -/
theorem integral_two_trefoil (Φ : CompletedChordAlgebra R (Fin 3)) (c : R)
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (h1 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0)
    (h2 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 2 Φ =
      c • (ChordAlgebra.of R (Fin 3) (chord 0 1) * ChordAlgebra.of R (Fin 3) (chord 1 2) -
        ChordAlgebra.of R (Fin 3) (chord 1 2) * ChordAlgebra.of R (Fin 3) (chord 0 1))) :
    ((trefoil false).combinatorialIntegral Φ 2 : Space R 1) =
      algebraMap ℚ R (9 / 8) • Space.of R crossedChords -
        (2 * c) • (Space.of R crossedChords - Space.of R parallelChords) := by
  -- the moves
  have hmove : ∀ (j : ℕ) (hj : j < 11) (rev : Bool) (f : (trefoil false).Strand → Option (Fin 3)),
      (trefoil false).levelValue Φ ⟨j, hj⟩ = pull R f (if rev then Ring.inverse Φ else Φ) →
      GradedCompletion.component (ChordAlgebra.degreePart R (trefoil false).Strand) 2
          ((trefoil false).levelValue Φ ⟨j, hj⟩) =
        (if rev then -c else c) • ((ChordAlgebra.pull R f (ChordAlgebra.of R (Fin 3) (chord 0 1))) *
            ChordAlgebra.pull R f (ChordAlgebra.of R (Fin 3) (chord 1 2)) -
          ChordAlgebra.pull R f (ChordAlgebra.of R (Fin 3) (chord 1 2)) *
            ChordAlgebra.pull R f (ChordAlgebra.of R (Fin 3) (chord 0 1))) := by
    intro j hj rev f e
    rw [e, CompletedChordAlgebra.component_pull, component_trefoil_move Φ c h0 h1 h2 rev, map_smul,
      map_sub, map_mul, map_mul]
  have m2 := hmove 2 (by decide) false _ (CompletedChordAlgebra.pull_pull R _ _ _)
  have m3 := hmove 3 (by decide) true _ (CompletedChordAlgebra.pull_pull R _ _ _)
  have m7 := hmove 7 (by decide) false _ (CompletedChordAlgebra.pull_pull R _ _ _)
  have m8 := hmove 8 (by decide) true _ (CompletedChordAlgebra.pull_pull R _ _ _)
  rw [pull_chord_double (a := trefoilStrand 2 0) (a' := trefoilStrand 2 1) (b := trefoilStrand 2 2)
      (show (0 : Fin 3) ≠ 1 by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    pull_chord (a := trefoilStrand 2 2) (b := trefoilStrand 2 3)
      (show (1 : Fin 3) ≠ 2 by decide) (by decide +kernel) (by decide +kernel)] at m2
  rw [pull_chord (a := trefoilStrand 3 0) (b := trefoilStrand 3 1)
      (show (0 : Fin 3) ≠ 1 by decide) (by decide +kernel) (by decide +kernel),
    pull_chord (a := trefoilStrand 3 1) (b := trefoilStrand 3 2)
      (show (1 : Fin 3) ≠ 2 by decide) (by decide +kernel) (by decide +kernel)] at m3
  rw [pull_chord (a := trefoilStrand 7 0) (b := trefoilStrand 7 1)
      (show (0 : Fin 3) ≠ 1 by decide) (by decide +kernel) (by decide +kernel),
    pull_chord (a := trefoilStrand 7 1) (b := trefoilStrand 7 2)
      (show (1 : Fin 3) ≠ 2 by decide) (by decide +kernel) (by decide +kernel)] at m7
  rw [pull_chord_double (a := trefoilStrand 8 0) (a' := trefoilStrand 8 1) (b := trefoilStrand 8 2)
      (show (0 : Fin 3) ≠ 1 by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    pull_chord (a := trefoilStrand 8 2) (b := trefoilStrand 8 3)
      (show (1 : Fin 3) ≠ 2 by decide) (by decide +kernel) (by decide +kernel)] at m8
  simp only [Bool.false_eq_true, if_false, if_true] at m2 m3 m7 m8
  -- the crossings
  obtain ⟨e4, f4⟩ := component_trefoil_crossing Φ 4 (by decide) (trefoilStrand 4 1).2
    (trefoilStrand 4 2).2
  obtain ⟨e5, f5⟩ := component_trefoil_crossing Φ 5 (by decide) (trefoilStrand 5 1).2
    (trefoilStrand 5 2).2
  obtain ⟨e6, f6⟩ := component_trefoil_crossing Φ 6 (by decide) (trefoilStrand 6 1).2
    (trefoilStrand 6 2).2
  have z := component_zero_levelValue (trefoil false) Φ h0
  have o2 := component_one_levelValue_move (trefoil false) Φ h0 h1 ⟨2, show 2 < 11 by decide⟩ rfl
  have o3 := component_one_levelValue_move (trefoil false) Φ h0 h1 ⟨3, show 3 < 11 by decide⟩ rfl
  have o7 := component_one_levelValue_move (trefoil false) Φ h0 h1 ⟨7, show 7 < 11 by decide⟩ rfl
  have o8 := component_one_levelValue_move (trefoil false) Φ h0 h1 ⟨8, show 8 < 11 by decide⟩ rfl
  have hL : List.ofFn ((trefoil false).levelValue Φ) =
      [1, 1, (trefoil false).levelValue Φ ⟨2, show 2 < 11 by decide⟩,
        (trefoil false).levelValue Φ ⟨3, show 3 < 11 by decide⟩,
        (trefoil false).levelValue Φ ⟨4, show 4 < 11 by decide⟩,
        (trefoil false).levelValue Φ ⟨5, show 5 < 11 by decide⟩,
        (trefoil false).levelValue Φ ⟨6, show 6 < 11 by decide⟩,
        (trefoil false).levelValue Φ ⟨7, show 7 < 11 by decide⟩,
        (trefoil false).levelValue Φ ⟨8, show 8 < 11 by decide⟩, 1, 1] :=
    List.ext_getElem rfl fun j h h' => by
      have hj : j < 11 := h'
      rw [List.getElem_ofFn]
      interval_cases j
      all_goals first
        | rfl
        | exact map_one _
  rw [integral_apply, hL]
  simp only [List.prod_cons, List.prod_nil, one_mul, mul_one]
  simp only [(component_mul_le_two _ _).1, (component_mul_le_two _ _).2.1,
    (component_mul_le_two _ _).2.2, z, o2, o3, o7, o8, e4, e5, e6, f4, f5, f6, m2, m3, m7, m8,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero]
  simp only [mul_add, add_mul, smul_add, smul_sub, neg_mul, mul_neg, neg_neg,
    smul_mul_assoc, mul_smul_comm, smul_neg, map_add, map_sub, map_smul, smul_smul]
  rw [closures_pair (trefoil false) (trefoilStrand 4 1) (trefoilStrand 4 2) (trefoilStrand 4 1)
      (trefoilStrand 4 2)
      (by decide) (by decide) (w := ![[0, 1, 0, 1]]) (by decide) (by decide +kernel),
    closures_pair (trefoil false) (trefoilStrand 4 1) (trefoilStrand 4 2) (trefoilStrand 5 1)
        (trefoilStrand 5 2)
      (by decide) (by decide) (w := ![[0, 1, 0, 1]]) (by decide) (by decide +kernel),
    closures_pair (trefoil false) (trefoilStrand 4 1) (trefoilStrand 4 2) (trefoilStrand 6 1)
        (trefoilStrand 6 2)
      (by decide) (by decide) (w := ![[0, 1, 0, 1]]) (by decide) (by decide +kernel),
    closures_pair (trefoil false) (trefoilStrand 5 1) (trefoilStrand 5 2) (trefoilStrand 5 1)
        (trefoilStrand 5 2)
      (by decide) (by decide) (w := ![[0, 1, 0, 1]]) (by decide) (by decide +kernel),
    closures_pair (trefoil false) (trefoilStrand 5 1) (trefoilStrand 5 2) (trefoilStrand 6 1)
        (trefoilStrand 6 2)
      (by decide) (by decide) (w := ![[0, 1, 0, 1]]) (by decide) (by decide +kernel),
    closures_pair (trefoil false) (trefoilStrand 6 1) (trefoilStrand 6 2) (trefoilStrand 6 1)
        (trefoilStrand 6 2)
      (by decide) (by decide) (w := ![[0, 1, 0, 1]]) (by decide) (by decide +kernel),
    closures_pair (trefoil false) (trefoilStrand 2 0) (trefoilStrand 2 2) (trefoilStrand 2 2)
        (trefoilStrand 2 3)
      (by decide) (by decide) (w := ![[1, 0, 1, 0]]) (by decide) (by decide +kernel),
    closures_pair (trefoil false) (trefoilStrand 2 2) (trefoilStrand 2 3) (trefoilStrand 2 0)
        (trefoilStrand 2 2)
      (by decide) (by decide) (w := ![[0, 0, 1, 1]]) (by decide) (by decide +kernel),
    closures_pair (trefoil false) (trefoilStrand 2 1) (trefoilStrand 2 2) (trefoilStrand 2 2)
        (trefoilStrand 2 3)
      (by decide) (by decide) (w := ![[0, 1, 0, 1]]) (by decide) (by decide +kernel),
    closures_pair (trefoil false) (trefoilStrand 2 2) (trefoilStrand 2 3) (trefoilStrand 2 1)
        (trefoilStrand 2 2)
      (by decide) (by decide) (w := ![[1, 0, 0, 1]]) (by decide) (by decide +kernel),
    closures_pair (trefoil false) (trefoilStrand 3 0) (trefoilStrand 3 1) (trefoilStrand 3 1)
        (trefoilStrand 3 2)
      (by decide) (by decide) (w := ![[0, 1, 1, 0]]) (by decide) (by decide +kernel),
    closures_pair (trefoil false) (trefoilStrand 3 1) (trefoilStrand 3 2) (trefoilStrand 3 0)
        (trefoilStrand 3 1)
      (by decide) (by decide) (w := ![[0, 1, 0, 1]]) (by decide) (by decide +kernel),
    closures_pair (trefoil false) (trefoilStrand 7 0) (trefoilStrand 7 1) (trefoilStrand 7 1)
        (trefoilStrand 7 2)
      (by decide) (by decide) (w := ![[1, 0, 1, 0]]) (by decide) (by decide +kernel),
    closures_pair (trefoil false) (trefoilStrand 7 1) (trefoilStrand 7 2) (trefoilStrand 7 0)
        (trefoilStrand 7 1)
      (by decide) (by decide) (w := ![[0, 0, 1, 1]]) (by decide) (by decide +kernel),
    closures_pair (trefoil false) (trefoilStrand 8 0) (trefoilStrand 8 2) (trefoilStrand 8 2)
        (trefoilStrand 8 3)
      (by decide) (by decide) (w := ![[0, 1, 1, 0]]) (by decide) (by decide +kernel),
    closures_pair (trefoil false) (trefoilStrand 8 2) (trefoilStrand 8 3) (trefoilStrand 8 0)
        (trefoilStrand 8 2)
      (by decide) (by decide) (w := ![[0, 1, 0, 1]]) (by decide) (by decide +kernel),
    closures_pair (trefoil false) (trefoilStrand 8 1) (trefoilStrand 8 2) (trefoilStrand 8 2)
        (trefoilStrand 8 3)
      (by decide) (by decide) (w := ![[0, 1, 1, 0]]) (by decide) (by decide +kernel),
    closures_pair (trefoil false) (trefoilStrand 8 2) (trefoilStrand 8 3) (trefoilStrand 8 1)
        (trefoilStrand 8 2)
      (by decide) (by decide) (w := ![[0, 1, 0, 1]]) (by decide) (by decide +kernel)]
  have h0 : OnCircles.mk ![[0, 1, 0, 1]] (by decide) = crossedChords := by decide
  have h1 : OnCircles.mk ![[1, 0, 1, 0]] (by decide) = crossedChords := by decide
  have h2 : OnCircles.mk ![[0, 0, 1, 1]] (by decide) = parallelChords := by decide
  have h3 : OnCircles.mk ![[1, 0, 0, 1]] (by decide) = parallelChords := by decide
  have h4 : OnCircles.mk ![[0, 1, 1, 0]] (by decide) = parallelChords := by decide
  simp only [h0, h1, h2, h3, h4]
  simp only [show (trefoil false).isUp (2, 0) = true by decide +kernel,
    show (trefoil false).isUp (2, 1) = false by decide +kernel,
    show (trefoil false).isUp (2, 2) = false by decide +kernel,
    show (trefoil false).isUp (2, 3) = true by decide +kernel,
    show (trefoil false).isUp (3, 0) = true by decide +kernel,
    show (trefoil false).isUp (3, 1) = false by decide +kernel,
    show (trefoil false).isUp (3, 2) = false by decide +kernel,
    show (trefoil false).isUp (4, 1) = false by decide +kernel,
    show (trefoil false).isUp (4, 2) = false by decide +kernel,
    show (trefoil false).isUp (5, 1) = false by decide +kernel,
    show (trefoil false).isUp (5, 2) = false by decide +kernel,
    show (trefoil false).isUp (6, 1) = false by decide +kernel,
    show (trefoil false).isUp (6, 2) = false by decide +kernel,
    show (trefoil false).isUp (7, 0) = true by decide +kernel,
    show (trefoil false).isUp (7, 1) = false by decide +kernel,
    show (trefoil false).isUp (7, 2) = false by decide +kernel,
    show (trefoil false).isUp (8, 0) = true by decide +kernel,
    show (trefoil false).isUp (8, 1) = false by decide +kernel,
    show (trefoil false).isUp (8, 2) = false by decide +kernel,
    show (trefoil false).isUp (8, 3) = true by decide +kernel,
    if_true, Bool.false_eq_true, if_false, mul_one, mul_neg,
    neg_smul, one_smul, ← map_mul]
  have h98 : algebraMap ℚ R (9 / 8) = algebraMap ℚ R 8⁻¹ + algebraMap ℚ R 8⁻¹ +
      algebraMap ℚ R 8⁻¹ + algebraMap ℚ R (2⁻¹ * 2⁻¹) + algebraMap ℚ R (2⁻¹ * 2⁻¹) +
      algebraMap ℚ R (2⁻¹ * 2⁻¹) := by
    simp only [← map_add]
    norm_num
  rw [h98]
  module

/-- **The left trefoil with the Knizhnik–Zamolodchikov associator**: modulo isolated chords the
term of degree two is twenty-five twenty-fourths of the two crossed chords, one more than at the
hump. -/
theorem toReduced_integral_two_trefoil_kz :
    Space.toReduced ℂ 1 ((trefoil false).combinatorialIntegral kzAssociator 2 : Space ℂ 1) =
        (25 / 24 : ℂ) • ReducedSpace.of ℂ crossedChords ∧
      Space.toReduced ℂ 1 (humpValue kzAssociator 2 : Space ℂ 1) =
        (1 / 24 : ℂ) • ReducedSpace.of ℂ crossedChords := by
  rw [integral_two_trefoil kzAssociator 24⁻¹ StrandChord.component_zero_kzAssociator
    StrandChord.component_one_kzAssociator StrandChord.component_two_kzAssociator, humpValue_two_kz]
  simp only [map_sub, map_smul, Space.toReduced_of,
    ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ (D := parallelChords) (by decide), sub_zero]
  refine ⟨?_, by norm_num⟩
  rw [← sub_smul]
  norm_num

/-! ### The first points of the walks -/

/-- Closing the strands of every component from any of its points in place of the first gives
the same integral: the first point of a walk does not matter. -/
theorem integral_eq_closures_of_isRotated {k : ℕ} (D : ParenthesizedDiagram k)
    (Φ : CompletedChordAlgebra R (Fin 3)) {o : Fin k → List D.Strand}
    (ho : ∀ c, D.strandsAlong c ~r o c) (d : ℕ) :
    ChordAlgebra.closures R D.componentOf o
        (GradedCompletion.component (ChordAlgebra.degreePart R D.Strand) d (D.composite Φ)) =
      (D.combinatorialIntegral Φ d : Space R k) :=
  DFunLike.congr_fun
    (ChordAlgebra.closures_of_isRotated R (mem_strandsAlong D).1 (mem_strandsAlong D).2 ho) _

/-! ### Components run backwards -/

/-- `D'` is `D` with the components in `A` run backwards: the levels have the same pictures, these
components pass their points in the opposite order, and their strands point the opposite way. -/
def IsReversed {k : ℕ} (A : Fin k → Bool) (D D' : ParenthesizedDiagram k) : Prop :=
  D'.levels = D.levels ∧
    (∀ c, (if A c then (D.walk c).reverse else D.walk c) ~r D'.walk c) ∧
      ∀ c, ∀ x ∈ D.walk c, D'.isUp x = (D.isUp x ^^ A c)

/-- Every diagram can be run backwards along any of its components. -/
theorem exists_isReversed {k : ℕ} (A : Fin k → Bool) (D : ParenthesizedDiagram k) :
    ∃ D', IsReversed A D D' :=
  ReverseDiagram.exists_reversed D A

/-- **Running components backwards runs their circles backwards, with the sign `-1` for every end
of a chord on them**: this is a linear map `S` of the space of chord diagrams, and it takes the
integral of every diagram to that of the diagram run backwards. -/
theorem integral_reversed {k : ℕ} (A : Fin k → Bool) : ∃ S : Space R k →ₗ[R] Space R k,
    (∀ w : Fin k → List ℕ, IsCode w → S (Space.ofWords R w) =
      (-1 : R) ^ (∑ c, if A c then (w c).length else 0) •
        Space.ofWords R fun c => if A c then (w c).reverse else w c) ∧
    ∀ D D' : ParenthesizedDiagram k, IsReversed A D D' →
      ∀ (Φ : CompletedChordAlgebra R (Fin 3)) (d : ℕ),
        (D'.combinatorialIntegral Φ d : Space R k) = S (D.combinatorialIntegral Φ d) := by
  obtain ⟨S, hS⟩ := ReverseCircles.exists_reverse A R
  exact ⟨S, hS, fun D D' h Φ d =>
    ReverseDiagram.combinatorialIntegral_reversed h.1 h.2.1 h.2.2 hS Φ d⟩

/-! ### The closed case of parenthesised tangles -/

section Tangles

open StandardForms.AssociatorIndependence

/-- The end point `h` on the line of the circle `j` moved one step round, among `n` points. -/
def step {c : ℕ} (j : Fin c) (n : ℕ) (z : (Fin 0 ⊕ Fin c) × ℕ) : (Fin 0 ⊕ Fin c) × ℕ :=
  if z.1 = .inr j then (z.1, (z.2 + 1) % n) else z

/-- The circle of a line, when there is no interval. -/
def circleOf {c : ℕ} : Fin 0 ⊕ Fin c → Fin c := Sum.elim Fin.elim0 id

omit [Algebra ℚ R] in
/-- Closing lines that all run upwards, read along their direction, does not see the point at
which a line was cut. -/
theorem closuresClass_rotate {c : ℕ} (D : Diagram (Fin 0 ⊕ Fin c)) (j : Fin c) :
    ((ParenthesizedTangle.rotate D j).glue (fun s => (s, 0)) fun _ => true).closuresClass R
        circleOf (fun i => [Sum.inr i]) =
      (D.glue (fun s => (s, 0)) fun _ => true).closuresClass R circleOf (fun i => [Sum.inr i]) := by
  classical
  set n := D.count (Sum.inr j : Fin 0 ⊕ Fin c) with hn
  have hlt : ∀ z ∈ Raw.points D.chords, z.1 = .inr j → z.2 < n := fun z hz hz1 => by
    have h := (D.mem_points_iff z.1 z.2).1 hz
    rwa [hz1] at h
  have hinj : Set.InjOn (step j n) (Raw.points D.chords : Set _) := by
    intro x hx y hy h
    by_cases hx1 : x.1 = .inr j <;> by_cases hy1 : y.1 = .inr j
    · simp only [step, if_pos hx1, if_pos hy1, Prod.mk.injEq] at h
      have a := hlt x hx hx1
      have b := hlt y hy hy1
      refine Prod.ext h.1 ?_
      have h2 := h.2
      rcases Nat.lt_or_ge (x.2 + 1) n with a' | a' <;> rcases Nat.lt_or_ge (y.2 + 1) n with b' | b'
      · rw [Nat.mod_eq_of_lt a', Nat.mod_eq_of_lt b'] at h2; omega
      · rw [Nat.mod_eq_of_lt a', show y.2 + 1 = n by omega, Nat.mod_self] at h2; omega
      · rw [Nat.mod_eq_of_lt b', show x.2 + 1 = n by omega, Nat.mod_self] at h2; omega
      · omega
    · simp only [step, if_pos hx1, if_neg hy1] at h
      exact absurd ((congrArg Prod.fst h).symm.trans hx1) hy1
    · simp only [step, if_neg hx1, if_pos hy1] at h
      exact absurd ((congrArg Prod.fst h).trans hy1) hx1
    · simpa only [step, if_neg hx1, if_neg hy1] using h
  have hU : Raw.IsValid (D.chords.image (Sym2.map (step j n))) := D.isValid_chords.image hinj
  have hlow : Raw.IsLower (Raw.points (D.chords.image (Sym2.map (step j n)))) := by
    intro x hx h hh
    rw [Raw.points_image, Finset.mem_image] at hx ⊢
    obtain ⟨z, hz, rfl⟩ := hx
    by_cases h0 : z.1 = .inr j
    · simp only [step, if_pos h0] at hh ⊢
      have hc := hlt z hz h0
      have hmod := Nat.mod_lt (z.2 + 1) (show 0 < n by omega)
      rcases Nat.eq_zero_or_pos h with rfl | hpos
      · refine ⟨(.inr j, n - 1), (D.mem_points_iff _ _).2 (by omega), ?_⟩
        simp [h0, show n - 1 + 1 = n by omega]
      · refine ⟨(.inr j, h - 1), (D.mem_points_iff _ _).2 (by omega), ?_⟩
        simp [h0, show h - 1 + 1 = h by omega, Nat.mod_eq_of_lt (show h < n by omega)]
    · simp only [step, if_neg h0] at hh ⊢
      exact ⟨(z.1, h), D.isLower_points z hz h hh, by simp [h0]⟩
  have hch : (ParenthesizedTangle.rotate D j).chords = D.chords.image (Sym2.map (step j n)) :=
    Diagram.chords_ofRaw hU hlow
  have hst : ∀ z, (step j n z).1 = z.1 := fun z => by unfold step; split <;> rfl
  have hcount : ∀ a, (ParenthesizedTangle.rotate D j).count a = D.count a := fun a => by
    show (Finset.filter _ (Raw.points (ParenthesizedTangle.rotate D j).chords)).card = _
    rw [hch, Raw.points_image, Finset.filter_image, Finset.card_image_of_injOn
      (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]
    exact congrArg Finset.card (Finset.filter_congr fun z _ => by rw [hst])
  set E := ParenthesizedTangle.rotate D j with hE
  set S : List (Finset (Sym2 ((Fin 0 ⊕ Fin c) × ℕ))) :=
    ((chordPoints E.chords).image (chordsAt E.chords)).toList with hS
  have hmemS : ∀ x ∈ chordPoints E.chords, chordsAt E.chords x ∈ S := fun x hx => by
    rw [hS, Finset.mem_toList]
    exact Finset.mem_image_of_mem _ hx
  have himage : ∀ z ∈ chordPoints D.chords,
      step j n z ∈ chordPoints E.chords ∧
        chordsAt E.chords (step j n z) = (chordsAt D.chords z).image (Sym2.map (step j n)) := by
    intro z hz
    rw [hch, chordPoints_image]
    exact ⟨Finset.mem_image_of_mem _ hz, chordsAt_image hinj hz⟩
  have ho : ∀ (s : Fin 0 ⊕ Fin c) i, s ∈ [Sum.inr i] ↔ circleOf s = i := by
    rintro (s | s) i
    · exact s.elim0
    · simp [circleOf]
  rw [Diagram.closuresClass_glue_turn R ho (fun i => List.nodup_singleton _) (fun _ => true) E
      S.idxOf (fun x hx y _ h => (List.idxOf_inj (hmemS x hx)).1 h),
    Diagram.closuresClass_glue_turn R ho (fun i => List.nodup_singleton _) (fun _ => true) D
      (fun L => S.idxOf (L.image (Sym2.map (step j n)))) ?_]
  · refine Space.ofWords_of_isRotated R fun i => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, if_true,
      Diagram.strandLetters, ← List.map_reverse, List.reverse_reverse, hcount, List.map_map,
      Function.comp_def]
    have hrange : ∀ h, h < D.count (Sum.inr i : Fin 0 ⊕ Fin c) →
        S.idxOf ((chordsAt D.chords (Sum.inr i, h)).image (Sym2.map (step j n))) =
          S.idxOf (chordsAt E.chords (step j n (Sum.inr i, h))) := fun h hh => by
      rw [(himage (Sum.inr i, h) ((D.mem_points_iff _ _).2 hh)).2]
    have of_eq : ∀ {l l' : List ℕ}, l = l' → l ~r l' := fun h => h ▸ List.IsRotated.refl _
    by_cases hi : i = j
    · subst hi
      rw [List.map_congr_left (fun h hh => hrange h (List.mem_range.1 hh))]
      refine List.IsRotated.trans ?_
        ((List.IsRotated.forall (List.range n) 1).map fun h => S.idxOf (chordsAt E.chords
          ((Sum.inr i : Fin 0 ⊕ Fin c), h)))
      refine of_eq (List.ext_getElem (by simp [hn]) fun p hp hp' => ?_)
      simp only [List.getElem_map, List.getElem_range, List.getElem_rotate, List.length_range,
        step, if_pos]
    · rw [List.map_congr_left (fun h hh => hrange h (List.mem_range.1 hh))]
      refine of_eq (List.map_congr_left fun h _ => ?_)
      simp [step, hi]
  · intro x hx y hy h
    obtain ⟨hx', ex⟩ := himage x hx
    obtain ⟨-, ey⟩ := himage y hy
    have h' : (chordsAt D.chords x).image (Sym2.map (step j n)) =
        (chordsAt D.chords y).image (Sym2.map (step j n)) := by
      refine (List.idxOf_inj ?_).1 h
      rw [← ex]
      exact hmemS _ hx'
    have hsub : ∀ z, (chordsAt D.chords z : Set (Sym2 ((Fin 0 ⊕ Fin c) × ℕ))) ⊆
        (D.chords : Set (Sym2 ((Fin 0 ⊕ Fin c) × ℕ))) := fun z w hw =>
      Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hw)).1
    refine Finset.coe_injective
      (((map_injOn_of_injOn hinj).image_eq_image_iff (hsub x) (hsub y)).1 ?_)
    rw [← Finset.coe_image, ← Finset.coe_image, h']

/-- The closure of the lines to circles, as a map of one degree. -/
def closeLines {c : ℕ} : ChordAlgebra R (Fin 0 ⊕ Fin c) →ₗ[R] Space R c :=
  (ChordAlgebra.closures R circleOf fun i => [Sum.inr i]).comp
    (ChordAlgebra.glue R (fun s => (s, 0)) fun _ => true)

/-- Every line is closed to its circle. -/
theorem mem_circle {c : ℕ} (s : Fin 0 ⊕ Fin c) : s ∈ [Sum.inr (circleOf s)] := by
  rcases s with s | s
  · exact s.elim0
  · exact List.mem_singleton_self _

omit [Algebra ℚ R] in
/-- The moves of cuts close to nothing. -/
theorem closeLines_rotationRel {c d : ℕ} {x : ChordAlgebra R (Fin 0 ⊕ Fin c)}
    (hx : x ∈ rotationRel R 0 c d) : closeLines x = 0 := by
  refine Submodule.span_induction ?_ (map_zero _) ?_ ?_ hx
  · rintro _ ⟨D, j, -, rfl⟩
    have hp : Function.Injective fun s : Fin 0 ⊕ Fin c => (s, 0) := fun a b h => (Prod.mk.inj h).1
    have hsign : ∀ U : Diagram (Fin 0 ⊕ Fin c), U.glueSign (fun _ => true) = 1 := fun U => by
      unfold Diagram.glueSign
      rw [Finset.filter_true_of_mem fun _ _ => rfl, Diagram.card_points_eq_two_mul_degree, pow_mul,
        neg_one_sq, one_pow]
    have hof : ∀ U : Diagram (Fin 0 ⊕ Fin c), closeLines (ChordAlgebra.of R _ U) =
        (U.glue (fun s => (s, 0)) fun _ => true).closuresClass R circleOf (fun i => [Sum.inr i]) :=
      fun U => by
        rw [closeLines, LinearMap.comp_apply, ChordAlgebra.glue_of R hp, hsign, one_smul]
        exact ChordAlgebra.closures_of R (comp := circleOf) (o := fun i => [Sum.inr i]) mem_circle _
    rw [map_sub, hof, hof, closuresClass_rotate, sub_self]
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, add_zero]
  · intro r a _ ha
    rw [map_smul, ha, smul_zero]

/-- The series on lines closed to circles, degree by degree. -/
def closeSeries {c : ℕ} : CompletedChordAlgebra R (Fin 0 ⊕ Fin c) →ₗ[R] Space.Completed R c where
  toFun x d := ⟨closeLines (GradedCompletion.component (ChordAlgebra.degreePart R _) d x), by
    show ChordAlgebra.closures R circleOf (fun i => [Sum.inr i]) (ChordAlgebra.glue R _ _ _) ∈ _
    refine Submodule.span_induction ?_ ?_ ?_ ?_
      (ChordAlgebra.glue_mem_degreePart R (fun s => (s, 0)) (fun _ => true) d _
        (GradedCompletion.component_mem d x))
    · rintro _ ⟨E, hE, rfl⟩
      exact hE ▸ ChordAlgebra.closures_of_mem_degree R circleOf (fun i => [Sum.inr i]) E
    · rw [map_zero]
      exact zero_mem _
    · intro a b _ _ ha hb
      rw [map_add]
      exact add_mem ha hb
    · intro z a _ ha
      rw [map_smul]
      exact Submodule.smul_mem _ z ha⟩
  map_add' x y := funext fun d => Subtype.ext (by simp only [map_add]; rfl)
  map_smul' r x := funext fun d => Subtype.ext (by simp only [map_smul]; rfl)

/-- On circles alone the space maps to the series of chord diagrams on circles. -/
def toCircles {c : ℕ} : TangleSeries R 0 c →ₗ[R] Space.Completed R c :=
  Submodule.liftQ _ closeSeries fun x hx => funext fun d => Subtype.ext <| by
    simp only [seriesRotationRel, Submodule.mem_iInf, Submodule.mem_comap] at hx
    exact closeLines_rotationRel (hx d)

/-- A one-to-one map keeps the place of an element in a list. -/
theorem idxOf_map_of_injective {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β}
    (hf : Function.Injective f) (a : α) : ∀ l : List α, (l.map f).idxOf (f a) = l.idxOf a
  | [] => rfl
  | b :: l => by
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, idxOf_map_of_injective hf a l,
      show (f b == f a) = (b == a) by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, hf.eq_iff]]

/-- A point lies on the walk of its component. -/
theorem mem_walk_componentAt {u v : NonAssocWord Bool} {a c : ℕ} (T : TangleDiagram u v a c)
    (s : T.Strand) : s.1 ∈ T.walk (T.componentAt s) :=
  (T.exists_walk s).choose_spec

/-- The place on its component is one-to-one. -/
theorem injective_place {u v : NonAssocWord Bool} {a c : ℕ} (T : TangleDiagram u v a c) :
    Function.Injective fun s : T.Strand =>
      (T.componentAt s, (T.walk (T.componentAt s)).idxOf s.1) := by
  intro s t h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  rw [← h1] at h2
  exact Subtype.ext ((List.idxOf_inj (mem_walk_componentAt T s)).1 h2)

open Kontsevich.CombinatorialIntegralSanity (mem_strandsAlong integral_apply) in
/-- **For a link the integral is the combinatorial integral**: a diagram of a link, read as a
tangle without end points with the same walks, has the same value once its lines are closed. -/
theorem toCircles_integral {k : ℕ} (D : ParenthesizedDiagram k)
    (T : TangleDiagram 1 1 0 k) (hs : T.slices = D.slices)
    (hw : ∀ j, T.walk (.inr j) = D.walk j) (Φ : CompletedChordAlgebra R (Fin 3)) :
    toCircles (T.integral Φ) = D.combinatorialIntegral Φ := by
  obtain ⟨slices, joins, walk, ex, ac, as, ast, cc, cs⟩ := T
  subst hs
  set T : TangleDiagram 1 1 0 k := ⟨D.slices, joins, walk, ex, ac, as, ast, cc, cs⟩ with hT
  have hlen : D.levels.length = D.slices.length := List.length_map _
  -- the points of the cuts are those of the diagram of the link
  have hdirs : cutDirs 1 D.slices = D.dirs := by
    have h := congrArg (List.map Level.signList) D.joins
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_map] at h
    show List.map Level.signList (1 :: D.slices.map Level.bottom) = Level.dirsOf D.slices
    rw [List.map_cons, List.map_map, ← h]
    rfl
  have hpts : ∀ x, x ∈ allPoints 1 D.slices ↔ x ∈ Level.cutPoints D.dirs D.levels.length := by
    intro x
    simp only [allPoints, hdirs, Level.cutPoints, List.mem_flatMap, List.mem_range, List.mem_map,
      hlen]
    constructor
    · rintro ⟨j, hj, p, hp, rfl⟩
      refine ⟨j, lt_of_le_of_ne (Nat.le_of_lt_succ hj) ?_, p, hp, rfl⟩
      rintro rfl
      rw [show D.dirs = D.slices.map (fun l => Level.signList l.top) ++ [[]] from rfl,
        List.getD_append_right _ _ _ _ (by simp)] at hp
      simp at hp
    · rintro ⟨j, hj, p, hp, rfl⟩
      exact ⟨j, by omega, p, hp, rfl⟩
  let e : D.Strand → T.Strand := fun s => ⟨s.1, (hpts _).2 s.2⟩
  let f : T.Strand → Option D.Strand := fun s => some ⟨s.1, (hpts _).1 s.2⟩
  have hf : ∀ t s, f t = some s ↔ e s = t := fun t s => by
    simp only [f, Option.some.injEq, e, Subtype.ext_iff, eq_comm]
  have he : Function.Injective e := fun s t h => Subtype.ext (congrArg (fun x : T.Strand => x.1) h)
  -- the elements of the levels
  have hlev : ∀ j : Fin D.slices.length,
      T.levelValue Φ j = pull R f (D.levelValue Φ (j.cast hlen.symm)) := by
    intro j
    unfold TangleDiagram.levelValue ParenthesizedDiagram.levelValue
    rw [CompletedChordAlgebra.pull_pull]
    let G : (l : Level.Shape) → T.Strand → Option (Fin l.width) := fun l s =>
      if h : s.1.1 = (j : ℕ) ∧ s.1.2 < l.width then some ⟨s.1.2, h.2⟩ else none
    have hl : ∀ l l' : Level.Shape, l = l' →
        pull R (G l) (Level.Shape.value Φ l) = pull R (G l') (Level.Shape.value Φ l') := by
      rintro l _ rfl
      rfl
    exact hl _ _ (List.getElem_map Level.shape).symm
  have hprod : (List.ofFn (T.levelValue Φ)).prod =
      pull R f (List.ofFn (D.levelValue Φ)).prod := by
    rw [map_list_prod, List.map_ofFn]
    congr 1
    rw [List.ofFn_congr hlen (Function.comp _ _)]
    exact congrArg List.ofFn (funext hlev)
  -- the components
  have hmemD : ∀ s : D.Strand, s.1 ∈ D.walk (D.componentOf s) := fun s => by
    obtain ⟨⟨x, hx⟩, hmem, rfl⟩ : ∃ t : D.Strand, t ∈ D.strandsAlong (D.componentOf s) ∧ t = s :=
      ⟨s, ((mem_strandsAlong D).1 s _).2 rfl, rfl⟩
    unfold ParenthesizedDiagram.strandsAlong at hmem
    rw [List.mem_pmap] at hmem
    obtain ⟨y, hy, hyx⟩ := hmem
    exact (congrArg (fun t : D.Strand => t.1) hyx) ▸ hy
  have hcomp : ∀ s : D.Strand, T.componentAt (e s) = .inr (D.componentOf s) := fun s =>
    T.componentAt_eq (e s) (by rw [hw]; exact hmemD s)
  have hidx : ∀ (s : D.Strand) c, (D.strandsAlong c).idxOf s = (D.walk c).idxOf s.1 := by
    intro s c
    have h : (D.strandsAlong c).map (fun t => t.1) = D.walk c := by
      rw [ParenthesizedDiagram.strandsAlong, List.map_pmap]
      simp
    rw [← h]
    exact (idxOf_map_of_injective Subtype.val_injective s _).symm
  funext d
  apply Subtype.ext
  show closeLines (GradedCompletion.component (ChordAlgebra.degreePart R _) d (T.composite Φ)) = _
  rw [integral_apply, TangleDiagram.composite, hprod,
    CompletedChordAlgebra.glue_pull_of_injective hf (injective_place T),
    CompletedChordAlgebra.component_glue, closeLines, LinearMap.comp_apply]
  set N : D.Strand → ℕ := fun s => (D.walk (D.componentOf s)).length
  let q : D.Strand → (Fin 0 ⊕ Fin k) × ℕ := fun s =>
    (.inr (D.componentOf s), N s - (D.walk (D.componentOf s)).idxOf s.1)
  have hltN : ∀ s, (D.walk (D.componentOf s)).idxOf s.1 < N s := fun s =>
    List.idxOf_lt_length_of_mem (hmemD s)
  have hq : Function.Injective q := by
    intro s t h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h1' := Sum.inr.inj h1
    have a := hltN s
    have b := hltN t
    simp only [N, ← h1'] at h2 a b
    exact Subtype.ext ((List.idxOf_inj (hmemD s)).1 (by omega))
  have hp : Function.Injective fun s : D.Strand =>
      (T.componentAt (e s), (T.walk (T.componentAt (e s))).idxOf s.1) := fun s t h =>
    he (injective_place T h)
  have hp' : Function.Injective fun s : Fin 0 ⊕ Fin k => (s, 0) := fun s t h => (Prod.mk.inj h).1
  have hturn : (fun s : D.Strand => !isUpAt 1 D.slices s.1) = fun s => !D.isUp s.1 := by
    funext s
    rw [isUpAt, hdirs]
    rfl
  show ChordAlgebra.closures R circleOf _ (ChordAlgebra.glue R _ _
    (ChordAlgebra.glue R (fun s : D.Strand =>
      (T.componentAt (e s), (T.walk (T.componentAt (e s))).idxOf s.1))
      (fun s : D.Strand => !isUpAt 1 D.slices s.1) _)) = _
  rw [hturn, ChordAlgebra.glue_glue R hp hp' _ _ hq (t := fun s => D.isUp s.1)
      (fun s => (hcomp s).symm) ?_ (fun s => by cases D.isUp s.1 <;> rfl)]
  · refine ChordAlgebra.closures_glue R (fun s => ((mem_strandsAlong D).1 s _).2 rfl) mem_circle
      hq _ (fun s => rfl) (fun s t hst h => ?_) _
    replace h : (D.walk (D.componentOf s)).idxOf s.1 < (D.walk (D.componentOf s)).idxOf t.1 := by
      refine (hidx s _) ▸ (hidx t _) ▸ ?_
      convert h
    refine Or.inr ⟨congrArg Sum.inr hst, ?_⟩
    have a := hltN s
    have b := hltN t
    simp only [q, N, ← hst] at a b h ⊢
    omega
  · intro s t h1 h2
    have h1' := Sum.inr.inj h1
    refine Or.inr ⟨by rw [hcomp, hcomp, h1'], ?_⟩
    rw [if_pos rfl]
    simp only [hcomp, hw, q, N, ← h1'] at h2 ⊢
    omega

/-- The word `(+ +)`. -/
def upUp : NonAssocWord Bool := .of true * .of true

/-- The move from `(+ +) +` below to `+ (+ +)` above. -/
def moveUp : TangleDiagram (.of true * upUp) (upUp * .of true) 3 0 where
  slices := [⟨.move false x 0 x x x (hi := by decide), .of true * upUp, upUp * .of true, rfl, rfl,
    by decide⟩]
  joins := rfl
  walk := Sum.elim ![[(1, 0), (0, 0)], [(1, 1), (0, 1)], [(1, 2), (0, 2)]] Fin.elim0
  exhausts := by decide
  arc_chain := by decide
  arc_starts := by decide
  arc_stops := by decide
  circle_cycle := fun j => j.elim0
  circle_start := fun j => j.elim0

/-- Three upward strands with no level. -/
def idThree : TangleDiagram (upUp * .of true) (upUp * .of true) 3 0 where
  slices := []
  joins := rfl
  walk := Sum.elim ![[(0, 0)], [(0, 1)], [(0, 2)]] Fin.elim0
  exhausts := by decide
  arc_chain := by decide
  arc_starts := by decide
  arc_stops := by decide
  circle_cycle := fun j => j.elim0
  circle_start := fun j => j.elim0

/-- Every strand of a level joined into its component. -/
theorem glue_levelValue {u v : NonAssocWord Bool} {a c : ℕ}
    (T : TangleDiagram u v a c) (Φ : CompletedChordAlgebra R (Fin 3)) (j : Fin T.slices.length)
    (e : Fin T.slices[j].shape.width → T.Strand) (he : ∀ i, (e i).1 = ((j : ℕ), (i : ℕ)))
    (k : Fin T.slices[j].shape.width → Fin a ⊕ Fin c)
    (hk : ∀ i, ((j : ℕ), (i : ℕ)) ∈ T.walk (k i)) :
    glue R (fun s => (T.componentAt s, (T.walk (T.componentAt s)).idxOf s.1))
        (fun s => !isUpAt u T.slices s.1) (T.levelValue Φ j) =
      glue R (fun i : Fin T.slices[j].shape.width =>
          (k i, (T.walk (k i)).idxOf ((j : ℕ), (i : ℕ))))
        (fun i : Fin T.slices[j].shape.width => !isUpAt u T.slices ((j : ℕ), (i : ℕ)))
        (Level.Shape.value Φ T.slices[j].shape) := by
  have hf : ∀ (t : T.Strand) (i : Fin T.slices[j].shape.width),
      (if h : t.1.1 = (j : ℕ) ∧ t.1.2 < T.slices[j].shape.width then some (⟨t.1.2, h.2⟩ : Fin _)
        else none) = some i ↔ e i = t := by
    intro t i
    rw [Subtype.ext_iff, he]
    constructor
    · intro h
      split_ifs at h with h1
      rw [Option.some.injEq] at h
      exact Prod.ext h1.1.symm (congrArg Fin.val h).symm
    · intro h
      rw [← h, dif_pos ⟨rfl, i.2⟩]
  unfold TangleDiagram.levelValue
  rw [CompletedChordAlgebra.glue_pull_of_injective hf (injective_place T)]
  congr 1
  congr 1
  · funext i
    rw [T.componentAt_eq (e i) (by rw [he]; exact hk i), he]
  · funext i
    rw [he]

/-- With no level the integral is the series without chords. -/
theorem integral_nil {u v : NonAssocWord Bool} {a c : ℕ}
    (T : TangleDiagram u v a c) (h : T.slices = []) (Φ : CompletedChordAlgebra R (Fin 3)) :
    T.integral Φ = TangleSeries.mk 1 := by
  obtain ⟨slices, joins, walk, ex, ac, as, ast, cc, cs⟩ := T
  subst h
  show TangleSeries.mk (glue R _ _ (List.prod (List.ofFn fun j : Fin 0 => _))) = _
  rw [List.ofFn_zero, List.prod_nil, CompletedChordAlgebra.glue_one (injective_place _)]

/-- The composite of a diagram of one level. -/
theorem prod_levelValue_one {u v : NonAssocWord Bool} {a c : ℕ}
    (T : TangleDiagram u v a c) (h : T.slices.length = 1) (Φ : CompletedChordAlgebra R (Fin 3)) :
    (List.ofFn (T.levelValue Φ)).prod = T.levelValue Φ ⟨0, by omega⟩ := by
  rw [List.ofFn_congr h, List.ofFn_succ, List.ofFn_zero, List.prod_singleton]
  rfl

/-- The move to `+ (+ +)` above from `(+ +) +` below has the value `Φ`. -/
theorem integral_moveUp (Φ : CompletedChordAlgebra R (Fin 3)) :
    moveUp.integral Φ = TangleSeries.mk (glue R
      (fun i : Fin 3 => ((Sum.inl i : Fin 3 ⊕ Fin 0), 1)) (fun _ => false) Φ) := by
  show TangleSeries.mk (glue R _ _ _) = _
  rw [prod_levelValue_one moveUp rfl, glue_levelValue moveUp Φ ⟨0, Nat.one_pos⟩
    (fun i => ⟨(0, i), by revert i; decide⟩) (fun _ => rfl)
    (fun i : Fin 3 => Sum.inl i) (by decide)]
  congr 1
  show glue R _ _ (Level.Shape.value Φ (Level.Shape.move false x 0 x x x (hi := by decide)) :
    CompletedChordAlgebra R (Fin 3)) = _
  rw [(value_move Φ).1]
  congr 1
  congr 1 <;>
    · funext i
      fin_cases i <;> decide

omit [Algebra ℚ R] in
/-- **Every diagram of a link is a parenthesised tangle with both outer words empty**: the same
levels and the same walks. -/
theorem exists_tangleDiagram {k : ℕ} (D : ParenthesizedDiagram k) :
    ∃ T : TangleDiagram 1 1 0 k, T.slices = D.slices ∧ ∀ j, T.walk (.inr j) = D.walk j := by
  have hlen : D.levels.length = D.slices.length := List.length_map _
  have hdirs : cutDirs 1 D.slices = D.dirs := by
    have h := congrArg (List.map Level.signList) D.joins
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_map] at h
    show List.map Level.signList (1 :: D.slices.map Level.bottom) = Level.dirsOf D.slices
    rw [List.map_cons, List.map_map, ← h]
    rfl
  have hlast : D.dirs.getD D.slices.length [] = [] := by
    rw [show D.dirs = D.slices.map (fun l => Level.signList l.top) ++ [[]] from rfl,
      List.getD_append_right _ _ _ _ (by simp)]
    simp
  have hall : allPoints 1 D.slices = Level.cutPoints D.dirs D.levels.length := by
    rw [allPoints, hdirs, hlen, Level.cutPoints, Level.cutPoints, List.range_succ,
      List.flatMap_append, List.flatMap_singleton, hlast]
    simp
  have hnone : ∀ x ∈ allPoints 1 D.slices, x.1 ≠ 0 ∧ x.1 ≠ D.slices.length := by
    intro x hx
    simp only [hall, hlen, Level.cutPoints, List.mem_flatMap, List.mem_range, List.mem_map] at hx
    obtain ⟨j, hj, p, hp, rfl⟩ := hx
    refine ⟨fun (h : j = 0) => ?_, Nat.ne_of_lt hj⟩
    rw [h, D.getD_dirs_zero] at hp
    exact Nat.not_lt_zero _ hp
  refine ⟨⟨D.slices, D.joins, Sum.elim Fin.elim0 D.walk, ?_, fun i => i.elim0, ?_, ?_, ?_,
    fun c => hdirs ▸ D.walk_start c⟩, rfl, fun _ => rfl⟩
  · rw [hall, List.ofFn_zero, List.flatten_nil, List.nil_append]
    exact D.covers
  · rw [List.filter_eq_nil_iff.2 fun x hx => by simp [isEntering, hnone x hx]]
    simp
  · rw [List.filter_eq_nil_iff.2 fun x hx => by simp [isLeaving, hnone x hx]]
    simp
  · intro c
    refine ⟨D.walk_ne_nil c, fun x hx => ?_⟩
    obtain ⟨g, hg, hga, hgw⟩ := D.exists_start c
    obtain ⟨-, hend, -, hlastg, hgmem⟩ := hg.orbit_closed D.isSliced
    obtain ⟨m, -, -, heq, -, -⟩ := Diagram.Sliced.exists_orbitAux_eq_iterate D.rows g
      (Diagram.Sliced.numEnds D.rows) g
    have horb : Diagram.Sliced.orbit D.rows g = List.iterate (Diagram.Sliced.next D.rows) g m :=
      heq
    have halong : ∀ i, Diagram.Sliced.along D.dirs ((Diagram.Sliced.next D.rows)^[i] g) = true := by
      intro i
      induction i with
      | zero => exact hga
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact (D.follows_next (hg.iterate_next D.isSliced i) ih).1
    have hwl : (D.walk c).length = m := by rw [← hgw, List.length_map, horb, List.length_iterate]
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hm : 0 < m := hwl ▸ Nat.zero_lt_of_lt hi
    have hget : ∀ j (hj : j < (D.walk c).length),
        (D.walk c)[j] = Level.cutPoint ((Diagram.Sliced.next D.rows)^[j] g) := fun j hj => by
      simp [← hgw, horb, List.getElem_iterate]
    have hclose : (Diagram.Sliced.next D.rows)^[m] g = g := by
      rw [horb, List.getLast?_eq_getElem?, List.length_iterate,
        List.getElem?_eq_getElem (by rw [List.length_iterate]; omega), Option.map_some,
        List.getElem_iterate, Option.some.injEq] at hlastg
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [Function.iterate_succ_apply']
      exact hlastg
    have hnd : (D.walk c).Nodup :=
      (List.nodup_flatten.1 (D.covers.nodup_iff.2 (nodup_cutPoints D))).1 _
        ((List.mem_ofFn' _ _).2 ⟨c, rfl⟩)
    show nextPoint 1 D.slices (D.walk c)[i] = some ((D.walk c).formPerm (D.walk c)[i])
    rw [List.formPerm_apply_getElem _ hnd i hi, hget i hi,
      hget ((i + 1) % (D.walk c).length) (Nat.mod_lt _ (by omega))]
    set z := (Diagram.Sliced.next D.rows)^[i] g with hz
    have hzE : Diagram.Sliced.IsEnd D.rows z := hg.iterate_next D.isSliced i
    have hzx : Level.cutPoint z ∈ allPoints 1 D.slices := by
      rw [hall]
      exact D.isEnd_iff.1 hzE
    have hback : (if isUpAt 1 D.slices (Level.cutPoint z) then
        ((Level.cutPoint z).1 - 1, false, (Level.cutPoint z).2)
        else ((Level.cutPoint z).1, true, (Level.cutPoint z).2)) = z := by
      have hd : Diagram.Sliced.along D.dirs z = true := halong i
      obtain ⟨j, b, p⟩ := z
      rw [isUpAt, hdirs]
      cases b <;> simp only [Diagram.Sliced.along, Bool.false_eq_true, if_false, if_true,
        Bool.not_eq_true'] at hd <;> simp [Level.cutPoint, hd, -List.getD_eq_getElem?_getD]
    have hcross : ∀ w, Diagram.Sliced.IsEnd D.rows w →
        Level.cutPoint (Diagram.Sliced.cross w) = Level.cutPoint w := by
      intro w hw
      have ho := hw.isOuter D.isSliced
      obtain ⟨j, b, p⟩ := w
      cases b
      · simp [Diagram.Sliced.cross, Level.cutPoint]
      · simp only [Diagram.Sliced.isOuter, if_true, decide_eq_false_iff_not] at ho
        simp [Diagram.Sliced.cross, Level.cutPoint, show j - 1 + 1 = j by omega]
    rw [nextPoint, if_neg (by simp [isLeaving, hnone _ hzx]), hback, hwl]
    refine congrArg some ((hcross _ hzE.exit).symm.trans (congrArg Level.cutPoint ?_))
    show Diagram.Sliced.next D.rows z = _
    rw [hz, ← Function.iterate_succ_apply' (Diagram.Sliced.next D.rows) i g]
    have him : i < m := hwl ▸ hi
    rcases Nat.lt_or_ge (i + 1) m with h | h
    · rw [Nat.mod_eq_of_lt h]
    · rw [Nat.succ_eq_add_one, show i + 1 = m by omega, Nat.mod_self, hclose]
      rfl

/-- **The integral of a link is the integral of parenthesised tangles in the case of no end
points**: every diagram of a link is such a tangle diagram, and its integral, with the lines
closed to circles, is `Z_Φ(D)`.  At the trivial tangle on three strands the same integral has the
value `Φ` with brackets `(+ +) +` below and `+ (+ +)` above, and `1` with the same brackets below and
above. -/
theorem integral_eq_tangle_integral (Φ : CompletedChordAlgebra R (Fin 3)) :
    (∀ {k : ℕ} (D : ParenthesizedDiagram k), ∃ T : TangleDiagram 1 1 0 k, T.slices = D.slices ∧
      toCircles (T.integral Φ) = D.combinatorialIntegral Φ) ∧
    moveUp.integral Φ = TangleSeries.mk (glue R
      (fun i : Fin 3 => ((Sum.inl i : Fin 3 ⊕ Fin 0), 1)) (fun _ => false) Φ) ∧
    (idThree.integral Φ : TangleSeries R 3 0) = TangleSeries.mk 1 := by
  refine ⟨fun D => ?_, integral_moveUp Φ, integral_nil idThree rfl Φ⟩
  obtain ⟨T, hs, hw⟩ := exists_tangleDiagram D
  exact ⟨T, hs, toCircles_integral D T hs hw Φ⟩

/-- **The trivial tangle on three strands**: cut at a move of brackets from `(+ +) +` below to
`+ (+ +)` above it has the associator of Knizhnik and Zamolodchikov as value, which is not `1`;
without a cut it has `1`. -/
theorem integral_trivial_three_strands_kz :
    moveUp.integral kzAssociator = TangleSeries.mk (glue ℂ
        (fun i : Fin 3 => ((Sum.inl i : Fin 3 ⊕ Fin 0), 1)) (fun _ => false) kzAssociator) ∧
      (idThree.integral kzAssociator : TangleSeries ℂ 3 0) = TangleSeries.mk 1 ∧
      kzAssociator ≠ 1 :=
  ⟨integral_moveUp kzAssociator, integral_nil idThree rfl kzAssociator,
    StrandChord.kzAssociator_ne_one⟩

/-- **The normalised integral of a link is that of parenthesised tangles in the case of no end
points** (`StandardForms.AssociatorIndependence.TangleDiagram.normalizedIntegral`): every diagram of
a link is such a tangle diagram, and its normalised integral, with the lines closed to circles, is
`Ẑ_Φ(D)`. -/
theorem normalized_eq_tangle_normalized {k : ℕ} (D : ParenthesizedDiagram k)
    (Φ : CompletedChordAlgebra R (Fin 3)) :
    ∃ T : TangleDiagram 1 1 0 k, T.slices = D.slices ∧
      toCircles (T.normalizedIntegral Φ) = D.normalizedCombinatorialIntegral Φ := by
  obtain ⟨T, hs, hw⟩ := exists_tangleDiagram D
  exact ⟨T, hs, toCircles_normalizedIntegral D T hs hw Φ⟩

end Tangles

/-! ### Normalised values against the analytic integral -/

section Analytic

/-- Every diagram of one chord on a circle goes to `0` modulo isolated chords. -/
theorem toReduced_degree_one {y : Space ℂ 1} (hy : y ∈ Space.degree ℂ 1 1) :
    Space.toReduced ℂ 1 y = 0 := by
  refine Submodule.span_induction ?_ (map_zero _) ?_ ?_ hy
  · rintro _ ⟨E, hE, rfl⟩
    rw [Space.toReduced_of,
      ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ
        (Kontsevich.hasIsolatedChord_of_order_eq_one hE)]
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, add_zero]
  · intro r a _ ha
    rw [map_smul, ha, smul_zero]

/-- The terms of degree at most one of the integral of a diagram of a knot, modulo isolated
chords. -/
theorem toReduced_integral_low (D : ParenthesizedDiagram 1) :
    (Space.Completed.toReduced ℂ 1 (D.combinatorialIntegral kzAssociator) 0 : ReducedSpace ℂ 1) =
        1 ∧
      (Space.Completed.toReduced ℂ 1 (D.combinatorialIntegral kzAssociator) 1 : ReducedSpace ℂ 1) =
        0 := by
  refine ⟨?_, toReduced_degree_one (D.combinatorialIntegral kzAssociator 1).2⟩
  rw [Space.Completed.toReduced_apply, integral_zero D _ StrandChord.component_zero_kzAssociator]
  exact Space.toReduced_one ℂ

/-- **The normalised integral of the left trefoil agrees with the analytic one in degree two**:
with two maxima and the Knizhnik–Zamolodchikov associator it is `23/24` of the two crossed
chords modulo isolated chords, as is the final Kontsevich integral of a Morse left trefoil,
which has three maxima. -/
theorem toReduced_normalized_trefoil_kz :
    (Space.Completed.toReduced ℂ 1
        ((trefoil false).normalizedCombinatorialIntegral kzAssociator) 2 : ReducedSpace ℂ 1) =
      (23 / 24 : ℂ) • ReducedSpace.of ℂ crossedChords ∧
    (Space.Completed.toReduced ℂ 1
        ((trefoil false).normalizedCombinatorialIntegral kzAssociator) 2 : ReducedSpace ℂ 1) =
      (Kontsevich.finalIntegral Knot.leftTrefoil 2 : ReducedSpace ℂ 1) := by
  obtain ⟨hT, hH⟩ := toReduced_integral_two_trefoil_kz
  let h : ChordDiagram.Completed ℂ 1 := Space.Completed.toReduced ℂ 1
    (ParenthesizedDiagram.hump.combinatorialIntegral kzAssociator)
  let t : ChordDiagram.Completed ℂ 1 := Space.Completed.toReduced ℂ 1
    ((trefoil false).combinatorialIntegral kzAssociator)
  obtain ⟨h0, h1⟩ := toReduced_integral_low ParenthesizedDiagram.hump
  obtain ⟨t0, t1⟩ := toReduced_integral_low (trefoil false)
  obtain ⟨i0, i1, i2⟩ := Kontsevich.inverse_apply_of_low h0 h1
  have low1 : ∀ {x : ChordDiagram.Completed ℂ 1}, (x 1 : ReducedSpace ℂ 1) = 0 →
      ∀ j, 0 < j → j < 2 → (x j : ReducedSpace ℂ 1) = 0 := fun hx j hj hj' => by
    obtain rfl : j = 1 := by omega
    exact hx
  obtain ⟨p0, plow, p2⟩ := Kontsevich.Invariance.pow_apply_of_low i0 (low1 i1) 2
  have hn : Space.Completed.toReduced ℂ 1
      ((trefoil false).normalizedCombinatorialIntegral kzAssociator) = Ring.inverse h ^ 2 * t := by
    show Space.Completed.toReduced ℂ 1 (Space.Completed.connectedSum 0
      (Ring.inverse (humpValue kzAssociator) ^ (trefoil false).numMaxima 0)
      ((trefoil false).combinatorialIntegral kzAssociator)) = _
    rw [numMaxima_trefoil, ← Space.Completed.mul_eq_connectedSum, Space.Completed.toReduced_mul,
      Space.Completed.toReduced_pow, Space.Completed.toReduced_ringInverse
        (isUnit_humpValue _ StrandChord.component_zero_kzAssociator)]
    rfl
  have key : (Space.Completed.toReduced ℂ 1
      ((trefoil false).normalizedCombinatorialIntegral kzAssociator) 2 : ReducedSpace ℂ 1) =
      (23 / 24 : ℂ) • ReducedSpace.of ℂ crossedChords := by
    rw [hn]
    refine (Kontsevich.Invariance.mul_apply_of_low p0 t0 plow two_pos le_rfl).trans ?_
    rw [p2 two_pos, i2]
    change 2 • -(Space.toReduced ℂ 1 (humpValue kzAssociator 2 : Space ℂ 1)) +
      Space.toReduced ℂ 1 ((trefoil false).combinatorialIntegral kzAssociator 2 : Space ℂ 1) = _
    rw [hT, hH, ← Nat.cast_smul_eq_nsmul ℂ, smul_neg, smul_smul, ← neg_smul, ← add_smul]
    norm_num
  refine ⟨key, key.trans ?_⟩
  exact Kontsevich.finalIntegral_leftTrefoil_apply_two.symm

/-- **In the multiplicative normalisation `Z_Φ(3₁) / Z_Φ(H)`**, which is the normalised integral
times the value at the hump, the left trefoil has in degree two the two crossed chords, modulo
isolated chords. -/
theorem toReduced_multiplicative_trefoil_kz :
    humpValue kzAssociator * (trefoil false).normalizedCombinatorialIntegral kzAssociator =
        Ring.inverse (humpValue kzAssociator) * (trefoil false).combinatorialIntegral kzAssociator ∧
      (Space.Completed.toReduced ℂ 1 (humpValue kzAssociator *
        (trefoil false).normalizedCombinatorialIntegral kzAssociator) 2 : ReducedSpace ℂ 1) =
      ReducedSpace.of ℂ crossedChords := by
  have hu := isUnit_humpValue kzAssociator StrandChord.component_zero_kzAssociator
  have hm : humpValue kzAssociator *
      (trefoil false).normalizedCombinatorialIntegral kzAssociator =
      Ring.inverse (humpValue kzAssociator) *
        (trefoil false).combinatorialIntegral kzAssociator := by
    show humpValue kzAssociator * Space.Completed.connectedSum 0
      (Ring.inverse (humpValue kzAssociator) ^ (trefoil false).numMaxima 0)
      ((trefoil false).combinatorialIntegral kzAssociator) = _
    rw [numMaxima_trefoil, ← Space.Completed.mul_eq_connectedSum, pow_two, ← mul_assoc,
      ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]
  refine ⟨hm, ?_⟩
  obtain ⟨hT, hH⟩ := toReduced_integral_two_trefoil_kz
  obtain ⟨h0, h1⟩ := toReduced_integral_low ParenthesizedDiagram.hump
  obtain ⟨t0, -⟩ := toReduced_integral_low (trefoil false)
  obtain ⟨i0, i1, i2⟩ := Kontsevich.inverse_apply_of_low h0 h1
  rw [hm, Space.Completed.toReduced_mul, Space.Completed.toReduced_ringInverse hu]
  refine (Kontsevich.Invariance.mul_apply_of_low i0 t0 (fun j hj hj' => ?_) two_pos le_rfl).trans ?_
  · obtain rfl : j = 1 := by omega
    exact i1
  · rw [i2]
    change -(Space.toReduced ℂ 1 (humpValue kzAssociator 2 : Space ℂ 1)) +
      Space.toReduced ℂ 1 ((trefoil false).combinatorialIntegral kzAssociator 2 : Space ℂ 1) = _
    rw [hT, hH, ← neg_smul, ← add_smul]
    norm_num

/-- **Any two associators give the same integral** of a diagram modulo isolated chords, over
every ring of coefficients. -/
theorem toReduced_integral_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    {Φ Φ' : CompletedChordAlgebra R (Fin 3)} (hΦ : IsAssociator R Φ) (hΦ' : IsAssociator R Φ')
    {k : ℕ} (D : ParenthesizedDiagram k) :
    Space.Completed.toReduced R k (D.combinatorialIntegral Φ) =
      Space.Completed.toReduced R k (D.combinatorialIntegral Φ') :=
  toReduced_combinatorialIntegral_eq_of_walk_ne_nil D D.walk_ne_nil hΦ hΦ'

/-- **Every associator gives the combinatorial Kontsevich integral back**: what the book builds with
the Knizhnik–Zamolodchikov associator is the integral for any other one, modulo isolated chords, for
every diagram whose crossings join upward strands. -/
theorem toReduced_integral_of_isAssociator {k : ℕ} (D : ParenthesizedDiagram k)
    (hD : D.slices ≠ [])
    (hup : ∀ l ∈ D.slices, ∀ pos t i hi, l.shape = .crossing pos t i (hi := hi) →
      (Level.signList l.top).getD i false = true ∧
        (Level.signList l.top).getD (i + 1) false = true) :
    ∃ P : List BracketedSlice,
      P.map (fun T => T.factors.map piece) = D.rows ∧
      P.map BracketedSlice.bottomWord = D.slices.map (fun l => Level.unsigned l.bottom) ∧
      ∀ Φ : CompletedChordAlgebra ℂ (Fin 3), IsAssociator ℂ Φ →
        Space.Completed.toReduced ℂ k (D.combinatorialIntegral Φ) =
          combinatorialKontsevich P fun c => (D.walk c).map fun x => (x.1 - 1, x.2) := by
  obtain ⟨P, h1, -, -, h2, h⟩ := toReduced_integral_kz D hD hup
  exact ⟨P, h1, h2, fun Φ hΦ => (toReduced_integral_eq hΦ .kzAssociator D).trans h⟩

/-- **The integral is rational**: an associator over `ℚ` exists, and modulo isolated chords the
integral of a diagram for it becomes over `ℂ` the integral for every complex associator. -/
theorem toReduced_integral_rational {k : ℕ} (D : ParenthesizedDiagram k) :
    ∃ Φ₀ : CompletedChordAlgebra ℚ (Fin 3), IsAssociator ℚ Φ₀ ∧
      ∀ Φ : CompletedChordAlgebra ℂ (Fin 3), IsAssociator ℂ Φ →
        Space.Completed.toReduced ℂ k (D.combinatorialIntegral Φ) =
          Space.Completed.toReduced ℂ k
            (Space.Completed.mapCoeff (algebraMap ℚ ℂ) (D.combinatorialIntegral Φ₀)) := by
  obtain ⟨Φ₀, h₀⟩ := exists_isAssociator_rat
  refine ⟨Φ₀, h₀, fun Φ hΦ => ?_⟩
  rw [D.mapCoeff_combinatorialIntegral _ h₀.component_zero]
  exact toReduced_integral_eq hΦ (h₀.baseChange _) D

/-- **The value at the hump is the Kontsevich integral of the hump**, modulo isolated chords and
for every associator. -/
theorem toReduced_humpValue_eq_integral {Φ : CompletedChordAlgebra ℂ (Fin 3)}
    (hΦ : IsAssociator ℂ Φ) :
    Space.Completed.toReduced ℂ 1 (humpValue Φ) = Kontsevich.integral Kontsevich.hump :=
  toReduced_humpValue_eq_integral_hump hΦ

open scoped Manifold in
/-- **The normalised integral of a diagram of a link is the final Kontsevich integral of the
link**, modulo isolated chords and for every associator. -/
theorem toReduced_normalized_eq_finalIntegral {k : ℕ} {D : ParenthesizedDiagram k}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hD : D.Presents L)
    {Φ : CompletedChordAlgebra ℂ (Fin 3)} (hΦ : IsAssociator ℂ Φ) :
    Space.Completed.toReduced ℂ k (D.normalizedCombinatorialIntegral Φ) =
      Kontsevich.finalIntegral L.toLink :=
  hD.toReduced_normalized_eq_finalIntegral hΦ

open scoped Manifold in
/-- **The final Kontsevich integral of a link is rational**: it is the normalised integral of any
diagram for any associator over `ℚ`. -/
theorem toReduced_normalized_rational {k : ℕ} {D : ParenthesizedDiagram k}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hD : D.Presents L)
    {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hΦ : IsAssociator ℚ Φ) :
    Space.Completed.toReduced ℂ k
        (Space.Completed.mapCoeff (algebraMap ℚ ℂ) (D.normalizedCombinatorialIntegral Φ)) =
      Kontsevich.finalIntegral L.toLink := by
  rw [D.mapCoeff_normalizedCombinatorialIntegral _ hΦ.component_zero]
  exact toReduced_normalized_eq_finalIntegral hD (hΦ.baseChange _)

open StandardForms.AssociatorIndependence (IsGroupLikeAssociator)

open scoped Manifold in
/-- **The normalised integral is an invariant of framed links**: diagrams of isotopic links with
the same framings have the same one, whatever associators it is computed from. -/
theorem normalized_isotopic {K : Type*} [Field K] [CharZero K]
    {Φ Φ' : CompletedChordAlgebra K (Fin 3)} (hΦ : IsGroupLikeAssociator K Φ)
    (hΦ' : IsGroupLikeAssociator K Φ') {k : ℕ} {D D' : ParenthesizedDiagram k}
    {L L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hD : D.Presents L)
    (hD' : D'.Presents L') (hL : L.toLink.IsotopicB L'.toLink) (hf : L.framing = L'.framing) :
    D.normalizedCombinatorialIntegral Φ = D'.normalizedCombinatorialIntegral Φ' :=
  (hD.normalized_eq_of_isotopicB hD' hL hf hΦ.toIsAssociator
    (StandardForms.AssociatorIndependence.component_one_eq_zero hΦ.toIsAssociator)
    hΦ.groupLike.isComulSquare).trans
    (StandardForms.AssociatorIndependence.normalizedCombinatorialIntegral_eq hΦ.toIsAssociator
      hΦ.groupLike hΦ'.toIsAssociator hΦ'.groupLike hD' hD')

open scoped Manifold in
/-- There is a group-like associator over `ℂ`, and for it isotopic framed links have the same
normalised integral. -/
theorem exists_normalized_isotopic : ∃ Φ : CompletedChordAlgebra ℂ (Fin 3),
    IsGroupLikeAssociator ℂ Φ ∧ ∀ {k : ℕ} {D D' : ParenthesizedDiagram k}
      {L L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}, D.Presents L →
      D'.Presents L' → L.toLink.IsotopicB L'.toLink → L.framing = L'.framing →
      D.normalizedCombinatorialIntegral Φ = D'.normalizedCombinatorialIntegral Φ := by
  obtain ⟨Φ, h, hs, -⟩ := exists_isAssociator_even_complex
  have hΦ : IsGroupLikeAssociator ℂ Φ := ⟨h, ⟨h.component_zero ℂ, hs⟩, h.hexagon_double_zero ℂ⟩
  exact ⟨Φ, hΦ, normalized_isotopic hΦ hΦ⟩

open scoped Manifold in
/-- **More maxima multiply by the value at the hump**: a diagram with `n c` maxima more on each
component `c` than another diagram of the same framed link, as after humps are put into its strands,
has the integral of that diagram with `Z_Φ(H) ^ n c` joined to each circle. -/
theorem integral_of_more_maxima {K : Type*} [Field K] [CharZero K]
    {Φ : CompletedChordAlgebra K (Fin 3)} (hΦ : IsGroupLikeAssociator K Φ) {k : ℕ}
    {D D' : ParenthesizedDiagram k}
    {L L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hD : D.Presents L)
    (hD' : D'.Presents L') (hL : L.toLink.IsotopicB L'.toLink) (hf : L.framing = L'.framing)
    (n : Fin k → ℕ) (hn : ∀ c, D'.numMaxima c = D.numMaxima c + n c) :
    D'.combinatorialIntegral Φ = (List.finRange k).foldr
      (fun c y => Space.Completed.connectedSum c (humpValue Φ ^ n c) y)
      (D.combinatorialIntegral Φ) := by
  have hu := isUnit_humpValue Φ hΦ.toIsAssociator.component_zero
  have h := normalized_isotopic hΦ hΦ hD hD' hL hf
  have key : ∀ (E : ParenthesizedDiagram k) (m : Fin k → ℕ),
      (List.finRange k).foldr (fun c y => Space.Completed.connectedSum c
          (humpValue Φ ^ (m c + E.numMaxima c)) y) (E.normalizedCombinatorialIntegral Φ) =
        (List.finRange k).foldr (fun c y => Space.Completed.connectedSum c (humpValue Φ ^ m c) y)
          (E.combinatorialIntegral Φ) := by
    intro E m
    unfold normalizedCombinatorialIntegral
    rw [← Space.Completed.foldr_connectedSum_mul]
    congr 1
    funext c y
    rw [pow_add, mul_assoc, ← mul_pow, Ring.mul_inverse_cancel _ hu, one_pow, mul_one]
  have h0 := key D' 0
  simp only [Pi.zero_apply, pow_zero, Space.Completed.connectedSum_one, List.foldr_fixed] at h0
  rw [← key D n, h, ← h0]
  simp only [hn, zero_add, Nat.add_comm]

open scoped Manifold in
/-- **Every hump has the value `Z_Φ(H)`**: it is the integral of each diagram with two maxima of the
unknot with framing `0`. -/
theorem integral_eq_humpValue {K : Type*} [Field K] [CharZero K]
    {Φ : CompletedChordAlgebra K (Fin 3)} (hΦ : IsGroupLikeAssociator K Φ)
    {D : ParenthesizedDiagram 1} {L L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hD : D.Presents L) (hc : circle.Presents L') (hL : L'.toLink.IsotopicB L.toLink)
    (hf : L'.framing = L.framing) (h : D.numMaxima 0 = 2) :
    D.combinatorialIntegral Φ = humpValue Φ := by
  rw [integral_of_more_maxima hΦ hc hD hL hf (fun _ => 1) fun c => by
    rw [Subsingleton.elim c 0, h, numMaxima_values.2.1], integral_circle]
  show Space.Completed.connectedSum 0 (humpValue Φ ^ 1) 1 = _
  rw [pow_one, ← Space.Completed.mul_eq_connectedSum, mul_one]

open scoped Manifold in
/-- **A change of the framing of a component by `n` multiplies the normalised integral by
`exp(n Θ / 2)`** on that component, `Θ` the diagram with one chord. -/
theorem normalized_reframe {Φ : CompletedChordAlgebra ℂ (Fin 3)} (hΦ : IsGroupLikeAssociator ℂ Φ)
    {k : ℕ} {D D' : ParenthesizedDiagram k}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} {w w' : Fin k → ℤ} (hD : D.Presents ⟨L, w⟩)
    (hD' : D'.Presents ⟨L, w'⟩) :
    D'.normalizedCombinatorialIntegral Φ = (List.finRange k).foldr
      (fun c y => Space.Completed.connectedSum c
        (framedIntegral.expTheta (((w' c - w c : ℤ) : ℂ) / 2)) y)
      (D.normalizedCombinatorialIntegral Φ) := by
  have h1 := StandardForms.AssociatorIndependence.component_one_eq_zero hΦ.toIsAssociator
  rw [hD.normalized_eq_framedLinkIntegral hΦ.toIsAssociator h1 hΦ.groupLike.isComulSquare,
    hD'.normalized_eq_framedLinkIntegral hΦ.toIsAssociator h1 hΦ.groupLike.isComulSquare]
  exact (SkeinStructure.LoopExpansion.framedLinkIntegral_reframe L w w').symm

end Analytic

end Kontsevich.CombinatorialIntegralSanity

/-! ### The signs of the book, and the hump upside down -/

namespace Supplements.CombinatorialIntegral

open StrandChord ChordDiagram Kontsevich
open StrandChord.CompletedChordAlgebra (pull)
open StrandChord.Diagram (chord)
open ParenthesizedDiagram
open ParenthesizedDiagramSanity (x)
open CombinatorialIntegralSanity

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **The signs of the book.**  In every degree the integral is the value, at the composed levels,
of the linear map that closes up each diagram of chords along the directions of its strands, with
the sign `-1` for each end of a chord on a strand directed downwards.  The first property fixes this
map, as the diagrams span. -/
theorem integral_eq_directed {k : ℕ} (D : ParenthesizedDiagram k)
    (Φ : CompletedChordAlgebra R (Fin 3)) (d : ℕ) :
    ∃ T : ChordAlgebra R D.Strand →ₗ[R] Space R k,
      (∀ E : Diagram D.Strand, T (ChordAlgebra.of R D.Strand E) =
        (-1 : ℤ) ^ ((Raw.points E.chords).filter fun z => D.isUp z.1.1 = false).card •
          (E.glue (fun s => (s, 0)) fun s => D.isUp s.1).closuresClass R D.componentOf
            D.strandsAlong) ∧
      (D.combinatorialIntegral Φ d : Space R k) =
        T (GradedCompletion.component (ChordAlgebra.degreePart R D.Strand) d
          (List.ofFn (D.levelValue Φ)).prod) :=
  FurtherNotions.exists_directedClosure (fun s => ((mem_strandsAlong D).1 s _).mpr rfl)
    (fun s => D.isUp s.1) (List.ofFn (D.levelValue Φ)).prod d

/-- The hump upside down: its one move of brackets goes from `x ((x x) x)` to `x (x (x x))`. -/
def flippedHump : ParenthesizedDiagram 1 where
  slices :=
    let p : NonAssocWord Bool := .of true * .of false
    let q : NonAssocWord Bool := .of true * (.of false * .of true * .of false)
    let r : NonAssocWord Bool := .of true * (.of false * (.of true * .of false))
    [⟨.cap x 0 (hi := by decide), 1, p, rfl, rfl, by decide⟩,
      ⟨.cap (x * (x * x)) 1 (hi := by decide), p, q, rfl, rfl, by decide⟩,
      ⟨.move true (x * x) 1 x x x (hi := by decide), q, r, rfl, rfl, by decide⟩,
      ⟨.cup (x * (x * x)) 2 (hi := by decide), r, p, rfl, rfl, by decide⟩,
      ⟨.cup x 0 (hi := by decide), p, 1, rfl, rfl, by decide⟩]
  walk := fun _ =>
    [(1, 1), (2, 3), (3, 3), (3, 2), (2, 2), (2, 1), (3, 1), (4, 1), (4, 0), (3, 0), (2, 0), (1, 0)]
  joins := rfl
  walk_follows := fun _ => ⟨(1, true, 1), by decide, by decide⟩
  exhausts := by decide
  walk_ne_nil := by decide
  walk_start := by decide

/-- **The hump upside down has the same term of degree two**: its move of brackets goes the other
way, so it has the inverse of `Φ`. -/
theorem integral_two_flippedHump (Φ : CompletedChordAlgebra R (Fin 3)) (c : R)
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (h1 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0)
    (h2 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 2 Φ =
      c • (ChordAlgebra.of R (Fin 3) (chord 0 1) * ChordAlgebra.of R (Fin 3) (chord 1 2) -
        ChordAlgebra.of R (Fin 3) (chord 1 2) * ChordAlgebra.of R (Fin 3) (chord 0 1))) :
    (flippedHump.combinatorialIntegral Φ 2 : Space R 1) =
      c • (Space.of R crossedChords - Space.of R parallelChords) := by
  let s (i : Fin 4) : flippedHump.Strand := ⟨(2, i), by revert i; decide⟩
  have hmove : GradedCompletion.component (ChordAlgebra.degreePart R flippedHump.Strand) 2
        (flippedHump.levelValue Φ ⟨2, show 2 < 5 by decide⟩) =
      -(c • (ChordAlgebra.of R _ (chord (s 1) (s 2)) * ChordAlgebra.of R _ (chord (s 2) (s 3)) -
        ChordAlgebra.of R _ (chord (s 2) (s 3)) * ChordAlgebra.of R _ (chord (s 1) (s 2)))) := by
    unfold levelValue
    rw [CompletedChordAlgebra.component_pull]
    show ChordAlgebra.pull R (fun s : flippedHump.Strand =>
        if h : s.1.1 = 2 ∧ s.1.2 < 4 then some (⟨s.1.2, h.2⟩ : Fin 4) else none)
      (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 4)) 2
        (pull R (Level.Shape.cabling 1 1 1 1 : Fin 4 → Option (Fin 3)) (Ring.inverse Φ))) = _
    rw [CompletedChordAlgebra.component_pull, ChordAlgebra.pull_pull,
      ((component_inverse h0).2 h1).2, h2]
    simp only [map_neg, map_smul, map_sub, map_mul]
    rw [pull_chord (a := s 1) (b := s 2) (show (0 : Fin 3) ≠ 1 by decide) (by decide) (by decide),
      pull_chord (a := s 2) (b := s 3) (show (1 : Fin 3) ≠ 2 by decide) (by decide) (by decide)]
  have hL : List.ofFn (flippedHump.levelValue Φ) =
      [1, 1, flippedHump.levelValue Φ ⟨2, show 2 < 5 by decide⟩, 1, 1] :=
    List.ext_getElem rfl fun j h h' => by
      have hj : j < 5 := h'
      rw [List.getElem_ofFn]
      interval_cases j
      all_goals first
        | rfl
        | exact map_one _
  rw [integral_apply, hL]
  simp only [List.prod_cons, List.prod_nil, one_mul, mul_one]
  rw [hmove]
  simp only [map_neg, map_smul, map_sub]
  rw [closures_pair flippedHump (s 1) (s 2) (s 2) (s 3) (by decide) (by decide)
      (w := ![[1, 1, 0, 0]]) (by decide) (by decide),
    closures_pair flippedHump (s 2) (s 3) (s 1) (s 2) (by decide) (by decide)
      (w := ![[0, 1, 0, 1]]) (by decide) (by decide)]
  have eX : OnCircles.mk ![[0, 1, 0, 1]] (by decide) = crossedChords := by decide
  have eP : OnCircles.mk ![[1, 1, 0, 0]] (by decide) = parallelChords := by decide
  rw [eX, eP]
  show -(c • ((1 : ℤ) • Space.of R parallelChords - (1 : ℤ) • Space.of R crossedChords)) = _
  rw [one_zsmul, one_zsmul, ← smul_neg, neg_sub]

end Supplements.CombinatorialIntegral

end
