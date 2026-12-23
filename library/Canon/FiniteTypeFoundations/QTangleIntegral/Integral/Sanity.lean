import Canon.FiniteTypeFoundations.QTangleIntegral.Integral
import Canon.FiniteTypeFoundations.QTangleIntegral.TangleT
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClosedChords
import Canon.Lemmas.FiniteTypeFoundations.QTangle.GluedChord
import Canon.Lemmas.FiniteTypeFoundations.QTangle.GroupLike
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Assembly
import Canon.Lemmas.StrandChord.ClosureIsolatedFactor
import Canon.Lemmas.StrandChord.Completed
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Examples
import Canon.Lemmas.FiniteTypeFoundations.QTangle.OfLink
import Canon.Lemmas.FiniteTypeFoundations.QTangle.ReversedValue
import Canon.Lemmas.FurtherTheory.QTangle.Extrema
import Canon.Lemmas.Kontsevich.Combinatorial.Assembly
import Canon.Lemmas.Kontsevich.Combinatorial.SubstituteCoherence
import Canon.Lemmas.StrandChord.ClosuresCap
import Canon.Lemmas.StrandChord.GluePull
import Canon.Lemmas.StrandChord.HorizontalPull
import Canon.Lemmas.StrandChord.Zigzag
import Canon.Kontsevich.Combinatorial.Integral
import Canon.StrandChord.KZAssociator.Sanity
import Canon.Kontsevich.Unknot
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.Lemmas.Kontsevich.Combinatorial.NuReduced
import Canon.Lemmas.StrandChord.TwistInduction

/-!
# Tests for the Kontsevich integral of q-tangles

The composite value begins with the diagram without chords.  On three rising strands a move has
the value `Φ`, and above a crossing the value `Φ * R₁₂` in all degrees, the upper level as the
upper factor; so have the integrals; a move over a word of two letters is cabled.  The value of a level begins with the diagram without chords; on the strands above
it a move is `Φ` or its inverse and a crossing `exp (± u / 2)`, in all degrees.  The strand with a minimum and a maximum has the integral of the straight strand;
the round circle has the integral `ν`, a maximum `1` and a minimum `ν`; one more `ν` on the
straight strand gives `ν`, on the circle `ν²`.  In the normalisation of Le and Murakami the round
circle and a maximum have the value `ν`, a minimum and the strand with both have `1`; on links it
is the normalised combinatorial integral, and it differs from the integral by the powers of `ν` that
Cheptea, Habiro and Massuyeau give.  In degree two `ν` is `1 / 24` times the chords side
by side less the crossed ones; a move and its inverse cancel.  In degree one a crossing of two falling strands has plus or minus half
a chord, a crossing of strands in opposite directions the opposite sign, and the clasp `T₁` has
minus the chord between its two arcs, the linking number `-1`.  On a diagram of a link the
composite, closed up, is the combinatorial integral of the link; the integral, closed up and taken
without framing, is Kontsevich's series of iterated integrals divided by that of the hump once for
each maximum.  For a group-like associator the integral
depends only on the framed tangle and its boundary words.  It turns diagrams side by side into
products and stacked diagrams into joins, and the order of the components does not matter.
-/

noncomputable section

namespace FiniteTypeFoundations.QTangleIntegralSanity

open StrandChord FiniteTypeFoundations
open StrandChord.CompletedChordAlgebra (rMatrix pull glue)
open StrandChord.Diagram (chord)
open QTangleExamples

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- A crossing always has two strands, so the value of a level never takes the default of a
crossing without room. -/
theorem crossing_lt_width (pos : Bool) (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) :
    i + 1 < (Kontsevich.Level.Shape.crossing pos t i (hi := hi)).width := by
  have h := NonAssocWord.length_substAt Kontsevich.Level.Shape.pair t i hi
  have h2 : NonAssocWord.length Kontsevich.Level.Shape.pair = 2 := rfl
  change i + 1 < NonAssocWord.length (NonAssocWord.substAt Kontsevich.Level.Shape.pair t i)
  omega

section general

variable {X : Type} [DecidableEq X] (D : QTangleDecomposition X)

omit [DecidableEq X] in
/-- Different short strands have different places in the composite. -/
theorem piece_injective : Function.Injective D.piece := by
  intro s t h
  have hc : D.componentOf s = D.componentOf t := congrArg Prod.fst h
  have hi := congrArg Prod.snd h
  simp only [QTangleDecomposition.piece, ← hc] at hi
  have hs := (D.componentOf_eq_iff s _).mp rfl
  have ht := (D.componentOf_eq_iff t _).mp hc.symm
  exact Subtype.ext ((List.idxOf_inj hs).mp hi)

omit [DecidableEq X] in
/-- Every level begins with the diagram without chords. -/
theorem component_zero_levelValue (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (j : Fin D.levels.length) :
    GradedCompletion.component (ChordAlgebra.degreePart R D.Strand) 0 (D.levelValue Φ j) = 1 := by
  have h : ∀ l : Kontsevich.Level.Shape,
      GradedCompletion.component (ChordAlgebra.degreePart R (Fin l.width)) 0
        (Kontsevich.Level.Shape.value Φ l) = 1 := by
    intro l
    cases l with
    | crossing pos t i =>
      simp only [Kontsevich.Level.Shape.value]
      split_ifs
      · simp only [CompletedChordAlgebra.component_zero_rMatrix]
      · simp only [CompletedChordAlgebra.component_zero_rMatrix_inv]
      · exact GradedCompletion.component_zero_one
    | cap t i => simp only [Kontsevich.Level.Shape.value, GradedCompletion.component_zero_one]
    | cup t i => simp only [Kontsevich.Level.Shape.value, GradedCompletion.component_zero_one]
    | move rev t i A B C =>
      simp only [Kontsevich.Level.Shape.value]
      rw [CompletedChordAlgebra.component_pull]
      cases rev
      · simp only [Bool.false_eq_true, if_false, h0, map_one]
      · have hu : IsUnit Φ := GradedCompletion.isUnit_of_component_zero_eq_one _ h0
        have e := congrArg (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0)
          (Ring.mul_inverse_cancel Φ hu)
        rw [GradedCompletion.component_zero_mul, h0, one_mul,
          GradedCompletion.component_zero_one] at e
        simp only [if_true, e, map_one]
  unfold QTangleDecomposition.levelValue
  rw [CompletedChordAlgebra.component_pull, h, map_one]

omit [Algebra ℚ R] in
/-- A product of series that begin with `1` begins with `1`, and its term of degree one is the
sum of theirs. -/
theorem component_prod {ι : Type*} [DecidableEq ι] (L : List (CompletedChordAlgebra R ι))
    (h0 : ∀ y ∈ L, GradedCompletion.component (ChordAlgebra.degreePart R ι) 0 y = 1) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) 0 L.prod = 1 ∧
      GradedCompletion.component (ChordAlgebra.degreePart R ι) 1 L.prod =
        (L.map (GradedCompletion.component (ChordAlgebra.degreePart R ι) 1)).sum := by
  induction L with
  | nil =>
    refine ⟨GradedCompletion.component_zero_one, ?_⟩
    rw [List.prod_nil, GradedCompletion.component_one, if_neg (by decide)]
    rfl
  | cons y L ih =>
    obtain ⟨i0, i1⟩ := ih fun z hz => h0 z (List.mem_cons_of_mem _ hz)
    have hy := h0 y List.mem_cons_self
    rw [List.prod_cons]
    refine ⟨by rw [GradedCompletion.component_zero_mul, hy, i0, mul_one], ?_⟩
    rw [GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, hy, i0, i1, one_mul, mul_one, List.map_cons,
      List.sum_cons]
    rw [add_comm]

/-- **The composite begins with the diagram without chords.** -/
theorem component_zero_compositeValue (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    GradedCompletion.component (ChordAlgebra.degreePart R X) 0 (D.compositeValue Φ) = 1 := by
  unfold QTangleDecomposition.compositeValue
  rw [CompletedChordAlgebra.component_glue, (component_prod (List.ofFn (D.levelValue Φ)) (by
    intro y hy
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hy
    exact component_zero_levelValue D Φ h0 j)).1, ChordAlgebra.glue_one (piece_injective D)]

/-- The term of degree one of the composite is glued from those of the levels. -/
theorem component_one_compositeValue (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    GradedCompletion.component (ChordAlgebra.degreePart R X) 1 (D.compositeValue Φ) =
      ∑ j, ChordAlgebra.glue R D.piece (fun s => !D.isUp s.1)
        (GradedCompletion.component (ChordAlgebra.degreePart R D.Strand) 1
          (D.levelValue Φ j)) := by
  unfold QTangleDecomposition.compositeValue
  rw [CompletedChordAlgebra.component_glue, (component_prod (List.ofFn (D.levelValue Φ)) (by
    intro y hy
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hy
    exact component_zero_levelValue D Φ h0 j)).2, List.map_ofFn, List.sum_ofFn, map_sum]
  rfl

omit [DecidableEq X] in
/-- A level whose value is `1` has no term of degree one. -/
theorem component_one_levelValue_eq_zero (Φ : CompletedChordAlgebra R (Fin 3))
    (j : Fin D.levels.length) (h : Kontsevich.Level.Shape.value Φ D.levels[j].shape = 1) :
    GradedCompletion.component (ChordAlgebra.degreePart R D.Strand) 1 (D.levelValue Φ j) = 0 := by
  unfold QTangleDecomposition.levelValue
  rw [h, map_one, GradedCompletion.component_one, if_neg (by decide)]

omit [DecidableEq X] in
/-- A move has no term of degree one when `Φ` has none. -/
theorem component_one_levelValue_move (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (h1 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0)
    (j : Fin D.levels.length) {rev : Bool} {t : FreeMagma Unit} {i : ℕ}
    {A B C : FreeMagma Unit} {hi : i < t.length}
    (h : D.levels[j].shape = Kontsevich.Level.Shape.move rev t i A B C (hi := hi)) :
    GradedCompletion.component (ChordAlgebra.degreePart R D.Strand) 1 (D.levelValue Φ j) = 0 := by
  have : ∀ l : Kontsevich.Level.Shape, l = Kontsevich.Level.Shape.move rev t i A B C (hi := hi) →
      GradedCompletion.component (ChordAlgebra.degreePart R (Fin l.width)) 1
        (Kontsevich.Level.Shape.value Φ l) = 0 := by
    rintro l rfl
    simp only [Kontsevich.Level.Shape.value]
    rw [CompletedChordAlgebra.component_pull]
    cases rev
    · simp only [Bool.false_eq_true, if_false, h1, map_zero]
    · have hu : IsUnit Φ := GradedCompletion.isUnit_of_component_zero_eq_one _ h0
      have e := congrArg (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 1)
        (Ring.mul_inverse_cancel Φ hu)
      rw [GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_one, GradedCompletion.component_one,
        if_neg (by decide)] at e
      simp only [Nat.sub_zero, Nat.sub_self, h0, h1, one_mul, zero_mul, add_zero] at e
      simp only [if_true, e, map_zero]
  unfold QTangleDecomposition.levelValue
  rw [CompletedChordAlgebra.component_pull, this _ h, map_zero]

omit [DecidableEq X] in
/-- The term of degree one of a level with a crossing is half the chord between its two strands,
with the sign of its type. -/
theorem component_one_levelValue_crossing (Φ : CompletedChordAlgebra R (Fin 3))
    (j : Fin D.levels.length) {pos : Bool} {t : FreeMagma Unit} {i : ℕ} {hi : i < t.length}
    (h : D.levels[j].shape = Kontsevich.Level.Shape.crossing pos t i (hi := hi))
    (a b : D.Strand)
    (hw : i + 1 < (Kontsevich.Level.Shape.crossing pos t i (hi := hi)).width)
    (ha : a.1 = ((j : ℕ), i)) (hb : b.1 = ((j : ℕ), i + 1)) :
    GradedCompletion.component (ChordAlgebra.degreePart R D.Strand) 1 (D.levelValue Φ j) =
      (if pos then algebraMap ℚ R 2⁻¹ else -algebraMap ℚ R 2⁻¹) •
        ChordAlgebra.of R D.Strand (chord a b) := by
  have hinv : ∀ {ι : Type} [DecidableEq ι] (u v : ι),
      GradedCompletion.component (ChordAlgebra.degreePart R ι) 1 (rMatrix R u v)⁻¹.val =
        -(algebraMap ℚ R 2⁻¹ • ChordAlgebra.of R ι (chord u v)) := by
    intro ι _ u v
    show GradedCompletion.component _ 1
      (GradedCompletion.exp (-CompletedChordAlgebra.halfChord R u v)) = _
    rw [GradedCompletion.component_one_exp, map_neg, CompletedChordAlgebra.component_halfChord,
      if_pos rfl]
  have key : ∀ l : Kontsevich.Level.Shape,
      l = Kontsevich.Level.Shape.crossing pos t i (hi := hi) →
      GradedCompletion.component (ChordAlgebra.degreePart R D.Strand) 1
        (pull R (fun s : D.Strand =>
          if h : s.1.1 = (j : ℕ) ∧ s.1.2 < l.width then some ⟨s.1.2, h.2⟩ else none)
          (Kontsevich.Level.Shape.value Φ l)) =
      (if pos then algebraMap ℚ R 2⁻¹ else -algebraMap ℚ R 2⁻¹) •
        ChordAlgebra.of R D.Strand (chord a b) := by
    rintro l rfl
    have hab : (⟨i, by omega⟩ : Fin (Kontsevich.Level.Shape.crossing pos t i (hi := hi)).width) ≠
        ⟨i + 1, hw⟩ := by
      intro e
      have := congrArg Fin.val e
      simp only at this
      omega
    have hf : ∀ (k : ℕ) (hk : k < (Kontsevich.Level.Shape.crossing pos t i (hi := hi)).width)
        (u : D.Strand), u.1 = ((j : ℕ), k) →
        Finset.univ.filter (fun s : D.Strand =>
          (if h : s.1.1 = (j : ℕ) ∧
              s.1.2 < (Kontsevich.Level.Shape.crossing pos t i (hi := hi)).width
            then some (⟨s.1.2, h.2⟩ :
              Fin (Kontsevich.Level.Shape.crossing pos t i (hi := hi)).width) else none) =
            some ⟨k, hk⟩) = {u} := by
      intro k hk u hu
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hs
        split_ifs at hs with h'
        exact Subtype.ext (Prod.ext (h'.1.trans (by rw [hu]))
          ((congrArg Fin.val (Option.some.inj hs)).trans (by rw [hu])))
      · rintro rfl
        rw [dif_pos ⟨by rw [hu], by rw [hu]; exact hk⟩]
        exact congrArg some (Fin.ext (by simp only [hu]))
    rw [CompletedChordAlgebra.component_pull]
    simp only [Kontsevich.Level.Shape.value, dif_pos hw]
    cases pos
    · simp only [Bool.false_eq_true, if_false]
      rw [hinv, map_neg, map_smul, ChordAlgebra.pull_of_chord R _ hab, hf i _ a ha,
        hf (i + 1) hw b hb, Finset.sum_singleton, Finset.sum_singleton, neg_smul]
    · simp only [if_true]
      rw [CompletedChordAlgebra.component_one_rMatrix, map_smul,
        ChordAlgebra.pull_of_chord R _ hab, hf i _ a ha, hf (i + 1) hw b hb,
        Finset.sum_singleton, Finset.sum_singleton]
  exact key _ h

/-- The value of the level of a positive crossing of two falling strands has, in degree one, half
the chord between the two strands above it. -/
theorem component_one_levelValue_crossingDown :
    ∀ (Φ : CompletedChordAlgebra ℚ (Fin 3)) (j : Fin (crossingDown true).levels.length)
      (a b : (crossingDown true).Strand), a.1 = ((j : ℕ), 0) → b.1 = ((j : ℕ), 1) →
      GradedCompletion.component (ChordAlgebra.degreePart ℚ (crossingDown true).Strand) 1
          ((crossingDown true).levelValue Φ j) =
        algebraMap ℚ ℚ 2⁻¹ • ChordAlgebra.of ℚ (crossingDown true).Strand (chord a b) := by
  intro Φ j a b ha hb
  have hj : j = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
  subst hj
  exact (component_one_levelValue_crossing (crossingDown true) Φ _ (t := .of ()) (i := 0)
    (hi := by decide) rfl a b (by decide) ha hb).trans (by rw [if_pos rfl])

/-- The product of `ν` on the components does not change the composite when no component gets
one. -/
theorem withNu_of_eq_zero [Fintype X] (Φ : CompletedChordAlgebra R (Fin 3)) {n : X → ℕ}
    (hn : ∀ x, n x = 0) : D.withNu Φ n = D.compositeValue Φ := by
  unfold QTangleDecomposition.withNu QTangleDecomposition.onComponent
  simp [hn]

end general

/-- **An extremum has no chord**: the level of a maximum or of a minimum has the value `1`, for
every `Φ`, so `ν` is not yet on it. -/
theorem levelValue_extremum {X : Type} (D : QTangleDecomposition X)
    (Φ : CompletedChordAlgebra R (Fin 3)) (j : Fin D.levels.length) {t : FreeMagma Unit} {i : ℕ}
    {hi : i < t.length}
    (h : D.levels[j].shape = Kontsevich.Level.Shape.cap t i (hi := hi) ∨
      D.levels[j].shape = Kontsevich.Level.Shape.cup t i (hi := hi)) :
    D.levelValue Φ j = 1 := by
  have key : Kontsevich.Level.Shape.value Φ D.levels[j].shape = 1 := by
    rcases h with h | h <;> rw [h] <;> rfl
  rw [QTangleDecomposition.levelValue, key, map_one]

/-- Both levels of the round circle, its maximum and its minimum, have the value `1`. -/
theorem levelValue_circle (Φ : CompletedChordAlgebra R (Fin 3)) :
    circle.levelValue Φ ⟨0, by decide⟩ = 1 ∧ circle.levelValue Φ ⟨1, by decide⟩ = 1 :=
  ⟨levelValue_extremum circle Φ _ (Or.inl rfl), levelValue_extremum circle Φ _ (Or.inr rfl)⟩

/-- **A move is cabled over its three words**: the seventh level of the clasp has `Φ` with the
third strand over the word of two letters, the third level has it on the last three of four
points. -/
theorem levelValue_tangleT_cabled :
    ∀ Φ : CompletedChordAlgebra ℚ (Fin 3),
      QTangleDecomposition.tangleT.levelValue Φ ⟨6, by decide⟩ =
          pull ℚ (fun s : QTangleDecomposition.tangleT.Strand =>
            if s.1 = (6, 0) then some 0 else if s.1 = (6, 1) then some 1
            else if s.1 = (6, 2) ∨ s.1 = (6, 3) then some 2 else none) Φ ∧
        QTangleDecomposition.tangleT.levelValue Φ ⟨2, by decide⟩ =
          pull ℚ (fun s : QTangleDecomposition.tangleT.Strand =>
            if s.1 = (2, 1) then some 0 else if s.1 = (2, 2) then some 1
            else if s.1 = (2, 3) then some 2 else none) Φ := by
  intro Φ
  refine ⟨?_, ?_⟩ <;>
    refine (CompletedChordAlgebra.pull_pull _ _ _ _).trans ?_ <;>
    refine congrArg (fun f => pull ℚ f Φ) (funext fun s => ?_) <;>
    · revert s
      decide +kernel

omit [Algebra ℚ R] in
/-- On one component, `ν` on that component is `ν`. -/
theorem onComponent_zero (a : CompletedChordAlgebra R (Fin 1)) :
    QTangleDecomposition.onComponent (0 : Fin 1) a = a := by
  unfold QTangleDecomposition.onComponent
  rw [show (fun y : Fin 1 => if y = 0 then some (0 : Fin 1) else none) = some from
    funext fun y => by rw [if_pos (Subsingleton.elim y 0), Subsingleton.elim y 0]]
  exact CompletedChordAlgebra.pull_some R a

/-- On one component, `n` copies of `ν` and the composite. -/
theorem withNu_one (D : QTangleDecomposition (Fin 1)) (Φ : CompletedChordAlgebra R (Fin 3))
    (n : Fin 1 → ℕ) : D.withNu Φ n = nu Φ ^ n 0 * D.compositeValue Φ := by
  unfold QTangleDecomposition.withNu
  rw [Finset.univ_unique, Finset.toList_singleton, List.map_singleton, List.prod_singleton,
    Fin.default_eq_zero, onComponent_zero]

/-- The composite of a diagram all of whose levels have value `1` is `1`. -/
theorem compositeValue_eq_one {X : Type} [DecidableEq X] (D : QTangleDecomposition X)
    (Φ : CompletedChordAlgebra R (Fin 3))
    (h : ∀ j : Fin D.levels.length, Kontsevich.Level.Shape.value Φ D.levels[j].shape = 1) :
    D.compositeValue Φ = 1 := by
  unfold QTangleDecomposition.compositeValue
  rw [show (List.ofFn (D.levelValue Φ)).prod = 1 from List.prod_eq_one (by
    intro y hy
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hy
    unfold QTangleDecomposition.levelValue
    rw [h j, map_one])]
  exact CompletedChordAlgebra.glue_one (piece_injective D) _

/-! ### The normalisation -/

/-- The value `ν` begins with `1`. -/
theorem component_zero_nu (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) 0 (nu Φ) = 1 := by
  have hz := component_zero_compositeValue QTangleDecomposition.zigzag Φ h0
  have e := congrArg (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) 0)
    (Ring.mul_inverse_cancel _ (GradedCompletion.isUnit_of_component_zero_eq_one _ hz))
  rwa [GradedCompletion.component_zero_mul, hz, one_mul,
    GradedCompletion.component_zero_one] at e

/-- **`ν` inverts the strand with a minimum and a maximum.** -/
theorem nu_mul_zigzag (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    nu Φ * QTangleDecomposition.zigzag.compositeValue Φ = 1 :=
  Ring.inverse_mul_cancel _ (GradedCompletion.isUnit_of_component_zero_eq_one _
    (component_zero_compositeValue QTangleDecomposition.zigzag Φ h0))

/-- **The strand with a minimum and a maximum has, read from above, the zigzag of `Φ`**, whose
inverse is the unknot correction of the combinatorial integral. -/
theorem glue_compositeValue_zigzag (Φ : CompletedChordAlgebra R (Fin 3)) :
    glue R (fun c : Fin 1 => (c, 0)) (fun _ => true) (QTangleDecomposition.zigzag.compositeValue Φ) =
      StrandChord.zigzag R Φ := by
  let e : Fin 3 → QTangleDecomposition.zigzag.Strand := fun i => ⟨(1, i.val), by revert i; decide⟩
  unfold QTangleDecomposition.compositeValue StrandChord.zigzag
  have h1 : (List.ofFn (QTangleDecomposition.zigzag.levelValue Φ)).prod =
      pull R (fun s : QTangleDecomposition.zigzag.Strand =>
        if h : s.1.1 = 1 ∧ s.1.2 < 3 then some (⟨s.1.2, h.2⟩ : Fin 3) else none) Φ := by
    refine (show _ = QTangleDecomposition.zigzag.levelValue Φ ⟨0, by decide⟩ *
      (QTangleDecomposition.zigzag.levelValue Φ ⟨1, by decide⟩ *
        (QTangleDecomposition.zigzag.levelValue Φ ⟨2, by decide⟩ * 1)) from rfl).trans ?_
    rw [show QTangleDecomposition.zigzag.levelValue Φ ⟨0, by decide⟩ = 1 from map_one _,
      show QTangleDecomposition.zigzag.levelValue Φ ⟨2, by decide⟩ = 1 from map_one _, one_mul,
      mul_one, mul_one]
    exact congrArg (pull R (fun s : QTangleDecomposition.zigzag.Strand =>
        if h : s.1.1 = 1 ∧ s.1.2 < 3 then some (⟨s.1.2, h.2⟩ : Fin 3) else none))
      (show pull R (Kontsevich.Level.Shape.cabling 0 1 1 1 : Fin 3 → Option (Fin 3)) Φ = Φ by
        rw [show (Kontsevich.Level.Shape.cabling 0 1 1 1 : Fin 3 → Option (Fin 3)) = some by decide,
          CompletedChordAlgebra.pull_some])
  rw [h1, CompletedChordAlgebra.glue_pull_of_injective (e := e) (by decide)
    (piece_injective QTangleDecomposition.zigzag)]
  have hpiece : ∀ i, (fun s => QTangleDecomposition.zigzag.piece (e s)) i =
      ![((0 : Fin 1), 1), (0, 4), (0, 5)] i := by
    intro i
    have h0 : QTangleDecomposition.zigzag.componentOf (e i) = 0 := Subsingleton.elim _ _
    show (QTangleDecomposition.zigzag.componentOf (e i), _) = _
    rw [h0]
    clear h0
    revert i
    decide
  rw [funext hpiece]
  exact CompletedChordAlgebra.glue_glue R (by decide) (fun a b h => (Prod.mk.inj h).1) _ _
    (by decide) (by decide) (by decide) (by decide) Φ

/-- **For a group-like `Φ` the series `ν` is group-like.** -/
theorem nu_groupLike (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (hΦ : CompletedChordAlgebra.IsComulSquare R Φ) :
    CompletedChordAlgebra.IsComulSquare R (nu Φ) :=
  isComulSquare_nu h0 hΦ

/-- **`ν` is the inverse of the value of Le and Murakami of the unknot**: closed up it is the
inverse of the combinatorial value at the hump, the unknot with two maxima and two minima. -/
theorem nu_closes_to_inverse_unknot (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    circleChords R (nu Φ) = Ring.inverse (Kontsevich.ParenthesizedDiagram.humpValue Φ) :=
  circleChords_nu Φ h0

/-- **`ν` is the Kontsevich integral of the unknot**: for every associator over `ℂ`, closed up into
a circle and taken without framing it is the series of Kontsevich's iterated integrals. -/
theorem nu_closes_to_unknotIntegral {Ψ : CompletedChordAlgebra ℂ (Fin 3)}
    (hΨ : IsAssociator ℂ Ψ) :
    ChordDiagram.Space.Completed.toReduced ℂ 1 (circleChords ℂ (nu Ψ)) =
      Kontsevich.unknotIntegral := by
  have h0 := hΨ.component_zero
  have hu : IsUnit (Kontsevich.ParenthesizedDiagram.humpValue Ψ) := by
    have h := congrArg (circleChordsHom ℂ) (nu_mul_zigzag Ψ h0)
    rw [map_mul, map_one] at h
    change circleChords ℂ (nu Ψ) * circleChords ℂ (QTangleDecomposition.zigzag.compositeValue Ψ) = 1 at h
    rw [circleChords_zigzag, mul_comm] at h
    exact IsUnit.of_mul_eq_one _ h
  rw [nu_closes_to_inverse_unknot Ψ h0,
    ChordDiagram.Space.Completed.toReduced_ringInverse hu,
    Kontsevich.ParenthesizedDiagram.toReduced_humpValue_eq_integral_hump hΨ]
  rfl

/-! ### The normalisation of Le and Murakami -/

/-- **`ν` closes up to the value of the round circle**, the unknot with framing zero. -/
theorem normalizedValue_circle (Φ : CompletedChordAlgebra R (Fin 3)) :
    circle.normalizedValue Φ = completedChordsToJacobi R circle.closed (nu Φ) :=
  QTangleDecomposition.normalizedValue_circle Φ

/-- **It is the composite value with one `ν` for each maximum**, as the integral is with one `ν` for
each minimum. -/
theorem normalizedValue_eq {X : Type} [Fintype X] [DecidableEq X] (D : QTangleDecomposition X)
    (Φ : CompletedChordAlgebra R (Fin 3)) :
    D.normalizedValue Φ = completedChordsToJacobi R D.closed (D.withNu Φ D.numMaxima) := by
  have h : ∀ (x : X) (a : CompletedChordAlgebra R (Fin 1)),
      glue R (fun _ : Fin 1 => (x, 0)) (fun _ => false) a = QTangleDecomposition.onComponent x a :=
    fun x a => by
      apply GradedCompletion.ext
      intro d
      rw [CompletedChordAlgebra.component_glue, QTangleDecomposition.onComponent,
        CompletedChordAlgebra.component_pull]
      refine (ChordAlgebra.pull_eq_glue_of_injective (e := fun _ => x) (fun y i => ?_) _).symm
      rw [Subsingleton.elim i 0, eq_comm (a := x)]
      split_ifs with hy <;> simp [hy]
  simp only [QTangleDecomposition.normalizedValue, QTangleDecomposition.withNu, h, nu]

/-- On one component it is one `ν` for each maximum and the composite value. -/
theorem normalizedValue_one (D : QTangleDecomposition (Fin 1)) (Φ : CompletedChordAlgebra R (Fin 3)) :
    D.normalizedValue Φ =
      completedChordsToJacobi R D.closed (nu Φ ^ D.numMaxima 0 * D.compositeValue Φ) := by
  rw [normalizedValue_eq, withNu_one]

/-- **A maximum has the value `ν` and a minimum no chord**: these are the values of `Ẑ_f` that
Cheptea, Habiro and Massuyeau list. -/
theorem normalizedValue_extrema (Φ : CompletedChordAlgebra R (Fin 3)) :
    capArc.normalizedValue Φ = completedChordsToJacobi R capArc.closed (nu Φ) ∧
      cupArc.normalizedValue Φ = completedChordsToJacobi R cupArc.closed 1 := by
  refine ⟨?_, ?_⟩
  · rw [normalizedValue_one, show capArc.numMaxima 0 = 1 by decide, pow_one,
      compositeValue_eq_one capArc Φ, mul_one]
    rintro ⟨j, hj⟩
    have hj' : j < 1 := hj
    interval_cases j
    rfl
  · rw [normalizedValue_one, show cupArc.numMaxima 0 = 0 by decide, pow_zero, one_mul,
      compositeValue_eq_one cupArc Φ]
    rintro ⟨j, hj⟩
    have hj' : j < 1 := hj
    interval_cases j
    rfl

/-- **The strand with a minimum and a maximum has the value of the straight strand.** -/
theorem normalizedValue_zigzag (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    QTangleDecomposition.zigzag.normalizedValue Φ =
      completedChordsToJacobi R QTangleDecomposition.zigzag.closed 1 := by
  rw [normalizedValue_one, show QTangleDecomposition.zigzag.numMaxima 0 = 1 by decide, pow_one,
    nu_mul_zigzag Φ h0]

/-- Without a maximum it is the composite value, as for crossings and moves. -/
theorem normalizedValue_of_eq_zero {X : Type} [Fintype X] [DecidableEq X]
    (D : QTangleDecomposition X) (Φ : CompletedChordAlgebra R (Fin 3))
    (h : ∀ x, D.numMaxima x = 0) :
    D.normalizedValue Φ = completedChordsToJacobi R D.closed (D.compositeValue Φ) := by
  rw [normalizedValue_eq, QTangleDecomposition.withNu]
  simp [QTangleDecomposition.onComponent, h]

/-- The numbers of maxima: none on the top arc of `T₁`, one on its bottom arc. -/
theorem numMaxima_tangleT :
    QTangleDecomposition.tangleT.numMaxima 0 = 0 ∧ QTangleDecomposition.tangleT.numMaxima 1 = 1 := by
  decide

/-- **On a diagram of a link the numbers of maxima are those of the link.** -/
theorem numMaxima_of_parenthesized {k : ℕ} (D : Kontsevich.ParenthesizedDiagram k)
    (E : QTangleDecomposition (Fin k)) (hl : E.levels = D.slices) (hw : E.walk = D.walk) :
    E.numMaxima = D.numMaxima := by
  funext x
  have key : ∀ {α : Type} (l : List α) (f : ℕ → α → Bool),
      (List.finRange l.length).countP (fun j : Fin l.length => f j l[j]) =
        l.zipIdx.countP fun p => f p.2 p.1 := fun l f => by
    rw [show l.zipIdx = (List.finRange l.length).map fun j : Fin l.length => (l[j], (j : ℕ)) from
      List.ext_getElem (by simp) (by simp), List.countP_map]
    rfl
  let f : ℕ → Kontsevich.Level.Shape → Bool := fun j s => match s with
    | .cap _ i => decide ((j + 1, i) ∈ D.walk x)
    | _ => false
  calc E.numMaxima x = (List.finRange E.levels.length).countP fun j : Fin E.levels.length =>
          f j E.levels[j].shape := by
        unfold QTangleDecomposition.numMaxima
        rw [hw]
        refine List.countP_congr fun j _ => ?_
        cases E.levels[j].shape <;> rfl
    _ = (List.finRange D.levels.length).countP fun j : Fin D.levels.length => f j D.levels[j] := by
        rw [key E.levels fun j l => f j l.shape, key D.levels f, hl,
          Kontsevich.ParenthesizedDiagram.levels, Kontsevich.Level.shapes, List.zipIdx_map,
          List.countP_map]
        rfl
    _ = D.numMaxima x := rfl

/-- **On a diagram of a link it is the normalised combinatorial integral of the link**: a series on
strands has the one as its closure to chord diagrams and the other as its closure to Jacobi
diagrams. -/
theorem exists_circleChords_eq_and_normalizedValue_eq {k : ℕ} (D : Kontsevich.ParenthesizedDiagram k)
    (E : QTangleDecomposition (Fin k)) (hl : E.levels = D.slices) (ht : E.top = 1)
    (hw : E.walk = D.walk) (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    ∃ z : CompletedChordAlgebra R (Fin k),
      circleChords R z = D.normalizedCombinatorialIntegral Φ ∧
        completedChordsToJacobi R E.closed z = E.normalizedValue Φ := by
  have hm : E.numMaxima = E.numMinima := (numMaxima_of_parenthesized D E hl hw).trans
    (funext fun x => (numMinima_eq_numMaxima_of_parenthesized hl hw x).symm)
  have h := circleChords_withNu_of_parenthesized Φ hl ht hw h0 0
  simp only [Pi.zero_apply, add_zero, pow_zero] at h
  refine ⟨E.withNu Φ E.numMaxima, ?_, (normalizedValue_eq E Φ).symm⟩
  rw [hm, h]
  induction List.finRange k with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, ih, ChordDiagram.Space.Completed.connectedSum_one]

omit [Algebra ℚ R] in
/-- Series on single components multiply component by component. -/
theorem prod_onComponent_mul {X : Type} [Fintype X] [DecidableEq X]
    (a b : X → CompletedChordAlgebra R (Fin 1)) (l : List X) :
    (l.map fun x => QTangleDecomposition.onComponent x (a x * b x)).prod =
      (l.map fun x => QTangleDecomposition.onComponent x (a x)).prod *
        (l.map fun x => QTangleDecomposition.onComponent x (b x)).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih, show QTangleDecomposition.onComponent x (a x * b x) =
      QTangleDecomposition.onComponent x (a x) * QTangleDecomposition.onComponent x (b x) from
        map_mul _ _ _]
    exact (QTangleDecomposition.commute_completed_pull_single x (b x) _).mul_mul_mul_comm _ _

/-- **`Z` is `Ẑ_f` with `ν ^ d` summed onto each component**, the definition of Cheptea, Habiro and
Massuyeau: `d` is the number of minima less the number of maxima.  A negative `d` is a power of `ν`
on the other side. -/
theorem integral_eq_normalizedValue {X : Type} [Fintype X] [DecidableEq X]
    (D : QTangleDecomposition X) (Φ : CompletedChordAlgebra R (Fin 3)) (m d : X → ℕ)
    (h : ∀ x, D.numMinima x + m x = D.numMaxima x + d x) :
    ∃ z w : CompletedChordAlgebra R X,
      completedChordsToJacobi R D.closed z = D.integral Φ ∧
      completedChordsToJacobi R D.closed w = D.normalizedValue Φ ∧
      (Finset.univ.toList.map fun x =>
        QTangleDecomposition.onComponent x (nu Φ ^ m x)).prod * z =
      (Finset.univ.toList.map fun x =>
        QTangleDecomposition.onComponent x (nu Φ ^ d x)).prod * w := by
  refine ⟨D.withNu Φ D.numMinima, D.withNu Φ D.numMaxima, rfl, (normalizedValue_eq D Φ).symm, ?_⟩
  rw [QTangleDecomposition.withNu, QTangleDecomposition.withNu, ← mul_assoc, ← mul_assoc,
    ← prod_onComponent_mul, ← prod_onComponent_mul]
  simp only [← pow_add, add_comm (m _), add_comm (d _), h]

/-- The exponent `d` of Cheptea, Habiro and Massuyeau for a component: `1` for an arc with both ends
on the top line, `-1` for one with both on the bottom line, `0` for any other arc and for a circle.
An arc begins on the top line if it begins downwards, and ends there if it ends upwards. -/
def endsExponent {X : Type} (D : QTangleDecomposition X) (x : X) : ℤ :=
  match D.closed x, D.isUp ((D.walk x).headD (0, 0)), D.isUp ((D.walk x).getLastD (0, 0)) with
  | false, false, true => 1
  | false, true, false => -1
  | _, _, _ => 0

/-- **A component has `d` more minima than maxima**, `d` being read off from its ends. -/
theorem numMinima_eq_numMaxima_add {X : Type} (D : QTangleDecomposition X) (x : X) :
    (D.numMinima x : ℤ) = D.numMaxima x + endsExponent D x := by
  have h := D.numMinima_add_eq x
  unfold endsExponent
  simp only [QTangleDecomposition.entryPlace, QTangleDecomposition.exitPlace] at h
  cases hc : D.closed x <;> cases he : D.isUp ((D.walk x).headD (0, 0)) <;>
    cases hl : D.isUp ((D.walk x).getLastD (0, 0)) <;>
    simp [hc, he, hl, -List.headD_eq_head?_getD, -List.getLastD_eq_getLast?] at h ⊢ <;> omega

/-- **`Z` is `Ẑ_f` with `ν ^ d` summed onto each component**, where `d` is `1`, `-1` or `0` by the
ends of the component: the definition of Cheptea, Habiro and Massuyeau as it stands. -/
theorem integral_eq_summed_normalizedValue {X : Type} [Fintype X] [DecidableEq X]
    (D : QTangleDecomposition X) (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    ∃ (ν : (CompletedChordAlgebra R (Fin 1))ˣ) (w : CompletedChordAlgebra R X), ν.1 = nu Φ ∧
      completedChordsToJacobi R D.closed w = D.normalizedValue Φ ∧
      D.integral Φ = completedChordsToJacobi R D.closed
        ((Finset.univ.toList.map fun x =>
          QTangleDecomposition.onComponent x (ν ^ endsExponent D x).1).prod * w) := by
  obtain ⟨ν, hν⟩ : IsUnit (nu Φ) := (GradedCompletion.isUnit_of_component_zero_eq_one _
    (component_zero_compositeValue QTangleDecomposition.zigzag Φ h0)).ringInverse
  refine ⟨ν, D.withNu Φ D.numMaxima, hν, (normalizedValue_eq D Φ).symm, ?_⟩
  rw [QTangleDecomposition.integral, QTangleDecomposition.withNu, QTangleDecomposition.withNu,
    ← mul_assoc, ← prod_onComponent_mul]
  have h : ∀ x, nu Φ ^ D.numMinima x = (ν ^ endsExponent D x).1 * nu Φ ^ D.numMaxima x := fun x => by
    rw [← hν, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      ← zpow_natCast, ← zpow_natCast, ← zpow_add, numMinima_eq_numMaxima_add, add_comm]
  simp only [h]

/-! ### The integral -/

/-- The integral of the straight strand is the empty diagram. -/
theorem integral_straight (Φ : CompletedChordAlgebra R (Fin 3)) :
    straight.integral Φ = completedChordsToJacobi R straight.closed 1 := by
  unfold QTangleDecomposition.integral
  rw [withNu_one, show straight.numMinima 0 = 0 from rfl, pow_zero, one_mul,
    compositeValue_eq_one straight Φ (fun j => j.elim0)]

/-- **The strand with a minimum and a maximum has the integral of the straight strand.** -/
theorem integral_zigzag (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    QTangleDecomposition.zigzag.integral Φ =
      completedChordsToJacobi R QTangleDecomposition.zigzag.closed 1 := by
  unfold QTangleDecomposition.integral
  rw [withNu_one, show QTangleDecomposition.zigzag.numMinima 0 = 1 by decide, pow_one,
    nu_mul_zigzag Φ h0]

/-- **The round circle has the integral `ν`.** -/
theorem integral_circle (Φ : CompletedChordAlgebra R (Fin 3)) :
    circle.integral Φ = completedChordsToJacobi R circle.closed (nu Φ) := by
  unfold QTangleDecomposition.integral
  rw [withNu_one, show circle.numMinima 0 = 1 by decide, pow_one,
    compositeValue_eq_one circle Φ, mul_one]
  rintro ⟨j, hj⟩
  have hj' : j < 2 := hj
  interval_cases j <;> rfl

/-- **A maximum has the integral `1` and a minimum the integral `ν`**, the normalisation of
Cheptea, Habiro and Massuyeau. -/
theorem integral_extrema (Φ : CompletedChordAlgebra R (Fin 3)) :
    capArc.integral Φ = completedChordsToJacobi R capArc.closed 1 ∧
      cupArc.integral Φ = completedChordsToJacobi R cupArc.closed (nu Φ) := by
  refine ⟨?_, ?_⟩ <;> unfold QTangleDecomposition.integral
  · rw [withNu_one, show capArc.numMinima 0 = 0 by decide, pow_zero,
      compositeValue_eq_one capArc Φ, one_mul]
    rintro ⟨j, hj⟩
    have hj' : j < 1 := hj
    interval_cases j
    rfl
  · rw [withNu_one, show cupArc.numMinima 0 = 1 by decide, pow_one,
      compositeValue_eq_one cupArc Φ, mul_one]
    rintro ⟨j, hj⟩
    have hj' : j < 1 := hj
    interval_cases j
    rfl

/-- One more `ν` on the straight strand gives `ν`; on no component it gives the integral. -/
theorem integralNu_straight (Φ : CompletedChordAlgebra R (Fin 3)) :
    straight.integralNu Φ (fun _ => true) = completedChordsToJacobi R straight.closed (nu Φ) ∧
      straight.integralNu Φ (fun _ => false) = straight.integral Φ := by
  unfold QTangleDecomposition.integralNu QTangleDecomposition.integral
  refine ⟨?_, rfl⟩
  rw [withNu_one, show straight.numMinima 0 = 0 from rfl,
    compositeValue_eq_one straight Φ (fun j => j.elim0)]
  simp

/-- **The round circle as a link has `Z(L^ν) = ν²`**, and outside the link it keeps its
integral. -/
theorem integralNu_circle (Φ : CompletedChordAlgebra R (Fin 3)) :
    circle.integralNu Φ (fun _ => true) = completedChordsToJacobi R circle.closed (nu Φ ^ 2) ∧
      circle.integralNu Φ (fun _ => false) = completedChordsToJacobi R circle.closed (nu Φ) := by
  have h : circle.compositeValue Φ = 1 := by
    refine compositeValue_eq_one circle Φ ?_
    rintro ⟨j, hj⟩
    have hj' : j < 2 := hj
    interval_cases j <;> rfl
  unfold QTangleDecomposition.integralNu
  refine ⟨?_, ?_⟩ <;> rw [withNu_one, show circle.numMinima 0 = 1 by decide, h, mul_one] <;> simp

/-- **A maximum in `L` has `ν` and a minimum in `L` has `ν²`**; outside `L` they keep their
integrals `1` and `ν`. -/
theorem integralNu_extrema (Φ : CompletedChordAlgebra R (Fin 3)) :
    (capArc.integralNu Φ (fun _ => true) = completedChordsToJacobi R capArc.closed (nu Φ) ∧
        cupArc.integralNu Φ (fun _ => true) = completedChordsToJacobi R cupArc.closed (nu Φ ^ 2)) ∧
      capArc.integralNu Φ (fun _ => false) = completedChordsToJacobi R capArc.closed 1 ∧
        cupArc.integralNu Φ (fun _ => false) = completedChordsToJacobi R cupArc.closed (nu Φ) := by
  have h : capArc.compositeValue Φ = 1 ∧ cupArc.compositeValue Φ = 1 := by
    constructor <;> refine compositeValue_eq_one _ Φ ?_ <;> rintro ⟨j, hj⟩ <;>
      obtain rfl : j = 0 := Nat.lt_one_iff.mp hj <;> rfl
  have hn : capArc.numMinima 0 = 0 ∧ cupArc.numMinima 0 = 1 := by decide
  unfold QTangleDecomposition.integralNu
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [withNu_one] <;> simp [h, hn]

/-- Of two components only the one in `L` gets one more `ν`. -/
theorem integralNu_crossing (Φ : CompletedChordAlgebra R (Fin 3)) :
    (crossingDown true).integralNu Φ (fun x => decide (x = 0)) =
      completedChordsToJacobi R (crossingDown true).closed
        (pull R (fun y : Fin 2 => if y = 0 then some (0 : Fin 1) else none) (nu Φ) *
          (crossingDown true).compositeValue Φ) := by
  unfold QTangleDecomposition.integralNu QTangleDecomposition.withNu
  congr 2
  have hn : ∀ y, (crossingDown true).numMinima y = 0 := by decide
  rw [List.prod_map_eq_pow_single (0 : Fin 2)]
  · simp [QTangleDecomposition.onComponent, hn, List.count_eq_one_of_mem (Finset.nodup_toList _)]
  · intro y hy _
    simp [QTangleDecomposition.onComponent, hn, hy]

/-- A constant `Φ` gives the inverse constant as `ν`: the strand with a minimum and a maximum
passes one move. -/
theorem nu_algebraMap {c c' : R} (hc : c * c' = 1) :
    nu (algebraMap R (CompletedChordAlgebra R (Fin 3)) c) =
      algebraMap R (CompletedChordAlgebra R (Fin 1)) c' := by
  have hraw : QTangleDecomposition.zigzag.compositeValue
      (algebraMap R (CompletedChordAlgebra R (Fin 3)) c) =
        algebraMap R (CompletedChordAlgebra R (Fin 1)) c := by
    unfold QTangleDecomposition.compositeValue
    have hp : (List.ofFn (QTangleDecomposition.zigzag.levelValue
        (algebraMap R (CompletedChordAlgebra R (Fin 3)) c))).prod =
        algebraMap R (CompletedChordAlgebra R QTangleDecomposition.zigzag.Strand) c := by
      refine (show _ = QTangleDecomposition.zigzag.levelValue _ ⟨0, by decide⟩ *
        (QTangleDecomposition.zigzag.levelValue _ ⟨1, by decide⟩ *
          (QTangleDecomposition.zigzag.levelValue _ ⟨2, by decide⟩ * 1)) from rfl).trans ?_
      have h0 : ∀ j, Kontsevich.Level.Shape.value
          (algebraMap R (CompletedChordAlgebra R (Fin 3)) c)
          (QTangleDecomposition.zigzag.levels[j]).shape = 1 →
            QTangleDecomposition.zigzag.levelValue (algebraMap R _ c) j = 1 := fun j h => by
        unfold QTangleDecomposition.levelValue; rw [h, map_one]
      have h1 : QTangleDecomposition.zigzag.levelValue
          (algebraMap R (CompletedChordAlgebra R (Fin 3)) c) ⟨1, by decide⟩ =
            algebraMap R _ c := by
        refine (congrArg (pull R _) (AlgHom.commutes (pull R
          (Kontsevich.Level.Shape.cabling 0 1 1 1)) c)).trans ?_
        exact AlgHom.commutes _ c
      rw [h0 ⟨0, by decide⟩ rfl, h0 ⟨2, by decide⟩ rfl, h1, one_mul, mul_one, mul_one]
    rw [hp, Algebra.algebraMap_eq_smul_one, map_smul,
      CompletedChordAlgebra.glue_one (piece_injective QTangleDecomposition.zigzag),
      ← Algebra.algebraMap_eq_smul_one]
  have hu : IsUnit (algebraMap R (CompletedChordAlgebra R (Fin 1)) c) :=
    (IsUnit.of_mul_eq_one c' hc).map _
  refine hu.mul_left_cancel ?_
  rw [← map_mul, hc, map_one, nu, hraw, Ring.mul_inverse_cancel _ hu]

/-- The series `ν` on an interval is the integral of a minimum. -/
theorem nuSeries_eq (Φ : CompletedChordAlgebra R (Fin 3)) :
    nuSeries Φ = cupArc.integral Φ :=
  (integral_extrema Φ).2.symm

/-- A constant `Φ` gives the inverse constant as `ν` on an interval. -/
theorem nuSeries_algebraMap {c c' : R} (hc : c * c' = 1) :
    nuSeries (algebraMap R (CompletedChordAlgebra R (Fin 3)) c) =
      completedChordsToJacobi R (fun _ : Fin 1 => false)
        (algebraMap R (CompletedChordAlgebra R (Fin 1)) c') := by
  unfold nuSeries
  rw [nu_algebraMap hc]

/-- Two chords on one strand whose ends alternate. -/
def crossedPair : StrandChord.Diagram (Fin 1) where
  chords := {s((0, 0), (0, 2)), s((0, 1), (0, 3))}
  not_isDiag := by decide
  disjoint := by decide
  lower := by decide

/-- Two chords on one strand, side by side. -/
def separatePair : StrandChord.Diagram (Fin 1) where
  chords := {s((0, 0), (0, 1)), s((0, 2), (0, 3))}
  not_isDiag := by decide
  disjoint := by decide
  lower := by decide

/-- **The value of the unknot in degree two**: for `Φ = 1 + c [u₁₂, u₂₃] + ⋯` the series `ν` is
`1 + c` times the two chords side by side less the two crossed chords, up to degree two. -/
theorem component_two_nu (Φ : CompletedChordAlgebra R (Fin 3)) (c : R)
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (h1 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0)
    (h2 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 2 Φ =
      c • (ChordAlgebra.of R (Fin 3) (chord 0 1) * ChordAlgebra.of R (Fin 3) (chord 1 2) -
        ChordAlgebra.of R (Fin 3) (chord 1 2) * ChordAlgebra.of R (Fin 3) (chord 0 1))) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) 1 (nu Φ) = 0 ∧
      GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) 2 (nu Φ) =
        c • (ChordAlgebra.of R (Fin 1) separatePair - ChordAlgebra.of R (Fin 1) crossedPair) := by
  let e : Fin 3 → QTangleDecomposition.zigzag.Strand := fun i => ⟨(1, i.val), by revert i; decide⟩
  have hz : QTangleDecomposition.zigzag.compositeValue Φ =
      glue R (fun i => QTangleDecomposition.zigzag.piece (e i))
        (fun i => !QTangleDecomposition.zigzag.isUp (e i).1) Φ := by
    unfold QTangleDecomposition.compositeValue
    have hl : (List.ofFn (QTangleDecomposition.zigzag.levelValue Φ)).prod =
        pull R (fun s : QTangleDecomposition.zigzag.Strand =>
          if h : s.1.1 = 1 ∧ s.1.2 < 3 then some (⟨s.1.2, h.2⟩ : Fin 3) else none) Φ := by
      refine (show _ = QTangleDecomposition.zigzag.levelValue Φ ⟨0, by decide⟩ *
        (QTangleDecomposition.zigzag.levelValue Φ ⟨1, by decide⟩ *
          (QTangleDecomposition.zigzag.levelValue Φ ⟨2, by decide⟩ * 1)) from rfl).trans ?_
      rw [show QTangleDecomposition.zigzag.levelValue Φ ⟨0, by decide⟩ = 1 from map_one _,
        show QTangleDecomposition.zigzag.levelValue Φ ⟨2, by decide⟩ = 1 from map_one _, one_mul,
        mul_one, mul_one]
      exact congrArg (pull R (fun s : QTangleDecomposition.zigzag.Strand =>
          if h : s.1.1 = 1 ∧ s.1.2 < 3 then some (⟨s.1.2, h.2⟩ : Fin 3) else none))
        (show pull R (Kontsevich.Level.Shape.cabling 0 1 1 1 : Fin 3 → Option (Fin 3)) Φ = Φ by
          rw [show (Kontsevich.Level.Shape.cabling 0 1 1 1 : Fin 3 → Option (Fin 3)) = some by decide,
            CompletedChordAlgebra.pull_some])
    rw [hl, CompletedChordAlgebra.glue_pull_of_injective (e := e) (by decide)
      (piece_injective QTangleDecomposition.zigzag)]
  have hp : (fun i => QTangleDecomposition.zigzag.piece (e i)) = ![((0 : Fin 1), 1), (0, 4), (0, 5)] := by
    funext i
    have hc : QTangleDecomposition.zigzag.componentOf (e i) = 0 := Subsingleton.elim _ _
    show (QTangleDecomposition.zigzag.componentOf (e i), _) = _
    rw [hc]
    clear hc
    revert i
    decide
  have hr : (fun i => !QTangleDecomposition.zigzag.isUp (e i).1) = ![true, false, true] := by
    funext i
    revert i
    decide
  rw [hp, hr] at hz
  have hinj : Function.Injective (![((0 : Fin 1), 1), (0, 4), (0, 5)] : Fin 3 → Fin 1 × ℕ) := by
    decide
  have z1 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) 1
      (QTangleDecomposition.zigzag.compositeValue Φ) = 0 := by
    rw [hz, CompletedChordAlgebra.component_glue, h1, map_zero]
  have z2 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) 2
      (QTangleDecomposition.zigzag.compositeValue Φ) =
      c • (ChordAlgebra.of R (Fin 1) crossedPair - ChordAlgebra.of R (Fin 1) separatePair) := by
    rw [hz, CompletedChordAlgebra.component_glue, h2, map_smul, map_sub, ← map_mul, ← map_mul,
      ChordAlgebra.glue_of R hinj, ChordAlgebra.glue_of R hinj,
      show StrandChord.Diagram.glue ![((0 : Fin 1), 1), (0, 4), (0, 5)] ![true, false, true]
        (chord (0 : Fin 3) 1 * chord 1 2) = crossedPair by exact StrandChord.Diagram.ext_chords (by decide),
      show StrandChord.Diagram.glue ![((0 : Fin 1), 1), (0, 4), (0, 5)] ![true, false, true]
        (chord (1 : Fin 3) 2 * chord 0 1) = separatePair by exact StrandChord.Diagram.ext_chords (by decide),
      show StrandChord.Diagram.glueSign ![true, false, true] (chord (0 : Fin 3) 1 * chord 1 2) = 1 by decide,
      show StrandChord.Diagram.glueSign ![true, false, true] (chord (1 : Fin 3) 2 * chord 0 1) = 1 by decide,
      one_smul, one_smul]
  have z0 := component_zero_compositeValue QTangleDecomposition.zigzag Φ h0
  have hn0 := component_zero_nu Φ h0
  have hmul := nu_mul_zigzag Φ h0
  have n1 := congrArg (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) 1) hmul
  rw [GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one, GradedCompletion.component_one,
    if_neg (by decide)] at n1
  simp only [Nat.sub_zero, Nat.sub_self, z0, z1, hn0, one_mul, mul_one, zero_add] at n1
  refine ⟨n1, ?_⟩
  have n2 := congrArg (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) 2) hmul
  rw [GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    GradedCompletion.component_one, if_neg (by decide)] at n2
  simp only [Nat.sub_zero, Nat.sub_self, z0, z2, hn0, n1, one_mul, mul_one, zero_mul,
    add_zero] at n2
  rw [eq_neg_of_add_eq_zero_right n2, ← smul_neg, neg_sub]

/-- **For the Knizhnik–Zamolodchikov associator the value of the unknot begins with a
twenty-fourth of the two chords side by side less the two crossed ones.** -/
theorem component_two_nu_kzAssociator :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 1)) 2 (nu kzAssociator) =
      (24⁻¹ : ℂ) •
        (ChordAlgebra.of ℂ (Fin 1) separatePair - ChordAlgebra.of ℂ (Fin 1) crossedPair) :=
  (component_two_nu kzAssociator 24⁻¹ component_zero_kzAssociator component_one_kzAssociator
    component_two_kzAssociator).2

/-! ### Moves and crossings in all degrees -/

/-- **On three rising strands the move from `(x x) x` below to `x (x x)` above has value `Φ`.** -/
theorem compositeValue_moveUp (Φ : CompletedChordAlgebra R (Fin 3)) :
    moveUp.compositeValue Φ = Φ := by
  unfold QTangleDecomposition.compositeValue
  rw [show (List.ofFn (moveUp.levelValue Φ)).prod =
      pull R (fun s : moveUp.Strand =>
        if h : s.1.1 = 0 ∧ s.1.2 < 3 then some (⟨s.1.2, h.2⟩ : Fin 3) else none)
        (pull R (Kontsevich.Level.Shape.cabling 0 1 1 1) Φ) from mul_one _,
    show (Kontsevich.Level.Shape.cabling 0 1 1 1 : Fin 3 → Option (Fin 3)) = some by decide,
    CompletedChordAlgebra.pull_some]
  let e : Fin 3 → moveUp.Strand := fun i => ⟨(0, i.val), by revert i; decide⟩
  refine glue_pull_eq_self R (e := e) (piece_injective moveUp) _ ?_ ?_ ?_ Φ
  · decide
  · decide
  · intro i
    exact (moveUp.componentOf_eq_iff (e i) i).mpr (by revert i; decide)

/-- **A move above a crossing of three rising strands has the value `Φ R₁₂`**: the level above is
the upper factor. -/
theorem compositeValue_moveCrossing (Φ : CompletedChordAlgebra R (Fin 3)) :
    moveCrossing.compositeValue Φ = Φ * (rMatrix R (0 : Fin 3) 1).val := by
  let e : Fin 2 → Fin 3 → moveCrossing.Strand := fun j i =>
    ⟨(j.val, i.val), by revert j i; decide⟩
  have hglue : ∀ (j : Fin 2) (y : CompletedChordAlgebra R (Fin 3)),
      glue R moveCrossing.piece (fun s => !moveCrossing.isUp s.1)
        (pull R (fun s : moveCrossing.Strand =>
          if h : s.1.1 = j.val ∧ s.1.2 < 3 then some (⟨s.1.2, h.2⟩ : Fin 3) else none) y) = y := by
    intro j y
    refine glue_pull_eq_self R (e := e j) (piece_injective moveCrossing) _ ?_ ?_ ?_ y
    · revert j; decide
    · revert j; decide
    · intro i
      exact (moveCrossing.componentOf_eq_iff (e j i) i).mpr (by revert j i; decide)
  have hsupp : ∀ (j : Fin 2) (y : CompletedChordAlgebra R (Fin 3)),
      CompletedChordAlgebra.SupportedOn R {s : moveCrossing.Strand | s.1.1 = j.val}
        (pull R (fun s : moveCrossing.Strand =>
          if h : s.1.1 = j.val ∧ s.1.2 < 3 then some (⟨s.1.2, h.2⟩ : Fin 3) else none) y) := by
    intro j y
    refine CompletedChordAlgebra.SupportedOn.mono ?_
      (CompletedChordAlgebra.supportedOn_pull _ _)
    intro s hs
    by_contra h
    exact hs (dif_neg fun h' => h h'.1)
  unfold QTangleDecomposition.compositeValue
  rw [show (List.ofFn (moveCrossing.levelValue Φ)).prod =
      pull R (fun s : moveCrossing.Strand =>
          if h : s.1.1 = ((0 : Fin 2) : ℕ) ∧ s.1.2 < 3 then some (⟨s.1.2, h.2⟩ : Fin 3) else none)
          (pull R (Kontsevich.Level.Shape.cabling 0 1 1 1) Φ) *
        pull R (fun s : moveCrossing.Strand =>
          if h : s.1.1 = ((1 : Fin 2) : ℕ) ∧ s.1.2 < 3 then some (⟨s.1.2, h.2⟩ : Fin 3) else none)
          (rMatrix R (0 : Fin 3) 1).val from congrArg₂ (· * ·) rfl (mul_one _),
    CompletedChordAlgebra.glue_mul_of_supportedOn (piece_injective moveCrossing) ?_
      (hsupp 0 _) (hsupp 1 _), hglue, hglue,
    show (Kontsevich.Level.Shape.cabling 0 1 1 1 : Fin 3 → Option (Fin 3)) = some by decide,
    CompletedChordAlgebra.pull_some]
  intro a ha b hb hab
  left
  have key : ∀ (x : Fin 3) (a b : moveCrossing.Strand), a.1.1 = 0 → b.1.1 = 1 →
      a.1 ∈ moveCrossing.walk x → b.1 ∈ moveCrossing.walk x →
      (moveCrossing.walk x).idxOf b.1 < (moveCrossing.walk x).idxOf a.1 := by decide
  have h := key (moveCrossing.componentOf a) a b ha hb ((moveCrossing.componentOf_eq_iff a _).mp rfl)
    ((moveCrossing.componentOf_eq_iff b _).mp hab.symm)
  simp only [QTangleDecomposition.piece] at hab ⊢
  rw [← hab]
  exact h

/-- Three strands directed upwards, with the move of brackets from `x (x x)` below to `(x x) x`
above. -/
def moveBack : QTangleDecomposition (Fin 3) where
  levels := [⟨.move true (.of ()) 0 (.of ()) (.of ()) (.of ()) (hi := by decide),
    .of true * .of true * .of true, .of true * (.of true * .of true), rfl, rfl, by decide⟩]
  top := .of true * .of true * .of true
  bottom := .of true * (.of true * .of true)
  joins := rfl
  closed := fun _ => false
  walk := fun i => [(1, i.val), (0, i.val)]
  walk_nodup := by decide
  covers := by unfold ExistsUnique; decide
  walk_ne_nil := by decide
  walk_arc := by decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- Read on the three strands above it, the move from `(x x) x` below to `x (x x)` above is `Φ`. -/
theorem levelValue_moveUp :
    ∀ Φ : CompletedChordAlgebra ℚ (Fin 3),
      pull ℚ (fun i : Fin 3 => some (⟨(0, i.val), by revert i; decide⟩ : moveUp.Strand))
        (moveUp.levelValue Φ ⟨0, Nat.one_pos⟩) = Φ := by
  intro Φ
  unfold QTangleDecomposition.levelValue
  rw [CompletedChordAlgebra.pull_pull]
  show pull ℚ _ (pull ℚ (Kontsevich.Level.Shape.cabling 0 1 1 1) Φ) = Φ
  rw [CompletedChordAlgebra.pull_pull]
  refine (congrArg (pull ℚ · Φ) (funext fun i => ?_)).trans (CompletedChordAlgebra.pull_some ℚ Φ)
  revert i
  decide

/-- The move the other way is the inverse of `Φ`. -/
theorem levelValue_moveBack (Φ : CompletedChordAlgebra R (Fin 3)) :
    pull R (fun i : Fin 3 => some (⟨(0, i.val), by revert i; decide⟩ : moveBack.Strand))
        (moveBack.levelValue Φ ⟨0, Nat.one_pos⟩) = Ring.inverse Φ := by
  unfold QTangleDecomposition.levelValue
  rw [CompletedChordAlgebra.pull_pull]
  show pull R _ (pull R (Kontsevich.Level.Shape.cabling 0 1 1 1) (Ring.inverse Φ)) = _
  rw [CompletedChordAlgebra.pull_pull]
  refine (congrArg (pull R · (Ring.inverse Φ)) (funext fun i => ?_)).trans
    (CompletedChordAlgebra.pull_some R _)
  revert i
  decide

/-- Read on the two strands above it, a crossing is `exp (u / 2)` if positive and `exp (- u / 2)`
if negative, `u` the chord of the two strands, in all degrees. -/
theorem levelValue_crossingDown (pos : Bool) (Φ : CompletedChordAlgebra R (Fin 3)) :
    pull R (fun i : Fin 2 =>
        some (⟨(0, i.val), by revert i; cases pos <;> decide⟩ : (crossingDown pos).Strand))
      ((crossingDown pos).levelValue Φ ⟨0, Nat.one_pos⟩) =
      (if pos then rMatrix R (0 : Fin 2) 1 else (rMatrix R (0 : Fin 2) 1)⁻¹).val := by
  unfold QTangleDecomposition.levelValue
  rw [CompletedChordAlgebra.pull_pull]
  cases pos
  all_goals
    refine (congrArg (pull R · _) (funext fun i => ?_)).trans
      (CompletedChordAlgebra.pull_some R _)
    fin_cases i <;> rfl

/-- **The integral of three rising strands with a move is `Φ`.** -/
theorem integral_moveUp (Φ : CompletedChordAlgebra R (Fin 3)) :
    moveUp.integral Φ = completedChordsToJacobi R moveUp.closed Φ := by
  unfold QTangleDecomposition.integral
  rw [withNu_of_eq_zero moveUp Φ (by decide), compositeValue_moveUp]

/-- **The integral of the move above the crossing is `Φ exp (u₁₂ / 2)`.** -/
theorem integral_moveCrossing (Φ : CompletedChordAlgebra R (Fin 3)) :
    moveCrossing.integral Φ =
      completedChordsToJacobi R moveCrossing.closed (Φ * (rMatrix R (0 : Fin 3) 1).val) := by
  unfold QTangleDecomposition.integral
  rw [withNu_of_eq_zero moveCrossing Φ (by decide), compositeValue_moveCrossing]

/-- Three rising strands with the move of brackets of `moveUp` above the move back. -/
def moveTwice : QTangleDecomposition (Fin 3) where
  levels := moveUp.levels ++ moveBack.levels
  top := .of true * (.of true * .of true)
  bottom := .of true * (.of true * .of true)
  joins := rfl
  closed := fun _ => false
  walk := fun i => [(2, i.val), (1, i.val), (0, i.val)]
  walk_nodup := by decide
  covers := by unfold ExistsUnique; decide
  walk_ne_nil := by decide
  walk_arc := by decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- **A q-tangle diagram cut with a redundant move and its inverse keeps its integral**: that of
three strands without a level, the empty diagram. -/
theorem compositeValue_moveTwice (Φ : CompletedChordAlgebra R (Fin 3)) (hΦ : IsUnit Φ) :
    moveTwice.compositeValue Φ = 1 := by
  let e : Fin 2 → Fin 3 → moveTwice.Strand := fun j i =>
    ⟨(j.val, i.val), by revert j i; decide⟩
  have hglue : ∀ (j : Fin 2) (y : CompletedChordAlgebra R (Fin 3)),
      glue R moveTwice.piece (fun s => !moveTwice.isUp s.1)
        (pull R (fun s : moveTwice.Strand =>
          if h : s.1.1 = j.val ∧ s.1.2 < 3 then some (⟨s.1.2, h.2⟩ : Fin 3) else none) y) = y := by
    intro j y
    refine glue_pull_eq_self R (e := e j) (piece_injective moveTwice) _ ?_ ?_ ?_ y
    · revert j; decide
    · revert j; decide
    · intro i
      exact (moveTwice.componentOf_eq_iff (e j i) i).mpr (by revert j i; decide)
  have hsupp : ∀ (j : Fin 2) (y : CompletedChordAlgebra R (Fin 3)),
      CompletedChordAlgebra.SupportedOn R {s : moveTwice.Strand | s.1.1 = j.val}
        (pull R (fun s : moveTwice.Strand =>
          if h : s.1.1 = j.val ∧ s.1.2 < 3 then some (⟨s.1.2, h.2⟩ : Fin 3) else none) y) := by
    intro j y
    refine CompletedChordAlgebra.SupportedOn.mono ?_
      (CompletedChordAlgebra.supportedOn_pull _ _)
    intro s hs
    by_contra h
    exact hs (dif_neg fun h' => h h'.1)
  unfold QTangleDecomposition.compositeValue
  rw [show (List.ofFn (moveTwice.levelValue Φ)).prod =
      pull R (fun s : moveTwice.Strand =>
          if h : s.1.1 = ((0 : Fin 2) : ℕ) ∧ s.1.2 < 3 then some (⟨s.1.2, h.2⟩ : Fin 3) else none)
          (pull R (Kontsevich.Level.Shape.cabling 0 1 1 1) Φ) *
        pull R (fun s : moveTwice.Strand =>
          if h : s.1.1 = ((1 : Fin 2) : ℕ) ∧ s.1.2 < 3 then some (⟨s.1.2, h.2⟩ : Fin 3) else none)
          (pull R (Kontsevich.Level.Shape.cabling 0 1 1 1) (Ring.inverse Φ))
        from congrArg₂ (· * ·) rfl (mul_one _),
    CompletedChordAlgebra.glue_mul_of_supportedOn (piece_injective moveTwice) ?_
      (hsupp 0 _) (hsupp 1 _), hglue, hglue,
    show (Kontsevich.Level.Shape.cabling 0 1 1 1 : Fin 3 → Option (Fin 3)) = some by decide,
    CompletedChordAlgebra.pull_some, CompletedChordAlgebra.pull_some,
    Ring.mul_inverse_cancel _ hΦ]
  intro a ha b hb hab
  left
  have key : ∀ (x : Fin 3) (a b : moveTwice.Strand), a.1.1 = 0 → b.1.1 = 1 →
      a.1 ∈ moveTwice.walk x → b.1 ∈ moveTwice.walk x →
      (moveTwice.walk x).idxOf b.1 < (moveTwice.walk x).idxOf a.1 := by decide
  have h := key (moveTwice.componentOf a) a b ha hb ((moveTwice.componentOf_eq_iff a _).mp rfl)
    ((moveTwice.componentOf_eq_iff b _).mp hab.symm)
  simp only [QTangleDecomposition.piece] at hab ⊢
  rw [← hab]
  exact h

/-- The integral of the redundant cut is the empty diagram. -/
theorem integral_moveTwice (Φ : CompletedChordAlgebra R (Fin 3)) (hΦ : IsUnit Φ) :
    moveTwice.integral Φ = completedChordsToJacobi R moveTwice.closed 1 := by
  unfold QTangleDecomposition.integral
  rw [withNu_of_eq_zero moveTwice Φ (by decide), compositeValue_moveTwice Φ hΦ]

/-! ### Degree one -/

/-- **A crossing of falling strands has plus or minus half the chord between them; a crossing of
opposite strands of the same type has the opposite sign.** -/
theorem component_one_crossing (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) 1
        ((crossingDown true).compositeValue Φ) =
      algebraMap ℚ R 2⁻¹ • ChordAlgebra.of R (Fin 2) (chord 0 1)) ∧
    (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) 1
        ((crossingDown false).compositeValue Φ) =
      -(algebraMap ℚ R 2⁻¹ • ChordAlgebra.of R (Fin 2) (chord 0 1))) ∧
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) 1
        (crossingMixed.compositeValue Φ) =
      -(algebraMap ℚ R 2⁻¹ • ChordAlgebra.of R (Fin 2) (chord 0 1)) := by
  have key : ∀ (D : QTangleDecomposition (Fin 2)) (hj : 0 < D.levels.length) (_ : D.levels.length = 1)
      {pos : Bool} {t : FreeMagma Unit} {i : ℕ} {hi : i < t.length}
      (_ : D.levels[(⟨0, hj⟩ : Fin _)].shape =
        Kontsevich.Level.Shape.crossing pos t i (hi := hi))
      (_ : i + 1 < (Kontsevich.Level.Shape.crossing pos t i (hi := hi)).width)
      (a b : D.Strand), a.1 = (0, i) → b.1 = (0, i + 1) → a.1 ∈ D.walk 0 → b.1 ∈ D.walk 1 →
      GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) 1 (D.compositeValue Φ) =
        (if pos then algebraMap ℚ R 2⁻¹ else -algebraMap ℚ R 2⁻¹) •
          (((if !D.isUp a.1 then -1 else 1) * (if !D.isUp b.1 then -1 else 1) : ℤ) •
            ChordAlgebra.of R (Fin 2) (chord 0 1)) := by
    intro D hj hn pos t i hi hs hw a b ha hb ha0 hb1
    have ea : (D.piece a).1 = 0 := (D.componentOf_eq_iff a 0).mpr ha0
    have eb : (D.piece b).1 = 1 := (D.componentOf_eq_iff b 1).mpr hb1
    have hne : a ≠ b := fun e => by simp [e, eb] at ea
    rw [component_one_compositeValue D Φ h0, Finset.sum_eq_single_of_mem (⟨0, hj⟩ : Fin _)
      (Finset.mem_univ _) (fun j _ h => absurd (Fin.ext (show (j : ℕ) = 0 by omega)) h),
      component_one_levelValue_crossing D Φ _ hs a b hw ha hb, map_smul,
      glue_chord_between R (piece_injective D) _ hne (by rw [ea, eb]; decide), ea, eb]
  refine ⟨?_, ?_, ?_⟩
  · rw [key (crossingDown true) Nat.one_pos rfl (t := .of ()) (i := 0) (hi := by decide) rfl
      (by decide) ⟨(0, 0), by decide⟩ ⟨(0, 1), by decide⟩ rfl rfl (by decide) (by decide)]
    show _ • ((-1) * (-1) : ℤ) • _ = _
    simp
  · rw [key (crossingDown false) Nat.one_pos rfl (t := .of ()) (i := 0) (hi := by decide) rfl
      (by decide) ⟨(0, 0), by decide⟩ ⟨(0, 1), by decide⟩ rfl rfl (by decide) (by decide)]
    show _ • ((-1) * (-1) : ℤ) • _ = _
    simp
  · rw [key crossingMixed Nat.one_pos rfl (t := .of ()) (i := 0) (hi := by decide) rfl
      (by decide) ⟨(0, 0), by decide⟩ ⟨(0, 1), by decide⟩ rfl rfl (by decide) (by decide)]
    show _ • ((-1) * (1) : ℤ) • _ = _
    simp

/-- **The clasp `T₁` has minus the chord between its arcs in degree one**: its two arcs have
linking number `-1`. -/
theorem component_one_tangleT (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (h1 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) 1
        (QTangleDecomposition.tangleT.compositeValue Φ) =
      -ChordAlgebra.of R (Fin 2) (chord 0 1) := by
  have hl : QTangleDecomposition.tangleT.levels.length = 8 := rfl
  have hcross : ∀ (j : Fin QTangleDecomposition.tangleT.levels.length)
      (_ : (j : ℕ) = 3 ∨ (j : ℕ) = 4) (a b : QTangleDecomposition.tangleT.Strand),
      a.1 = ((j : ℕ), 1) → b.1 = ((j : ℕ), 2) →
      ChordAlgebra.glue R QTangleDecomposition.tangleT.piece
        (fun s => !QTangleDecomposition.tangleT.isUp s.1)
        (GradedCompletion.component (ChordAlgebra.degreePart R QTangleDecomposition.tangleT.Strand) 1
          (QTangleDecomposition.tangleT.levelValue Φ j)) =
        -(algebraMap ℚ R 2⁻¹ • ChordAlgebra.of R (Fin 2) (chord 0 1)) := by
    intro j hj a b ha hb
    have hs : QTangleDecomposition.tangleT.levels[j].shape =
        Kontsevich.Level.Shape.crossing true (.of () * (.of () * .of ())) 1 (hi := by decide) := by
      rcases j with ⟨j, hj'⟩
      rcases hj with rfl | rfl <;> rfl
    rw [component_one_levelValue_crossing _ Φ j hs a b (by decide) ha hb, map_smul]
    have hab : a ≠ b := fun e => by
      rw [e, hb] at ha
      simp at ha
    rcases j with ⟨j, hj'⟩
    rcases hj with rfl | rfl
    · have ea : (QTangleDecomposition.tangleT.piece a).1 = 0 :=
        (QTangleDecomposition.tangleT.componentOf_eq_iff a 0).mpr (by rw [ha]; simp only; decide)
      have eb : (QTangleDecomposition.tangleT.piece b).1 = 1 :=
        (QTangleDecomposition.tangleT.componentOf_eq_iff b 1).mpr (by rw [hb]; simp only; decide)
      rw [glue_chord_between R (piece_injective _) _ hab (by rw [ea, eb]; decide), ea, eb, ha, hb]
      show algebraMap ℚ R 2⁻¹ • ((1 : ℤ) * (-1)) • _ = _
      simp
    · have ea : (QTangleDecomposition.tangleT.piece a).1 = 1 :=
        (QTangleDecomposition.tangleT.componentOf_eq_iff a 1).mpr (by rw [ha]; simp only; decide)
      have eb : (QTangleDecomposition.tangleT.piece b).1 = 0 :=
        (QTangleDecomposition.tangleT.componentOf_eq_iff b 0).mpr (by rw [hb]; simp only; decide)
      rw [glue_chord_between R (piece_injective _) _ hab (by rw [ea, eb]; decide), ea, eb, ha, hb,
        StrandChord.Diagram.chord_comm (show (1 : Fin 2) ≠ 0 by decide)]
      show algebraMap ℚ R 2⁻¹ • ((-1 : ℤ) * 1) • _ = _
      simp
  rw [component_one_compositeValue _ Φ h0,
    Finset.sum_eq_add_of_mem (⟨3, by omega⟩ : Fin QTangleDecomposition.tangleT.levels.length)
      ⟨4, by omega⟩ (Finset.mem_univ _) (Finset.mem_univ _) (by simp) ?_,
    hcross ⟨3, by omega⟩ (Or.inl rfl) ⟨(3, 1), by decide⟩ ⟨(3, 2), by decide⟩ rfl rfl,
    hcross ⟨4, by omega⟩ (Or.inr rfl) ⟨(4, 1), by decide⟩ ⟨(4, 2), by decide⟩ rfl rfl]
  · rw [← neg_add, ← add_smul, ← map_add]
    norm_num
  · rintro ⟨j, hj⟩ - hne
    have hj' : j < 8 := hl ▸ hj
    have h3 : j ≠ 3 := fun e => hne.1 (Fin.ext e)
    have h4 : j ≠ 4 := fun e => hne.2 (Fin.ext e)
    have hz : GradedCompletion.component
        (ChordAlgebra.degreePart R QTangleDecomposition.tangleT.Strand) 1
          (QTangleDecomposition.tangleT.levelValue Φ ⟨j, hj⟩) = 0 := by
      interval_cases j
      all_goals first
        | exact absurd rfl h3
        | exact absurd rfl h4
        | exact component_one_levelValue_eq_zero _ Φ _ rfl
        | exact component_one_levelValue_move _ Φ h0 h1 _ rfl
    rw [hz, map_zero]

/-- The numbers of minima: one on the top arc of `T₁`, none on its bottom arc. -/
theorem numMinima_tangleT :
    QTangleDecomposition.tangleT.numMinima 0 = 1 ∧ QTangleDecomposition.tangleT.numMinima 1 = 0 := by
  decide

/-! ### Invariance -/

/-- **The integral depends only on the framed tangle and the words on its boundary lines**, for a
group-like associator: another decomposition that presents the same tangle gives the same
integral, also with `ν` added on some components. -/
theorem integral_eq_of_presents {X : Type} [Fintype X] [DecidableEq X]
    {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
    {a c : ℕ} {e : X ≃ Fin a ⊕ Fin c} {S : FramedTangleB a c} {D D' : QTangleDecomposition X}
    (hD : D.Presents e S) (hD' : D'.Presents e S) (ht : D.top = D'.top)
    (hb : D.bottom = D'.bottom) (L : X → Bool) :
    D.integral Φ = completedChordsToJacobi ℚ D.closed (D'.withNu Φ D'.numMinima) ∧
      D.integralNu Φ L = completedChordsToJacobi ℚ D.closed
        (D'.withNu Φ fun x => D'.numMinima x + if L x then 1 else 0) :=
  ⟨by simpa [QTangleDecomposition.integral] using
      hD.completedChordsToJacobi_withNu_eq hΦ hG hD' ht hb (fun _ => 0),
    hD.completedChordsToJacobi_withNu_eq hΦ hG hD' ht hb fun x => if L x then 1 else 0⟩

section links

open Kontsevich

/-- **On a diagram of a link the composite, closed up, is the combinatorial integral of the
link**, in every degree. -/
theorem closures_compositeValue {k : ℕ} (D : ParenthesizedDiagram k) (E : QTangleDecomposition (Fin k))
    (hl : E.levels = D.slices) (ht : E.top = 1) (hw : E.walk = D.walk)
    (Φ : CompletedChordAlgebra R (Fin 3)) (d : ℕ) :
    (D.combinatorialIntegral Φ d).1 =
      ChordAlgebra.closures R (id : Fin k → Fin k) (fun c => [c])
        (ChordAlgebra.glue R (fun c : Fin k => (c, 0)) (fun _ => true)
          (GradedCompletion.component (ChordAlgebra.degreePart R (Fin k)) d
            (E.compositeValue Φ))) := by
  obtain ⟨L, t, b, joins, closed, walk, hnd, hcov, hne, harc, hcirc, hstart⟩ := E
  dsimp only at hl ht hw
  subst hl ht hw
  set E : QTangleDecomposition (Fin k) :=
    ⟨D.slices, 1, b, joins, closed, D.walk, hnd, hcov, hne, harc, hcirc, hstart⟩ with hE
  have hpts := points_eq_of_parenthesized D
  let e : D.Strand → E.Strand := fun s => ⟨s.1, hpts.symm ▸ s.2⟩
  let f : E.Strand → Option D.Strand := fun s => some ⟨s.1, hpts ▸ s.2⟩
  have hf : ∀ (a : E.Strand) (i : D.Strand), f a = some i ↔ e i = a := fun a i =>
    ⟨fun h => Subtype.ext (congrArg (fun z : D.Strand => z.1) (Option.some.inj h)).symm,
      fun h => by subst h; rfl⟩
  have hlen : D.levels.length = D.slices.length := List.length_map _
  -- the values of the levels
  have hprod : (List.ofFn (E.levelValue Φ)).prod = pull R f (List.ofFn (D.levelValue Φ)).prod := by
    rw [map_list_prod, List.map_ofFn]
    refine congrArg List.prod (List.ext_getElem (by simp [hlen, hE]) fun j h1 h2 => ?_)
    simp only [List.getElem_ofFn, Function.comp_apply]
    unfold QTangleDecomposition.levelValue ParenthesizedDiagram.levelValue
    rw [CompletedChordAlgebra.pull_pull]
    have key : ∀ l l' : Kontsevich.Level.Shape, l = l' →
        pull R (fun s : E.Strand =>
          if h : s.1.1 = j ∧ s.1.2 < l.width then some (⟨s.1.2, h.2⟩ : Fin l.width) else none)
          (Kontsevich.Level.Shape.value Φ l) =
        pull R (fun c => (f c).bind fun s : D.Strand =>
          if h : s.1.1 = j ∧ s.1.2 < l'.width then some (⟨s.1.2, h.2⟩ : Fin l'.width) else none)
          (Kontsevich.Level.Shape.value Φ l') := by
      rintro l _ rfl
      rfl
    exact key _ _ (by simp [hE, ParenthesizedDiagram.levels, Level.shapes])
  -- the components
  have hcomp : ∀ s : D.Strand, E.componentOf (e s) = D.componentOf s := fun s =>
    (E.componentOf_eq_iff (e s) _).mpr ((D.componentOf_eq_iff s _).mp rfl)
  have hmap : ∀ c, (D.strandsAlong c).map Subtype.val = D.walk c := fun c => by
    rw [ParenthesizedDiagram.strandsAlong, List.map_pmap, List.pmap_eq_map, List.map_id']
  have key : ∀ {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {g : α → β},
      Function.Injective g → ∀ (l : List α) (a : α), l.idxOf a = (l.map g).idxOf (g a) := by
    intro α β _ _ _ _ g hg l a
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.map_cons, List.idxOf_cons, ← ih]
      by_cases h : x = a
      · simp [h]
      · have h' : g x ≠ g a := fun e => h (hg e)
        simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h']
  have hidx := fun (c : Fin k) (s : D.Strand) =>
    (@key D.Strand (ℕ × ℕ) instBEqOfDecidableEq inferInstance inferInstance inferInstance
      Subtype.val Subtype.val_injective (D.strandsAlong c) s).trans
      (congrArg (List.idxOf s.1) (hmap c))
  have hlenw : ∀ c, (D.strandsAlong c).length = (D.walk c).length := fun c => by
    rw [← hmap c, List.length_map]
  have hpinj : Function.Injective E.piece := by
    intro s t h
    have hc : E.componentOf s = E.componentOf t := congrArg Prod.fst h
    have hi := congrArg Prod.snd h
    simp only [QTangleDecomposition.piece, ← hc] at hi
    exact Subtype.ext ((List.idxOf_inj ((E.componentOf_eq_iff s _).mp rfl)).mp hi)
  have ho : ∀ s : D.Strand, s ∈ D.strandsAlong (D.componentOf s) := fun s =>
    (D.mem_strandsAlong_iff s _).2 rfl
  have heinj : Function.Injective e := fun a b h => Subtype.ext (congrArg (·.1) h)
  show ChordAlgebra.closures R D.componentOf D.strandsAlong
    (GradedCompletion.component (ChordAlgebra.degreePart R D.Strand) d (D.composite Φ)) = _
  unfold ParenthesizedDiagram.composite QTangleDecomposition.compositeValue
  rw [CompletedChordAlgebra.component_glue, CompletedChordAlgebra.component_glue, hprod,
    CompletedChordAlgebra.component_pull, ChordAlgebra.glue_pull_of_injective hf hpinj,
    ← ChordAlgebra.closures_glue_circlePiece R ho (fun s => D.isUp s.1)]
  congr 1
  refine (ChordAlgebra.glue_glue R (hpinj.comp heinj) (fun a b h => (Prod.mk.inj h).1) _ _
    (ChordAlgebra.circlePiece_injective ho) (fun a => (hcomp a).symm) ?_ ?_ _).symm
  · intro a b hab hlt
    have hc : D.componentOf a = D.componentOf b := hab
    refine Or.inr ⟨(hcomp a).trans (hc.trans (hcomp b).symm), ?_⟩
    simp only [ChordAlgebra.circlePiece, hc, hidx, hlenw] at hlt
    simp only [Function.comp_apply, QTangleDecomposition.piece, hcomp, hc, if_true]
    show (D.walk (D.componentOf b)).idxOf b.1 < (D.walk (D.componentOf b)).idxOf a.1
    omega
  · intro a
    show D.isUp a.1 = xor (!E.isUp a.1) true
    have : E.isUp a.1 = D.isUp a.1 := by
      show QTangle.isUp 1 D.slices a.1 = _
      unfold QTangle.isUp ParenthesizedDiagram.isUp
      rw [dirs_eq_of_parenthesized]
    rw [this, Bool.xor_true, Bool.not_not]

open scoped Manifold in
/-- **On links it is the integral of Kontsevich**, `Kontsevich.integral`, up to normalisation. Let
`E` be the q-tangle diagram of a link in Morse position and `Φ` an associator over `ℂ`. The integral
of `E` is given by a series of chord diagrams that, closed up into circles and taken without
framing, is the series of iterated integrals of the link divided by that of the hump, on every
component once for each maximum. -/
theorem integral_closes_to_kontsevichIntegral {k : ℕ} {D : ParenthesizedDiagram k}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hD : D.Presents L)
    (hL : L.toLink.IsMorse) {E : QTangleDecomposition (Fin k)} (hl : E.levels = D.slices)
    (ht : E.top = 1) (hw : E.walk = D.walk) {Φ : CompletedChordAlgebra ℂ (Fin 3)}
    (hΦ : IsAssociator ℂ Φ) :
    ∃ z : CompletedChordAlgebra ℂ (Fin k),
      E.integral Φ = completedChordsToJacobi ℂ E.closed z ∧
        ChordDiagram.Space.Completed.toReduced ℂ k (circleChords ℂ z) =
          (List.finRange k).foldr (fun i x => ChordDiagram.Completed.connectedSum i
              (Ring.inverse (Kontsevich.integral hump) ^ (numCritical L.toLink i / 2)) x)
            (Kontsevich.integral L.toLink) := by
  refine ⟨_, rfl, ?_⟩
  have h := circleChords_withNu_of_parenthesized Φ hl ht hw hΦ.component_zero fun _ => 0
  simp only [add_zero, pow_zero, ChordDiagram.Space.Completed.connectedSum_one,
    List.foldr_fixed] at h
  exact (congrArg _ h).trans ((hD.toReduced_normalized_eq_finalIntegral hΦ).trans (if_pos hL))

end links

/-- **The orientation can be put in level by level.** Turning the strands of a level that run
upwards, with the sign `-1` for each end of a chord on them, gives the value of the elementary
tangle with its own orientation; joined along the components these values give `Z_f`. -/
theorem compositeValue_eq_oriented {X : Type} [DecidableEq X] (D : QTangleDecomposition X)
    (Φ : CompletedChordAlgebra R (Fin 3)) :
    D.compositeValue Φ = glue R D.piece (fun _ => true)
      (List.ofFn fun j => glue R (fun s : D.Strand => (s, 0)) (fun s => D.isUp s.1)
        (D.levelValue Φ j)).prod := by
  have hp : Function.Injective fun s : D.Strand => (s, 0) := fun a b h => (Prod.mk.inj h).1
  have hS : ∀ j : Fin D.levels.length, CompletedChordAlgebra.SupportedOn R
      {s : D.Strand | s.1.1 = (j : ℕ)} (D.levelValue Φ j) := fun j =>
    (CompletedChordAlgebra.supportedOn_pull _ _).mono fun s hs => by
      by_contra hne
      exact hs (dif_neg fun h => hne h.1)
  have key : ∀ (l : List (Fin D.levels.length)), l.Nodup →
      CompletedChordAlgebra.SupportedOn R {s : D.Strand | ∃ j ∈ l, s.1.1 = (j : ℕ)}
          (l.map (D.levelValue Φ)).prod ∧
        glue R (fun s : D.Strand => (s, 0)) (fun s => D.isUp s.1) (l.map (D.levelValue Φ)).prod =
          (l.map fun j => glue R (fun s : D.Strand => (s, 0)) (fun s => D.isUp s.1)
            (D.levelValue Φ j)).prod := by
    intro l hl
    induction l with
    | nil =>
      refine ⟨?_, CompletedChordAlgebra.glue_one hp _⟩
      have h1 := CompletedChordAlgebra.supportedOn_pull (R := R)
        (fun _ : D.Strand => (none : Option D.Strand)) (1 : CompletedChordAlgebra R D.Strand)
      rw [map_one] at h1
      exact h1.mono fun a ha => absurd rfl ha
    | cons i l ih =>
      obtain ⟨h1, h2⟩ := ih (List.nodup_cons.mp hl).2
      simp only [List.map_cons, List.prod_cons]
      have hi : {s : D.Strand | s.1.1 = (i : ℕ)} ⊆
          {s : D.Strand | ∃ j ∈ i :: l, s.1.1 = (j : ℕ)} := fun s hs => ⟨i, by simp, hs⟩
      have hl' : {s : D.Strand | ∃ j ∈ l, s.1.1 = (j : ℕ)} ⊆
          {s : D.Strand | ∃ j ∈ i :: l, s.1.1 = (j : ℕ)} := fun s ⟨j, hj, hs⟩ =>
        ⟨j, List.mem_cons_of_mem _ hj, hs⟩
      refine ⟨((hS i).mono hi).mul (h1.mono hl'), ?_⟩
      rw [CompletedChordAlgebra.glue_mul_of_supportedOn hp (fun a ha b hb hab => ?_) (hS i) h1, h2]
      obtain ⟨j, hj, hb⟩ := hb
      have hab' : a = b := hab
      have : (i : ℕ) = j := by rw [← ha, ← hb, hab']
      exact absurd (Fin.ext this ▸ hj) (List.nodup_cons.mp hl).1
  have h := (key _ (List.nodup_finRange _)).2
  rw [← List.ofFn_eq_map, ← List.ofFn_eq_map] at h
  rw [← h]
  unfold QTangleDecomposition.compositeValue
  exact (CompletedChordAlgebra.glue_glue R hp (piece_injective D) _ _ (piece_injective D)
    (fun _ => rfl) (fun _ _ _ h => Or.inl h) (fun a => (Bool.xor_true _).symm) _).symm

/-- **Reversing components applies `S`:** the value of the tangle with the components `r` reversed
is that of the tangle with their strands turned, each end of a chord on them counted by `-1`. -/
theorem compositeValue_reversed {X : Type} [Fintype X] [DecidableEq X]
    {D D' : QTangleDecomposition X} {r : X → Bool} (h : D'.IsReversalOf D r)
    (Φ : CompletedChordAlgebra ℚ (Fin 3)) :
    completedChordsToJacobi ℚ D.closed (D'.compositeValue Φ) =
      completedChordsToJacobi ℚ D.closed (glue ℚ (fun x : X => (x, 0)) r (D.compositeValue Φ)) :=
  h.completedChordsToJacobi_compositeValue

/-- **`Z(L^ν ∪ γ)` is `Z(L ∪ γ)` with one `ν` summed onto each component of `L`.** -/
theorem integralNu_eq_summed {X : Type} [Fintype X] [DecidableEq X] (D : QTangleDecomposition X)
    (Φ : CompletedChordAlgebra R (Fin 3)) (L : X → Bool) :
    D.integralNu Φ L = completedChordsToJacobi R D.closed
      ((Finset.univ.toList.map fun x =>
          if L x then QTangleDecomposition.onComponent x (nu Φ) else 1).prod *
        D.withNu Φ D.numMinima) := by
  unfold QTangleDecomposition.integralNu
  refine congrArg _ ?_
  rw [QTangleDecomposition.withNu, QTangleDecomposition.withNu, ← mul_assoc]
  congr 1
  induction (Finset.univ : Finset X).toList with
  | nil => simp
  | cons x l ih =>
    have hc : Commute (QTangleDecomposition.onComponent (R := R) x (nu Φ ^ D.numMinima x))
        (l.map fun y => if L y then QTangleDecomposition.onComponent y (nu Φ) else 1).prod :=
      QTangleDecomposition.commute_completed_pull_single _ _ _
    have hx : QTangleDecomposition.onComponent (R := R) x
          (nu Φ ^ (D.numMinima x + if L x then 1 else 0)) =
        (if L x then QTangleDecomposition.onComponent x (nu Φ) else 1) *
          QTangleDecomposition.onComponent x (nu Φ ^ D.numMinima x) := by
      unfold QTangleDecomposition.onComponent
      split
      · rw [pow_succ', map_mul]
      · rw [add_zero, one_mul]
    simp only [List.map_cons, List.prod_cons]
    rw [ih, hx]
    simp only [mul_assoc]
    congr 1
    rw [← mul_assoc, hc.eq, mul_assoc]

/-- The order in which the powers of `ν` are put on the components does not matter. -/
theorem withNu_eq_of_perm {X : Type} [Fintype X] [DecidableEq X] (D : QTangleDecomposition X)
    (Φ : CompletedChordAlgebra R (Fin 3)) (n : X → ℕ) {l : List X}
    (hl : l.Perm Finset.univ.toList) :
    D.withNu Φ n =
      (l.map fun x => QTangleDecomposition.onComponent x (nu Φ ^ n x)).prod * D.compositeValue Φ := by
  unfold QTangleDecomposition.withNu
  congr 1
  refine ((hl.symm.map _).prod_eq' (List.pairwise_of_forall_mem_list fun u hu v _ => ?_))
  obtain ⟨w, -, rfl⟩ := List.mem_map.mp hu
  exact QTangleDecomposition.commute_completed_pull_single _ _ _

/-- **The place of `ν` on a component does not matter**: below the diagram it gives the same. -/
theorem withNu_eq_below {X : Type} [Fintype X] [DecidableEq X] (D : QTangleDecomposition X)
    (Φ : CompletedChordAlgebra R (Fin 3)) (n : X → ℕ) :
    D.withNu Φ n = D.compositeValue Φ *
      (Finset.univ.toList.map fun x => QTangleDecomposition.onComponent x (nu Φ ^ n x)).prod :=
  (Commute.list_prod_left _ _ fun u hu => by
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hu
    exact QTangleDecomposition.commute_completed_pull_single _ _ _).eq

/-- **The integral preserves the tensor product:** of two diagrams side by side it is the image of
the two values on their own components, powers of `ν` included. -/
theorem integral_beside {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {D : QTangleDecomposition (X ⊕ Y)} {A : QTangleDecomposition X} {B : QTangleDecomposition Y}
    (h : D.IsBeside A B) (Φ : CompletedChordAlgebra R (Fin 3)) :
    D.integral Φ = completedChordsToJacobi R D.closed
      (pull R Sum.getLeft? (A.withNu Φ A.numMinima) *
        pull R Sum.getRight? (B.withNu Φ B.numMinima)) := by
  rw [QTangleDecomposition.integral, h.numMinima_eq, h.withNu_eq]

/-- **The integral turns stacking into joining along the components:** for diagrams one above
another the two values side by side, joined. -/
theorem integral_stack {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] {D : QTangleDecomposition X} {A : QTangleDecomposition Y}
    {B : QTangleDecomposition Z} {c : X → List (Y ⊕ Z)} (h : D.IsStack A B c)
    (Φ : CompletedChordAlgebra R (Fin 3)) (d : ℕ) :
    (D.integral Φ).1 d = joinSpace R h.isJoining
      ((completedChordsToJacobi R (fun _ => false)
        (pull R (Sum.elim some fun _ => none) (A.withNu Φ A.numMinima) *
          pull R (Sum.elim (fun _ => none) some) (B.withNu Φ B.numMinima))).1 d) :=
  h.completedChordsToJacobi_withNu Φ A.numMinima B.numMinima D.numMinima h.numMinima_eq d

/-- The hypotheses hold: two diagrams always stand side by side, and one above another when they
share a word. -/
theorem exists_beside_stack {X Y : Type} (A : QTangleDecomposition X) (B : QTangleDecomposition Y) :
    (∃ D : QTangleDecomposition (X ⊕ Y), D.IsBeside A B) ∧
      (A.bottom = B.top → ∃ (n : ℕ) (E : QTangleDecomposition (Fin n)) (c : Fin n → List (X ⊕ Y)),
        E.IsStack A B c) :=
  ⟨QTangleDecomposition.exists_isBeside A B, fun hm => by
    obtain ⟨n, E, c, hE, -⟩ := QTangleDecomposition.exists_stack A B hm
    exact ⟨n, E, c, hE.toIsStack⟩⟩

end FiniteTypeFoundations.QTangleIntegralSanity

end
