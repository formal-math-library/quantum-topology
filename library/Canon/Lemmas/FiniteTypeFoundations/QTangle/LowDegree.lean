import Canon.FiniteTypeFoundations.QTangleIntegral.Integral
import Canon.FiniteTypeFoundations.QTangleIntegral.TangleT
import Canon.Lemmas.FiniteTypeFoundations.QTangle.GluedChord
import Canon.Lemmas.Kontsevich.Combinatorial.GroupLike

/-!
# The integral of q-tangles in degrees zero and one

The composite value of a q-tangle diagram and the series `ν` begin with `1`; the term of degree
one of the composite is glued from those of the crossings, and `ν` has none.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.component_one_compositeValue`.
* `FiniteTypeFoundations.QTangleDecomposition.component_one_withNu`.
* `FiniteTypeFoundations.QTangleDecomposition.component_one_tangleT`: the clasp has minus one chord.
-/

noncomputable section

namespace FiniteTypeFoundations.QTangleDecomposition

open StrandChord
open StrandChord.CompletedChordAlgebra (rMatrix pull)
open StrandChord.Diagram (chord)

variable {R : Type*} [CommRing R] [Algebra ℚ R]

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
  unfold QTangleDecomposition.levelValue
  rw [CompletedChordAlgebra.component_pull,
    Kontsevich.ParenthesizedDiagram.component_zero_value h0, map_one]

omit [DecidableEq X] in
/-- All levels begin with the diagram without chords. -/
theorem component_zero_levelValues (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    ∀ y ∈ List.ofFn (D.levelValue Φ),
      GradedCompletion.component (ChordAlgebra.degreePart R D.Strand) 0 y = 1 := by
  intro y hy
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hy
  exact component_zero_levelValue D Φ h0 j

/-- **The composite begins with the diagram without chords.** -/
theorem component_zero_compositeValue (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    GradedCompletion.component (ChordAlgebra.degreePart R X) 0 (D.compositeValue Φ) = 1 := by
  unfold QTangleDecomposition.compositeValue
  rw [CompletedChordAlgebra.component_glue,
    GradedCompletion.component_zero_list_prod (D.component_zero_levelValues Φ h0),
    ChordAlgebra.glue_one (piece_injective D)]

/-- The term of degree one of the composite is glued from those of the levels. -/
theorem component_one_compositeValue (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    GradedCompletion.component (ChordAlgebra.degreePart R X) 1 (D.compositeValue Φ) =
      ∑ j, ChordAlgebra.glue R D.piece (fun s => !D.isUp s.1)
        (GradedCompletion.component (ChordAlgebra.degreePart R D.Strand) 1
          (D.levelValue Φ j)) := by
  unfold QTangleDecomposition.compositeValue
  rw [CompletedChordAlgebra.component_glue,
    GradedCompletion.component_one_list_prod (D.component_zero_levelValues Φ h0), List.map_ofFn,
    List.sum_ofFn, map_sum]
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
  unfold QTangleDecomposition.levelValue
  rw [CompletedChordAlgebra.component_pull,
    Kontsevich.ParenthesizedDiagram.component_one_value_eq_zero h0 h1 _ fun _ _ _ _ e =>
      (nomatch h.symm.trans e), map_zero]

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

/-- The value `ν` begins with `1`. -/
theorem component_zero_nu (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) 0 (nu Φ) = 1 :=
  GradedCompletion.component_zero_ringInverse (component_zero_compositeValue zigzag Φ h0)

/-- **`ν` inverts the strand with a minimum and a maximum.** -/
theorem nu_mul_zigzag (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    nu Φ * zigzag.compositeValue Φ = 1 :=
  Ring.inverse_mul_cancel _ (GradedCompletion.isUnit_of_component_zero_eq_one _
    (component_zero_compositeValue QTangleDecomposition.zigzag Φ h0))

/-- The series `ν` has no term of degree one when `Φ` has none. -/
theorem component_one_nu (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (h1 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) 1 (nu Φ) = 0 := by
  rw [nu, GradedCompletion.component_one_ringInverse (component_zero_compositeValue zigzag Φ h0),
    neg_eq_zero, component_one_compositeValue _ Φ h0]
  refine Finset.sum_eq_zero ?_
  rintro ⟨j, hj⟩ -
  have hj' : j < 3 := hj
  interval_cases j
  · rw [component_one_levelValue_eq_zero _ Φ _ rfl, map_zero]
  · rw [component_one_levelValue_move _ Φ h0 h1 _ rfl, map_zero]
  · rw [component_one_levelValue_eq_zero _ Φ _ rfl, map_zero]

/-- Powers of `ν` on the components begin with `1` and do not change the term of degree one. -/
theorem component_one_withNu [Fintype X] (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (h1 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0) (n : X → ℕ) :
    GradedCompletion.component (ChordAlgebra.degreePart R X) 1 (D.withNu Φ n) =
      GradedCompletion.component (ChordAlgebra.degreePart R X) 1 (D.compositeValue Φ) := by
  have key : ∀ Z ∈ Finset.univ.toList.map fun x => onComponent x (nu Φ ^ n x),
      GradedCompletion.component (ChordAlgebra.degreePart R X) 0 Z = 1 ∧
        GradedCompletion.component (ChordAlgebra.degreePart R X) 1 Z = 0 := by
    intro Z hZ
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hZ
    have h0' : ∀ y ∈ List.replicate (n x) (nu Φ),
        GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) 0 y = 1 :=
      fun y hy => List.eq_of_mem_replicate hy ▸ component_zero_nu Φ h0
    have hp := GradedCompletion.component_zero_list_prod h0'
    have hq := GradedCompletion.component_one_list_prod h0'
    rw [List.map_replicate, component_one_nu Φ h0 h1, List.sum_replicate, smul_zero] at hq
    rw [List.prod_replicate] at hp hq
    simp only [onComponent, CompletedChordAlgebra.component_pull, hp, hq, map_one, map_zero,
      and_self]
  rw [withNu, GradedCompletion.component_one_mul_eq_add
    (GradedCompletion.component_zero_list_prod fun Z hZ => (key Z hZ).1)
    (component_zero_compositeValue D Φ h0),
    GradedCompletion.component_one_list_prod fun Z hZ => (key Z hZ).1,
    List.sum_eq_zero fun y hy => ?_, zero_add]
  obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hy
  exact (key Z hZ).2

/-- **The clasp `T₁` has minus the chord between its arcs in degree one**: its two arcs have
linking number `-1`. -/
theorem component_one_tangleT (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (h1 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) 1
        (tangleT.compositeValue Φ) =
      -ChordAlgebra.of R (Fin 2) (chord 0 1) := by
  have hl : tangleT.levels.length = 8 := rfl
  have hcross : ∀ (j : Fin tangleT.levels.length)
      (_ : (j : ℕ) = 3 ∨ (j : ℕ) = 4) (a b : tangleT.Strand),
      a.1 = ((j : ℕ), 1) → b.1 = ((j : ℕ), 2) →
      ChordAlgebra.glue R tangleT.piece
        (fun s => !tangleT.isUp s.1)
        (GradedCompletion.component (ChordAlgebra.degreePart R tangleT.Strand) 1
          (tangleT.levelValue Φ j)) =
        -(algebraMap ℚ R 2⁻¹ • ChordAlgebra.of R (Fin 2) (chord 0 1)) := by
    intro j hj a b ha hb
    have hs : tangleT.levels[j].shape =
        Kontsevich.Level.Shape.crossing true (.of () * (.of () * .of ())) 1 (hi := by decide) := by
      rcases j with ⟨j, hj'⟩
      rcases hj with rfl | rfl <;> rfl
    rw [component_one_levelValue_crossing _ Φ j hs a b (by decide) ha hb, map_smul]
    have hab : a ≠ b := fun e => by
      rw [e, hb] at ha
      simp at ha
    rcases j with ⟨j, hj'⟩
    rcases hj with rfl | rfl
    · have ea : (tangleT.piece a).1 = 0 :=
        (tangleT.componentOf_eq_iff a 0).mpr (by rw [ha]; simp only; decide)
      have eb : (tangleT.piece b).1 = 1 :=
        (tangleT.componentOf_eq_iff b 1).mpr (by rw [hb]; simp only; decide)
      rw [glue_chord_between R (piece_injective _) _ hab (by rw [ea, eb]; decide), ea, eb, ha, hb]
      show algebraMap ℚ R 2⁻¹ • ((1 : ℤ) * (-1)) • _ = _
      simp
    · have ea : (tangleT.piece a).1 = 1 :=
        (tangleT.componentOf_eq_iff a 1).mpr (by rw [ha]; simp only; decide)
      have eb : (tangleT.piece b).1 = 0 :=
        (tangleT.componentOf_eq_iff b 0).mpr (by rw [hb]; simp only; decide)
      rw [glue_chord_between R (piece_injective _) _ hab (by rw [ea, eb]; decide), ea, eb, ha, hb,
        StrandChord.Diagram.chord_comm (show (1 : Fin 2) ≠ 0 by decide)]
      show algebraMap ℚ R 2⁻¹ • ((-1 : ℤ) * 1) • _ = _
      simp
  rw [component_one_compositeValue _ Φ h0,
    Finset.sum_eq_add_of_mem (⟨3, by omega⟩ : Fin tangleT.levels.length)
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
        (ChordAlgebra.degreePart R tangleT.Strand) 1
          (tangleT.levelValue Φ ⟨j, hj⟩) = 0 := by
      interval_cases j
      all_goals first
        | exact absurd rfl h3
        | exact absurd rfl h4
        | exact component_one_levelValue_eq_zero _ Φ _ rfl
        | exact component_one_levelValue_move _ Φ h0 h1 _ rfl
    rw [hz, map_zero]

end FiniteTypeFoundations.QTangleDecomposition

end
