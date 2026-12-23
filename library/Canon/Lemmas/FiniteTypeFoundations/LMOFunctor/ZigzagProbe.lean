import Canon.FiniteTypeFoundations.QTangleIntegral
import Canon.Lemmas.StrandChord.GlueAlgebra
import Canon.Lemmas.StrandChord.PullComp
import Canon.Lemmas.StrandChord.DegreeOne

/-!
# A series on three strands with a simple zigzag

For `Φ = 1 + [t₀₁, t₁₂]` the strand with a minimum and a maximum has the value `1` plus the
crossing pair of chords minus the pair of chords one above the other.

## Main definitions

* `LMOExamples.probe`: this series.
* `LMOExamples.crossMinusSide`: the difference of the two diagrams with two chords.
-/

noncomputable section

namespace FiniteTypeFoundations.LMOExamples

open StrandChord StrandChord.Diagram

/-- The chords `0—1` above `1—2`. -/
abbrev chordsAbove : StrandChord.Diagram (Fin 3) := chord 0 1 * chord 1 2

/-- The chords `1—2` above `0—1`. -/
abbrev chordsBelow : StrandChord.Diagram (Fin 3) := chord 1 2 * chord 0 1

/-- Two crossing chords on one strand. -/
abbrev crossPair : StrandChord.Diagram (Fin 1) := ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))}

/-- Two chords on one strand, one above the other. -/
abbrev sidePair : StrandChord.Diagram (Fin 1) := ofRaw {s((0, 0), (0, 1)), s((0, 2), (0, 3))}

theorem degree_chordsAbove : chordsAbove.degree = 2 := by decide +kernel

theorem degree_chordsBelow : chordsBelow.degree = 2 := by decide +kernel

theorem degree_crossPair : crossPair.degree = 2 := by decide +kernel

theorem degree_sidePair : sidePair.degree = 2 := by decide +kernel

/-- The commutator of the chords `0—1` and `1—2`. -/
def commutatorTerm : ChordAlgebra.degreePart ℚ (Fin 3) 2 :=
  ⟨ChordAlgebra.of ℚ _ chordsAbove - ChordAlgebra.of ℚ _ chordsBelow,
    sub_mem (Submodule.subset_span ⟨_, degree_chordsAbove, rfl⟩)
      (Submodule.subset_span ⟨_, degree_chordsBelow, rfl⟩)⟩

/-- The series `1 + [t₀₁, t₁₂]`. -/
def probe : CompletedChordAlgebra ℚ (Fin 3) :=
  1 + GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart ℚ (Fin 3)) 2 commutatorTerm

/-- The crossing pair minus the pair one above the other. -/
def crossMinusSide : ChordAlgebra.degreePart ℚ (Fin 1) 2 :=
  ⟨ChordAlgebra.of ℚ _ crossPair - ChordAlgebra.of ℚ _ sidePair,
    sub_mem (Submodule.subset_span ⟨_, degree_crossPair, rfl⟩)
      (Submodule.subset_span ⟨_, degree_sidePair, rfl⟩)⟩

theorem component_zero_probe :
    GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 probe = 1 := by
  rw [probe, map_add, GradedCompletion.component_zero_one,
    GradedCompletion.component_ofHomogeneous, if_neg (by decide), add_zero]

/-- The move of the zigzag carries its three short strands. -/
def moveStrands (s : QTangleDecomposition.zigzag.Strand) : Option (Fin 3) :=
  if h : s.1.1 = 1 ∧ s.1.2 < 3 then some ⟨s.1.2, h.2⟩ else none

/-- The place of a short strand of the zigzag on its one component. -/
def zigzagPlace (s : QTangleDecomposition.zigzag.Strand) : Fin 1 × ℕ :=
  (0, (QTangleDecomposition.zigzag.walk 0).idxOf s.1)

theorem piece_zigzag : QTangleDecomposition.zigzag.piece = zigzagPlace :=
  funext fun s => Prod.ext (Subsingleton.elim _ _)
    (congrArg (fun x => (QTangleDecomposition.zigzag.walk x).idxOf s.1)
      (Subsingleton.elim (QTangleDecomposition.zigzag.componentOf s) 0))

theorem zigzagPlace_injective : Function.Injective zigzagPlace := by
  intro s t h
  have hs : s.1 ∈ QTangleDecomposition.zigzag.walk 0 := (QTangleDecomposition.zigzag.componentOf_eq_iff s 0).1
    (Subsingleton.elim _ _)
  exact Subtype.ext ((List.idxOf_inj hs).1 (congrArg Prod.snd h))

/-- The short strands directed downwards. -/
abbrev zigzagDown (s : QTangleDecomposition.zigzag.Strand) : Bool := !QTangleDecomposition.zigzag.isUp s.1

theorem glued_chordsAbove :
    ((lifts moveStrands chordsAbove).map fun E =>
      (glueSign zigzagDown E, E.glue zigzagPlace zigzagDown)) = {(1, crossPair)} := by
  decide +kernel

theorem glued_chordsBelow :
    ((lifts moveStrands chordsBelow).map fun E =>
      (glueSign zigzagDown E, E.glue zigzagPlace zigzagDown)) = {(1, sidePair)} := by
  decide +kernel

/-- One lifted diagram glues to one diagram. -/
theorem glue_pull_of {D : StrandChord.Diagram (Fin 3)} {E : StrandChord.Diagram (Fin 1)}
    (h : ((lifts moveStrands D).map fun F =>
      (glueSign zigzagDown F, F.glue zigzagPlace zigzagDown)) = {(1, E)}) :
    ChordAlgebra.glue ℚ zigzagPlace zigzagDown
        (ChordAlgebra.pull ℚ moveStrands (ChordAlgebra.of ℚ _ D)) = ChordAlgebra.of ℚ _ E := by
  obtain ⟨F, hF, hFE⟩ := Multiset.map_eq_singleton.1 h
  rw [ChordAlgebra.pull_of, hF, Multiset.map_singleton, Multiset.sum_singleton,
    ChordAlgebra.glue_of ℚ zigzagPlace_injective, show glueSign zigzagDown F = 1 from congrArg Prod.fst hFE,
    show F.glue zigzagPlace zigzagDown = E from congrArg Prod.snd hFE, one_smul]

/-- **The zigzag of `1 + [t₀₁, t₁₂]`.** -/
theorem compositeValue_zigzag_probe :
    QTangleDecomposition.zigzag.compositeValue probe =
      1 + GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart ℚ (Fin 1)) 2 crossMinusSide := by
  have hone : ∀ j : Fin QTangleDecomposition.zigzag.levels.length,
      Kontsevich.Level.Shape.value probe (QTangleDecomposition.zigzag.levels[j]).shape = 1 →
        QTangleDecomposition.zigzag.levelValue probe j = 1 := fun j h => by
    unfold QTangleDecomposition.levelValue
    rw [h, map_one]
  have hp : (List.ofFn (QTangleDecomposition.zigzag.levelValue probe)).prod =
      CompletedChordAlgebra.pull ℚ moveStrands probe := by
    refine (show _ = QTangleDecomposition.zigzag.levelValue probe ⟨0, by decide⟩ *
      (QTangleDecomposition.zigzag.levelValue probe ⟨1, by decide⟩ *
        (QTangleDecomposition.zigzag.levelValue probe ⟨2, by decide⟩ * 1)) from rfl).trans ?_
    rw [hone ⟨0, by decide⟩ rfl, hone ⟨2, by decide⟩ rfl, one_mul, mul_one, mul_one]
    refine (CompletedChordAlgebra.pull_pull ℚ (Kontsevich.Level.Shape.cabling 0 1 1 1) _ probe).trans
      (congrArg (fun f => CompletedChordAlgebra.pull ℚ f probe) (funext fun s => ?_))
    revert s
    decide +kernel
  refine GradedCompletion.ext fun d => ?_
  unfold QTangleDecomposition.compositeValue
  rw [hp, CompletedChordAlgebra.component_glue, CompletedChordAlgebra.component_pull, probe,
    map_add, map_add, map_add, map_add]
  rw [piece_zigzag]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [GradedCompletion.component_one, GradedCompletion.component_one]
    split_ifs
    · rw [map_one]
      exact ChordAlgebra.glue_one zigzagPlace_injective _
    · rw [map_zero, map_zero]
  · rw [GradedCompletion.component_ofHomogeneous, GradedCompletion.component_ofHomogeneous]
    split_ifs
    · rw [commutatorTerm, crossMinusSide]
      simp only [map_sub]
      rw [glue_pull_of glued_chordsAbove, glue_pull_of glued_chordsBelow]
    · rw [map_zero, map_zero]

end FiniteTypeFoundations.LMOExamples

end
