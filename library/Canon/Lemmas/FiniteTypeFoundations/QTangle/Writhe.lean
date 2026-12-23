import Canon.Lemmas.FiniteTypeFoundations.Associator.DegreeOne
import Canon.Lemmas.FiniteTypeFoundations.QTangle.LowDegree
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Relations.Threads
import Canon.Lemmas.Jacobi.RemoveChord

/-!
# The chords of the integral in degree one

In degree one the integral of a q-tangle diagram has half a chord at every crossing, between the
components of its two strands, with the sign of the crossing. So the coefficient of the chord
between two components is half the sum of the signs of their crossings.

## Main definitions and results

* `FiniteTypeFoundations.QTangleDecomposition.writhe`: the signs of the crossings of two components.
* `FiniteTypeFoundations.QTangleDecomposition.chordCount_withNu`, over any `ℚ`-algebra, and
  `FiniteTypeFoundations.QTangleDecomposition.chordCount_integralNu`.
-/

noncomputable section

namespace FiniteTypeFoundations.QTangleDecomposition

open StrandChord Jacobi
open StrandChord.Diagram (chord gluePt glueSign)

variable {X : Type} [DecidableEq X] (D : QTangleDecomposition X)

/-- The sign of the level `j` as a crossing between the components `a` and `b`: `±1` by its type,
changed when its two strands are directed oppositely, and `0` if it is no such crossing. -/
def crossingSign (a b : X) (j : ℕ) : Kontsevich.Level.Shape → ℤ
  | .crossing pos _ i =>
    if ((j, i) ∈ D.walk a ∧ (j, i + 1) ∈ D.walk b) ∨ ((j, i) ∈ D.walk b ∧ (j, i + 1) ∈ D.walk a)
    then (if pos then 1 else -1) * (if D.isUp (j, i) = D.isUp (j, i + 1) then 1 else -1)
    else 0
  | _ => 0

/-- The sum of the signs of the crossings between the components `a` and `b`; for `a = b` this is
the writhe of the component. -/
def writhe (a b : X) : ℤ :=
  ∑ j : Fin D.levels.length, D.crossingSign a b j D.levels[j].shape

/-- The end points on a strand of a glued diagram come from the strands glued into it. -/
theorem count_glue {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {p : ι → κ × ℕ}
    (hp : Function.Injective p) (r : ι → Bool) (E : StrandChord.Diagram ι) (y : κ) :
    (E.glue p r).count y = ((Raw.points E.chords).filter fun z => (p z.1).1 = y).card := by
  classical
  unfold StrandChord.Diagram.count StrandChord.Diagram.glue
  rw [StrandChord.Diagram.points_ofRaw (StrandChord.Diagram.isValid_image_gluePt hp r E),
    Finset.filter_image, Finset.card_image_of_injOn
      ((Raw.rank_injOn _).mono fun z hz => (Finset.mem_filter.mp hz).1),
    Raw.points_image, Finset.filter_image, Finset.card_image_of_injOn fun u hu v hv h =>
      StrandChord.Diagram.gluePt_injOn hp r
        (StrandChord.Diagram.snd_lt_two_mul_degree E (Finset.mem_filter.mp hu).1)
        (StrandChord.Diagram.snd_lt_two_mul_degree E (Finset.mem_filter.mp hv).1) h]
  exact congrArg Finset.card (Finset.filter_congr fun z _ => by simp [gluePt])

/-- The Jacobi diagram of a chord diagram has as many legs on a component as end points. -/
theorem numLegs_chordTangle_eq_count (E : StrandChord.Diagram X) (y : X) :
    (chordTangle E).numLegs y = E.count y := by
  change (sortByHeight (fun z : {z // z ∈ Raw.points E.chords} => z.1) y).length = _
  unfold sortByHeight
  rw [List.length_mergeSort, Finset.length_toList]
  exact Finset.card_bij (fun z _ => z.1)
    (fun z hz => Finset.mem_filter.mpr ⟨z.2, (Finset.mem_filter.mp hz).2⟩)
    (fun a _ b _ h => Subtype.ext h)
    fun z hz => ⟨⟨z, (Finset.mem_filter.mp hz).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, rfl⟩

/-- Two pairs of components have one pair of numbers of feet exactly when they agree as
unordered pairs. -/
theorem chordFeet_eq_iff (c d a b : X) :
    TangleSpace.chordFeet c d = TangleSpace.chordFeet a b ↔
      (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  refine ⟨fun h => ?_, ?_⟩
  · have hc := congrFun h c
    have hd := congrFun h d
    have ha := congrFun h a
    have hb := congrFun h b
    simp only [TangleSpace.chordFeet] at hc hd ha hb
    by_cases h1 : c = a <;> by_cases h2 : d = b <;> by_cases h3 : c = b <;> by_cases h4 : d = a <;>
      simp_all [eq_comm]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact funext fun s => Nat.add_comm _ _

variable {R : Type*} [CommRing R] [Fintype X]

/-- A glued chord counts for the pair of components it joins, with the sign of the turned
strands. -/
theorem chordCount_glue_chord (closed : X → Bool) {ι : Type} [DecidableEq ι] {p : ι → X × ℕ}
    (hp : Function.Injective p) (r : ι → Bool) {u v : ι} (huv : u ≠ v) (a b : X) :
    TangleSpace.chordCount R (skeletonKinds closed) a b (chordsToJacobi R closed
        (ChordAlgebra.glue R p r (ChordAlgebra.of R ι (chord u v)))) =
      if ((p u).1 = a ∧ (p v).1 = b) ∨ ((p u).1 = b ∧ (p v).1 = a) then
        ((if r u = r v then 1 else -1 : ℤ) : R) else 0 := by
  have hne : ((u, 0) : ι × ℕ) ≠ (v, 0) := fun e => huv (Prod.mk.inj e).1
  have hpts : Raw.points (chord u v).chords = {((u, 0) : ι × ℕ), (v, 0)} := by
    rw [StrandChord.Diagram.chords_chord huv, Raw.points_singleton]
  have hsign : glueSign r (chord u v) = if r u = r v then 1 else -1 := by
    unfold glueSign
    rw [hpts]
    cases hu : r u <;> cases hv : r v <;>
      simp [Finset.filter_insert, Finset.filter_singleton, hu, hv, hne]
  have hlegs : (chordTangle ((chord u v).glue p r)).numLegs =
      TangleSpace.chordFeet (p u).1 (p v).1 := funext fun y => by
    rw [numLegs_chordTangle_eq_count, count_glue hp, hpts, Finset.filter_insert,
      Finset.filter_singleton]
    by_cases h1 : (p u).1 = y <;> by_cases h2 : (p v).1 = y <;>
      simp [TangleSpace.chordFeet, h1, h2, Ne.symm, hne, eq_comm]
  rw [ChordAlgebra.glue_of R hp, map_zsmul, chordsToJacobi_of, map_zsmul,
    TangleSpace.chordCount_of, hsign, hlegs]
  have hV : Fintype.card (chordTangle ((chord u v).glue p r)).V = 0 := Fintype.card_fin 0
  simp only [hV, true_and, chordFeet_eq_iff]
  split_ifs <;> simp

/-- **In degree one the chord between two components counts half the signs of their
crossings**, for every series `Φ` that begins with `1` and has no term of degree one. -/
theorem chordCount_withNu [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (h1 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0) (n : X → ℕ)
    (a b : X) :
    TangleSpace.chordCount R (skeletonKinds D.closed) a b
        ((completedChordsToJacobi R D.closed (D.withNu Φ n)).1 1) =
      algebraMap ℚ R ((D.writhe a b : ℚ) / 2) := by
  rw [completedChordsToJacobi_apply, component_one_withNu D Φ h0 h1,
    component_one_compositeValue D Φ h0, map_sum, map_sum, writhe, Int.cast_sum, Finset.sum_div,
    map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  induction hsh : D.levels[j].shape using Kontsevich.Level.Shape.kind_cases with
  | @crossing pos t i hi =>
    have hw : i + 1 < D.levels[j].shape.width := by
      have hl := NonAssocWord.length_substAt Kontsevich.Level.Shape.pair t i hi
      have hp : Kontsevich.Level.Shape.pair.length = 2 := rfl
      rw [hsh]
      show i + 1 < (NonAssocWord.substAt Kontsevich.Level.Shape.pair t i).length
      omega
    let u : D.Strand := ⟨((j : ℕ), i), mem_points_above D j ⟨i, by omega⟩⟩
    let v : D.Strand := ⟨((j : ℕ), i + 1), mem_points_above D j ⟨i + 1, hw⟩⟩
    have huv : u ≠ v := fun e => by
      have := congrArg (fun s : D.Strand => s.1.2) e
      simp [u, v] at this
    rw [component_one_levelValue_crossing D Φ j hsh u v (hsh ▸ hw) rfl rfl, map_smul, map_smul,
      map_smul, chordCount_glue_chord D.closed (piece_injective D) _ huv]
    have hu : ∀ x, (D.piece u).1 = x ↔ ((j : ℕ), i) ∈ D.walk x := fun x =>
      D.componentOf_eq_iff u x
    have hv : ∀ x, (D.piece v).1 = x ↔ ((j : ℕ), i + 1) ∈ D.walk x := fun x =>
      D.componentOf_eq_iff v x
    simp only [hu, hv, crossingSign, u, v]
    by_cases hP : ((j : ℕ), i) ∈ D.walk a ∧ ((j : ℕ), i + 1) ∈ D.walk b ∨
        ((j : ℕ), i) ∈ D.walk b ∧ ((j : ℕ), i + 1) ∈ D.walk a
    · rw [if_pos hP, if_pos hP]
      cases pos <;> cases D.isUp ((j : ℕ), i) <;> cases D.isUp ((j : ℕ), i + 1) <;> norm_num
    · rw [if_neg hP, if_neg hP]
      simp
  | @cap t i hi =>
    rw [component_one_levelValue_eq_zero D Φ j (by rw [hsh]; rfl), map_zero, map_zero, map_zero]
    simp [crossingSign]
  | @cup t i hi =>
    rw [component_one_levelValue_eq_zero D Φ j (by rw [hsh]; rfl), map_zero, map_zero, map_zero]
    simp [crossingSign]
  | @move rev t i A B C hi =>
    rw [component_one_levelValue_move D Φ h0 h1 j hsh, map_zero, map_zero, map_zero]
    simp [crossingSign]

/-- **In degree one the chord between two components counts half the signs of their
crossings.** -/
theorem chordCount_integralNu {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hΦ : IsAssociator ℚ Φ)
    (hG : IsGroupLike Φ) (L : X → Bool) (a b : X) :
    TangleSpace.chordCount ℚ (skeletonKinds D.closed) a b ((D.integralNu Φ L).1 1) =
      (D.writhe a b : ℚ) / 2 :=
  D.chordCount_withNu hG.component_zero (component_one_of_isAssociator hΦ) _ a b

end FiniteTypeFoundations.QTangleDecomposition

end
