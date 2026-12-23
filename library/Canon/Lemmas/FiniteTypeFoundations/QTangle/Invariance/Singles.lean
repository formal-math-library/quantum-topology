/-
Series on one strand act on series of Jacobi diagrams.
-/
import Canon.Jacobi.MixedConnSum
import Canon.Lemmas.FiniteTypeFoundations.QTangle.ChordStack
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stack

/-!
# Series on one strand act on series of Jacobi diagrams

Summing a chord diagram of one strand onto a component is inserting it into that component, which
is an operation on Jacobi diagrams, circles included. So series of chord diagrams with the same
series of Jacobi diagrams keep the same ones when series on single components are summed onto
them.

## Main results

* `FiniteTypeFoundations.completedChordsToJacobi_singles_congr`.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Jacobi
open StrandChord.CompletedChordAlgebra (pull)

variable {R : Type*} [CommRing R] {X : Type} [DecidableEq X] {closed : X → Bool}

/-- The diagram on one site of a chord diagram whose ends all lie on one strand. -/
def oneSiteTangle (x : X) (E : StrandChord.Diagram X) (hE : ∀ a, E.count a ≠ 0 → a = x) :
    TangleDiagram Unit where
  V := (chordTangle E).V
  L := (chordTangle E).L
  graph := (chordTangle E).graph
  legs _ := (chordTangle E).legs x
  legs_nodup _ := (chordTangle E).legs_nodup x
  legs_disjoint s t h := absurd (Subsingleton.elim s t) h
  legs_cover l := by
    obtain ⟨y, hy⟩ := (chordTangle E).legs_cover l
    refine ⟨(), ?_⟩
    have hz := (mem_sortByHeight (fun z : {z // z ∈ Raw.points E.chords} => z.1)).mp hy
    have h := (E.mem_points_iff _ _).1 l.2
    have hyx : y = x := hz ▸ hE _ (Nat.ne_of_gt (Nat.zero_lt_of_lt h))
    exact hyx ▸ hy
  linked_leg := (chordTangle E).linked_leg

/-- Summing a diagram with all ends on one component is inserting it there. -/
theorem chordsToJacobi_mul_of_oneSite (x : X) (E D : StrandChord.Diagram X)
    (hE : ∀ a, E.count a ≠ 0 → a = x) :
    chordsToJacobi R closed (ChordAlgebra.of R X (D * E)) =
      TangleSpace.insertRight R (skeletonKinds closed) x (oneSiteTangle x E hE)
        (chordsToJacobi R closed (ChordAlgebra.of R X D)) := by
  rw [chordsToJacobi_of, chordsToJacobi_of, TangleSpace.insertRight_of]
  refine (TangleSpace.of_iso (k := R) (chordTangle_mul_iso D E (skeletonKinds closed))).trans ?_
  refine congrArg _ ?_
  have hlegs : ∀ t, t ≠ x → (chordTangle E).legs t = [] := fun t ht => by
    refine List.eq_nil_iff_forall_not_mem.mpr fun a ha => ht ?_
    have hz := (mem_sortByHeight (fun z : {z // z ∈ Raw.points E.chords} => z.1)).mp ha
    have h := (E.mem_points_iff _ _).1 a.2
    exact hz ▸ hE _ (Nat.ne_of_gt (Nat.zero_lt_of_lt h))
  simp only [TangleDiagram.stack, TangleDiagram.unionAt, oneSiteTangle]
  congr 1
  funext t
  by_cases ht : t = x
  · subst ht
    rw [if_pos rfl]
    rfl
  · rw [hlegs t ht, if_neg ht]
    rfl

/-- Chord series with one Jacobi series keep one when an element on one strand is summed on. -/
theorem chordsToJacobi_single_congr [Fintype X] (x : X) {w : ChordAlgebra R X}
    (hw : w ∈ ChordAlgebra.supportedOn R {x}) {u u' : ChordAlgebra R X}
    (h : chordsToJacobi R closed u = chordsToJacobi R closed u') :
    chordsToJacobi R closed (u * w) = chordsToJacobi R closed (u' * w) := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨E, hE, rfl⟩ := hw
    have key : ∀ v, chordsToJacobi R closed (v * ChordAlgebra.of R X E) =
        TangleSpace.insertRight R (skeletonKinds closed) x (oneSiteTangle x E hE)
          (chordsToJacobi R closed v) := fun v => by
      induction v using ChordAlgebra.induction_smul_of with
      | zero => simp
      | add a b ha hb => simp only [add_mul, map_add, ha, hb]
      | smul_of r D =>
        simp only [smul_mul_assoc, map_smul, ← map_mul, chordsToJacobi_mul_of_oneSite x E D hE]
    rw [key, key, h]
  | zero => simp
  | add a b _ _ ha hb => simp only [mul_add, map_add, ha, hb]
  | smul r a _ ha => simp only [mul_smul_comm, map_smul, ha]

variable [Fintype X]

/-- Chord series with one Jacobi series keep one when a series on one strand is summed on. -/
theorem completedChordsToJacobi_single_congr (x : X) (b : CompletedChordAlgebra R (Fin 1))
    {u u' : CompletedChordAlgebra R X}
    (h : completedChordsToJacobi R closed u = completedChordsToJacobi R closed u') :
    completedChordsToJacobi R closed (pull R (singleStrand x) b * u) =
      completedChordsToJacobi R closed (pull R (singleStrand x) b * u') := by
  refine Subtype.ext (funext fun d => ?_)
  rw [(QTangleDecomposition.commute_completed_pull_single x b u).eq,
    (QTangleDecomposition.commute_completed_pull_single x b u').eq, completedChordsToJacobi_apply,
    completedChordsToJacobi_apply, GradedCompletion.component_mul, GradedCompletion.component_mul,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  refine chordsToJacobi_single_congr x ?_ ?_
  · rw [CompletedChordAlgebra.component_pull]
    exact pull_single_mem_supportedOn x _
  · rw [← completedChordsToJacobi_apply, ← completedChordsToJacobi_apply, h]

/-- Chord series with one Jacobi series keep one when series on single strands are summed on. -/
theorem completedChordsToJacobi_singles_congr {T : Type} (L : List T) (e : T → X)
    (a : T → CompletedChordAlgebra R (Fin 1)) {u u' : CompletedChordAlgebra R X}
    (h : completedChordsToJacobi R closed u = completedChordsToJacobi R closed u') :
    completedChordsToJacobi R closed
        ((L.map fun t => pull R (singleStrand (e t)) (a t)).prod * u) =
      completedChordsToJacobi R closed
        ((L.map fun t => pull R (singleStrand (e t)) (a t)).prod * u') := by
  induction L with
  | nil => simpa using h
  | cons t L ih =>
    simp only [List.map_cons, List.prod_cons, mul_assoc]
    exact completedChordsToJacobi_single_congr _ _ ih

end FiniteTypeFoundations

end
