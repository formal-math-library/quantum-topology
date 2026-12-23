import Canon.Jacobi.ParallelStrands
import Canon.Lemmas.Jacobi.LegCount
import Canon.Lemmas.Jacobi.StrandChordDiagrams
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.ColouredOpenAlgebra
import Canon.Lemmas.Jacobi.Parallel.StrandTheta

/-!
# Tests for the parallels of a strand

* The empty diagram goes to the empty diagram, whatever the number of parallels.
* One parallel changes nothing: every diagram keeps its graph and the order of its legs.
* A chord goes to the sum of the chords of the ordered pairs of parallels: on two parallels both
  chords at one strand occur once and the chord between them twice.
* With no parallel a diagram that has a leg goes to zero.
* The degree is kept.
* Parallels of a stack are the stack of the parallels, the upper factor staying above.
-/

noncomputable section

namespace Jacobi

namespace ParallelStrandsSanity

open TangleSpace TangleDiagram SmallDiagram

variable (k : Type*) [CommRing k]

theorem parallelStrands_of (n : ℕ) (D : TangleDiagram Unit) :
    parallelStrands k n (of k (fun _ : Unit => SiteKind.interval) D) =
      ∑ f : D.L → Fin n, of k (fun _ : Fin n => SiteKind.interval) (D.liftLegs f) := by
  exact lift_of _ _ _ _ _ _ D

/-- The empty diagram goes to the empty diagram, also for no parallel at all. -/
theorem parallelStrands_empty (n : ℕ) :
    parallelStrands k n (of k (fun _ : Unit => SiteKind.interval) (empty Unit)) =
      of k (fun _ : Fin n => SiteKind.interval) (empty (Fin n)) := by
  have h : Subsingleton ((empty Unit).L → Fin n) :=
    ⟨fun f g => funext fun l => (l : Empty).elim⟩
  refine (parallelStrands_of k n _).trans ((Fintype.sum_subsingleton _ fun l => (l : Empty).elim).trans ?_)
  exact congrArg _ (mk_legs_congr _ (funext fun _ => rfl) ..)

/-- The diagram on one strand read on the strand `0` of one parallel, legs in the same order. -/
def onOneStrand (D : TangleDiagram Unit) : TangleDiagram (Fin 1) where
  V := D.V
  L := D.L
  graph := D.graph
  legs _ := D.legs ()
  legs_nodup _ := D.legs_nodup ()
  legs_disjoint s t h := absurd (Subsingleton.elim s t) h
  legs_cover l := by
    obtain ⟨⟨⟩, hs⟩ := D.legs_cover l
    exact ⟨0, hs⟩
  linked_leg := D.linked_leg

/-- One parallel changes nothing, and in particular keeps the order of the legs. -/
theorem parallelStrands_one (D : TangleDiagram Unit) :
    parallelStrands k 1 (of k (fun _ : Unit => SiteKind.interval) D) =
      of k (fun _ : Fin 1 => SiteKind.interval) (onOneStrand D) := by
  refine (parallelStrands_of k 1 D).trans ((Fintype.sum_subsingleton _ fun _ => (0 : Fin 1)).trans ?_)
  refine congrArg _ (mk_legs_congr _ (funext fun j => ?_) ..)
  change ((D.legs ()).filter fun _ => (0 : Fin 1) = j) = D.legs ()
  refine List.filter_eq_self.mpr fun a _ => ?_
  simp [Subsingleton.elim j 0]

/-- A chord goes to the sum over the ordered pairs of parallels of the chords between them. -/
theorem parallelStrands_chord (n : ℕ) :
    parallelStrands k n (of k (fun _ : Unit => SiteKind.interval) (strandChord () ())) =
      ∑ a : Fin n, ∑ b : Fin n, of k (fun _ : Fin n => SiteKind.interval) (strandChord a b) := by
  rw [parallelStrands_of, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (finTwoArrowEquiv (Fin n)) _ _ fun f => ?_
  refine congrArg _ (mk_legs_congr _ (funext fun j => ?_) ..)
  change ([(0 : Fin 2), 1].filter fun l => f l = j) =
    (if j = f 0 then [(0 : Fin 2)] else []) ++ if j = f 1 then [1] else []
  by_cases h0 : f 0 = j <;> by_cases h1 : f 1 = j <;>
    simp [h0, h1, Ne.symm]

/-- On two parallels the chords at one strand occur once and the chord between them twice. -/
theorem parallelStrands_chord_two :
    parallelStrands k 2 (of k (fun _ : Unit => SiteKind.interval) (strandChord () ())) =
      of k (fun _ : Fin 2 => SiteKind.interval) (strandChord 0 0) +
        of k (fun _ : Fin 2 => SiteKind.interval) (strandChord 1 1) +
        (of k (fun _ : Fin 2 => SiteKind.interval) (strandChord 0 1) +
          of k (fun _ : Fin 2 => SiteKind.interval) (strandChord 1 0)) := by
  rw [parallelStrands_chord]
  simp only [Fin.sum_univ_two]
  abel

/-- The chord between the two parallels is seen: the image of a chord is not the sum of the chords
at single strands. -/
theorem parallelStrands_chord_two_ne :
    parallelStrands ℚ 2 (of ℚ (fun _ : Unit => SiteKind.interval) (strandChord () ())) ≠
      of ℚ (fun _ : Fin 2 => SiteKind.interval) (strandChord 0 0) +
        of ℚ (fun _ : Fin 2 => SiteKind.interval) (strandChord 1 1) := by
  intro h
  rw [parallelStrands_chord_two] at h
  have := congrArg (legCount ℚ (fun _ : Fin 2 => SiteKind.interval)
    fun m => if m 0 = 1 then (1 : ℚ) else 0) h
  simp only [map_add, legCount_of] at this
  have h00 : (strandChord (0 : Fin 2) 0).numLegs 0 = 2 := rfl
  have h11 : (strandChord (1 : Fin 2) 1).numLegs 0 = 0 := rfl
  have h01 : (strandChord (0 : Fin 2) 1).numLegs 0 = 1 := rfl
  have h10 : (strandChord (1 : Fin 2) 0).numLegs 0 = 1 := rfl
  have hV : ∀ a b : Fin 2, Fintype.card (strandChord a b).V = 0 := fun _ _ => rfl
  simp [h00, h11, h01, h10, hV] at this

/-- With no parallel a diagram that has a leg goes to zero. -/
theorem parallelStrands_zero (D : TangleDiagram Unit) (l : D.L) :
    parallelStrands k 0 (of k (fun _ : Unit => SiteKind.interval) D) = 0 := by
  rw [parallelStrands_of]
  have : IsEmpty (D.L → Fin 0) := ⟨fun f => (f l).elim0⟩
  exact Finset.sum_of_isEmpty _

/-- The parallels of a stack are the stack of the parallels in the same order: every parallel
runs through the two factors in the direction of the strand. -/
theorem parallelStrands_stack (n : ℕ)
    (a b : TangleSpace k (fun _ : Unit => SiteKind.interval)) :
    parallelStrands k n (stack k _ (fun _ => Or.inl rfl) a b) =
      stack k _ (fun _ => Or.inl rfl) (parallelStrands k n a) (parallelStrands k n b) :=
  parallelStrands_mul n a b

/-- On two parallels a chord above another goes to the square of the sum of the four chords, so
that the terms have their legs along each parallel in the order that they had on the strand. -/
theorem parallelStrands_chord_sq_two :
    parallelStrands k 2 (stack k _ (fun _ => Or.inl rfl)
        (of k (fun _ : Unit => SiteKind.interval) (strandChord () ()))
        (of k (fun _ : Unit => SiteKind.interval) (strandChord () ()))) =
      stack k _ (fun _ => Or.inl rfl)
        (∑ a : Fin 2, ∑ b : Fin 2, of k (fun _ : Fin 2 => SiteKind.interval) (strandChord a b))
        (∑ a : Fin 2, ∑ b : Fin 2, of k (fun _ : Fin 2 => SiteKind.interval) (strandChord a b)) := by
  rw [parallelStrands_stack, parallelStrands_chord]

/-- The degree is kept. -/
theorem parallelStrands_degree (n d : ℕ)
    {x : TangleSpace k (fun _ : Unit => SiteKind.interval)}
    (hx : x ∈ TangleSpace.degreePart k (fun _ : Unit => SiteKind.interval) d) :
    parallelStrands k n x ∈ TangleSpace.degreePart k (fun _ : Fin n => SiteKind.interval) d :=
  parallelStrands_mem_degreePart k n hx

end ParallelStrandsSanity

end Jacobi

end
