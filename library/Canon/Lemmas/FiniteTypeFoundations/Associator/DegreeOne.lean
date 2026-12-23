import Canon.Lemmas.StrandChord.AssociatorPull
import Canon.Lemmas.StrandChord.ChordSum
import Canon.Lemmas.StrandChord.DegreeOne

/-!
# An associator has no term of degree one

Deleting a strand of an associator gives `1`, and a term of degree one is determined by its
images under these deletions.

## Main results

* `FiniteTypeFoundations.component_one_of_isAssociator`.
-/

namespace FiniteTypeFoundations

open StrandChord StrandChord.Diagram

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **An associator has no term of degree one**: every chord on three strands misses one of
them. -/
theorem component_one_of_isAssociator {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0 := by
  let omit' : Fin 3 → Fin 3 → Option (Fin 3) := fun j b => if b = j then none else some b
  let only : Fin 3 → Fin 3 → Option (Fin 3) := fun j b => if b = j then some b else none
  have key : ∀ x ∈ ChordAlgebra.degreePart R (Fin 3) 1,
      (∑ j, ChordAlgebra.pull R (omit' j) x) - ∑ j, ChordAlgebra.pull R (only j) x = x := by
    intro x hx
    rw [ChordAlgebra.degreePart_one_fin_three] at hx
    induction hx using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨k, rfl⟩ := hm
      fin_cases k <;> simp +decide [ChordAlgebra.chordsThree, omit', only, Fin.sum_univ_three,
        ChordAlgebra.pull_of_chord, ChordAlgebra.pull_of_chord_self, Finset.sum_filter]
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [map_add, Finset.sum_add_distrib]
      rw [add_sub_add_comm, ha, hb]
    | smul r a _ ha => simp only [map_smul, ← Finset.smul_sum, ← smul_sub, ha]
  have h0 : ∀ (f : Fin 3 → Option (Fin 3)) (j : Fin 3), (∀ c, f c ≠ some j) →
      ChordAlgebra.pull R f (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ) = 0 :=
    fun f j hj => by
      rw [← CompletedChordAlgebra.component_pull, h.pull_eq_one f j hj,
        GradedCompletion.component_one, if_neg one_ne_zero]
  rw [← key _ (GradedCompletion.component_mem 1 Φ),
    Finset.sum_eq_zero fun j _ => h0 _ j fun c => by simp [omit'],
    Finset.sum_eq_zero fun j _ => h0 _ (j + 1) fun c => by revert j c; decide, sub_zero]

end FiniteTypeFoundations
