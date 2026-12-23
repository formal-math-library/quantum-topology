/-
Disjoint copies of structured bordisms.
-/
import Canon.Lemmas.Bordism.Higher.StrShift
import Canon.Lemmas.Bordism.Higher.StrStabilize

/-!
# Disjoint copies of structured bordisms

The value at `⟨m⟩` of the `Γ`-object of structured bordisms consists of tuples of *disjoint*
bordisms.  This loses none of them: structured bordisms with common intervals, which may meet or
coincide, become disjoint when each is moved to a height of its own in a new direction of the
ambient space.  This is how Calaque and Scheimbauer begin the proof of Proposition 7.2.

## Main results

* `Checks.EmbeddedBordisms.exists_tuple_shift`: the copies form a tuple.
-/

open Bundle CategoryTheory HigherBord Opposite

namespace Checks.EmbeddedBordisms

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n d m : ℕ} {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- Structured bordisms `q β` with common intervals have disjoint copies: the copy of `q β` lies at
the height `β` in a new first coordinate, with the same map to `X` and the same isomorphisms. -/
theorem exists_tuple_shift (I : ∀ i : Fin d, IntSimplex (K.unop i).len L.unop.len)
    (q : Fin m → ((PBordStr F E n d).obj K).obj L) (hq : ∀ β, (q β).1.1 = I) :
    ∃ p : (((PBordStrGamma F E n d).obj m).obj K).obj L,
      p.1.1 = I ∧ ∀ β : Fin m, p.1.2 β = GraphInf.shift ((β : ℕ) : ℝ) '' (q β).1.2 := by
  choose r σ hI hG using fun β => (q β).2
  choose τ hτI hτG using fun β => ((σ β).shift ((β : ℕ) : ℝ)).exists_graphInf_eq
    (Finset.le_sup (f := fun β => r β + 1) (Finset.mem_univ β))
  refine ⟨⟨(I, fun β => GraphInf.shift ((β : ℕ) : ℝ) '' (q β).1.2), ⟨_, fun β => ⟨τ β, ?_, ?_⟩⟩,
    fun β β' h => Set.disjoint_left.2 ?_⟩, rfl, fun _ => rfl⟩
  · exact (hτI β).trans ((hI β).trans (hq β))
  · rw [hτG, StrSimplex.graphInf_shift, hG]
  · rintro _ ⟨_, ⟨z, -, rfl⟩, rfl⟩ ⟨_, ⟨z', -, rfl⟩, hz⟩
    exact h (Fin.ext (Nat.cast_injective (R := ℝ) (congrFun (congrArg Prod.fst hz) 0).symm))

end Checks.EmbeddedBordisms
