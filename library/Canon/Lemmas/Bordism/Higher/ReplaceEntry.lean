import Canon.Lemmas.Bordism.Higher.StrStabilize

/-!
# Another structure on an entry of a tuple

Whether structured bordisms form a tuple depends on their points alone, so an entry can be replaced
by a bordism with the same points and another structure.

## Main results

* `HigherBord.StableStrTuple.exists_replace`: the statement.
-/

open Bundle

namespace HigherBord.StableStrTuple

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n d m l : ℕ} {k : Fin d → ℕ}

/-- An entry of a tuple of structured bordisms can be replaced by a bordism with the same points. -/
theorem exists_replace (z : StableStrTuple F E n d m k l) (β : Fin m)
    (p : StableStrTuple F E n d 1 k l) (hI : p.1.1 = z.1.1)
    (hs : GraphInf.support F E (p.1.2 0) = GraphInf.support F E (z.1.2 β)) :
    ∃ z' : StableStrTuple F E n d m k l, z'.1 = (z.1.1, Function.update z.1.2 β (p.1.2 0)) := by
  obtain ⟨⟨r, hr⟩, hz⟩ := z.2
  obtain ⟨r', hr'⟩ := p.2.1
  refine ⟨⟨(z.1.1, Function.update z.1.2 β (p.1.2 0)), ⟨max r r', fun β' => ?_⟩, ?_⟩, rfl⟩
  · obtain rfl | h := eq_or_ne β' β
    · obtain ⟨σ, hσ, hG⟩ := hr' 0
      obtain ⟨τ, hτ, hG'⟩ := σ.exists_graphInf_eq (le_max_right r r')
      exact ⟨τ, hτ.trans (hσ.trans hI),
        hG'.trans (hG.trans (Function.update_self β' (p.1.2 0) z.1.2).symm)⟩
    · obtain ⟨σ, hσ, hG⟩ := hr β'
      obtain ⟨τ, hτ, hG'⟩ := σ.exists_graphInf_eq (le_max_left r r')
      exact ⟨τ, hτ.trans hσ,
        hG'.trans (hG.trans (Function.update_of_ne h (p.1.2 0) z.1.2).symm)⟩
  · have h : (fun β' => GraphInf.support F E (Function.update z.1.2 β (p.1.2 0) β')) =
        fun β' => GraphInf.support F E (z.1.2 β') := funext fun β' => by
      obtain rfl | h := eq_or_ne β' β
      · rw [Function.update_self, hs]
      · rw [Function.update_of_ne h]
    exact h ▸ hz

end HigherBord.StableStrTuple
