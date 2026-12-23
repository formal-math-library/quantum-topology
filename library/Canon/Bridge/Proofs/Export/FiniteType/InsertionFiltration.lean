import Canon.Bridge.Proofs.Export.FiniteType.MatchingPresented
import Canon.Bridge.Proofs.Manifold3.YFiltration.Straight
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.InsertionFiltration
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Normal.Span
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitWeight

/-!
# The filtration by Y-graphs through presented insertions

The filtration by Y-graphs of this library is spanned by alternating sums over inserted conjugates
of the Borromean braid, and modulo the next step by the sums of the matchings of its slots.

## Main results

* `Export.map_yFiltration_eq_span_presentedInsertionSums`: the span.
* `Export.map_yFiltration_eq_span_matchings_sup`: the spanning of the graded pieces.
-/

noncomputable section

namespace Export

open Canon Canon.BraidGroup

/-- Insertions respect the weight. -/
theorem insertion_respectsWeight : RespectsWeight :=
  respectsWeight YGraphModel.insertionBrackets_subset_yGraphFiltration

/-- The step `d` of the filtration is the span of the presented sums over `d` insertions. -/
theorem map_yFiltration_eq_span_presentedInsertionSums (d : ℕ) :
    (Manifold3.yFiltration ℚ d).map
        (Finsupp.lmapDomain ℚ ℚ Manifold3.HomologySphereClass.otherEquiv) =
      Submodule.span ℚ (presentedInsertionSums d) := by
  rw [Clasper.map_yFiltration_eq, ← span_insertionBrackets_eq]
  exact le_antisymm (yGraphFiltration_le_span_insertionBrackets d)
    (Submodule.span_le.2 (YGraphModel.insertionBrackets_subset_yGraphFiltration d))

/-- The configurations of matchings lie in the step of their number of boxes. -/
theorem matchingBracket_mem_yGraphFiltration {n : ℕ} (τ : Equiv.Perm (Fin n × Fin 3)) :
    matchingBracket τ ∈ yGraphFiltration ℚ n := by
  rw [matchingBracket, slotBracket]
  refine insertion_respectsWeight _ _ _ n _ ?_
  let l := List.ofFn fun i : Fin n => (1, tripleBox
    (Fintype.equivFin (SlotLabel n (Fin 0)) (Sum.inr (i, 0)))
    (Fintype.equivFin _ (Sum.inr (i, 1))) (Fintype.equivFin _ (Sum.inr (i, 2))))
  have h := augmentationProd_mem (R := ℚ) (N := pureSeries _) l (fun p hp => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
    exact tripleBox_mem _ _ _) (w := n) (by simp [l, List.map_ofFn, Function.comp_def])
  simpa [l, List.map_ofFn, Function.comp_def] using h

/-- A step is the sum of the configurations of the matchings and the next step, for any choice
congruent to signed configurations. -/
theorem map_yFiltration_eq_span_matchings_sup {n : ℕ}
    {b : Equiv.Perm (Fin n × Fin 3) → HomologySphereClass →₀ ℚ}
    (hb : ∀ τ ∈ slotMatchings n,
      (Submodule.Quotient.mk (b τ) : YGraphQuotient n) = (-1 : ℚ) ^ n • matchingValue τ) :
    (Manifold3.yFiltration ℚ n).map
        (Finsupp.lmapDomain ℚ ℚ Manifold3.HomologySphereClass.otherEquiv) =
      Submodule.span ℚ (b '' slotMatchings n) ⊔ yGraphFiltration ℚ (n + 1) := by
  rw [Clasper.map_yFiltration_eq, ← span_matchingBracket_sup hb]
  exact le_antisymm (yGraphFiltration_le_span_matchingBracket insertion_respectsWeight
      (yGraphFiltration_le_span_insertionBrackets n))
    (sup_le (Submodule.span_le.2 fun _ ⟨τ, _, e⟩ => e ▸ matchingBracket_mem_yGraphFiltration τ)
      (antitone_yGraphFiltration n.le_succ))

end Export
