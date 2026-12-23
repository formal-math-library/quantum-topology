/-
Families joined by steps off the basepoints are exchanged by numbered moves.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ChainOffPoints
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.FamilyMoves

/-!
# The exchange of families of a numbered diagram

A family joined to that of a diagram by steps off the basepoints replaces it by moves which keep
the numbers, when each further point reaches its basepoint in a connected set off both families
and the other numbered points.

## Main definitions

* `FloerAnalysis.Link.LinkPointed.IsExchangeable P γ a`: the family `a` is joined to `γ` and the
  further points reach their basepoints off both.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsExchangeable.exists_chain`: the chain of the steps.
-/

open Set Function Relation
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

open INV (IsPointedFamily IsFamilyStep IsFamilyStepOff)
open HeegaardFloer.CurveFamily (Crosses)

variable {k : ℕ}

/-- The family `a` is joined to `γ` by steps off the basepoints, and for every pair a connected
set holds the further point and a basepoint, off both families and the other numbered points. -/
structure IsExchangeable (P : LinkPointed k) (γ a : Fin P.D.d → Circle → P.D.Surface) : Prop where
  /-- The steps. -/
  joined : ReflTransGen (IsFamilyStep P.D.w) γ a
  /-- The first family. -/
  left : IsPointedFamily P.D.w γ
  /-- The sets in which the further points move. -/
  connected : ∀ i, ∃ (j : Fin k) (C : Set P.D.Surface), IsPreconnected C ∧ P.z i ∈ C ∧ P.w j ∈ C ∧
    Disjoint C ((⋃ l, range (γ l)) ∪ ⋃ l, range (a l)) ∧
    C ∩ (range P.w ∪ range P.z) ⊆ {P.z i, P.w j}

variable {P : LinkPointed k} {γ a b : Fin P.D.d → Circle → P.D.Surface}

/-- The second family is pointed. -/
theorem IsExchangeable.right (h : P.IsExchangeable γ a) : IsPointedFamily P.D.w a := by
  rcases h.joined.cases_tail with he | ⟨c, -, hs⟩
  · exact he ▸ h.left
  · exact hs.2.1

/-- The steps can be made off all numbered points. -/
theorem IsExchangeable.exists_chain (h : P.IsExchangeable γ a)
    (hzw : Disjoint (range P.z) (range P.D.w)) :
    ReflTransGen (IsFamilyStepOff P.D.w (range P.z)) γ a := by
  refine BP.exists_chain_off_points
    (fun l => (h.left.isSmoothEmbedding l).isEmbedding.continuous)
    (fun l => (h.right.isSmoothEmbedding l).isEmbedding.continuous)
    (ReflTransGen.mono (fun c c' hs => ?_) _ _ h.joined)
    (fun i => disjoint_left.1 hzw ⟨i, rfl⟩) fun i => ?_
  · unfold IsFamilyStepOff
    rwa [union_empty]
  · obtain ⟨j, C, h1, h2, h3, h4, h5⟩ := h.connected i
    obtain ⟨m, hm⟩ := P.range_w ▸ mem_range_self j
    exact ⟨m, C, h1, h2, hm.symm ▸ h3, h4, by rwa [hm, ← P.range_w]⟩

end FloerAnalysis.Link.LinkPointed

end
