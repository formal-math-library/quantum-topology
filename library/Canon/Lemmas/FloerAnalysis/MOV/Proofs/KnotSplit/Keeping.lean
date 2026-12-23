/-
Knot splitting sets differ by flows which keep the knot.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotSplit.Unique
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.Placed

/-!
# Knot splitting sets in terms of flows keeping the knot

A flow of a field tangent to the knot keeps the knot at all times, so the moves between knot
splitting sets are moves keeping its range.

## Main results

* `FloerAnalysis.KnotSplit.IsKnotMovable.isFlowMovableKeeping`: the comparison of the moves.
* `FloerAnalysis.IsKnotHeight.isFlowMovableKeeping_of_isKnotSplittingSet`: uniqueness.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff

namespace FloerAnalysis.KnotSplit

variable {M : ClosedOrientedManifold 3} {K : Circle → M.carrier}

/-- Moves by tangent flows keep the range of the knot. -/
theorem IsKnotMovable.isFlowMovableKeeping (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K)
    {U V : Set M.carrier} (h : IsKnotMovable K U V) :
    MOV.IsFlowMovableKeeping (range K) U V :=
  Relation.ReflTransGen.mono (fun _ _ ⟨ψ, Y, hY, hT, _, _, hψ, e⟩ =>
    ⟨ψ, Y, hY, hψ, fun t => Subset.antisymm
      (by rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩; exact flow_mem_range_knot hK hY hψ hT t z)
      (by
        rintro _ ⟨z, rfl⟩
        exact ⟨ψ (-t) (K z), flow_mem_range_knot hK hY hψ hT (-t) z, hψ.apply_neg _ _⟩),
      e⟩) _ _ h

/-- Any two knot splitting sets of an adapted Morse function differ by flows keeping the knot. -/
theorem _root_.FloerAnalysis.IsKnotHeight.isFlowMovableKeeping_of_isKnotSplittingSet
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) {f : M.carrier → ℝ}
    (hf : IsKnotHeight K f) (hm : IsMorseFunction (𝓡 3) f) {U V : Set M.carrier}
    (hU : IsKnotSplittingSet K f U) (hV : IsKnotSplittingSet K f V) :
    MOV.IsFlowMovableKeeping (range K) U V :=
  (hf.isKnotMovable_of_isKnotSplittingSet hK hm hU hV).isFlowMovableKeeping hK

end FloerAnalysis.KnotSplit

end
