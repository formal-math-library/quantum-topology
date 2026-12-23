/-
Chains of moves in a disc without crossings give flat maps of product shape.
-/
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.Soundness

/-!
# Shapes of chains of moves

A chain of moves inside a disc that has no crossing in it gives a flat map whose piece, seen
through an isotopy that carries the drawings of links along, is the product over the segments in
the disc.

## Main results

* `FloerLinks.InnerMoves.InnerChain.exists_isShaped`: the statement.
-/

open Set GlFoam FoamCat
open scoped Manifold

noncomputable section

namespace FloerLinks.InnerMoves

open FlatMap SameLink TraceMatching

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- **A chain of moves in a disc without crossings gives a flat map of product shape**, with the
class of traces that follow the chain. -/
theorem InnerChain.exists_isShaped {U : Set (ℝ × ℝ)} {D D' : DrawnDiagram}
    {s : ℝ × ℝ → ℝ × ℝ} (h : InnerChain U D.numCrossings D D' s)
    (hA : AgreeOutside D D U D.numCrossings) (hrim : TouchesRimAtEnds D U) (N : ℕ) :
    ∃ (ω : PlaneIsotopy) (T : LocalTerm N) (f F : GradedChainMap N D D' 0)
      (σ : Fin D.numCrossings ≃ Fin D'.numCrossings),
      IsFlatMap U T f ∧ IsTraceMap ω σ F ∧
      FoamKom.homMk (X := (⟨D⟩ : FoamKom N)) (Y := ⟨D'⟩) f =
        FoamKom.homMk (X := (⟨D⟩ : FoamKom N)) (Y := ⟨D'⟩) F ∧
      (∀ x ∉ interior U, ω.toFun 1 x = x) ∧
      ω.toFun 1 '' discSupport D U = discSupport D' U ∧
      IsShaped (Homeomorph.refl _) (ω.toFun 1).symm (rimPoints D U) T
        (discSupport D U ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
        {k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}, Draws D L k → Draws D' L ((ω.toFun 1).symm.trans k)) ∧
      ∀ x ∈ plainSupport D, JoinedIn (freeSupport D') (ω.toFun 1 x) (s x) := by
  obtain ⟨-, -, -, ω, ⟨f, F, σ, -, hF, hfF, hp⟩, hjoin⟩ := h.exists_isTraced hA hrim N
  obtain ⟨hfix, himg, hdraw, T, hT, hshape⟩ := hp rfl
  exact ⟨ω, T, f, F, σ, hT, hF, hfF, hfix, himg, hshape, fun hk => hdraw hk, hjoin⟩

end FloerLinks.InnerMoves

end
