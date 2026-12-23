/-
A cycle of top degree of the hat complex is a cycle of the link minus complex.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.FloerAnalysis.LINK.HatEntries
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.LoopIndex
import Canon.Lemmas.FloerAnalysis.LINK.Triangle.Quadruple
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.TopDegree

/-!
# Cycles of top degree for any number of pairs

From a generator of greatest Maslov degree an entry of the link minus differential has no
variable.  So the top generator of the quadruple of a handleslide or a short step, a cycle of the
hat complex, is a cycle of the minus complex with the basepoints numbered.

## Main results

* `FloerAnalysis.Link.minusDifferential_eq_zero_of_isTopOfDegree`: the cycle.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

/-- **A minus cycle.**  With periodic classes of all jumps at `θ` of top degree, `θ` is a cycle of
the minus complex of its pair at the numbered basepoints when it is one of the hat complex. -/
theorem minusDifferential_eq_zero_of_isTopOfDegree {Q : MultiDiagram 4} {k : ℕ}
    {w : Fin k → Q.Surface} (hinj : Function.Injective w) (hrange : range w = range Q.w)
    {θ : Q.Generator 1 2} (hθ : HS.HasPrescribedJumps Q θ)
    (htop : MinusMoves.IsTopOfDegree Q θ)
    {J : ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
    (hhat : (Q.pair 1 2 (by decide)).hatDifferential J (Finsupp.single θ 1) = 0) :
    minusDifferential (range ∘ Q.curve 1) (range ∘ Q.curve 2) w J (Finsupp.single θ 1) = 0 := by
  have : Finite ↥(torus (range ∘ Q.curve 1) ∩ torus (range ∘ Q.curve 2)) :=
    (Q.pair 1 2 (by decide)).finite_generator
  obtain ⟨M, hM, hMθ⟩ := exists_grading_of_isTopOfDegree hθ htop
  obtain ⟨σ, hσ⟩ := Transport.exists_equiv_of_range_eq hinj Q.w_injective hrange
  refine minusDifferential_eq_zero_of_top (fun x y φ μ nw hμ hn => ?_) hMθ ?_
  · rw [hM x y φ μ (nw ∘ σ) hμ fun i => (hσ i).symm ▸ hn (σ i), maslovDifference,
      maslovDifference, ← σ.sum_comp nw]
    rfl
  · rw [hatFloerDifferential_congr_range hrange]
    exact hhat

end FloerAnalysis.Link

end
