/-
The other side of a surface in the reversed manifold.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SameSideDiagrams

/-!
# The other side

Outside the closure of a side lies a side of the manifold with the reversed orientation: the node
is reversed, and the flows are the same.

## Main results

* `FloerAnalysis.MOV.IsSide.reverse`: the other side, its closure and its frontier.
-/

noncomputable section

open Set Canon
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

variable {M : ClosedOrientedManifold 3}

/-- **The other side.**  The exterior of a side is a side in the reversed manifold, with the
complement of the side as closure and the same frontier. -/
theorem IsSide.reverse {U : Set M.carrier} (h : IsSide U) :
    IsSide (M := M.reverse) (closure U)ᶜ ∧ closure (closure U)ᶜ = Uᶜ ∧
      frontier (closure U)ᶜ = frontier U := by
  obtain ⟨N, hN⟩ := h
  suffices IsFlowMovable 3 (M := M.carrier) N.middle.reverse.lowSide (closure U)ᶜ ∧
      closure (closure U)ᶜ = Uᶜ ∧ frontier (closure U)ᶜ = frontier U from
    ⟨⟨⟨N.flow.reverse, N.middle.reverse⟩, this.1⟩, this.2⟩
  induction hN with
  | refl =>
    refine ⟨?_, closure_compl_closure_lowSide N, ?_⟩
    · rw [N.middle.lowSide_reverse]
      exact .refl
    · rw [_root_.frontier_compl, frontier_closure_lowSide N]
  | @tail A B _ hAB ih =>
    obtain ⟨ψ, Y, hY, hψ, rfl⟩ := hAB
    set φ := (hψ.timeDiffeo 1).toHomeomorph
    have himg : (φ '' (closure A)ᶜ) = (closure (φ '' A))ᶜ := by
      rw [φ.image_compl, φ.image_closure]
    refine ⟨ih.1.tail ⟨ψ, Y, hY, hψ, himg⟩, ?_, ?_⟩
    · show closure (closure (φ '' A))ᶜ = (φ '' A)ᶜ
      rw [← himg, ← φ.image_closure, ih.2.1, φ.image_compl]
    · show frontier (closure (φ '' A))ᶜ = frontier (φ '' A)
      rw [← himg, ← φ.image_frontier, ih.2.2, φ.image_frontier]

end FloerAnalysis.MOV

end
