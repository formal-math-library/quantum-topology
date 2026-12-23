/-
The isolated flows of the children of a cut make one of the cut.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Union
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Children

/-!
# The flow of a whole cut

The children of a cut of one width are finitely many disjoint sides next to which their height is
that of the cut, and each component is a child whose function on the edge is a multiple of that of
the cut.  So isolated flows of all children give one of the cut.

## Main results

* `Canon.Sutured.HasIsolatedFlow.cut`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {o : Manifold.Orientation (𝓡 3) N}

/-- **The flow of a cut.** If every child of a sheet for an admissible width has an isolated flow,
so has the whole cut. -/
theorem HasIsolatedFlow.cut {P : Piece N} {φ : N → ℂ} {ε : ℝ} (hφ : P.IsSheet φ)
    (hε : P.IsAdmissibleWidth φ ε)
    (H : ∀ P', P.IsChildOfWidth φ ε P' → HasIsolatedFlow o P'.height P'.sign) :
    HasIsolatedFlow o (P.cutHeight φ ε) (P.cutSign φ) := by
  obtain ⟨m, Q, hQ, hd, hU⟩ := hφ.exists_children hε
  choose z hz using fun i => (Q i).isConnected.nonempty
  choose R hR hside C hC hsign using fun i =>
    hφ.exists_isChildOfWidth_scaled hε ((hQ i).cutHeight_nonneg (hz i))
  have hsides : ∀ i, (R i).side = (Q i).side := fun i => by
    obtain ⟨-, ⟨a, -, ha⟩, -⟩ := hQ i
    rw [hside, ha, connectedComponentIn_eq (ha.le (hz i))]
  refine hasIsolatedFlow_of_disjoint (H := fun i => (R i).height) (C := C)
    (hε.2 ε ⟨hε.1, le_rfl⟩).1.contMDiff.continuous
    ((Piece.contMDiff_cutSign hφ.contMDiff).mdifferentiable (by simp))
    (fun i => (R i).isCompactSide.isCompact.isClosed)
    (fun i j hij => show Disjoint (R i).side (R j).side by
      rw [hsides, hsides]
      exact hd hij)
    (hU.symm.trans (iUnion_congr fun i => (hsides i).symm))
    (fun i x hx => ?_) hC fun i => hsign i ▸ H (R i) (hR i)
  obtain ⟨-, -, ⟨U, hUo, hRU, heq⟩, -⟩ := hR i
  exact heq.eventuallyEq_of_mem (hUo.mem_nhds (hRU hx))

end Canon.Sutured

end
