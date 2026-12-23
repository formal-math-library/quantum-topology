/-
The open side of a piece is path connected.
-/
import Canon.KnotFloer.Proofs.Fibred.GermCollar

/-!
# The open side of a piece

## Main results

* `FarFloer.FibredDetection.isPathConnected_openSide`: the open side is path connected, since the
  piece is connected and can be pushed off its edge
-/

noncomputable section

open Set Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]

/-- The open side of a piece is path connected. -/
theorem isPathConnected_openSide (P : Piece N) : IsPathConnected {x | 0 < P.height x} := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have ho : IsOpen {x | 0 < P.height x} :=
    isOpen_lt continuous_const P.isCompactSide.contMDiff.continuous
  obtain ⟨Φ, hΦ, hΦ0, -, hkeep, hpush, -⟩ := exists_push_side P zero_lt_one
  have hC : IsPreconnected ((fun x => Φ (1, x)) '' P.side) :=
    P.isConnected.isPreconnected.image _ (hΦ.comp (by fun_prop) fun x hx => ⟨mem_univ _, hx⟩)
  obtain ⟨o, ho'⟩ := P.isConnected.nonempty
  refine ho.isConnected_iff_isPathConnected.1 ⟨⟨_, hpush o ho'⟩,
    isPreconnected_of_forall (Φ (1, o)) fun x hx => ?_⟩
  have hxs : x ∈ P.side := le_of_lt (show 0 < P.height x from hx)
  refine ⟨(fun x => Φ (1, x)) '' P.side ∪ range fun t : unitInterval => Φ (t, x), ?_,
    Or.inl ⟨o, ho', rfl⟩, Or.inr ⟨0, hΦ0 x hxs⟩, hC.union (Φ (1, x)) ⟨x, hxs, rfl⟩ ⟨1, rfl⟩
      (isPreconnected_range (hΦ.comp_continuous (by fun_prop) fun t => ⟨mem_univ _, hxs⟩))⟩
  rintro _ (⟨y, hy, rfl⟩ | ⟨t, rfl⟩)
  · exact hpush y hy
  · exact hkeep t x hx

end FarFloer.FibredDetection
