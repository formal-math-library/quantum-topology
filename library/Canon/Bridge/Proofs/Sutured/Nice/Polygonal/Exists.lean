/-
Fingers lead from a crossed stage to a polygonal one.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Polygonal.Step
import Mathlib.Order.WellFounded

/-!
# A polygonal stage

While some region off the boundary of a crossed stage is not a disc two fingers improve the graph
of its two families, and improvements end.  So isotopies that lead from stage to stage lead to a
polygonal stage.

## Main results

* `Sutured.Nice.Stage.exists_isPolygonal`.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Sutured.Nice.Stage

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {F : Frame M} {Q : DecomposingSurface γ → Prop}

/-- **A polygonal stage.**  From a crossed stage isotopies of the families lead to a polygonal
one, if they lead from stage to stage. -/
theorem exists_isPolygonal (hmove : HasIsotopies F Q) (s : Stage F Q) (hs : s.IsCrossed) :
    ∃ s' : Stage F Q, s'.IsPolygonal := by
  rcases isEmpty_or_nonempty F.Closed with h | ⟨⟨x₀⟩⟩
  · exact ⟨s, hs, fun q => h.elim q⟩
  have : LocallyPathConnectedSpace F.Closed :=
    Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡 2)
  have : Nonempty F.Closed := ⟨x₀⟩
  have : ConnectedSpace F.Closed := { toNonempty := ⟨x₀⟩ }
  have : PathConnectedSpace F.Closed := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : Group.FG (FundamentalGroup F.Closed x₀) :=
    Canon.fundamentalGroup_fg_of_isCompact (𝓡 2) x₀
  revert hs
  refine (InvImage.wf (fun s : Stage F Q => s.fine.union false ∪ s.fine.union true)
    (wellFounded_improves x₀)).induction (C := fun s => s.IsCrossed → ∃ s' : Stage F Q,
      s'.IsPolygonal) s fun s ih hs => ?_
  by_cases hdisc : ∀ q ∈ s.fine.off, closure (s.fine.regionOf q) ⊆ F.surface →
      Nonempty (s.fine.regionOf q ≃ₜ ball (0 : ℂ) 1)
  · exact ⟨s, hs, hdisc⟩
  push Not at hdisc
  obtain ⟨q, hq, hsub, hq'⟩ := hdisc
  obtain ⟨s', hs', himp⟩ := exists_improved hmove hs hq hsub hq' x₀
  exact ih s' himp hs'

end Sutured.Nice.Stage
