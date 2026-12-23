/-
Framings of the switch squares stay framings along segments of paths.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.LocallyFramed
import Canon.InstantonFloer.Closed.Proofs.Cylinder.SegmentTerms
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPath

/-!
# Framings along segments of paths

The segment between two paths with the same ends consists of paths with these ends, and the lifts
of their Hessians depend continuously on its parameter.  So a framing of a switch operator of one
of them frames continuously those of the nearby ones.

## Main results

* `FarTopology.InstantonClosed.exists_isContinuousFraming_segment`: framings stay framings.
-/

open Set Topology InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open scoped Manifold ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {α β : Form M} {A B : ℝ → Form M}

/-- **Framings stay framings along segments.**  Between two paths with the ends of trajectories,
the late one of injective Hessian, a border which frames a switch operator of the segment frames
continuously those of the nearby parameters and centres. -/
theorem exists_isContinuousFraming_segment (hA : IsEndPath e α β A) (hB : IsEndPath e α β B)
    (hα : IsConnection α) (hβ : IsConnection β)
    (hinj : Function.Injective (hessianEnd P π hβ)) (σ : ℝ) (p : ℝ × ℝ)
    {g : Border (PairPath M) (PairPath M)}
    (hg : g.IsFraming (switchOperator (fun t => hessian P π ((1 - σ) • A t + σ • B t)) p)
      (orientationSubmodule e) (orientationSubmodule e) (evalForms M)) :
    ∃ V ∈ 𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (σ, p), IsContinuousFraming
      (fun z : ℝ × ℝ × ℝ =>
        switchOperator (fun t => hessian P π ((1 - z.1) • A t + z.1 • B t)) z.2)
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) V g := by
  have hseg := fun τ => hA.segment hB hα hβ τ
  have hends := fun τ => exists_hessianEnd_sub_le_of_ends (P := P) (π := π) hα (hseg τ).1
    (hseg τ).2.1 (hseg τ).2.2.1 (hseg τ).2.2.2 hα hβ
  obtain ⟨-, h⟩ := exists_isFraming_switch (P := P) (π := π) hα
    (A := fun (τ : ℝ) t => (1 - τ) • A t + τ • B t) (fun τ => (hseg τ).1) (fun τ => (hends τ).1)
    (fun n hn => exists_segmentLifts P π hα
      (isBddPairPath_sub_of_ends hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 hα hβ hα)
      (isBddPairPath_sub_of_ends hB.1 hB.2.1 hB.2.2.1 hB.2.2.2 hα hβ hα)
      (fun τ => (hseg τ).1) hn)
    hα hβ (fun τ => (hends τ).2) hinj (σ, p)
  obtain ⟨V, hV, hgV⟩ := h g hg
  exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, hgV⟩

end FarTopology.InstantonClosed

end
