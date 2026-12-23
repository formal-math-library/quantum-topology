/-
The lower handlebody of a diagram as a side of the manifold.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Transport
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.Placed
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.CompatibleFieldExists
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign

/-!
# The lower handlebody of a diagram is a side

The flow of a complex diagram lives on a diffeomorphic manifold.  The diffeomorphism carries it to
a flow of the manifold itself, whose low side is the inner part of the lower handlebody; if it
reverses the orientation, so does the middle surface.

## Main results

* `FloerAnalysis.MOV.isSide_image_lowSide`: diffeomorphisms carry low sides to sides.
* `FloerAnalysis.SpinClass.isSide_interior_of_diagram`: the inner part of the lower handlebody.
-/

open Set Function Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

open Canon

/-- **Diffeomorphisms carry low sides to sides**, whether they preserve the orientation or not. -/
theorem isSide_image_lowSide {N M : ClosedOrientedManifold 3} [PreconnectedSpace N.carrier]
    {H : HeegaardFlow N} (m : H.MiddleSurface) (Φ : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier) :
    IsSide (Φ '' m.lowSide) := by
  rcases (_root_.Manifold.Orientation.ofOther N.orientation).preserves_or_neg_of_diffeomorph
    (_root_.Manifold.Orientation.ofOther M.orientation) Φ with h | h
  · have hΦ := (_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).1 h
    exact ⟨SplittingNode.map ⟨H, m⟩ Φ hΦ, SplittingNode.lowSide_map ⟨H, m⟩ hΦ ▸ .refl⟩
  · have hΦ : IsOrientationPreserving N.orientation M.reverse.orientation Φ :=
      (_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).1 h
    let n : SplittingNode M.reverse := SplittingNode.map ⟨H, m⟩ Φ hΦ
    let m' : HeegaardFlow.MiddleSurface (H.map Φ : HeegaardFlow M) :=
      { surface := m.surface.reverse
        collar := n.middle.collar
        connectedSpace := m.connectedSpace
        isLocalDiffeomorph := n.middle.isLocalDiffeomorph
        injective := n.middle.injective
        range_eq := n.middle.range_eq
        flow_collar := n.middle.flow_collar
        preservesOrientation := fun z => by
          have h := preservesOrientation_neg_iff.2 (n.middle.preservesOrientation z)
          rw [← prodOrientation_neg_left] at h
          exact (neg_neg (M.orientation.orient (Φ (m.collar z)))) ▸ h }
    exact ⟨⟨_, m'⟩, (show Φ '' m.lowSide = m'.lowSide from
      (SplittingNode.lowSide_map ⟨H, m⟩ hΦ).symm) ▸ .refl⟩

end FloerAnalysis.MOV

namespace FloerAnalysis.SpinClass

open Canon HeegaardFloer

/-- **The inner part of the lower handlebody of a complex diagram is a side.** -/
theorem isSide_interior_of_diagram {M : ClosedOrientedManifold 3} {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ} {H₁ H₂ : Set M.carrier}
    {lo up : Fin (g + 1 - 1) → Circle → S} {z : Fin 1 → M.carrier} {emb : S → M.carrier}
    (hdia : IsComplexHeegaardDiagram (_root_.Manifold.Orientation.ofOther M.orientation) g 1 H₁ H₂
      (fun i => emb ∘ lo i) (fun i => emb ∘ up i) z emb) :
    MOV.IsSide (interior H₁) := by
  have h := hdia.complexStructure.isHeegaardSplitting
  obtain ⟨N, H, m, Φ, -, -, -, -, -, hΦ, -⟩ := exists_heegaardFlow hdia
  have := h.connectedSpace
  have : ConnectedSpace N.carrier :=
    Φ.symm.surjective.connectedSpace Φ.symm.continuous
  have hr := Bridge.reverse_sideBelow_zero m
  rw [neg_zero] at hr
  rw [MOV.interior_fst_eq h, ← hΦ, hr, ← image_compl_eq (f := ⇑Φ) Φ.bijective, compl_compl]
  exact MOV.isSide_image_lowSide m Φ

end FloerAnalysis.SpinClass
