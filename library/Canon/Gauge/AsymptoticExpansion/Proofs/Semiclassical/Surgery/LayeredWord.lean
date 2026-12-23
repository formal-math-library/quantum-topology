/-
Every closed oriented 3-manifold is surgery on the layered link of a word of twists.
-/
import Canon.Bridge.Proofs.Surface.ClosedModel
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.Layer
import Canon.Other.Proofs.Manifold.Surgery.Presentation.Proofs.LickorishWallace
import Canon.Other.Proofs.QuantumInvariant.WRT.Manifold

/-!
# Twist words of a manifold

Every closed connected oriented 3-manifold, over any model and in any universe, is presented by
the framed link of a word of twists along positive bands with non-separating cores on a standard
surface in space, the cores at increasing levels of the collar.

## Main results

* `ConjectureProofs.Semiclassical.exists_layeredWord`
-/

noncomputable section

open scoped Manifold ContDiff

namespace ConjectureProofs.Semiclassical

open Canon

/-- A closed connected oriented manifold of the other part of the library is presented by a layered link. -/
theorem exists_layeredWord_closedOrientedManifold (T : ClosedOrientedManifold 3)
    [ConnectedSpace T.carrier] :
    ∃ (g : ℕ) (s : LayeredSetting g) (w : List (SignedBand s.surface.carrier)),
      s.IsGoodWord w ∧ T.IsPresentedBy (s.collar.layeredLink w) := by
  obtain ⟨L, N, hN, hTN⟩ := lickorish_wallace_proved T
  obtain ⟨g, s, w, hw, hiso⟩ := exists_isGoodWord_isIsotopicUnoriented L
  exact ⟨g, s, w, hw, N, hN.of_isIsotopicUnoriented hiso.symm, hTN.symm⟩

/-- Every closed connected oriented 3-manifold is diffeomorphic, preserving orientation, to a
manifold presented by the layered link of a good word of twists. -/
theorem exists_layeredWord {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (g : ℕ) (s : LayeredSetting g) (w : List (SignedBand s.surface.carrier))
      (T : ClosedOrientedManifold 3) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ T.carrier),
      o.Preserves (Manifold.Orientation.ofOther T.orientation) Φ ∧
        T.IsPresentedBy (s.collar.layeredLink w) ∧ s.IsGoodWord w := by
  obtain ⟨T, Φ, hΦ⟩ := o.exists_closedOrientedManifold_other finrank_euclideanSpace_fin
  have : ConnectedSpace T.carrier := Φ.surjective.connectedSpace Φ.continuous
  obtain ⟨g, s, w, hw, hT⟩ := exists_layeredWord_closedOrientedManifold T
  exact ⟨g, s, w, T, Φ, hΦ, hT, hw⟩

end ConjectureProofs.Semiclassical

end
