/-
A hypersurface of five-space bounded by a homology sphere of Rokhlin invariant one.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Detection.LevelBordism
import Canon.Lemmas.Manifold.Proofs.HypersurfaceSpin
import Canon.Lemmas.Manifold3.Proofs.RokhlinHomeomorph
import Canon.Lemmas.Manifold3.Proofs.RokhlinUnique

/-!
# No filling by a hypersurface of signature zero

A compact smooth hypersurface of a 5-dimensional vector space is spin.  If its boundary is a
homology sphere of Rokhlin invariant one, the signature of the part with this boundary is therefore
not zero.

## Main results

* `KirbySiebenmann.false_of_isRokhlinInvariantMod2_one`.
-/

open Module Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace KirbySiebenmann

/-- **No filling of signature zero.**  A homology sphere of Rokhlin invariant one is not the
boundary of a compact smooth hypersurface of a 5-dimensional vector space of which the part with
this boundary has signature zero. -/
theorem false_of_isRokhlinInvariantMod2_one {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (hM : Manifold3.IsRokhlinInvariantMod2 o 1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : finrank ℝ E = 5)
    {g q : E → ℝ} (hg : ContDiff ℝ ∞ g) (hq : ContDiff ℝ ∞ q)
    (hc : IsCompact {x | g x = 0 ∧ q x ≤ 0})
    (h1 : ∀ x, g x = 0 → q x ≤ 0 → fderiv ℝ g x ≠ 0)
    (h2 : ∀ x, g x = 0 → q x = 0 → LinearIndependent ℝ ![fderiv ℝ g x, fderiv ℝ q x])
    (e : {x // g x = 0 ∧ q x = 0} ≃ₜ M)
    (hsig : ∀ (W : Type) [TopologicalSpace W] [T2Space W] [CompactSpace W] [ConnectedSpace W]
      [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
      (oW : Manifold.Orientation (𝓡∂ 4) W) (f : W → {x // g x = 0 ∧ q x ≤ 0}),
      IsOpenEmbedding f → (∀ x, q (f x).1 = 0 ↔ (𝓡∂ 4).IsBoundaryPoint x) →
      (∀ y : {x // g x = 0 ∧ q x ≤ 0}, q y.1 = 0 → y ∈ range f) →
      Manifold.IsSignature 1 oW 0) : False := by
  have : ConnectedSpace M := hM.1.2.2.2.2.1
  obtain ⟨L, W, j, hW, hj, hjs, hjd, hjb, hjr, ⟨ε⟩⟩ := exists_bordism_of_levels hE hg hq hc h1 h2
    (isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous))
  have : ConnectedSpace L.carrier :=
    (ε.trans e).symm.surjective.connectedSpace (ε.trans e).symm.continuous
  obtain ⟨p₀, σ, F, τ, hσ⟩ := BordismB.exists_isBoundaryOf_of_hypersurface W (by rw [hE])
    (hjs.of_le (by simp)) hjd (hg.of_le (by simp)) (fun w => (j w).2.1)
    fun w => h1 _ (j w).2.1 (j w).2.2
  have hL : Manifold3.IsRokhlinInvariantMod2 L.orientation 1 := hM.of_homeomorph (ε.trans e)
  have h0 : Manifold3.IsRokhlinInvariantMod2 L.orientation 0 :=
    ⟨hL.1, inferInstance, p₀, σ, W.carrier, inferInstance, inferInstance, inferInstance,
      inferInstance, W.orientation, W.outEnd, F, τ, 0, inferInstance, inferInstance,
      W.contMDiff_outEnd, hσ, by simpa using hsig W.carrier W.orientation j hj hjb hjr, by simp⟩
  exact absurd ((Manifold3.existsUnique_isRokhlinInvariantMod2 L.orientation hL.1).unique hL h0)
    (by decide)

end KirbySiebenmann
