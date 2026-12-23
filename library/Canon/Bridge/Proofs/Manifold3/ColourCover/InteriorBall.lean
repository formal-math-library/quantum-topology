/-
The interior of the chambers is space.
-/
import Canon.Bridge.Proofs.Manifold3.CoverPushBall
import Canon.Lemmas.Manifold3.ColourCover.Chambers.Interior

/-!
# The interior of the chambers is space

Given absorption, the chambers of a pattern on an irreducible orientable manifold with boundary
have, over the interior of the colour cover, a copy of 3-space: the points over the interior of
the manifold in the simply connected cover are one.

## Main results

* `Manifold3.ColourPattern.nonempty_homeomorph_interior_chambers`
-/

noncomputable section

open Set Topology TopManifold

namespace Manifold3.ColourPattern

/-- **The interior of the chambers is space.** -/
theorem nonempty_homeomorph_interior_chambers {N W : Type} [TopologicalSpace N]
    [TopologicalSpace W] [CompactSpace N] [ConnectedSpace N] [T2Space W] [SimplyConnectedSpace W]
    [LocallyPathConnectedSpace W] {P : ColourPattern N} {p : W → N}
    (hN : IsTopologicalManifold 3 N) (hor : Canon.IsOrientableManifold 3 N)
    (hirr : IsIrreducible N) (hbd : (boundary 3 N).Nonempty) (hp : IsCoveringMap p)
    (hps : Function.Surjective p) (hcol : ∀ b, ∃ f, P.colour f = b)
    (habs : ∀ K : Set N, IsCompact K → Disjoint K (boundary 3 N) →
      ∃ T : ↥(boundary 3 N)ᶜ ≃ₜ ↥(P.rootCover p ⁻¹' (boundary 3 P.Cover)ᶜ),
        ∀ w (h : p w ∉ boundary 3 N), p w ∈ K →
          (T ⟨p w, h⟩).1 = P.toRoot p (P.chamber p 1 w)) :
    Nonempty (EuclideanSpace ℝ (Fin 3) ≃ₜ ↥(P.toCover p ⁻¹' (boundary 3 P.Cover)ᶜ)) := by
  obtain ⟨e⟩ := nonempty_homeomorph_preimage_compl_boundary hN hor hirr hbd hp hps
  obtain ⟨e'⟩ := nonempty_homeomorph_interior hN hp hps hcol habs
  exact ⟨e.trans e'⟩

end Manifold3.ColourPattern

end
