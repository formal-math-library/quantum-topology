/-
Lemmas only: complex structures that differ from a given one only near finitely many points.
-/
import Canon.Lemmas.BareCurves.Slice.NearSurfaces
import Canon.Lemmas.BareCurves.Slice.Structures

/-!
# Changes of complex structures near finitely many points

A compact surface has finitely many points such that each complex structure near the given one is
isomorphic, by a map near the identity, to one that differs from the given one only near these
points.

## Main result

* `BareCurves.exists_finset_forall_eventually_exists_diffeomorph`
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- **Small changes of the complex structure** of a surface can be moved into small sets. -/
theorem exists_finset_forall_eventually_exists_diffeomorph {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S] {P : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {j : P → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hj : IsSurfaceFamily j) :
    ∃ A : Finset S, ∀ W : Set S, IsOpen W → ↑A ⊆ W → ∀ D ∈ 𝓝ˢ (diagonal S), ∀ᶠ f in 𝓝 (0 : P),
      ∃ g : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S, (∀ p, (p, g p) ∈ D) ∧ ∀ p ∉ W, ∀ b,
        mfderiv (𝓡∂ 2) (𝓡∂ 2) g p (turn b) = j f (g p) (mfderiv (𝓡∂ 2) (𝓡∂ 2) g p b) := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  choose c hc hc' using fun p : S => ((𝓡∂ 2).dense_interior (M := S)).inter_open_nonempty
    (connectedComponent p) isOpen_connectedComponent ⟨p, mem_connectedComponent⟩
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover (fun p : S => connectedComponent p)
    fun p _ => isOpen_connectedComponent.mem_nhds mem_connectedComponent
  refine ⟨s.image c, fun W hW hA D hD => ?_⟩
  obtain ⟨Q, k, i, hQ, hQi, -, h0, hi, hi', hb, hW', hE⟩ := Double.exists_structures dense_univ
    (hW.inter ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp))) inter_subset_right fun p => by
      obtain ⟨x, hx, hp⟩ := mem_iUnion₂.1 (hs (mem_univ p))
      exact ⟨c x, connectedComponent_eq hp ▸ hc x, hA (Finset.mem_image_of_mem c hx), hc' x⟩
  have hd (p : S) (b : EuclideanSpace ℝ (Fin 2)) :
      mfderiv (𝓡∂ 2) (𝓡∂ 2) (Diffeomorph.refl (𝓡∂ 2) S ∞) p b = b := by
    simp only [Diffeomorph.coe_refl, mfderiv_id]
    rfl
  have hθ : Straightens (i 0) (Diffeomorph.refl (𝓡∂ 2) S ∞) := fun p b => by
    rw [h0, hd, hd]
  obtain ⟨O, hO, D', hD', h⟩ := Double.exists_isomorphism hi hi' hb hQ hQi _ hθ hj
    (Double.isExactAt_symm hi hi' hb hθ hE hj) univ_mem hD
  filter_upwards [hO] with f hf
  obtain ⟨m, -, e, he, -, heD⟩ := h f hf id fun q _ => subset_of_mem_nhdsSet hD' (mem_diagonal q)
  refine ⟨e, heD, fun p hp b => ?_⟩
  rw [← he, hW' p (fun h => hp h.1)]

end BareCurves
