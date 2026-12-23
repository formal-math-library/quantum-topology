/-
Homeomorphisms of compact 3-manifolds are homotopic to diffeomorphisms.
-/
import Canon.Lemmas.Topology.SupportedHomotopicId
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.RelativeDiffeomorph

/-!
# Diffeomorphisms homotopic to a homeomorphism

A homeomorphism of compact smooth 3-manifolds without boundary becomes a diffeomorphism by
displacements supported in small balls, so it is homotopic to a diffeomorphism.

* `Manifold3.exists_diffeomorph_homotopic_of_boundaryless`.
-/

open Set Function Metric Topology Canon.Smoothing
open scoped Manifold ContDiff

namespace Manifold3

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A homeomorphism of compact smooth 3-manifolds without boundary is homotopic to a
diffeomorphism. -/
theorem exists_diffeomorph_homotopic_of_boundaryless [T2Space M] [CompactSpace M] (F : M ≃ₜ N) :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
      (Φ.toHomeomorph : C(M, N)).Homotopic (F : C(M, N)) := by
  classical
  choose ι hι hιd hι0 using fun x : M => exists_isOpenEmbedding_apply_zero x
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => ι x '' ball 0 (1 / 2))
    (fun x => (hι x).isOpenMap _ isOpen_ball)
    fun x _ => mem_iUnion.2 ⟨x, 0, mem_ball_self (by norm_num), hι0 x⟩
  have key : ∀ t : Finset M, ∃ G : M ≃ₜ N, (G : C(M, N)).Homotopic (F : C(M, N)) ∧
      (⋃ x ∈ t, ι x '' closedBall 0 (1 / 2)) ⊆ regularSet G := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨F, .refl _, by simp⟩
    | @insert a t _ ih =>
      obtain ⟨G, hGF, hG⟩ := ih
      obtain ⟨T, -, -, -, hT, -, hG'⟩ := exists_regular_union (hι a) (hιd a) G
        (t.finite_toSet.isClosed_biUnion fun x _ =>
          ((isCompact_closedBall _ _).image (hι x).continuous).isClosed) hG
        (show (1 / 2 : ℝ) < 1 by norm_num)
      let ψ := ((hι a).toOpenPartialHomeomorph (ι a)).symm
      have hTid : (T : C(M, M)).Homotopic (ContinuousMap.id M) :=
        ψ.homotopic_id_of_supported (isCompact_closedBall _ _) (convex_closedBall 0 1)
          (by simp [ψ]) T fun x hx => hT x fun h => hx (by simpa [ψ] using h)
      refine ⟨T.trans G, ((ContinuousMap.Homotopic.refl (G : C(M, N))).comp hTid).trans hGF, ?_⟩
      rw [Finset.set_biUnion_insert, union_comm (ι a '' _)]
      exact hG'
  obtain ⟨G, hGF, hG⟩ := key t
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ G := fun p => by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_iUnion₂.1 (ht (mem_univ p))
    exact hG (mem_iUnion₂.2 ⟨x, hx, y, ball_subset_closedBall hy, rfl⟩)
  exact ⟨hloc.diffeomorphOfBijective G.bijective, hGF⟩

end Manifold3
