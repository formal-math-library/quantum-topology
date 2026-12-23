/-
Stages as regular sublevels bounded by closed orientable surfaces.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.Arcs
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.SmoothSide
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.StageFrontier
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.InfiniteSurfaceGroup

/-!
# The surface and the smooth side of a stage

In a closed orientable manifold the surface of a stage is a closed orientable surface, connected
with the stage when the straight surface and the first piece are, and in some smooth structure of
the manifold the stage is where a smooth function with regular zeros is nonnegative, the zeros
being the surface.

## Main results

* `CyclicSurgery.TubedPosition.SolidParam.exists_smooth_stage`
* `CyclicSurgery.TubedPosition.SolidParam.hasPlaneCharts_stageSurface`,
  `isOrientableManifold_stageSurface`, `isPathConnected_stage`, `isPathConnected_stageSurface`
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace CyclicSurgery.TubedPosition.SolidParam

section Connected

variable {W : Type*} [TopologicalSpace W] {P : TubedPosition W} (E : P.SolidParam)
  {A : Set Circle} (hA : IsArcs P.num A)
include hA

omit hA in
/-- The point of the torus beyond a point of the closed disc is joined to it in the disc. -/
private theorem joinedIn_disc {z : ℂ} (hz : ‖z‖ ≤ 1) (θ : Circle) :
    JoinedIn (E.hat '' (closedBall 0 1 ×ˢ {θ})) (E.hat (1, θ)) (E.hat (z, θ)) :=
  ((((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩).prod
    (isPathConnected_singleton θ)).image E.isOpenEmbedding_hat.continuous).joinedIn _
      (mem_image_of_mem E.hat (x := ((1 : ℂ), θ)) ⟨by simp, rfl⟩) _
      (mem_image_of_mem E.hat (x := (z, θ)) ⟨mem_closedBall_zero_iff.2 hz, rfl⟩)

/-- A stage is path connected when the first piece is. -/
theorem isPathConnected_stage (hone : IsPathConnected P.pieceOne) :
    IsPathConnected (E.stage A) := by
  obtain ⟨x₀, hx₀, hjoin⟩ := hone
  refine ⟨x₀, E.pieceOne_subset_stage hx₀, fun {y} hy => ?_⟩
  rcases hy with hy | ⟨⟨z, θ⟩, ⟨hz, hθ⟩, rfl⟩
  · exact (hjoin hy).mono E.pieceOne_subset_stage
  · have h1 : E.hat (1, θ) ∈ P.pieceOne :=
      (E.hat_mem_pieceOne _).2 ⟨by simp, hA.subset hθ⟩
    exact ((hjoin h1).mono E.pieceOne_subset_stage).trans
      ((E.joinedIn_disc (mem_closedBall_zero_iff.1 hz) θ).mono
        ((image_mono (prod_mono subset_rfl (singleton_subset_iff.2 hθ))).trans
          subset_union_right))

/-- The surface of a stage is path connected when the straight surface is. -/
theorem isPathConnected_stageSurface (hsurf : IsPathConnected P.surface) :
    IsPathConnected (E.stageSurface A) := by
  obtain ⟨x₀, hx₀, hjoin⟩ := hsurf
  refine ⟨x₀, E.surface_subset_stageSurface hx₀, fun {y} hy => ?_⟩
  rcases hy with hy | ⟨⟨z, θ⟩, ⟨hz, hθ⟩ | ⟨hz, hθ⟩, rfl⟩
  · exact (hjoin hy).mono E.surface_subset_stageSurface
  · -- along the tube to its edge
    obtain ⟨η, hη, h0, hj⟩ := hA.diff.joinedIn_zero P.num_pos hθ
    have h1 : E.hat (z, η) ∈ P.surface :=
      (E.hat_mem_surface _).2 ⟨(mem_sphere_zero_iff_norm.1 hz).ge, h0⟩
    refine ((hjoin h1).mono E.surface_subset_stageSurface).trans ?_
    refine (((hj.symm.map (f := fun ξ => E.hat (z, ξ))
      (E.isOpenEmbedding_hat.continuous.comp (by fun_prop)))).mono ?_)
    rintro _ ⟨ξ, hξ, rfl⟩
    exact .inr (mem_image_of_mem _ (.inl ⟨hz, hξ⟩))
  · have h1 : E.hat (1, θ) ∈ P.surface := (E.hat_mem_surface _).2 ⟨by simp, hθ.2⟩
    refine ((hjoin h1).mono E.surface_subset_stageSurface).trans
      ((E.joinedIn_disc (mem_closedBall_zero_iff.1 hz) θ).mono ?_)
    exact (image_mono fun p hp => Or.inr ⟨hp.1, (show p.2 = θ from hp.2) ▸ hθ⟩).trans
      subset_union_right

end Connected

variable {W : Type} [TopologicalSpace W] {P : TubedPosition W} (E : P.SolidParam) {A : Set Circle}
  [T2Space W] [SecondCountableTopology W] (hA : IsArcs P.num A)
  (hW : Canon.manifoldInterior 3 W = univ)
  (hflat : ∀ x ∈ P.surface, x ∉ range P.chart →
    ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.outer ↔ (Φ y).2 ≤ 0))
include hA hW hflat

/-- The surface of a stage has plane charts. -/
theorem hasPlaneCharts_stageSurface : Canon.HasPlaneCharts (E.stageSurface A) := by
  rw [← E.frontier_stage hA hflat]
  exact (E.hasHalfCharts_stage hA hflat).hasPlaneCharts_frontier (E.isClosed_stage hA.isClosed) hW

variable [CompactSpace W]

omit [SecondCountableTopology W] hW in
/-- The surface of a stage is compact. -/
theorem isCompact_stageSurface : IsCompact (E.stageSurface A) := by
  rw [← E.frontier_stage hA hflat]
  exact isClosed_frontier.isCompact

/-- The surface of a stage in an orientable manifold is orientable. -/
theorem isOrientableManifold_stageSurface (hor : Canon.IsOrientableManifold 3 W) :
    Canon.IsOrientableManifold 2 (E.stageSurface A) := by
  have hX := E.isClosed_stage hA.isClosed
  have hh := E.hasHalfCharts_stage hA hflat
  obtain ⟨C, hC, -⟩ := hh.exists_collar hX hW
  have hne : Nonempty C.surface := by
    rw [hC, E.frontier_stage hA hflat]
    exact ⟨⟨E.hat (1, 1), E.surface_subset_stageSurface
      ((E.hat_mem_surface _).2 ⟨by simp, by simp⟩)⟩⟩
  have hint := hh.manifoldInterior_frontier hX hW
  rw [← hC] at hint
  have := C.isOrientableManifold_surface hor hint
  rwa [hC, E.frontier_stage hA hflat] at this

/-- **The smooth side of a stage.** -/
theorem exists_smooth_stage :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) W) (H : W → ℝ), IsManifold (𝓡 3) ∞ W ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H ∧ (∀ x, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0) ∧
      (∀ x, H x = 0 ↔ x ∈ E.stageSurface A) ∧ ∀ x, 0 ≤ H x ↔ x ∈ E.stage A := by
  have hX := E.isClosed_stage hA.isClosed
  have hh := E.hasHalfCharts_stage hA hflat
  obtain ⟨C, hC, hCX⟩ := hh.exists_collar hX hW
  rw [← E.frontier_stage hA hflat]
  exact exists_smooth_side (fun x => (hW.symm ▸ mem_univ x : x ∈ Canon.manifoldInterior 3 W))
    hX C hC
    (hC ▸ hh.hasPlaneCharts_frontier hX hW) hCX

end CyclicSurgery.TubedPosition.SolidParam
