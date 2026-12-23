/-
Maps of surfaces at boundary points.
-/
import Canon.Lemmas.BareCurves.Nodes
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.SkeinCount.Bands.Loops

/-!
# The direction of the boundary

At a boundary point a map of surfaces that preserves the orientation and the boundary preserves the
direction of the boundary, and it takes inward vectors to inward vectors.

## Main results

* `BareCurves.exists_mfderiv_boundary`: the derivative of such a map.
* `BareCurves.exists_mfderiv_eq_smul_of_boundary`: the velocity of a boundary loop after the map.
-/

open Manifold Set SkeinCount SkeinsOnBranes
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {S' : Type} [TopologicalSpace S']
  [ChartedSpace (EuclideanHalfSpace 2) S'] [BorderedRiemannSurface S']

/-- The derivative of an oriented map at a point that it takes to the boundary. -/
theorem exists_mfderiv_boundary {e : S → S'} {p : S}
    (he : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) e p)
    (ho : (BorderedRiemannSurface.orientation S).PreservesAt
      (BorderedRiemannSurface.orientation S') e p) (hb : e p ∈ (𝓡∂ 2).boundary S') :
    ∃ a > (0 : ℝ), ∃ b : ℝ, ∃ c > (0 : ℝ),
      (show EuclideanSpace ℝ (Fin 2) from mfderiv (𝓡∂ 2) (𝓡∂ 2) e p (EuclideanSpace.single 0 1)) =
        a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 ∧
      (show EuclideanSpace ℝ (Fin 2) from mfderiv (𝓡∂ 2) (𝓡∂ 2) e p (EuclideanSpace.single 1 1)) =
        c • EuclideanSpace.single 1 1 := by
  obtain ⟨A, hA, hor⟩ := ho
  let T : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡∂ 2) (𝓡∂ 2) e p
  have hTD (x) : T x = D x := hA x
  -- inward vectors go inward
  have hin {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 ≤ v 0) : 0 ≤ D v 0 := by
    let : ChartedSpace (EuclideanHalfSpace (1 + 1)) S' :=
      inferInstanceAs (ChartedSpace (EuclideanHalfSpace 2) S')
    refine Manifold.mfderiv_apply_zero_nonneg (m := 1) (W := S') he hb ?_
    have hr := extChartAt_target_subset_range p (mem_extChartAt_target (I := 𝓡∂ 2) p)
    rw [range_modelWithCornersEuclideanHalfSpace] at hr ⊢
    exact add_nonneg hr hv
  have h0 : D (EuclideanSpace.single 1 1) 0 = 0 := by
    refine le_antisymm ?_ (hin (by simp))
    simpa using hin (v := -EuclideanSpace.single 1 1) (by simp)
  have hdet : 0 < D.det := by
    have e : Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) T
        planeBasis.orientation = planeBasis.orientation :=
      (Manifold.Orientation.reindex_finCongr_self T.finrank_eq _).symm.trans hor
    have h := (Orientation.map_eq_iff_det_pos _ T (by simp)).1 e
    rwa [show D.det = LinearMap.det (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      from congrArg LinearMap.det (LinearMap.ext fun x => (hTD x).symm)]
  rw [Manifold.det_plane_eq_mul_of_apply_single_one_zero D h0] at hdet
  have h1 := pos_of_mul_pos_right hdet (hin (by simp))
  refine ⟨_, pos_of_mul_pos_left hdet h1.le, D (EuclideanSpace.single 0 1) 1, _, h1, ?_, ?_⟩
  · show D _ = _
    ext k
    fin_cases k <;> simp
  · show D _ = _
    ext k
    fin_cases k <;> simp [h0]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {n : ℕ} {γ : Fin n → ℝ → S} {j : Fin n} {s : ℝ}

/-- **The direction of the boundary** is preserved by a map of surfaces that preserves the
orientation and the boundary. -/
theorem exists_mfderiv_eq_smul_of_boundary (hγ : IsBoundaryLoops γ) {K : Set S} (hK : IsOpen K)
    (hs : γ j s ∈ K) {e : S → S'} (he : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ e K)
    (ho : ∀ p ∈ K, (BorderedRiemannSurface.orientation S).PreservesAt
      (BorderedRiemannSurface.orientation S') e p)
    (hb : ∀ p ∈ K, p ∈ (𝓡∂ 2).boundary S → e p ∈ (𝓡∂ 2).boundary S') {v : S' → X}
    (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v) :
    ∃ c > (0 : ℝ), (show E from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => v (e (γ j s))) s (1 : ℝ)) =
      c • (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v (e (γ j s)) (EuclideanSpace.single 1 (1 : ℝ))) := by
  obtain ⟨h1, h2⟩ := hγ.1 j
  have he' : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) e (γ j s) :=
    (he.contMDiffAt (hK.mem_nhds hs)).mdifferentiableAt (by simp)
  have hγ' : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ j) s := h1.mdifferentiableAt (by simp)
  obtain ⟨-, -, -, c, hc, -, h3⟩ := exists_mfderiv_boundary he' (ho _ hs) (hb _ hs (h2 s).2.1)
  refine ⟨_, mul_pos (h2 s).2.2 hc, ?_⟩
  have h4 := mfderiv_comp s (I' := 𝓡∂ 2) (hv.mdifferentiableAt (by simp) (x := e (γ j s)))
    (he'.comp s hγ')
  rw [mfderiv_comp s he' hγ'] at h4
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡∂ 2) e (γ j s)
  let D' : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v (e (γ j s))
  have h5 : D (EuclideanSpace.single 1 1) = c • EuclideanSpace.single 1 1 := h3
  have h6 (t : ℝ) : D' (D (t • EuclideanSpace.single 1 1)) =
      (t * c) • D' (EuclideanSpace.single 1 1) := by
    rw [map_smul, h5, map_smul, map_smul, smul_smul]
  exact ((congrArg (fun L => L (1 : ℝ)) h4).trans
    (congrArg (D' ∘ D) (mfderiv_boundary_curve h1 (fun u => (h2 u).2.1) s))).trans (h6 _)

end BareCurves
