import Canon.Lemmas.AdditionalLemmas.InstantonFloer.NormalVector
import Canon.Lemmas.Manifold.InteriorFlatChart

/-!
# Vectors normal to a surface, in a straight chart

## Main result

* `AdditionalLemmas.isNormalVector_iff_of_flat`: if the surface is the kernel of a linear map in a chart,
  the normal vectors are those that the map does not kill.
-/

open Set Topology Filter InstantonFloer
open scoped Manifold ContDiff

namespace AdditionalLemmas

variable {n : ℕ} [NeZero n] {W F : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace n) W] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In a chart in which a subset is the kernel of a linear map `L`, a vector is normal to the subset
exactly when `L` does not kill it. -/
theorem isNormalVector_iff_of_flat {S : Set W}
    {Φ : PartialDiffeomorph (𝓡∂ n) (𝓡 n) W (EuclideanSpace ℝ (Fin n)) ∞}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] F} (hS : ∀ y ∈ Φ.source, y ∈ S ↔ L (Φ y) = 0) {x : W}
    (hx : x ∈ Φ.source) (hxS : x ∈ S) (v : TangentSpace (𝓡∂ n) x) :
    IsNormalVector (𝓡∂ n) S x v ↔ L (mfderiv (𝓡∂ n) (𝓡 n) Φ x v) ≠ 0 := by
  constructor
  · intro hv h0
    let w : EuclideanSpace ℝ (Fin n) := mfderiv (𝓡∂ n) (𝓡 n) Φ x v
    have hw : L w = 0 := h0
    have hc : Continuous fun s : ℝ => Φ x + s • w := by fun_prop
    obtain ⟨ε, hε, hεt⟩ : ∃ ε > 0, ∀ s ∈ Metric.ball (0 : ℝ) ε, Φ x + s • w ∈ Φ.target :=
      Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds
        (by simpa using Φ.open_target.mem_nhds (Φ.map_source' hx)))
    have h00 : Φ x + (0 : ℝ) • w = Φ x := by simp
    refine hv (Submodule.subset_span ⟨fun s => Φ.symm (Φ x + min s (ε / 2) • w), ?_, ?_, ?_⟩)
    · simpa [min_eq_left (half_pos hε).le] using Φ.left_inv' hx
    · rintro _ ⟨s, hs, rfl⟩
      have hm : Φ x + min s (ε / 2) • w ∈ Φ.target := hεt _ (by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg (le_min hs (half_pos hε).le)]
        exact (min_le_right _ _).trans_lt (half_lt_self hε))
      have hr : Φ (Φ.symm (Φ x + min s (ε / 2) • w)) = Φ x + min s (ε / 2) • w := Φ.right_inv' hm
      refine (hS (Φ.symm _) (Φ.map_target' hm)).2 ?_
      rw [hr, map_add, map_smul, hw, smul_zero, add_zero]
      exact (hS x hx).1 hxS
    · have h1 : HasMFDerivAt 𝓘(ℝ) (𝓡 n) (fun s : ℝ => Φ x + s • w) 0
          ((1 : ℝ →L[ℝ] ℝ).smulRight w) := by
        refine hasMFDerivAt_iff_hasFDerivAt.2 ?_
        exact (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (Φ x)).hasFDerivAt.congr_fderiv
          (ContinuousLinearMap.ext_ring (one_smul ℝ ((1 : ℝ) • w)))
      have h2 : HasMFDerivAt (𝓡 n) (𝓡∂ n) Φ.symm (Φ x + (0 : ℝ) • w)
          (mfderiv (𝓡 n) (𝓡∂ n) Φ.symm (Φ x)) := by
        have key : ∀ y, y = Φ x → HasMFDerivAt (𝓡 n) (𝓡∂ n) Φ.symm y
            (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
              mfderiv (𝓡 n) (𝓡∂ n) Φ.symm (Φ x)) := by
          rintro _ rfl
          exact (Φ.symm.mdifferentiableAt (by simp) (Φ.map_source' hx)).hasMFDerivAt
        exact key _ h00
      refine ((h2.comp 0 h1).hasMFDerivWithinAt (s := Ici 0)).congr_of_eventuallyEq ?_ ?_
        |>.congr_mfderiv ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hε))] with s hs
        simp [min_eq_left (le_of_lt (show s < ε / 2 from hs))]
      · simp [min_eq_left (half_pos hε).le]
      · refine ContinuousLinearMap.ext_ring ?_
        have h5 : mfderiv (𝓡 n) (𝓡∂ n) Φ.symm (Φ x) w = v := Manifold.mfderiv_symm_comp_flat hx v
        show mfderiv (𝓡 n) (𝓡∂ n) Φ.symm (Φ x) ((1 : ℝ) • w) = (1 : ℝ) • v
        rw [one_smul, one_smul, h5]
  · intro hv
    refine isNormalVector_of_mfderiv_ne_zero (g := fun y => L (Φ y)) ?_ ?_ ?_
    · exact L.mdifferentiableAt.comp x (Φ.mdifferentiableAt (by simp) hx)
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Φ.open_source.mem_nhds hx)]
        with y hy hys
      rw [(hS y hys).1 hy, (hS x hx).1 hxS]
    · rwa [show (fun y => L (Φ y)) = L ∘ Φ from rfl, mfderiv_comp x L.mdifferentiableAt
        (Φ.mdifferentiableAt (by simp) hx), L.mfderiv_eq]

end AdditionalLemmas
