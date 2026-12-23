/-
A tetrahedron that is not subdivided has no smoothing.
-/
import Canon.Lemmas.ComplementaryLemmas.TetrahedronBall.Subdivision
import Canon.Topology.PiecewiseLinear.PiecewiseDifferentiable
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Corners are not smooth

No homeomorphism from the tetrahedron, with its faces as only simplices, to a manifold with
boundary is a piecewise smooth immersion: near a vertex a smooth immersion of the whole tetrahedron
takes it to a corner, which is no neighbourhood of a point of a half-space.

## Main results

* `ComplementaryLemmas.TetrahedronBall.not_isPiecewiseSmoothImmersion`: the statement.
-/

noncomputable section

open Set Filter Geometry Geometry.SimplicialComplex Manifold
open scoped Manifold ContDiff Topology

namespace ComplementaryLemmas.TetrahedronBall

/-- The vertices lie in the tetrahedron. -/
theorem vertex_mem (i : Fin 4) : vertex i ∈ complex.space := by
  rw [mem_space]
  refine ⟨fun j => ?_, by simp [vertex]⟩
  by_cases h : j = i <;> simp [vertex, h]

/-- The distance from a vertex is bounded by the drop of its coordinate. -/
theorem norm_sub_vertex_le {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ complex.space) :
    ‖p - vertex 0‖ ≤ 2 * (1 - p 0) := by
  obtain ⟨h0, h1⟩ := (mem_space p).1 hp
  rw [Fin.sum_univ_four] at h1
  have h2 : 0 ≤ 1 - p 0 := by linarith [h0 1, h0 2, h0 3]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [PiLp.sub_apply, vertex, Real.norm_eq_abs, sq_abs]
  have e0 : (EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) 0 = 1 := by simp
  have e1 : (EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) 1 = 0 := by simp
  have e2 : (EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) 2 = 0 := by simp
  have e3 : (EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) 3 = 0 := by simp
  rw [e0, e1, e2, e3]
  have h3 : 1 - p 0 = p 1 + p 2 + p 3 := by linarith
  rw [h3, show p 0 - 1 = -(p 1 + p 2 + p 3) by linarith]
  nlinarith [mul_nonneg (h0 1) (h0 2), mul_nonneg (h0 1) (h0 3), mul_nonneg (h0 2) (h0 3)]

/-- **A tetrahedron that is not subdivided has no smoothing**, for any smooth structure. -/
theorem not_isPiecewiseSmoothImmersion {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] (φ : complex.space ≃ₜ M) :
    ¬complex.IsPiecewiseSmoothImmersion (𝓡∂ 3) φ := by
  classical
  intro h
  let s : Finset (EuclideanSpace ℝ (Fin 4)) := Finset.univ.image vertex
  have hs : s ∈ complex.faces := (mem_faces s).2 ⟨_, Finset.univ_nonempty, rfl⟩
  have hspace : complex.space = convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 4))) := by
    refine Subset.antisymm (fun p hp => ?_) (complex.convexHull_subset_space hs)
    obtain ⟨t, ht, hpt⟩ := mem_space_iff.1 hp
    obtain ⟨u, -, rfl⟩ := (mem_faces t).1 ht
    exact convexHull_mono
      (Finset.coe_subset.2 (Finset.image_subset_image (Finset.subset_univ u))) hpt
  let x : complex.space := ⟨vertex 0, vertex_mem 0⟩
  obtain ⟨g, U, hU, hg, hgφ, hinj⟩ := h s hs x (hspace ▸ x.2)
  set e := extChartAt (𝓡∂ 3) (φ x) with he
  set L := fderiv ℝ g (x : EuclideanSpace ℝ (Fin 4)) with hL
  have hgd : HasFDerivAt g L (x : EuclideanSpace ℝ (Fin 4)) :=
    ((hg.contDiffAt hU).differentiableAt (by simp)).hasFDerivAt
  -- a functional which recovers the drop of the coordinate from the derivative
  obtain ⟨R, hR⟩ : ∃ R :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, ∀ v ∈ vectorSpan ℝ (s : Set (EuclideanSpace ℝ (Fin 4))),
      R (L v) = -v 0 := by
    let L' : vectorSpan ℝ (s : Set (EuclideanSpace ℝ (Fin 4))) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      L.toLinearMap ∘ₗ (vectorSpan ℝ (s : Set (EuclideanSpace ℝ (Fin 4)))).subtype
    have hker : LinearMap.ker L' = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun v hv => Subtype.ext (hinj v v.2 hv)
    obtain ⟨r, hr⟩ := L'.exists_leftInverse_of_injective hker
    refine ⟨LinearMap.toContinuousLinearMap
      (-(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).toLinearMap ∘ₗ
        (vectorSpan ℝ (s : Set (EuclideanSpace ℝ (Fin 4)))).subtype ∘ₗ r), fun v hv => ?_⟩
    have h1 : r (L v) = ⟨v, hv⟩ := LinearMap.congr_fun hr ⟨v, hv⟩
    simp [h1]
  -- near the vertex the functional grows on the image of the tetrahedron
  have hgrow : ∀ᶠ p in 𝓝 (x : EuclideanSpace ℝ (Fin 4)), p ∈ complex.space → p ≠ x → 0 <
      R (g p - g x) := by
    have h1 := hgd.isLittleO.def (c := (4 * (‖R‖ + 1))⁻¹) (by positivity)
    filter_upwards [h1] with p hp hpK hpx
    have h2 :
        p - (x : EuclideanSpace ℝ (Fin 4)) ∈ vectorSpan ℝ (s : Set (EuclideanSpace ℝ (Fin 4))) := by
      rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction
        (convexHull_subset_affineSpan _ (hspace ▸ hpK))
        (convexHull_subset_affineSpan _ (hspace ▸ x.2))
    have h3 := hR _ h2
    have h4 : -(p - (x : EuclideanSpace ℝ (Fin 4))) 0 = 1 - p 0 := by simp [x, vertex]
    have h5 := norm_sub_vertex_le hpK
    have h6 : 0 < ‖p - (x : EuclideanSpace ℝ (Fin 4))‖ := norm_pos_iff.2 (sub_ne_zero.2 hpx)
    have h7 : ‖R (g p - g x - L (p - x))‖ ≤ 4⁻¹ * ‖p - (x : EuclideanSpace ℝ (Fin 4))‖ := by
      refine (R.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans ?_)
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [mul_inv, ← mul_assoc, mul_comm ‖R‖, mul_assoc]
      refine mul_le_of_le_one_right (by norm_num) ?_
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    have h8 : R (g p - g x) = R (g p - g x - L (p - x)) + (1 - p 0) := by
      rw [map_sub R (g p - g x), h3, h4]
      ring
    have h9 := (abs_le.1 ((Real.norm_eq_abs _).symm.le.trans h7)).1
    have h10 : ‖p - vertex 0‖ = ‖p - (x : EuclideanSpace ℝ (Fin 4))‖ := rfl
    rw [h8]
    linarith
  -- move along the boundary of the half-space, in two opposite directions
  have hgx : g x = e (φ x) := (hgφ x ⟨mem_of_mem_nhds hU, hspace ▸ x.2⟩).2
  have hdir : ∀ w : EuclideanSpace ℝ (Fin 3), w 0 = 0 → w ≠ 0 → 0 < R w := by
    intro w hw0 hw
    let c : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => φ.symm (e.symm (e (φ x) + t • w))
    have hz : Tendsto (fun t : ℝ => e (φ x) + t • w) (𝓝 0) (𝓝[range (𝓡∂ 3)] e (φ x)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => ?_⟩
      · have : Continuous fun t : ℝ => e (φ x) + t • w := by fun_prop
        simpa using this.tendsto 0
      · have h1 : e (φ x) ∈ range (𝓡∂ 3) := mem_range_self _
        rw [range_modelWithCornersEuclideanHalfSpace] at h1 ⊢
        simpa [hw0] using h1
    have hc : Tendsto c (𝓝 0) (𝓝 (x : EuclideanSpace ℝ (Fin 4))) := by
      have h1 : Tendsto e.symm (𝓝 (e (φ x))) (𝓝 (φ x)) := by
        have := continuousAt_extChartAt_symm (I := 𝓡∂ 3) (φ x)
        rwa [ContinuousAt, extChartAt_to_inv] at this
      have h2 :
          Tendsto (fun y => (φ.symm y : EuclideanSpace ℝ (Fin 4))) (𝓝 (φ x))
          (𝓝 (x : EuclideanSpace ℝ (Fin 4))) := by
        have := (continuous_subtype_val.comp φ.symm.continuous).tendsto (φ x)
        rwa [Function.comp_apply, φ.symm_apply_apply] at this
      exact h2.comp (h1.comp (hz.mono_right nhdsWithin_le_nhds))
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 → 0 < R (t • w) := by
      filter_upwards [hc.eventually hgrow, hc.eventually hU,
        hz.eventually (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 3) (φ x))] with t h1 h2 h3 h4
      have h5 : g (c t) = e (φ x) + t • w := by
        have h6 := (hgφ (φ.symm (e.symm (e (φ x) + t • w)))
          ⟨h2, hspace ▸ Subtype.property _⟩).2
        rw [φ.apply_symm_apply] at h6
        exact h6.trans (e.right_inv h3)
      have h6 : c t ≠ x := fun h7 => by
        have h8 : e (φ x) + t • w = e (φ x) := by rw [← h5, h7, hgx]
        exact hw ((smul_eq_zero.1 (add_eq_left.1 h8)).resolve_left h4)
      have h7 := h1 (Subtype.property _) h6
      rwa [h5, hgx, add_sub_cancel_left] at h7
    obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    have h1 := ht (ne_of_gt ht0)
    rw [map_smul, smul_eq_mul] at h1
    exact (pos_iff_pos_of_mul_pos h1).1 ht0
  have h1 := hdir (EuclideanSpace.single 1 1) (by simp) (by simp)
  have h2 := hdir (-EuclideanSpace.single 1 1) (by simp) (by simp)
  rw [map_neg] at h2
  linarith

end ComplementaryLemmas.TetrahedronBall
