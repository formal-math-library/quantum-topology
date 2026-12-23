import Canon.Bridge.Proofs.Manifold.LocalDegree
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.SignDet
import Canon.Lemmas.Topology.LocalDegree
import Canon.Lemmas.Topology.LocalDegreeConj
import Canon.Surface.MappingClassGroup

/-!
# The local degree of a diffeomorphism at a fixed point

An orientation-preserving diffeomorphism of an oriented surface has local degree one at a fixed
point, read in any embedded plane centred there, smooth or not.

## Main results

* `DefectTQFT.AGS.isOrientationPreservingAt_of_mem_diffeoGroup`
* `DefectTQFT.AGS.not_isOrientationPreservingAt_of_preserves_neg`: a reversing one has not.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.AGS

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  {o : Manifold.Orientation (𝓡 2) S}

/-- A homeomorphism is continuous in the chart near a fixed point. -/
theorem eventually_continuousAt_chart {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    (f : X ≃ₜ X) {y : X} (hfix : f y = y) :
    ∀ᶠ z in 𝓝 (chartAt (EuclideanSpace ℝ (Fin 2)) y y), ContinuousAt
      (chartAt (EuclideanSpace ℝ (Fin 2)) y ∘ f ∘
        (chartAt (EuclideanSpace ℝ (Fin 2)) y).symm) z := by
  set c := chartAt (EuclideanSpace ℝ (Fin 2)) y
  have hy := mem_chart_source (EuclideanSpace ℝ (Fin 2)) y
  have h1 : ContinuousAt (f ∘ c.symm) (c y) :=
    f.continuous.continuousAt.comp (c.continuousAt_symm (c.map_source hy))
  filter_upwards [c.open_target.mem_nhds (c.map_source hy),
    h1.preimage_mem_nhds (c.open_source.mem_nhds (by
      rw [Function.comp_apply, c.left_inv hy, hfix]; exact hy))] with z hz hz'
  exact ContinuousAt.comp (g := c) (f := f ∘ c.symm) (c.continuousAt hz')
    (ContinuousAt.comp (g := f) (f := c.symm) f.continuous.continuousAt (c.continuousAt_symm hz))

/-- The local degree at a fixed point does not depend on the chart. -/
theorem isOrientationPreservingAt_chart_change {X : Type*} [TopologicalSpace X] {f : X ≃ₜ X}
    {y : X} (hfix : f y = y) (c c' : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)))
    (hc : y ∈ c.source)
    (hc' : y ∈ c'.source) (h : IsOrientationPreservingAt (c ∘ f ∘ c.symm) (c y)) :
    IsOrientationPreservingAt (c' ∘ f ∘ c'.symm) (c' y) := by
  have hgx : (c ∘ f ∘ c.symm) (c y) = c y := by simp [c.left_inv hc, hfix]
  have hnear : ∀ᶠ z in 𝓝 (c y), z ∈ c.target ∧ c.symm z ∈ c'.source := by
    refine Eventually.and (c.open_target.mem_nhds (c.map_source hc))
      ((c.continuousAt_symm (c.map_source hc)).preimage_mem_nhds (c'.open_source.mem_nhds ?_))
    rwa [c.left_inv hc]
  have hnear' : ∀ᶠ z in 𝓝 (c' y), z ∈ c'.target ∧ c'.symm z ∈ c.source ∧
      f (c'.symm z) ∈ c.source := by
    have h1 : ContinuousAt c'.symm (c' y) := c'.continuousAt_symm (c'.map_source hc')
    refine Eventually.and (c'.open_target.mem_nhds (c'.map_source hc')) (Eventually.and
      (h1.preimage_mem_nhds (c.open_source.mem_nhds ?_))
      ((ContinuousAt.comp (g := f) (f := c'.symm) f.continuous.continuousAt h1).preimage_mem_nhds
        (c.open_source.mem_nhds ?_)))
    · rwa [c'.left_inv hc']
    · rwa [Function.comp_apply, c'.left_inv hc', hfix]
  have hxy : (c' ∘ c.symm) (c y) = c' y := by simp [c.left_inv hc]
  have key := h.conj_of_leftInverse (h := c' ∘ c.symm) (h' := c ∘ c'.symm) hgx
    (by filter_upwards [hnear] with z hz
        show c (c'.symm (c' (c.symm z))) = z
        rw [c'.left_inv hz.2, c.right_inv hz.1])
    (by rw [hxy]
        filter_upwards [hnear'] with z hz
        show c' (c.symm (c (c'.symm z))) = z
        rw [c.left_inv hz.2.1, c'.right_inv hz.1])
    (by filter_upwards [hnear] with z hz
        exact ContinuousAt.comp (g := c') (f := c.symm) (c'.continuousAt hz.2)
          (c.continuousAt_symm hz.1))
    (by rw [hxy]
        filter_upwards [hnear'] with z hz
        exact ContinuousAt.comp (g := c) (f := c'.symm) (c.continuousAt hz.2.1)
          (c'.continuousAt_symm hz.1))
  rw [hxy] at key
  refine key.congr ?_
  filter_upwards [hnear'] with z hz
  show c' (c.symm (c (f (c.symm (c (c'.symm z)))))) = _
  rw [c.left_inv hz.2.1, c.left_inv hz.2.2]
  rfl

/-- An orientation-preserving diffeomorphism has positive, and a reversing one negative,
determinant in the chart at a fixed point. -/
theorem exists_hasFDerivAt_chart {f : S ≃ₜ S} (hsm : ContMDiff (𝓡 2) (𝓡 2) ∞ f) {y : S}
    (hfix : f y = y) :
    ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (chartAt (EuclideanSpace ℝ (Fin 2)) y ∘ f ∘
          (chartAt (EuclideanSpace ℝ (Fin 2)) y).symm) L (chartAt (EuclideanSpace ℝ (Fin 2)) y y) ∧
      (∀ o' : Manifold.Orientation (𝓡 2) S, o'.Preserves o' f → 0 < L.det) ∧
      ∀ o' : Manifold.Orientation (𝓡 2) S, o'.Preserves (-o') f → L.det < 0 := by
  set c := chartAt (EuclideanSpace ℝ (Fin 2)) y
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) f y
  have hgd : HasFDerivAt (c ∘ f ∘ c.symm) L (c y) := by
    have h := ((hsm y).mdifferentiableAt (by simp)).hasMFDerivAt.2
    simp only [writtenInExtChartAt, mfld_simps] at h
    have h' : HasFDerivWithinAt (chartAt (EuclideanSpace ℝ (Fin 2)) (f y) ∘ f ∘ c.symm) L univ
        (c y) := h
    rw [hfix] at h'
    exact hasFDerivWithinAt_univ.1 h'
  refine ⟨L, hgd, fun o' ho => ?_, fun o' ho => ?_⟩
  · let w : S → _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := fun x => o'.toFun x
    have h : Manifold.CarriesOrientation (w y) (w (f y)) L := ho y
    rw [hfix] at h
    have h' := (Manifold.carriesOrientation_iff_sign_det (w y) (w y) (w y) L).1 h
    simp only [if_true, one_mul] at h'
    exact sign_eq_one_iff.1 h'.symm
  · let w : S → _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := fun x => o'.toFun x
    have h : Manifold.CarriesOrientation (w y) (-w (f y)) L := ho y
    rw [hfix] at h
    have h' := (Manifold.carriesOrientation_iff_sign_det (w y) (w y) (-w y) L).1 h
    rw [if_neg (fun e => Module.Ray.ne_neg_self (w y) e.symm), if_pos rfl, one_mul] at h'
    exact sign_eq_neg_one_iff.1 h'.symm

/-- An orientation-preserving diffeomorphism has local degree one at a fixed point in every
embedded plane centred there. -/
theorem isOrientationPreservingAt_of_mem_diffeoGroup {f : S ≃ₜ S}
    (hf : f ∈ Surface.diffeoGroup o (∅ : Set S)) {D : EuclideanSpace ℝ (Fin 2) → S}
    (hD : IsOpenEmbedding D)
    (hfix : f (D 0) = D 0) :
    Canon.IsOrientationPreservingAt
      (fun v => (hD.toOpenPartialHomeomorph D).symm (f (D v))) 0 := by
  refine Bridge.otherPreservingAt_of_preservingAt ?_
  have hsm := Surface.contMDiff_of_mem_diffeoGroup hf
  obtain ⟨L, hL, hpos, -⟩ := exists_hasFDerivAt_chart hsm hfix
  have key := isOrientationPreservingAt_chart_change hfix (chartAt (EuclideanSpace ℝ (Fin 2)) (D 0))
    (hD.toOpenPartialHomeomorph D).symm (mem_chart_source (EuclideanSpace ℝ (Fin 2)) _)
    (by simp) (isOrientationPreservingAt_of_hasFDerivAt hL
      (eventually_continuousAt_chart f hfix) (hpos o hf.1.1.2.2))
  rw [show (hD.toOpenPartialHomeomorph D).symm (D 0) = 0 from
    (hD.toOpenPartialHomeomorph D).left_inv (mem_univ 0)] at key
  exact key

/-- An orientation-reversing diffeomorphism does not have local degree one at a fixed point in
any embedded plane centred there. -/
theorem not_isOrientationPreservingAt_of_preserves_neg {f : S ≃ₜ S}
    (hsm : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (hf : o.Preserves (-o) f) {D : EuclideanSpace ℝ (Fin 2) → S}
    (hD : IsOpenEmbedding D) (hfix : f (D 0) = D 0) :
    ¬ Canon.IsOrientationPreservingAt
      (fun v => (hD.toOpenPartialHomeomorph D).symm (f (D v))) 0 := by
  intro h
  set d := (hD.toOpenPartialHomeomorph D).symm with hd
  have hd0 : d (D 0) = 0 := (hD.toOpenPartialHomeomorph D).left_inv (mem_univ 0)
  have hroot : IsOrientationPreservingAt (d ∘ f ∘ d.symm) (d (D 0)) := by
    rw [hd0]
    refine Bridge.preservingAt_of_otherPreservingAt ?_ h
    have h1 : Continuous fun v => f (D v) := f.continuous.comp hD.continuous
    filter_upwards [h1.continuousAt.preimage_mem_nhds
      (hD.isOpen_range.mem_nhds (by rw [hfix]; exact ⟨0, rfl⟩ : f (D 0) ∈ range D))] with v hv
    exact ContinuousAt.comp (g := d) (f := fun v => f (D v))
      (d.continuousAt (by simpa [hd] using hv)) h1.continuousAt
  obtain ⟨L, hL, -, hneg⟩ := exists_hasFDerivAt_chart hsm hfix
  exact not_isOrientationPreservingAt_of_hasFDerivAt hL (hneg o hf)
    (isOrientationPreservingAt_chart_change hfix d (chartAt (EuclideanSpace ℝ (Fin 2)) (D 0))
        (by simp [hd])
      (mem_chart_source (EuclideanSpace ℝ (Fin 2)) _) hroot)

end DefectTQFT.AGS
