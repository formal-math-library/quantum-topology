/-
Lemmas only: the sheets of a curve as coordinates of its domain.
-/
import Canon.Lemmas.BareCurves.Node.FlatPlanes
import Canon.Lemmas.BareCurves.Node.SheetSeries

/-!
# The coordinates of the sheets

Near the sheets of a curve the first coordinate of the flat chart is a coordinate of the curve.

## Main results

* `BareCurves.HasSheets.map_nhdsWithin`: the neighbourhoods of the points of the sheets.
* `BareCurves.HasSheets.exists_det_pos`: the coordinate is oriented.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.HasSheets

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Type} {J' : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ} {u : S → X} {φ : ℝ → X → Fin 3 → ℂ}
  {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ} {κ : Fin n → ℂ → S} {a : ℂ}

/-- The points of the sheets belong to one value of the coordinate only. -/
theorem eq_and_eq (h : HasSheets J' i t₀ u φ U Ω κ) {k l : Fin n} {b : ℂ} (ha : a ∈ Ω) (hb : b ∈ Ω)
    (he : κ k a = κ l b) : k = l ∧ a = b := by
  refine ⟨not_not.1 fun hkl => (h.disjoint k l hkl).le_bot ⟨⟨a, ha, rfl⟩, b, hb, he.symm⟩, ?_⟩
  rw [← h.apply_zero k a ha, he, h.apply_zero l b hb]

/-- The sheets carry the neighbourhoods of the points of the disc to those of their values. -/
theorem map_nhdsWithin (h : HasSheets J' i t₀ u φ U Ω κ) (k : Fin n) (ha : a ∈ Ω) :
    map (κ k) (𝓝[Ω] a) = 𝓝 (κ k a) := by
  rw [nhdsWithin_eq_map_subtype_coe ha, map_map]
  exact (h.isOpenEmbedding k).map_nhds_eq ⟨a, ha⟩

theorem uniqueDiffOn (h : HasSheets J' i t₀ u φ U Ω κ) : UniqueDiffOn ℝ Ω := by
  rcases h.domain with rfl | rfl
  · rw [Series.halfDisc_eq]
    refine UniqueDiffOn.inter (uniqueDiffOn_convex (convex_halfSpace_im_ge 0) ?_) isOpen_ball
    rw [Complex.interior_setOfPred_le_im]
    exact ⟨Complex.I, by simp⟩
  · exact isOpen_ball.uniqueDiffOn

/-- The closed parts of the disc off its border are compact. -/
theorem isCompact_inter (h : HasSheets J' i t₀ u φ U Ω κ) {R : ℝ} (hR : R < 2) :
    IsCompact (Ω ∩ {a | ‖a‖ ≤ R}) := by
  rcases h.domain with rfl | rfl
  · have h2 : halfDisc 2 ∩ {a : ℂ | ‖a‖ ≤ R} = {a | 0 ≤ a.im} ∩ closedBall 0 R := by
      ext a
      simp only [halfDisc, mem_inter_iff, mem_ofPred_eq, mem_closedBall_zero_iff]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_lt hR⟩, h.2⟩⟩
    rw [h2]
    exact (isCompact_closedBall _ _).inter_left
      (isClosed_le continuous_const Complex.continuous_im)
  · have h2 : ball 0 2 ∩ {a : ℂ | ‖a‖ ≤ R} = closedBall 0 R := by
      ext a
      simp only [mem_inter_iff, mem_ball_zero_iff, mem_ofPred_eq, mem_closedBall_zero_iff]
      exact ⟨fun h => h.2, fun h => ⟨h.trans_lt hR, h⟩⟩
    rw [h2]
    exact isCompact_closedBall _ _

/-- The points off the closed discs in the sheets are an open set. -/
theorem isOpen_off [T2Space S] (h : HasSheets J' i t₀ u φ U Ω κ) {R : ℝ} (hR : R < 2) :
    IsOpen {p | ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ R → p ≠ κ k a} := by
  have h1 := isClosed_iUnion_of_finite fun k => ((h.isCompact_inter hR).image_of_continuousOn
    ((h.contMDiffOn k).continuousOn.mono inter_subset_left)).isClosed
  convert h1.isOpen_compl using 1
  ext p
  simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and,
    mem_inter_iff]
  exact ⟨fun h k a ha hp => h k a ha.1 ha.2 hp.symm, fun h k a ha ha' hp => h k a ⟨ha, ha'⟩ hp.symm⟩

/-- The first coordinate of the chart is the inverse of the sheets. -/
theorem eventually_eq (h : HasSheets J' i t₀ u φ U Ω κ) (k : Fin n) (ha : a ∈ Ω) :
    ∀ᶠ p in 𝓝 (κ k a), φ t₀ (u p) 0 ∈ Ω ∧ κ k (φ t₀ (u p) 0) = p := by
  rw [← h.map_nhdsWithin k ha, eventually_map]
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [h.apply_zero k b hb]
  exact ⟨hb, rfl⟩

theorem contMDiffAt_apply (h : HasSheets J' i t₀ u φ U Ω κ) (k : Fin n) (ha : a ∈ Ω) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ∞ (φ t₀) (u (κ k a)) :=
  (h.isFlatChart.contMDiffOn.contMDiffAt (h.isFlatChart.isOpen.mem_nhds (h.mem k a ha).1)).comp
    (u (κ k a)) (contMDiffAt_const.prodMk contMDiffAt_id)

theorem contMDiffAt_apply_zero (h : HasSheets J' i t₀ u φ U Ω κ) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (k : Fin n) (ha : a ∈ Ω) : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun p => φ t₀ (u p) 0) (κ k a) :=
  (contMDiffAt_pi_space.1 ((h.contMDiffAt_apply k ha).comp (κ k a) (hu _))) 0

/-- **The first coordinate of the chart is an oriented coordinate** of the curve. -/
theorem exists_det_pos (h : HasSheets J' i t₀ u φ U Ω κ) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (k : Fin n) (ha : a ∈ Ω) (hu' : HasComplexPlaneAt (J' t₀) u (κ k a)) :
    ∃ A : ℂ →L[ℝ] ℂ, 0 < A.det ∧
      HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun p => φ t₀ (u p) 0) (κ k a)
        (A.comp (planeEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun p => φ t₀ (u p) 0) (κ k a)
  have hL : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun p => φ t₀ (u p) 0) (κ k a) L :=
    ((h.contMDiffAt_apply_zero hu k ha).mdifferentiableAt (by simp)).hasMFDerivAt
  let A : ℂ →L[ℝ] ℂ := L.comp (planeEquiv.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))
  have hA : A.comp (planeEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) = L :=
    ContinuousLinearMap.ext fun v => congrArg L (planeEquiv.symm_apply_apply v)
  refine ⟨A, h.isFlatChart.det_pos (h.mem k a ha).1 hu' (fun h0 => ?_) (j := 0) fun v => ?_,
    hA ▸ hL⟩
  · let K : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) (κ k) Ω a
    have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℂ) (𝓡∂ 2) (κ k) Ω a K :=
      ((h.contMDiffOn k a ha).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have h2 : HasFDerivWithinAt (fun b => b) (L.comp K) Ω a :=
      (hL.comp_hasMFDerivWithinAt a h1).hasFDerivWithinAt.congr
        (fun b hb => (h.apply_zero k b hb).symm) (h.apply_zero k a ha).symm
    have h3 := DFunLike.congr_fun ((h.uniqueDiffOn a ha).eq h2 (hasFDerivWithinAt_id a Ω)) 1
    rw [← hA, h0] at h3
    exact zero_ne_one h3
  · have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) 0).hasMFDerivAt).comp
      (κ k a) ((((h.contMDiffAt_apply k ha).mdifferentiableAt (by simp)).hasMFDerivAt).comp
        (κ k a) ((hu (κ k a)).mdifferentiableAt (by simp)).hasMFDerivAt)
    exact (DFunLike.congr_fun (hasMFDerivAt_unique h1 hL) v).trans
      (congrArg L (planeEquiv.symm_apply_apply v).symm)

end BareCurves.HasSheets
