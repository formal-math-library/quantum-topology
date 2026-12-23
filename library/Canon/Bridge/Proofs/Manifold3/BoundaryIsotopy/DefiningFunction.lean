/-
Defining functions of properly embedded surfaces in 3-manifolds.
-/
import Canon.Geometry.Manifold.ProperlyEmbedded
import Canon.Lemmas.Checks.Manifold.NeatCurve
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Defining functions of properly embedded surfaces

A properly embedded surface in a compact 3-manifold that separates a closed region from the rest is
the zero set of a smooth function that is regular along the boundary and has the region as the set
where it is not positive.

## Main results

* `Manifold3.exists_localDefining`: near each of its points a properly embedded surface is the zero
  set of a coordinate that is regular along the boundary.
* `Manifold3.exists_definingFunction`: the function on the whole manifold.
-/

open Set Filter Function Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

section Chart

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]
  {φ : OpenPartialHomeomorph X (EuclideanHalfSpace n)}

/-- The inverse of a chart, read in the space of the half-space. -/
theorem symm_model_symm_apply {x : X} (hx : x ∈ φ.source) : φ.symm ((𝓡∂ n).symm (φ x).val) = x := by
  rw [show (φ x).val = (𝓡∂ n) (φ x) from rfl, (𝓡∂ n).left_inv, φ.left_inv hx]

/-- Points of the half-space near a point of the target of a chart are coordinates. -/
theorem exists_chart_val_eq {V : Set X} (hV : IsOpen V) {x₀ : X} (hx₀ : x₀ ∈ φ.source)
    (hxV : x₀ ∈ V) :
    ∃ ε > (0 : ℝ), ∀ u ∈ Metric.ball (φ x₀).val ε, 0 ≤ u 0 → ∃ x ∈ φ.source ∩ V, (φ x).val = u := by
  obtain ⟨O, hO, hOs⟩ := isOpen_induced_iff.1 (φ.isOpen_image_source_inter hV)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO _
    ((Set.ext_iff.1 hOs (φ x₀)).2 ⟨x₀, ⟨hx₀, hxV⟩, rfl⟩)
  refine ⟨ε, hε, fun u hu h0 => ?_⟩
  obtain ⟨x, hx, h⟩ := (Set.ext_iff.1 hOs ⟨u, h0⟩).1 (hball hu)
  exact ⟨x, hx, congrArg Subtype.val h⟩

/-- The part of a chart in a convex set is connected if all points of the half-space in this set are
coordinates. -/
theorem isPreconnected_chart_preimage {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    (h : ∀ y ∈ C, 0 ≤ y 0 → ∃ x ∈ φ.source, (φ x).val = y) :
    IsPreconnected {x ∈ φ.source | (φ x).val ∈ C} := by
  have h1 : {x ∈ φ.source | (φ x).val ∈ C} =
      (fun y => φ.symm ((𝓡∂ n).symm y)) '' (C ∩ {y | 0 ≤ y 0}) := by
    ext x
    constructor
    · rintro ⟨hx, hxC⟩
      exact ⟨(φ x).val, ⟨hxC, (φ x).2⟩, symm_model_symm_apply hx⟩
    · rintro ⟨y, ⟨hy, hy0⟩, rfl⟩
      obtain ⟨x, hx, rfl⟩ := h y hy hy0
      dsimp only
      rw [symm_model_symm_apply hx]
      exact ⟨hx, hy⟩
  rw [h1]
  refine (hC.inter (convex_halfSpace_ge (EuclideanSpace.proj 0).isLinear 0)).isPreconnected.image _
    (φ.continuousOn_symm.comp (𝓡∂ n).continuous_symm.continuousOn ?_)
  rintro y ⟨hy, hy0⟩
  obtain ⟨x, hx, rfl⟩ := h y hy hy0
  rw [show (φ x).val = (𝓡∂ n) (φ x) from rfl, (𝓡∂ n).left_inv]
  exact φ.map_source hx

variable [ChartedSpace (EuclideanHalfSpace n) X]

/-- A linear coordinate of a chart that is not constant along the boundary of the half-space is
regular along the boundary of the manifold. -/
theorem exists_mfderiv_coordinate_pos (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ X)
    {Λ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {w : EuclideanSpace ℝ (Fin n)} (hw0 : w 0 = 0)
    (hw : Λ w = 1) {x : X} (hx : x ∈ φ.source) :
    ∃ v : EuclideanSpace ℝ (Fin n), (x ∈ (𝓡∂ n).boundary X → v 0 = 0) ∧
      (0 : ℝ) < mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) (fun x => Λ (φ x).val) x v := by
  set y : EuclideanSpace ℝ (Fin n) := (φ x).val
  obtain ⟨ε, hε, hsurj⟩ := exists_chart_val_eq isOpen_univ hx (mem_univ x)
  have hy0 : 0 ≤ y 0 := (φ x).2
  have hs0 : ∀ s : ℝ, 0 ≤ (y + s • w) 0 := fun s => by simpa [hw0] using hy0
  have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), y + s • w ∈ Metric.ball y ε :=
    (show Continuous fun s : ℝ => y + s • w by fun_prop).continuousAt.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (by simpa using hε))
  let p : ℝ → X := fun s => φ.symm ((𝓡∂ n).symm (y + s • w))
  have hpx : p 0 = x := by
    simp only [p, zero_smul, add_zero]
    exact symm_model_symm_apply hx
  have hpφ : ∀ᶠ s in 𝓝 (0 : ℝ), p s ∈ φ.source ∧ (φ (p s)).val = y + s • w := by
    filter_upwards [hmem] with s hs
    obtain ⟨x', ⟨hx', -⟩, he⟩ := hsurj _ hs (hs0 s)
    have : p s = x' := by
      simp only [p, ← he]
      exact symm_model_symm_apply hx'
    rw [this]
    exact ⟨hx', he⟩
  have hp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ n) p 0 := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ n) ∞ fun s : ℝ => (𝓡∂ n).symm (y + s • w) := by
      rw [← contMDiffOn_univ]
      refine (𝓡∂ n).contMDiffOn_symm.comp
        (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffOn fun s _ => ?_
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hs0 s
    have h2 : (𝓡∂ n).symm (y + (0 : ℝ) • w) ∈ φ.target := by
      rw [zero_smul, add_zero, show y = (𝓡∂ n) (φ x) from rfl, (𝓡∂ n).left_inv]
      exact φ.map_source hx
    exact (((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_target.mem_nhds h2)).comp (0 : ℝ) h1.contMDiffAt).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, ℝ) (fun x => Λ (φ x).val) (p 0) := by
    refine ContMDiffAt.mdifferentiableAt (n := ∞)
      ((Λ.contMDiff.comp (𝓡∂ n).contMDiff).contMDiffAt.comp (p 0)
        ((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds ?_))) (by simp)
    rwa [hpx]
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((fun x => Λ (φ x).val) ∘ p) 0
      (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) := by
    have h : HasDerivAt (fun s : ℝ => Λ y + s) 1 0 := (hasDerivAt_id _).const_add _
    refine h.hasFDerivAt.hasMFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [hpφ] with s hs
    simp [hs.2, hw]
  have h2 := congrArg (fun T : ℝ →L[ℝ] ℝ => T 1)
    (hasMFDerivAt_unique (hg.hasMFDerivAt.comp (0 : ℝ) hp.hasMFDerivAt) h1)
  have h3 : ∃ v : EuclideanSpace ℝ (Fin n), (p 0 ∈ (𝓡∂ n).boundary X → v 0 = 0) ∧
      (0 : ℝ) < mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) (fun x => Λ (φ x).val) (p 0) v :=
    ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡∂ n) p 0 (1 : ℝ), fun hb => Manifold.mfderiv_apply_zero_eq_zero hp
      BoundarylessManifold.isInteriorPoint hb _,
      lt_of_lt_of_eq one_pos (h2.trans (one_smul ℝ (1 : ℝ))).symm⟩
  rwa [hpx] at h3

/-- A function that is not negative where `g` is positive does not decrease in a direction along the
boundary in which `g` grows. -/
theorem mfderiv_nonneg_of_imp {g h : X → ℝ} {x : X} (hg : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, ℝ) g x)
    (hh : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, ℝ) h x) (hg0 : g x = 0) (hh0 : h x = 0)
    (hgh : ∀ᶠ y in 𝓝 x, 0 < g y → 0 ≤ h y) {v : EuclideanSpace ℝ (Fin n)}
    (hv0 : x ∈ (𝓡∂ n).boundary X → v 0 = 0)
    (hv : (0 : ℝ) < mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) g x v) :
    (0 : ℝ) ≤ mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) h x v := by
  have hline : Tendsto (fun t : ℝ => extChartAt (𝓡∂ n) x x + t • v) (𝓝[>] 0)
      (𝓝 (extChartAt (𝓡∂ n) x x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous fun t : ℝ => extChartAt (𝓡∂ n) x x + t • v).tendsto' _ _ (by simp))
  have hrange : ∀ᶠ t : ℝ in 𝓝[>] 0, extChartAt (𝓡∂ n) x x + t • v ∈ range (𝓡∂ n) := by
    rcases (𝓡∂ n).isInteriorPoint_or_isBoundaryPoint x with hx | hx
    · exact (hline.eventually (isOpen_interior.mem_nhds hx)).mono fun t ht => interior_subset ht
    · refine .of_forall fun t => ?_
      have h0 : extChartAt (𝓡∂ n) x x ∈ range (𝓡∂ n) := mem_range_self _
      rw [range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq] at h0 ⊢
      rwa [PiLp.add_apply, PiLp.smul_apply, hv0 hx, smul_zero, add_zero]
  have key : ∀ f : X → ℝ, MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, ℝ) f x → f x = 0 →
      Tendsto (fun t : ℝ => t⁻¹ * f ((extChartAt (𝓡∂ n) x).symm (extChartAt (𝓡∂ n) x x + t • v)))
        (𝓝[>] 0) (𝓝 (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f x v)) := fun f hf h0 => by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f x
    have hd : HasFDerivWithinAt (f ∘ (extChartAt (𝓡∂ n) x).symm) L (range (𝓡∂ n))
        (extChartAt (𝓡∂ n) x x) := hf.hasMFDerivAt.2
    have := hd.lim (tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous fun t : ℝ => t • v).tendsto' _ _ (zero_smul _ _))) hrange
      (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t ht =>
        (inv_smul_smul₀ (ne_of_gt ht) v).symm))
    simp only [comp_apply, extChartAt_to_inv, h0, sub_zero] at this
    exact this
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < g ((extChartAt (𝓡∂ n) x).symm (extChartAt (𝓡∂ n) x x + t • v)) := by
    filter_upwards [(key g hg hg0).eventually (lt_mem_nhds hv), self_mem_nhdsWithin] with t ht ht0
    exact (mul_pos_iff_of_pos_left (inv_pos.2 ht0)).1 ht
  have hx : Tendsto (fun t : ℝ => (extChartAt (𝓡∂ n) x).symm (extChartAt (𝓡∂ n) x x + t • v))
      (𝓝[>] 0) (𝓝 x) := by
    have := (continuousAt_extChartAt_symm (I := 𝓡∂ n) x).tendsto.comp hline
    rwa [extChartAt_to_inv] at this
  refine ge_of_tendsto (key h hh hh0) ?_
  filter_upwards [hpos, hx.eventually hgh, self_mem_nhdsWithin] with t ht hgt ht0
  exact mul_nonneg (inv_pos.2 ht0).le (hgt ht)

end Chart

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {i : S → M}

/-- **Local defining functions.**  Near each of its points a properly embedded surface is the zero
set of a coordinate that is regular along the boundary and whose two sides are connected. -/
theorem exists_localDefining (hi : Manifold.IsProperlyEmbedded (𝓡∂ 2) (𝓡∂ 3) i) (x₀ : S) :
    ∃ (V : Set M) (g : M → ℝ), IsOpen V ∧ i x₀ ∈ V ∧ ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g V ∧
      (∀ q ∈ V, q ∈ range i ↔ g q = 0) ∧ IsPreconnected {q ∈ V | 0 < g q} ∧
      IsPreconnected {q ∈ V | g q < 0} ∧
      ∀ q ∈ V, ∃ v : EuclideanSpace ℝ (Fin 3), (q ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
        (0 : ℝ) < mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q v := by
  have h := hi.isSmoothEmbedding.isImmersion.isImmersionAt x₀
  set φ := h.domChart
  set ψ := h.codChart
  set L := h.equiv
  have hφ := h.domChart_mem_maximalAtlas
  have hψ := h.codChart_mem_maximalAtlas
  have hxφ : x₀ ∈ φ.source := h.mem_domChart_source
  have hyψ : i x₀ ∈ ψ.source := h.mem_codChart_source
  have hsrc : ∀ x ∈ φ.source, i x ∈ ψ.source := fun x hx => h.source_subset_preimage_source hx
  have hi0 : ∀ x ∈ φ.source, (ψ (i x)).val = L ((φ x).val, 0) := fun x hx => by
    have h1 := h.writtenInCharts ((φ.extend (𝓡∂ 2)).map_source (by simpa using hx))
    simp only [comp_apply] at h1
    rwa [φ.extend_left_inv hx] at h1
  -- the surface near the point
  obtain ⟨V₁, hV₁, hV₁φ⟩ := hi.isSmoothEmbedding.isEmbedding.isInducing.isOpen_iff.1 φ.open_source
  have hbd : ∀ x ∈ φ.source, ((φ x).val 0 = 0 ↔ (ψ (i x)).val 0 = 0) := fun x hx => by
    rw [← Checks.NeatCurve.isBoundaryPoint_iff_chart_apply_zero hφ hx,
      ← Checks.NeatCurve.isBoundaryPoint_iff_chart_apply_zero hψ (hsrc x hx)]
    exact (Set.ext_iff.1 hi.preimage_boundary x).symm
  set u₀ : EuclideanSpace ℝ (Fin 2) := (φ x₀).val with hu₀
  obtain ⟨ε₁, hε₁, hsurj⟩ := exists_chart_val_eq isOpen_univ hxφ (mem_univ x₀)
  -- the plane of the surface runs into the boundary from the side of the surface
  have hpos : ∀ u ∈ Metric.ball u₀ ε₁, 0 < u 0 → 0 < (L (u, 0)) 0 := fun u hu h0 => by
    obtain ⟨x, ⟨hx, -⟩, rfl⟩ := hsurj u hu h0.le
    rw [← hi0 x hx]
    exact lt_of_le_of_ne (ψ (i x)).2 fun h => h0.ne' ((hbd x hx).2 h.symm)
  obtain ⟨ε, hε, hεε, hside⟩ : ∃ ε > (0 : ℝ), ε ≤ ε₁ ∧
      ∀ u ∈ Metric.ball u₀ ε, 0 ≤ (L (u, 0)) 0 → 0 ≤ u 0 := by
    have h00 : 0 ≤ u₀ 0 := (φ x₀).2
    rcases h00.eq_or_lt with h0 | h0
    · refine ⟨ε₁, hε₁, le_rfl, fun u hu hL => not_lt.1 fun hneg => ?_⟩
      have h1 := hpos (u₀ - (u - u₀)) (by
        simpa [dist_eq_norm, norm_sub_rev] using hu) (by simp [← h0, hneg])
      have h2 : L (u₀ - (u - u₀), 0) = L (u₀, 0) - (L (u, 0) - L (u₀, 0)) := by
        rw [← map_sub, ← map_sub]
        simp
      have h3 : (L (u₀, 0)) 0 = 0 := by
        rw [hu₀, ← hi0 x₀ hxφ]
        exact (hbd x₀ hxφ).1 h0.symm
      rw [h2] at h1
      simp only [PiLp.sub_apply, h3] at h1
      linarith
    · refine ⟨min ε₁ (u₀ 0), lt_min hε₁ h0, min_le_left _ _, fun u hu _ => ?_⟩
      have h1 : |(u - u₀) 0| ≤ ‖u - u₀‖ := by
        simpa using PiLp.norm_apply_le (u - u₀) 0
      have h2 := (mem_ball_iff_norm.1 hu).trans_le (min_le_right _ _)
      rw [PiLp.sub_apply] at h1
      linarith [(abs_le.1 h1).1]
  -- the coordinate across the surface
  have : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2) × h.complement) :=
    L.symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ h.complement :=
    Module.Finite.of_surjective (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) h.complement)
      LinearMap.snd_surjective
  have hfr : finrank ℝ h.complement = finrank ℝ ℝ := by
    have := L.toLinearEquiv.finrank_eq
    rw [finrank_prod] at this
    simp at this
    simp
    omega
  let κ : h.complement ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq hfr
  let Λ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (κ : h.complement →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (L.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) × h.complement))
  have hΛL : ∀ u f, Λ (L (u, f)) = κ f := fun u f => by simp [Λ]
  have hΛ0 : ∀ y, Λ y = 0 → y = L ((L.symm y).1, 0) := fun y hy => by
    have : (L.symm y).2 = 0 := κ.injective (hy.trans (map_zero κ).symm)
    rw [← this, Prod.mk.eta, L.apply_symm_apply]
  set p₀ : EuclideanSpace ℝ (Fin 3) := (ψ (i x₀)).val with hp₀
  obtain ⟨r₁, hr₁, hr₁s⟩ := exists_chart_val_eq hV₁ hyψ
    (by rw [← mem_preimage, hV₁φ]; exact hxφ)
  obtain ⟨r₂, hr₂, hr₂s⟩ := Metric.mem_nhds_iff.1
    ((continuous_fst.comp L.symm.continuous).continuousAt.preimage_mem_nhds (x := p₀)
      (Metric.ball_mem_nhds _ hε))
  have hfst : (L.symm p₀).1 = u₀ := by rw [hp₀, hi0 x₀ hxφ, L.symm_apply_apply]
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hsurjV : ∀ y ∈ Metric.ball p₀ r, 0 ≤ y 0 → ∃ q ∈ ψ.source ∩ V₁, (ψ q).val = y :=
    fun y hy => hr₁s y (Metric.ball_subset_ball (min_le_left _ _) hy)
  have hV : IsOpen (ψ.source ∩ ψ ⁻¹' (Subtype.val ⁻¹' Metric.ball p₀ r)) :=
    ψ.isOpen_inter_preimage (Metric.isOpen_ball.preimage continuous_subtype_val)
  -- a direction across the surface along the boundary
  obtain ⟨w, hw0, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin 3), w 0 = 0 ∧ Λ w = 1 := by
    set u₁ : EuclideanSpace ℝ (Fin 2) := u₀ + (ε₁ / 2) • EuclideanSpace.single 0 1 with hu₁
    have h1 : 0 < (L (u₁, 0)) 0 := hpos u₁ (by
      rw [mem_ball_iff_norm, hu₁, add_sub_cancel_left, norm_smul, PiLp.norm_single, norm_one,
        mul_one, Real.norm_of_nonneg (half_pos hε₁).le]
      exact half_lt_self hε₁) (by
        have : 0 ≤ u₀ 0 := (φ x₀).2
        simp [hu₁]
        linarith)
    refine ⟨L (0, κ.symm 1) - ((L (0, κ.symm 1)) 0 / (L (u₁, 0)) 0) • L (u₁, 0), ?_, ?_⟩
    · simp [div_mul_cancel₀ _ h1.ne']
    · rw [map_sub, map_smul, hΛL, hΛL]
      simp
  refine ⟨ψ.source ∩ ψ ⁻¹' (Subtype.val ⁻¹' Metric.ball p₀ r), fun q => Λ (ψ q).val, hV,
    ⟨hyψ, Metric.mem_ball_self hr⟩, ?_, fun q hq => ⟨?_, fun hq0 => ?_⟩, ?_, ?_, fun q hq => ?_⟩
  · exact ((Λ.contMDiff.comp (𝓡∂ 3).contMDiff).comp_contMDiffOn
      (contMDiffOn_of_mem_maximalAtlas hψ)).mono inter_subset_left
  · rintro ⟨x, rfl⟩
    obtain ⟨q', hq', he⟩ := hsurjV _ hq.2 (ψ (i x)).2
    have hx : x ∈ φ.source := by
      rw [← hV₁φ, mem_preimage, ← ψ.injOn hq'.1 hq.1 (Subtype.ext he)]
      exact hq'.2
    show Λ (ψ (i x)).val = 0
    rw [hi0 x hx, hΛL, map_zero]
  · have h1 := hΛ0 _ hq0
    have h2 : (L.symm (ψ q).val).1 ∈ Metric.ball u₀ ε := by
      rw [← hfst]
      exact hr₂s (Metric.ball_subset_ball (min_le_right _ _) hq.2)
    obtain ⟨x, ⟨hx, -⟩, hxu⟩ := hsurj _ (Metric.ball_subset_ball hεε h2)
      (hside _ h2 (by rw [← h1]; exact (ψ q).2))
    refine ⟨x, ψ.injOn (hsrc x hx) hq.1 (Subtype.ext ?_)⟩
    rw [hi0 x hx, hxu, ← h1]
  · have h1 := isPreconnected_chart_preimage (φ := ψ)
      ((convex_ball p₀ r).inter (convex_halfSpace_gt Λ.isLinear 0)) fun y hy hy0 =>
      (hsurjV y hy.1 hy0).imp fun q hq => ⟨hq.1.1, hq.2⟩
    convert h1 using 1
    exact ext fun q => and_assoc
  · have h1 := isPreconnected_chart_preimage (φ := ψ)
      ((convex_ball p₀ r).inter (convex_halfSpace_lt Λ.isLinear 0)) fun y hy hy0 =>
      (hsurjV y hy.1 hy0).imp fun q hq => ⟨hq.1.1, hq.2⟩
    convert h1 using 1
    exact ext fun q => and_assoc
  · exact exists_mfderiv_coordinate_pos hψ hw0 hw hq.1

/-- **Local defining functions with a sign.**  If a properly embedded surface lies in a closed set
`R`, which is open off the surface and has the surface in the closure of both sides, then near each
point of the surface `R` is where a defining function is not positive. -/
theorem exists_localDefining_sign (hi : Manifold.IsProperlyEmbedded (𝓡∂ 2) (𝓡∂ 3) i) {R : Set M}
    (hR : IsClosed R) (hiR : range i ⊆ R) (hRo : IsOpen (R \ range i)) {x₀ : S}
    (hin : i x₀ ∈ closure (R \ range i)) (hout : i x₀ ∈ closure Rᶜ) :
    ∃ (V : Set M) (g : M → ℝ), IsOpen V ∧ i x₀ ∈ V ∧ ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g V ∧
      (∀ q ∈ V, q ∈ range i ↔ g q = 0) ∧ (∀ q ∈ V, q ∈ R ↔ g q ≤ 0) ∧
      ∀ q ∈ V, ∃ v : EuclideanSpace ℝ (Fin 3), (q ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
        (0 : ℝ) < mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q v := by
  obtain ⟨V, g, hV, hxV, hg, hgi, hpos, hneg, hreg⟩ := exists_localDefining hi x₀
  -- each side is inside or outside
  have hside : ∀ A : Set M, IsPreconnected A → Disjoint A (range i) → A ⊆ R \ range i ∨ A ⊆ Rᶜ := by
    intro A hA hAi
    refine hA.subset_or_subset hRo hR.isOpen_compl
      (disjoint_left.2 fun q hq hq' => hq' hq.1) fun q hq => ?_
    by_cases hqR : q ∈ R
    · exact .inl ⟨hqR, disjoint_left.1 hAi hq⟩
    · exact .inr hqR
  have hp := hside _ hpos (disjoint_left.2 fun q hq hqi => hq.2.ne' ((hgi q hq.1).1 hqi))
  have hn := hside _ hneg (disjoint_left.2 fun q hq hqi => hq.2.ne ((hgi q hq.1).1 hqi))
  obtain ⟨a, haV, haR⟩ := mem_closure_iff.1 hin V hV hxV
  obtain ⟨b, hbV, hbR⟩ := mem_closure_iff.1 hout V hV hxV
  have ha0 : g a ≠ 0 := fun h => haR.2 ((hgi a haV).2 h)
  have hb0 : g b ≠ 0 := fun h => hbR (hiR ((hgi b hbV).2 h))
  have hzero : ∀ q ∈ V, g q = 0 → q ∈ R := fun q hq h => hiR ((hgi q hq).2 h)
  rcases hp with hp | hp <;> rcases hn with hn | hn
  · exact (hb0.lt_or_gt.elim (fun h => hbR (hn ⟨hbV, h⟩).1) fun h => hbR (hp ⟨hbV, h⟩).1).elim
  · refine ⟨V, -g, hV, hxV, hg.neg, fun q hq => (hgi q hq).trans (by simp), fun q hq => ?_,
      fun q hq => ?_⟩
    · rw [Pi.neg_apply, neg_nonpos]
      refine ⟨fun h => not_lt.1 fun h' => hn ⟨hq, h'⟩ h, fun h => ?_⟩
      rcases h.eq_or_lt with h | h
      exacts [hzero q hq h.symm, (hp ⟨hq, h⟩).1]
    · obtain ⟨v, hv0, hv⟩ := hreg q hq
      refine ⟨-v, fun h => by simp [hv0 h], lt_of_lt_of_eq hv ?_⟩
      let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q
      rw [mfderiv_neg]
      exact ((neg_apply L (-v)).trans (by rw [map_neg, neg_neg]; rfl)).symm
  · refine ⟨V, g, hV, hxV, hg, hgi, fun q hq => ⟨fun h => not_lt.1 fun h' => hp ⟨hq, h'⟩ h,
      fun h => ?_⟩, hreg⟩
    rcases h.eq_or_lt with h | h
    exacts [hzero q hq h, (hn ⟨hq, h⟩).1]
  · exact (ha0.lt_or_gt.elim (fun h => hn ⟨haV, h⟩ haR.1) fun h => hp ⟨haV, h⟩ haR.1).elim

/-- **A defining function.**  If a properly embedded surface lies in a closed set `R`, which is open
off the surface and has the surface in the closure of both sides, then a smooth function vanishes
exactly on the surface, regularly along the boundary, and is not positive exactly on `R`. -/
theorem exists_definingFunction [T2Space M] [CompactSpace M]
    (hi : Manifold.IsProperlyEmbedded (𝓡∂ 2) (𝓡∂ 3) i) {R : Set M} (hR : IsClosed R)
    (hiR : range i ⊆ R) (hRo : IsOpen (R \ range i)) (hin : ∀ x, i x ∈ closure (R \ range i))
    (hout : ∀ x, i x ∈ closure Rᶜ) (hiC : IsClosed (range i)) :
    ∃ f : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ q, q ∈ range i ↔ f q = 0) ∧
      (∀ q, q ∈ R ↔ f q ≤ 0) ∧
      ∀ q ∈ range i, ∃ v : EuclideanSpace ℝ (Fin 3), (q ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
        (0 : ℝ) < mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q v := by
  classical
  choose V g hV hxV hg hgi hgR hreg using fun x : S =>
    exists_localDefining_sign hi hR hiR hRo (hin x) (hout x)
  -- the local functions, with one more off the surface
  let U : Option S → Set M := fun j => j.elim (range i)ᶜ V
  let G : Option S → M → ℝ := fun j => j.elim (fun q => if q ∈ R then -1 else 1) g
  have hU : ∀ j, IsOpen (U j) := fun j => by
    cases j
    exacts [hiC.isOpen_compl, hV _]
  have hG : ∀ j, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (G j) (U j) := fun j => by
    cases j
    · intro q hq
      refine ContMDiffAt.contMDiffWithinAt ?_
      by_cases hqR : q ∈ R
      · refine (contMDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hRo.mem_nhds ⟨hqR, hq⟩] with y hy using if_pos hy.1
      · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hR.isOpen_compl.mem_nhds hqR] with y hy using if_neg hy
    · exact hg _
  have hG0 : ∀ j, ∀ q ∈ U j, q ∈ range i ↔ G j q = 0 := fun j q hq => by
    cases j
    · refine iff_of_false hq ?_
      show (if q ∈ R then (-1 : ℝ) else 1) ≠ 0
      split_ifs <;> norm_num
    · exact hgi _ q hq
  have hGR : ∀ j, ∀ q ∈ U j, q ∈ R ↔ G j q ≤ 0 := fun j q hq => by
    cases j
    · show q ∈ R ↔ (if q ∈ R then (-1 : ℝ) else 1) ≤ 0
      split_ifs with h
      exacts [iff_of_true h (by norm_num), iff_of_false h (by norm_num)]
    · exact hgR _ q hq
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU fun q _ => by
    by_cases hq : q ∈ range i
    · obtain ⟨x, rfl⟩ := hq
      exact mem_iUnion.2 ⟨some x, hxV x⟩
    · exact mem_iUnion.2 ⟨none, hq⟩
  obtain ⟨w, hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 3) (s := (univ : Set M))
    isClosed_univ (fun j : t => U j) (fun j => hU j) fun x hx => by
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨j, hj⟩, hxj⟩
  have hwU : ∀ j q, w j q ≠ 0 → q ∈ U j := fun j q hq => hw j (subset_tsupport _ hq)
  let f : M → ℝ := fun q => ∑ᶠ j, w j q • G j q
  have hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f :=
    hw.contMDiff_finsum_smul (fun j => hU j) fun j => hG j
  have hsum : ∀ q, f q = ∑ j, w j q * G j q := fun q => finsum_eq_sum_of_fintype _
  have hle : ∀ q ∈ R, ∀ j, w j q * G j q ≤ 0 := fun q hq j => by
    by_cases h : w j q = 0
    · rw [h, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (w.nonneg j q) ((hGR j q (hwU j q h)).1 hq)
  have hge : ∀ q ∉ R, ∀ j, 0 ≤ w j q * G j q := fun q hq j => by
    by_cases h : w j q = 0
    · rw [h, zero_mul]
    · exact mul_nonneg (w.nonneg j q) (not_le.1 fun h' => hq ((hGR j q (hwU j q h)).2 h')).le
  have hf0 : ∀ q ∈ range i, f q = 0 := fun q hq => (hsum q).trans
    (Finset.sum_eq_zero fun j _ => by
      by_cases h : w j q = 0
      · rw [h, zero_mul]
      · rw [(hG0 j q (hwU j q h)).1 hq, mul_zero])
  have hfneg : ∀ q ∈ R \ range i, f q < 0 := fun q hq => by
    obtain ⟨j, hj⟩ := w.exists_pos_of_mem (mem_univ q)
    rw [hsum]
    refine Finset.sum_neg' (fun j _ => hle q hq.1 j) ⟨j, Finset.mem_univ _, ?_⟩
    have hq' := hwU j q hj.ne'
    exact mul_neg_of_pos_of_neg hj (lt_of_le_of_ne ((hGR j q hq').1 hq.1) fun h =>
      hq.2 ((hG0 j q hq').2 h))
  have hfpos : ∀ q ∉ R, 0 < f q := fun q hq => by
    obtain ⟨j, hj⟩ := w.exists_pos_of_mem (mem_univ q)
    rw [hsum]
    refine Finset.sum_pos' (fun j _ => hge q hq j) ⟨j, Finset.mem_univ _, ?_⟩
    exact mul_pos hj (not_le.1 fun h' => hq ((hGR j q (hwU j q hj.ne')).2 h'))
  refine ⟨f, hf, fun q => ⟨hf0 q, fun h => ?_⟩, fun q => ⟨fun hq => ?_, fun h => ?_⟩,
    fun q hq => ?_⟩
  · by_contra hq
    by_cases hqR : q ∈ R
    exacts [(hfneg q ⟨hqR, hq⟩).ne h, (hfpos q hqR).ne' h]
  · by_cases hqi : q ∈ range i
    exacts [(hf0 q hqi).le, (hfneg q ⟨hq, hqi⟩).le]
  · exact by_contra fun hq => (hfpos q hq).not_ge h
  · obtain ⟨⟨_ | x, hjt⟩, hj⟩ := w.exists_pos_of_mem (mem_univ q)
    · exact (hwU _ q hj.ne' hq).elim
    set j : t := ⟨some x, hjt⟩
    have hqV : q ∈ V x := hwU j q hj.ne'
    obtain ⟨v, hv0, hv⟩ := hreg x q hqV
    have hfd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f q := hf.mdifferentiableAt (by simp)
    have hgd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (g x) q :=
      ((hg x).contMDiffAt ((hV x).mem_nhds hqV)).mdifferentiableAt (by simp)
    -- compare with a small multiple of the local function
    set c : ℝ := w j q / 2
    have hd := hfd.hasMFDerivAt.sub (hgd.hasMFDerivAt.const_smul c)
    have h1 := mfderiv_nonneg_of_imp hgd hd.mdifferentiableAt ((hgi x q hqV).1 hq)
      (show f q - c * g x q = 0 by rw [hf0 q hq, (hgi x q hqV).1 hq, mul_zero, sub_zero])
      (by
        filter_upwards [(hV x).mem_nhds hqV, (w j).contMDiff.continuous.continuousAt.eventually
          (lt_mem_nhds (half_lt_self hj))] with y hyV hyw hy
        show 0 ≤ f y - c * g x y
        have hyR : y ∉ R := fun h => ((hgR x y hyV).1 h).not_gt hy
        have h2 : w j y * g x y ≤ f y := (hsum y).symm ▸
          Finset.single_le_sum (f := fun j => w j y * G j y) (fun k _ => hge y hyR k)
            (Finset.mem_univ j)
        exact sub_nonneg.2 ((mul_lt_mul_of_pos_right hyw hy).le.trans h2)) hv0 hv
    rw [hd.mfderiv] at h1
    refine ⟨v, hv0, ?_⟩
    let L₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q
    let L₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (g x) q
    have h2 : 0 ≤ L₁ v - c * L₂ v := h1
    have h3 : 0 < c * L₂ v := mul_pos (half_pos hj) hv
    show 0 < L₁ v
    linarith

end Manifold3
