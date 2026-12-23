/-
A star is straight away from its apex.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.StraightDisc
import Canon.Lemmas.DefectTQFT.FRS.Net.Substar

/-!
# Stars away from the apex

At each of its points in the open disc other than the apex a star is a straight line of some
chart.

## Main results

* `DefectTQFT.Net.IsStar.eventually_ray`: near such a point it is one ray.
* `DefectTQFT.Net.IsStar.exists_straight`: it is straight there.
-/

open Set Filter Metric Topology
open scoped Manifold ContDiff

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {n : ℕ} {G : Set X} {D : Disc X} {θ : Fin n → ℝ → ℝ}

/-- Near a point of a ray other than the apex a star is this ray. -/
theorem IsStar.eventually_ray (h : IsStar G D θ) {p : X} (hp : p ∈ D.openPart)
    {j : Fin n} {ρ : ℝ} (hρ : 0 < ρ) (he : D.coord p = polar D.centre ρ (θ j ρ))
    {J : Set ℝ} (hJ : J ∈ 𝓝 ρ) : ∀ᶠ y in 𝓝 p, y ∈ G → y ∈ D.openPart ∧
      dist (D.coord y) D.centre ∈ J ∧
      D.coord y = polar D.centre (dist (D.coord y) D.centre)
        (θ j (dist (D.coord y) D.centre)) := by
  have hd : dist (D.coord p) D.centre = ρ := by rw [he, dist_polar, abs_of_pos hρ]
  have hdc : ContinuousAt (fun y => dist (D.coord y) D.centre) p :=
    ((D.chart.continuousAt_extend hp.1).dist continuousAt_const)
  have hdiff : ∀ i, i ≠ j → ∀ᶠ y in 𝓝 p, D.coord y ≠
      polar D.centre (dist (D.coord y) D.centre) (θ i (dist (D.coord y) D.centre)) := by
    intro i hij
    have hc : ContinuousAt (fun y => D.coord y -
        polar D.centre (dist (D.coord y) D.centre) (θ i (dist (D.coord y) D.centre))) p :=
      (D.chart.continuousAt_extend hp.1).sub
        (((continuous_polar D.centre continuous_id (h.continuous i)).continuousAt).comp hdc)
    refine (hc.eventually_ne (y := 0) ?_).mono fun y hy e => hy (sub_eq_zero.2 e)
    rw [hd, he, sub_ne_zero]
    intro e
    have e' : dir (θ j ρ) = dir (θ i ρ) := by
      simpa [polar, smul_right_inj hρ.ne'] using e
    exact hij (h.separated ρ ⟨hρ.le, hd ▸ (mem_ball.1 hp.2).le⟩ e'.symm)
  filter_upwards [D.isOpen_openPart.mem_nhds hp, hdc.preimage_mem_nhds (by rw [hd]; exact hJ),
    hdc.eventually_ne (show dist (D.coord p) D.centre ≠ 0 by rw [hd]; exact hρ.ne'),
    eventually_all.2 fun i => eventually_imp_distrib_left.2 (hdiff i)] with y hy hyJ hy0 hyd hyG
  refine ⟨hy, hyJ, ?_⟩
  rcases mem_insert_iff.1 ((h.mem_iff (D.openPart_subset_carrier hy)).1 hyG) with e | e
  · exact absurd (by rw [e, dist_self]) hy0
  obtain ⟨i, σ, hσ, e⟩ := mem_iUnion.1 e
  have hσd : dist (D.coord y) D.centre = σ := by rw [← e, dist_polar, abs_of_nonneg hσ.1]
  rcases eq_or_ne i j with rfl | hij
  · rw [hσd]; exact e.symm
  · exact absurd (by rw [hσd]; exact e.symm) (hyd i hij)

/-- A function smooth on an interval is near an inner point a smooth function on the line. -/
theorem exists_contDiff_eventuallyEq {f : ℝ → ℝ} {R ρ : ℝ} (hf : ContDiffOn ℝ ∞ f (Icc 0 R))
    (hρ : ρ ∈ Ioo 0 R) : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ φ =ᶠ[𝓝 ρ] f := by
  set m := min ρ (R - ρ) / 2 with hm
  have hm0 : 0 < m := half_pos (lt_min hρ.1 (by linarith [hρ.2]))
  have hm1 : m < ρ ∧ m < R - ρ :=
    ⟨by linarith [min_le_left ρ (R - ρ)], by linarith [min_le_right ρ (R - ρ)]⟩
  set χ : ContDiffBump ρ := ⟨m / 2, m, half_pos hm0, half_lt_self hm0⟩
  refine ⟨fun σ => χ σ * f σ, contDiff_iff_contDiffAt.2 fun σ => ?_, ?_⟩
  · by_cases hσ : σ ∈ tsupport χ
    · rw [χ.tsupport_eq, mem_closedBall, Real.dist_eq, abs_le] at hσ
      refine χ.contDiff.contDiffAt.mul (hf.contDiffAt (Icc_mem_nhds ?_ ?_))
      · linarith [hσ.1, show χ.rOut = m from rfl]
      · linarith [hσ.2, show χ.rOut = m from rfl]
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hσ] with y hy
      simp [hy]
  · filter_upwards [χ.eventuallyEq_one] with σ hσ
    simp [hσ]

/-- **A star is straight away from its apex.** -/
theorem IsStar.exists_straight [IsManifold (𝓡∂ 2) ∞ X] [T2Space X] (h : IsStar G D θ)
    (hG : (𝓡∂ 2).boundary X ⊆ G) {p : X}
    (hp : p ∈ G ∩ D.openPart) (hne : D.coord p ≠ D.centre) :
    ∃ (W : Disc X) (t : ℝ), W.centrePt = p ∧
      IsStar G W ![fun _ => t, fun _ => t + Real.pi] := by
  have hpc := D.openPart_subset_carrier hp.2
  obtain ⟨j, ρ, hρ, heq⟩ := mem_iUnion.1
    ((mem_insert_iff.1 ((h.mem_iff hpc).1 hp.1)).resolve_left hne)
  have hρ0 : 0 < ρ := hρ.1.lt_of_ne fun h0 => hne (by rw [← heq, ← h0]; exact polar_zero _ _)
  have hρR : ρ < D.radius := by
    have h1 := mem_ball.1 hp.2.2
    rwa [← heq, dist_polar, abs_of_pos hρ0] at h1
  have he : D.coord p = polar D.centre ρ (θ j ρ) := heq.symm
  obtain ⟨φ, hφ, hφθ⟩ := exists_contDiff_eventuallyEq (h.smooth j) ⟨hρ0, hρR⟩
  have hφρ : φ ρ = θ j ρ := hφθ.self_of_nhds
  set γ : ℝ → Plane := fun σ => polar D.centre σ (φ σ) with hγ
  have hγs : ContDiff ℝ ∞ γ :=
    contDiff_const.add (contDiff_id.smul (contDiff_dir.comp hφ))
  replace heq : polar D.centre ρ (φ ρ) = D.coord p := by rw [hφρ]; exact heq
  replace he : D.coord p = polar D.centre ρ (φ ρ) := heq.symm
  have he' : D.coord p = polar D.centre ρ (θ j ρ) := by rw [← hφρ]; exact he
  rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint p with hi | hb
  · -- inside: the ray is a regular curve
    have h0 : 0 < γ ρ 0 := by
      refine lt_of_le_of_ne (by rw [show γ ρ = D.coord p from heq]; exact D.coord_nonneg hp.2.1) fun e => ?_
      refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hi
        ((isBoundaryPoint_iff_zero D.chart hp.2.1).2 ?_)
      show D.coord p 0 = 0
      rw [← show γ ρ = D.coord p from heq, e]
    set c : ℝ → X := fun σ => D.coord.symm (γ σ) with hc
    have hcp : c ρ = p := by
      rw [hc]
      show D.coord.symm (polar D.centre ρ (φ ρ)) = p
      rw [← he, D.coord.left_inv (by rw [D.coord_source]; exact hp.2.1)]
    have hO : IsOpen (ball D.centre D.radius ∩ {z : Plane | 0 < z 0}) :=
      isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))
    have hOt : ball D.centre D.radius ∩ {z : Plane | 0 < z 0} ⊆ D.coord.target :=
      fun z hz => D.mem_target (ball_subset_closedBall hz.1) (show 0 ≤ z 0 from le_of_lt hz.2)
    have hγρ : γ ρ ∈ ball D.centre D.radius ∩ {z : Plane | 0 < z 0} :=
      ⟨by rw [mem_ball, hγ, dist_polar, abs_of_pos hρ0]; exact hρR, h0⟩
    have hev : ∀ᶠ σ in 𝓝 ρ, γ σ ∈ ball D.centre D.radius ∩ {z : Plane | 0 < z 0} :=
      hγs.continuous.continuousAt.eventually_mem (hO.mem_nhds hγρ)
    have hcs : ∀ᶠ σ in 𝓝 ρ, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c σ := by
      filter_upwards [hev] with σ hσ
      refine ContMDiffAt.comp (g := D.coord.symm) σ ?_ hγs.contMDiff.contMDiffAt
      refine ((contMDiffOn_extend_symm D.chart_mem).mono fun z hz => ?_).contMDiffAt
        (hO.mem_nhds hσ)
      have h := hOt hz
      rwa [Disc.coord, D.chart.extend_target, ← (𝓡∂ 2).image_eq] at h
    have hcG : ∀ᶠ σ in 𝓝 ρ, c σ ∈ G := by
      filter_upwards [hev, Ioo_mem_nhds hρ0 hρR, hφθ] with σ hσ hσR hσφ
      have ht := hOt hσ
      have hm : c σ ∈ D.carrier := ⟨D.coord_source ▸ D.coord.map_target ht, by
        rw [mem_preimage, D.coord.right_inv ht]; exact ball_subset_closedBall hσ.1⟩
      refine (h.mem_iff hm).2 ?_
      rw [D.coord.right_inv ht]
      exact mem_insert_of_mem _ (mem_iUnion.2 ⟨j, σ, Ioo_subset_Icc_self hσR, by simp [hγ, hσφ]⟩)
    have hv : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) c ρ (1 : ℝ) ≠ 0 := by
      intro hz
      have hcρ : c ρ ∈ D.chart.source := by rw [hcp]; exact hp.2.1
      have h1 := ((D.chart.contMDiffAt_extend D.chart_mem hcρ).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp ρ
          ((hcs.self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt)
      have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) (D.coord ∘ c) ρ (fderiv ℝ γ ρ) := by
        refine ((hγs.differentiable (by simp) ρ).hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq ?_
        filter_upwards [hev] with σ hσ using D.coord.right_inv (hOt hσ)
      have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h2 h1) (1 : ℝ)
      have h4 : fderiv ℝ γ ρ 1 = 0 := by
        refine h3.trans ?_
        show (mfderiv (𝓡∂ 2) 𝓘(ℝ, Plane) (D.chart.extend (𝓡∂ 2)) (c ρ))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) c ρ (1 : ℝ)) = 0
        rw [hz]
        exact map_zero _
      refine derivWithin_polar_ne_zero (R := D.radius) D.radius_pos
        hφ.contDiffOn D.centre ⟨hρ0.le, hρR.le⟩ ?_
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hρ0 hρR)]
      exact h4
    refine hcp ▸ exists_straight_of_curve (s₀ := ρ) (c := c) (hcp.symm ▸ hi) hcs hv hcG ?_
    intro J hJ
    rw [hcp]
    filter_upwards [h.eventually_ray hp.2 hρ0 he' (inter_mem hJ hφθ)] with y hy hyG
    obtain ⟨hyo, ⟨hyJ, hyφ⟩, hye⟩ := hy hyG
    refine ⟨_, hyJ, ?_⟩
    show D.coord.symm (polar D.centre _ (φ _)) = y
    rw [show φ _ = θ j _ from hyφ, ← hye,
      D.coord.left_inv (by rw [D.coord_source]; exact hyo.1)]
  · -- on the boundary the star is the boundary
    refine exists_straight_of_boundary hb ?_
    have hp0 : D.coord p 0 = 0 := (isBoundaryPoint_iff_zero D.chart hp.2.1).1 hb
    have hc0 : D.centre 0 = 0 := by
      by_contra hc0
      exact D.not_isBoundaryPoint (D.centred.resolve_left hc0) hpc hb
    set κ := D.coord p 1 - D.centre 1 with hκ
    have hκ0 : κ ≠ 0 := fun e => hne (by
      ext i
      fin_cases i
      · show D.coord p 0 = D.centre 0
        rw [hp0, hc0]
      · show D.coord p 1 = D.centre 1
        linarith)
    have hκd : |κ| = ρ := by
      have h1 : dist (D.coord p) D.centre = ρ := by rw [he, dist_polar, abs_of_pos hρ0]
      rw [← h1, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [hp0, hc0, hκ, Real.sqrt_sq_eq_abs]
    set s := κ / ρ with hs
    have hs1 : |s| = 1 := by rw [hs, abs_div, hκd, abs_of_pos hρ0, div_self hρ0.ne']
    -- the point of the line at a given distance
    set q : ℝ → Plane := fun σ => !₂[0, D.centre 1 + s * σ] with hq
    have hqp : q ρ = D.coord p := by
      ext i
      fin_cases i
      · show (0 : ℝ) = D.coord p 0
        exact hp0.symm
      · show D.centre 1 + κ / ρ * ρ = D.coord p 1
        rw [div_mul_cancel₀ _ hρ0.ne', hκ, add_sub_cancel]
    have hqd : ∀ σ, dist (q σ) D.centre = |σ| := fun σ => by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [hq, hc0, Real.sqrt_sq_eq_abs, hs1]
    have hqt : ∀ᶠ σ in 𝓝 ρ, q σ ∈ D.coord.target := by
      filter_upwards [Ioo_mem_nhds hρ0 hρR] with σ hσ
      exact D.mem_target (mem_closedBall.2 ((hqd σ).trans_le (by
        rw [abs_of_pos hσ.1]; exact hσ.2.le))) (show 0 ≤ q σ 0 by simp [hq])
    have hqc : ContinuousAt (fun σ => D.coord.symm (q σ)) ρ := by
      have hmem : ∀ᶠ σ in 𝓝 ρ, q σ ∈ closedBall D.centre D.radius ∩ upper := by
        filter_upwards [Ioo_mem_nhds hρ0 hρR] with σ hσ
        exact ⟨mem_closedBall.2 ((hqd σ).trans_le (by rw [abs_of_pos hσ.1]; exact hσ.2.le)),
          show 0 ≤ q σ 0 by simp [hq]⟩
      refine ((D.continuousOn_coord_symm _ hmem.self_of_nhds).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨?_, hmem⟩))
      exact (show Continuous q by fun_prop).continuousAt
    have hqp' : D.coord.symm (q ρ) = p := by
      rw [hqp, D.coord.left_inv (by rw [D.coord_source]; exact hp.2.1)]
    -- near the point the line points lie on the ray
    have hline : ∀ᶠ σ in 𝓝 ρ, polar D.centre σ (θ j σ) = q σ := by
      have hcs : Tendsto (fun σ => D.coord.symm (q σ)) (𝓝 ρ) (𝓝 p) := hqp' ▸ hqc
      filter_upwards [hqt, Ioo_mem_nhds hρ0 hρR,
        hcs.eventually (h.eventually_ray hp.2 hρ0 he' univ_mem)] with σ hσ hσI hray
      have hsrc : D.coord.symm (q σ) ∈ D.chart.source := D.coord_source ▸ D.coord.map_target hσ
      have hbd : (𝓡∂ 2).IsBoundaryPoint (D.coord.symm (q σ)) :=
        (isBoundaryPoint_iff_zero D.chart hsrc).2 (by
          show D.coord (D.coord.symm (q σ)) 0 = 0
          rw [D.coord.right_inv hσ]; simp [hq])
      obtain ⟨-, -, hray'⟩ := hray (hG hbd)
      rw [D.coord.right_inv hσ, hqd, abs_of_pos hσI.1] at hray'
      exact hray'.symm
    filter_upwards [h.eventually_ray hp.2 hρ0 he' hline, D.isOpen_openPart.mem_nhds hp.2]
      with y hy hyo
    refine ⟨fun hyG => ?_, fun hyb => hG hyb⟩
    obtain ⟨-, hyl, hye⟩ := hy hyG
    refine (isBoundaryPoint_iff_zero D.chart hyo.1).2 ?_
    show D.coord y 0 = 0
    rw [hye, show polar D.centre _ (θ j _) = q (dist (D.coord y) D.centre) from hyl]
    simp [hq]

end

end DefectTQFT.Net
