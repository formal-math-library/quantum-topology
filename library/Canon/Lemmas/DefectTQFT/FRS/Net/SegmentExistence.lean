/-
The parts of a net between finitely many of its points are smooth segments.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Segments

/-!
# Existence of segments

If a net is, off finitely many points, near each point a straight line in some chart, then each
component of the rest whose closure meets these points is the inner part of one smooth regular
curve with both ends among them.

## Main results

* `DefectTQFT.Net.IsStar.arcChart`: a ray of a star as a chart of an arc.
* `DefectTQFT.Net.IsNet.exists_segment`: the segments.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff RealInnerProductSpace Real

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- A curve whose plane image has non-zero velocity is regular. -/
theorem mfderivWithin_ne_zero_of_comp {μ : ℝ → X} {g : X → Plane} {J : Set ℝ} {u : ℝ}
    (hJ : UniqueDiffWithinAt ℝ J u) (hμ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) μ J u)
    (hg : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Plane) g (μ u))
    (hd : derivWithin (g ∘ μ) J u ≠ 0) : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) μ J u 1 ≠ 0 := by
  intro h
  refine hd ?_
  have hc := hg.hasMFDerivAt.comp_hasMFDerivWithinAt u hμ.hasMFDerivWithinAt
  have h1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) (g ∘ μ) J u (1 : ℝ) = (0 : Plane) := by
    rw [hc.mfderivWithin hJ.uniqueMDiffWithinAt]
    exact (congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, Plane) g (μ u)) h).trans (map_zero _)
  rw [mfderivWithin_eq_fderivWithin] at h1
  exact fderivWithin_derivWithin.symm.trans h1

/-- A curve of the plane in a disc, carried to the surface, is smooth. -/
theorem Disc.contMDiffOn_coord_symm_comp (D : Disc X) {g : ℝ → Plane} {J : Set ℝ}
    (hg : ContDiffOn ℝ ∞ g J) (hmaps : MapsTo g J (closedBall D.centre D.radius ∩ upper)) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (D.coord.symm ∘ g) J :=
  (contMDiffOn_extend_symm D.chart_mem).comp hg.contMDiffOn fun u hu => by
    have h := D.subset_target (hmaps hu)
    rwa [D.chart.extend_target, ← (𝓡∂ 2).image_eq] at h

/-- A curve of the plane in a disc with non-zero velocity is regular on the surface. -/
theorem Disc.regular_coord_symm_comp (D : Disc X) {g : ℝ → Plane} {p q : ℝ} (hpq : p < q)
    (hg : ContDiffOn ℝ ∞ g (Icc p q))
    (hmaps : MapsTo g (Icc p q) (closedBall D.centre D.radius ∩ upper)) {u : ℝ}
    (hu : u ∈ Icc p q) (hd : derivWithin g (Icc p q) u ≠ 0) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (D.coord.symm ∘ g) (Icc p q) u 1 ≠ 0 := by
  refine mfderivWithin_ne_zero_of_comp (uniqueDiffOn_Icc hpq u hu)
    ((D.contMDiffOn_coord_symm_comp hg hmaps u hu).mdifferentiableWithinAt (by simp))
    (g := D.coord) ((D.chart.contMDiffAt_extend D.chart_mem
      (D.coord_source ▸ D.coord.map_target (D.subset_target (hmaps hu)))).mdifferentiableAt
        (by simp)) ?_
  show derivWithin (fun v => D.coord (D.coord.symm (g v))) (Icc p q) u ≠ 0
  rwa [derivWithin_congr (f := g)
    (fun v hv => D.coord.right_inv (D.subset_target (hmaps hv)))
    (D.coord.right_inv (D.subset_target (hmaps hu)))]

/-- The `j`-th ray of a disc, as a curve of the surface by its radius. -/
def Disc.rayCurve (D : Disc X) {n : ℕ} (θ : Fin n → ℝ → ℝ) (j : Fin n) (ρ : ℝ) : X :=
  D.coord.symm (polar D.centre ρ (θ j ρ))

/-- The open disc without the centre and the rays other than the `j`-th. -/
def Disc.rayDomain (D : Disc X) {n : ℕ} (θ : Fin n → ℝ → ℝ) (j : Fin n) : Set X :=
  D.openPart \ ({D.centrePt} ∪ ⋃ i ∈ {i | i ≠ j}, D.rayCurve θ i '' Icc 0 D.radius)

/-- The points of a ray are among the rays. -/
theorem polar_mem_rays {n : ℕ} {c : Plane} {θ : Fin n → ℝ → ℝ} {R ρ : ℝ} (j : Fin n)
    (hρ : ρ ∈ Icc 0 R) : polar c ρ (θ j ρ) ∈ rays c θ R :=
  mem_insert_of_mem _ (mem_iUnion.2 ⟨j, ρ, hρ, rfl⟩)

namespace IsStar

variable {n : ℕ} {G : Set X} {D : Disc X} {θ : Fin n → ℝ → ℝ} (h : IsStar G D θ)
include h

theorem mapsTo_polar (j : Fin n) :
    MapsTo (fun ρ => polar D.centre ρ (θ j ρ)) (Icc 0 D.radius)
      (closedBall D.centre D.radius ∩ upper) := fun _ hρ =>
  ⟨rays_subset_closedBall _ _ D.radius_pos.le (polar_mem_rays _ hρ),
    h.rays_subset_upper (polar_mem_rays _ hρ)⟩

/-- The coordinates of a ray. -/
theorem coord_rayCurve {j : Fin n} {ρ : ℝ} (hρ : ρ ∈ Icc 0 D.radius) :
    D.coord (D.rayCurve θ j ρ) = polar D.centre ρ (θ j ρ) :=
  D.coord.right_inv (D.subset_target (h.mapsTo_polar j hρ))

/-- Rays lie in the disc. -/
theorem rayCurve_mem {j : Fin n} {ρ : ℝ} (hρ : ρ ∈ Icc 0 D.radius) :
    D.rayCurve θ j ρ ∈ G ∩ D.carrier := by
  rw [h.inter_carrier_eq]
  exact mem_image_of_mem _ (polar_mem_rays _ hρ)

/-- Rays are continuous. -/
theorem continuousOn_rayCurve (j : Fin n) : ContinuousOn (D.rayCurve θ j) (Icc 0 D.radius) :=
  D.continuousOn_coord_symm.comp (contDiffOn_polar (h.smooth j) _).continuousOn
    (h.mapsTo_polar j)

/-- A ray as a curve with the radius as its parameter. -/
theorem arcChart [T2Space X] (j : Fin n) :
    ArcChart G (D.rayDomain θ j) (D.rayCurve θ j) (fun x => dist (D.coord x) D.centre) 0
      D.radius where
  lt := D.radius_pos
  isOpen := by
    refine D.isOpen_openPart.sdiff (isClosed_singleton.union ?_)
    refine (Set.toFinite {i | i ≠ j}).isClosed_biUnion fun i _ => ?_
    exact (isCompact_Icc.image_of_continuousOn (h.continuousOn_rayCurve i)).isClosed
  smooth := D.contMDiffOn_coord_symm_comp (contDiffOn_polar (h.smooth j) _) (h.mapsTo_polar j)
  regular u hu := D.regular_coord_symm_comp D.radius_pos (contDiffOn_polar (h.smooth j) _)
    (h.mapsTo_polar j) hu (derivWithin_polar_ne_zero D.radius_pos (h.smooth j) _ hu)
  smooth_inv := by
    intro x hx
    have hne : D.coord x - D.centre ≠ 0 := sub_ne_zero.2 fun he => hx.2 (Or.inl (by
      rw [mem_singleton_iff, ← D.coord.left_inv (x := x) (by rw [D.coord_source]; exact hx.1.1), he]
      rfl))
    have hd : ContDiffAt ℝ ∞ (fun z : Plane => dist z D.centre) (D.coord x) := by
      simp only [dist_eq_norm]
      exact (contDiffAt_norm ℝ hne).comp (f := fun z : Plane => z - D.centre) (D.coord x)
        (contDiffAt_id.sub contDiffAt_const)
    exact (hd.contMDiffAt.comp x (D.chart.contMDiffAt_extend D.chart_mem hx.1.1)).contMDiffWithinAt
  left_inv u hu := by
    rw [h.coord_rayCurve hu, dist_polar, abs_of_nonneg hu.1]
  inter_eq := by
    ext x
    constructor
    · rintro ⟨hxG, hx, hx'⟩
      rcases mem_insert_iff.1 ((h.mem_iff (D.openPart_subset_carrier hx)).1 hxG) with hc | hc
      · refine absurd (Or.inl ?_) hx'
        rw [mem_singleton_iff, ← D.coord.left_inv (x := x) (by rw [D.coord_source]; exact hx.1), hc]
        rfl
      · obtain ⟨i, ρ, hρ, he⟩ := mem_iUnion.1 hc
        have hxe : D.rayCurve θ i ρ = x := by
          show D.coord.symm (polar D.centre ρ (θ i ρ)) = x
          rw [show polar D.centre ρ (θ i ρ) = D.coord x from he,
            D.coord.left_inv (D.coord_source.symm ▸ hx.1)]
        obtain rfl : i = j := by
          by_contra hij
          exact hx' (Or.inr (mem_biUnion hij ⟨ρ, hρ, hxe⟩))
        refine ⟨ρ, ⟨hρ.1.lt_of_ne fun h0 => hx' (Or.inl ?_), ?_⟩, hxe⟩
        · rw [mem_singleton_iff, ← hxe, ← h0, Disc.rayCurve, polar_zero]
          rfl
        · have hd : dist (D.coord x) D.centre < D.radius := hx.2
          rwa [← hxe, h.coord_rayCurve hρ, dist_polar, abs_of_nonneg hρ.1] at hd
    · rintro ⟨ρ, hρ, rfl⟩
      have hρ' := Ioo_subset_Icc_self hρ
      have hmem := h.rayCurve_mem (j := j) hρ'
      have hd : dist (D.coord (D.rayCurve θ j ρ)) D.centre = ρ := by
        rw [h.coord_rayCurve hρ', dist_polar, abs_of_nonneg hρ.1.le]
      refine ⟨hmem.1, ⟨hmem.2.1, mem_ball.2 (hd.symm ▸ hρ.2)⟩, ?_⟩
      rintro (hc | hc)
      · rw [mem_singleton_iff.1 hc, D.coord_centrePt, dist_self] at hd
        linarith [hρ.1]
      · obtain ⟨i, hij, σ, hσ, he⟩ := mem_iUnion₂.1 hc
        have hσρ : σ = ρ := by
          rw [← hd, ← he, h.coord_rayCurve hσ, dist_polar, abs_of_nonneg hσ.1]
        subst hσρ
        have hv := congrArg D.coord he
        rw [h.coord_rayCurve hσ, h.coord_rayCurve hσ] at hv
        exact hij (h.separated σ hσ
          (smul_right_injective Plane hρ.1.ne' (add_left_cancel hv)))

end IsStar

/-- The two rays of a straight line. -/
theorem rays_straight {c : Plane} {t R : ℝ} (hR : 0 ≤ R) :
    rays c ![fun _ => t, fun _ => t + π] R = (fun u : ℝ => c + u • dir t) '' Icc (-R) R := by
  have hflip : ∀ u : ℝ, polar c u (t + π) = c + (-u) • dir t := fun u => by
    ext i
    fin_cases i <;> simp [polar]
  ext z
  simp only [rays, mem_insert_iff, mem_iUnion, mem_image]
  constructor
  · rintro (rfl | ⟨j, ρ, hρ, rfl⟩)
    · exact ⟨0, ⟨by linarith, hR⟩, by simp⟩
    · fin_cases j
      · exact ⟨ρ, ⟨by linarith [hρ.1], hρ.2⟩, rfl⟩
      · exact ⟨-ρ, ⟨by linarith [hρ.2], by linarith [hρ.1]⟩, (hflip ρ).symm⟩
  · rintro ⟨u, hu, rfl⟩
    rcases le_total 0 u with h | h
    · exact Or.inr ⟨0, u, ⟨h, hu.2⟩, rfl⟩
    · exact Or.inr ⟨1, -u, ⟨by linarith, by linarith [hu.1]⟩, by simpa using hflip (-u)⟩

/-- A straight line in a disc as a chart of an arc. -/
theorem IsStar.straightChart [T2Space X] {G : Set X} {D : Disc X} {t : ℝ}
    (h : IsStar G D ![fun _ => t, fun _ => t + π]) :
    ArcChart G D.openPart (fun u => D.coord.symm (D.centre + u • dir t))
      (fun x => ⟪D.coord x - D.centre, dir t⟫) (-D.radius) D.radius := by
  set g : ℝ → Plane := fun u => D.centre + u • dir t with hg
  have hin : ∀ u : ℝ, ⟪g u - D.centre, dir t⟫ = u := fun u => by
    simp [hg, real_inner_smul_left]
  have hray : ∀ u ∈ Icc (-D.radius) D.radius,
      g u ∈ rays D.centre ![fun _ => t, fun _ => t + π] D.radius := fun u hu => by
    rw [rays_straight D.radius_pos.le]
    exact mem_image_of_mem _ hu
  have hmaps : MapsTo g (Icc (-D.radius) D.radius) (closedBall D.centre D.radius ∩ upper) :=
    fun u hu => ⟨rays_subset_closedBall _ _ D.radius_pos.le (hray u hu),
      h.rays_subset_upper (hray u hu)⟩
  have hgd : ∀ u, HasDerivAt g (dir t) u := fun u => by
    simpa [hg] using ((hasDerivAt_id u).smul_const (dir t)).const_add D.centre
  have hlt : -D.radius < D.radius := by linarith [D.radius_pos]
  refine ⟨hlt, D.isOpen_openPart,
    D.contMDiffOn_coord_symm_comp (g := g) (contDiffOn_const.add
      (contDiffOn_id.smul contDiffOn_const)) hmaps,
    fun u hu => D.regular_coord_symm_comp hlt (g := g) (contDiffOn_const.add
      (contDiffOn_id.smul contDiffOn_const)) hmaps hu ?_, fun x hx => ?_, fun u hu => ?_, ?_⟩
  · rw [(hgd u).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlt u hu)]
    intro h0
    simpa [h0] using norm_dir t
  · have hd : ContDiff ℝ ∞ fun z : Plane => ⟪z - D.centre, dir t⟫ :=
      (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
    exact (hd.contDiffAt.contMDiffAt.comp x
      (D.chart.contMDiffAt_extend D.chart_mem hx.1)).contMDiffWithinAt
  · show ⟪D.coord (D.coord.symm (g u)) - D.centre, dir t⟫ = u
    rw [D.coord.right_inv (D.subset_target (hmaps hu)), hin]
  · have hdist : ∀ u : ℝ, dist (g u) D.centre = |u| := fun u => by
      simp [hg, dist_eq_norm, norm_smul]
    ext x
    constructor
    · rintro ⟨hxG, hx⟩
      have hm := (h.mem_iff (D.openPart_subset_carrier hx)).1 hxG
      rw [rays_straight D.radius_pos.le] at hm
      obtain ⟨u, -, he⟩ := hm
      have hd : dist (D.coord x) D.centre < D.radius := hx.2
      rw [← he, hdist, abs_lt] at hd
      refine ⟨u, hd, ?_⟩
      show D.coord.symm (g u) = x
      rw [show g u = D.coord x from he, D.coord.left_inv (D.coord_source.symm ▸ hx.1)]
    · rintro ⟨u, hu, rfl⟩
      have hu' := Ioo_subset_Icc_self hu
      have hm : D.coord.symm (g u) ∈ G ∩ D.carrier := by
        rw [h.inter_carrier_eq]
        exact mem_image_of_mem _ (hray u hu')
      refine ⟨hm.1, hm.2.1, ?_⟩
      show D.coord (D.coord.symm (g u)) ∈ ball D.centre D.radius
      rw [D.coord.right_inv (D.subset_target (hmaps hu')), mem_ball, hdist, abs_lt]
      exact hu

namespace ArcChart

variable {G O : Set X} {μ : ℝ → X} {ν : X → ℝ} {p q : ℝ}

/-- An arc ending in a chart is continued, in its direction, to a parameter inside or to the end of
the chart in that direction. -/
theorem exists_continuation [T2Space X] (h : ArcChart G O μ ν p q) {γ : ℝ → X}
    (hγ : IsRegularArc γ) (hne : γ 0 ≠ γ 1) (hG : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∈ G) (h0 : γ 0 ∉ O)
    {a b u₀ : ℝ} (ha : p < a) (hb : b < q) (hu₀ : u₀ ∈ Ioo a b) (h1 : γ 1 = μ u₀) :
    ∃ Γ : ℝ → X, IsRegularArc Γ ∧ Γ 0 = γ 0 ∧ Γ 1 ∉ γ '' Icc 0 1 ∧ Γ 1 ∈ μ '' Icc a b ∧
      γ '' Icc 0 1 ⊆ Γ '' Icc 0 1 ∧ μ '' Icc a b ⊆ Γ '' Icc 0 1 ∧
      Γ '' Icc 0 1 ⊆ γ '' Icc 0 1 ∪ μ '' Icc a b ∧
      (∃ m > (0 : ℝ), EqOn Γ γ (Icc 0 m)) ∧ ∀ s ∈ Ioc (0 : ℝ) 1, Γ s ∈ G := by
  have hu : u₀ ∈ Ioo p q := ⟨ha.trans hu₀.1, hu₀.2.trans hb⟩
  have hO : γ 1 ∈ O := h1 ▸ (h.map_mem hu).2
  have key : ∀ {μ : ℝ → X} {ν : X → ℝ} {p q a b u₀ : ℝ}, ArcChart G O μ ν p q → p < a → b < q →
      u₀ ∈ Ioo a b → γ 1 = μ u₀ → 0 < derivWithin (ν ∘ γ) (Icc 0 1) 1 →
      ∃ Γ : ℝ → X, IsRegularArc Γ ∧ Γ 0 = γ 0 ∧ Γ 1 ∉ γ '' Icc 0 1 ∧ Γ 1 ∈ μ '' Icc a b ∧
        γ '' Icc 0 1 ⊆ Γ '' Icc 0 1 ∧ μ '' Icc a b ⊆ Γ '' Icc 0 1 ∧
        Γ '' Icc 0 1 ⊆ γ '' Icc 0 1 ∪ μ '' Icc a b ∧
        (∃ m > (0 : ℝ), EqOn Γ γ (Icc 0 m)) ∧ ∀ s ∈ Ioc (0 : ℝ) 1, Γ s ∈ G := by
    intro μ ν p q a b u₀ h ha hb hu₀ h1 hd
    obtain ⟨hl, hr, Γ, hΓ, hΓ0, hΓ1, himg, hm, hΓG⟩ := h.exists_extension hγ hne hG h0
      ⟨ha.trans hu₀.1, hu₀.2.trans hb⟩ h1 hd (u₁ := b) ⟨hu₀.2, hb.le⟩ fun he => absurd he hb.ne
    refine ⟨Γ, hΓ, hΓ0, hΓ1 ▸ hr hb, hΓ1 ▸ mem_image_of_mem μ
      (right_mem_Icc.2 (hu₀.1.trans hu₀.2).le), himg ▸ subset_union_left, ?_,
      himg.trans_subset (union_subset_union_right _
        (image_mono (Icc_subset_Icc_left hu₀.1.le))), hm, fun s hs => ?_⟩
    · rw [himg]
      rintro _ ⟨u, hu, rfl⟩
      rcases le_total u u₀ with hle | hle
      · exact Or.inl (hl ⟨u, ⟨ha.trans_le hu.1, hle⟩, rfl⟩)
      · exact Or.inr ⟨u, ⟨hle, hu.2⟩, rfl⟩
    · rcases hs.2.eq_or_lt with rfl | hlt
      · rw [hΓ1]
        exact (h.map_mem ⟨ha.trans (hu₀.1.trans hu₀.2), hb⟩).1
      · exact hΓG s ⟨hs.1, hlt⟩
  rcases lt_or_gt_of_ne (h.deriv_ne_zero hγ hG ⟨zero_lt_one, le_rfl⟩ hO) with hd | hd
  · have e : (fun u => μ (-u)) '' Icc (-b) (-a) = μ '' Icc a b := by
      rw [← image_image μ (fun u : ℝ => -u), image_neg_Icc, neg_neg, neg_neg]
    have h1' : γ 1 = (fun u => μ (-u)) (-u₀) := by simpa using h1
    have hd' : 0 < derivWithin ((fun x => -ν x) ∘ γ) (Icc 0 1) 1 := by
      rw [show (fun x => -ν x) ∘ γ = fun s => -(ν ∘ γ) s from rfl, derivWithin.fun_neg]
      linarith
    obtain ⟨Γ, hΓ⟩ := key h.neg (neg_lt_neg hb) (neg_lt_neg ha)
      ⟨neg_lt_neg hu₀.2, neg_lt_neg hu₀.1⟩ h1' hd'
    rw [e] at hΓ
    exact ⟨Γ, hΓ⟩
  · exact key h ha hb hu₀ h1 hd

end ArcChart

/-- **Segments.** If off the finite set `P` a net is a straight line near each point, every
component of the rest whose closure meets `P` is the inner part of one smooth regular curve with
both ends in `P`. -/
theorem IsNet.exists_segment [CompactSpace X] [T2Space X] {G P : Set X} (hG : IsNet G)
    (hP : P.Finite)
    (hline : ∀ x ∈ G \ P, ∃ (D : Disc X) (t : ℝ), D.centrePt = x ∧
      IsStar G D ![fun _ => t, fun _ => t + π]) {x : X} (hx : x ∈ G \ P)
    (hmeet : (closure (connectedComponentIn (G \ P) x) ∩ P).Nonempty) :
    ∃ γ : ℝ → X, IsRegularArc γ ∧ γ 0 ∈ P ∧ γ 1 ∈ P ∧
      γ '' Ioo 0 1 = connectedComponentIn (G \ P) x := by
  classical
  set C := connectedComponentIn (G \ P) x with hC
  have hCsub : C ⊆ G \ P := connectedComponentIn_subset _ _
  have hClass : ∀ {y : X} {K : Set X}, y ∈ C → y ∈ K → IsPreconnected K → K ⊆ G \ P → K ⊆ C :=
    fun {y K} hy hyK hK hKs => by
      rw [hC, connectedComponentIn_eq hy]
      exact hK.subset_connectedComponentIn hyK hKs
  -- discs avoiding the other points of `P`
  have hstar : ∀ b : P, ∃ (D : Disc X) (n : ℕ) (θ : Fin n → ℝ → ℝ), b.1 ∈ G →
      D.centrePt = b.1 ∧ IsStar G D θ ∧ ∀ b' ∈ P, b' ∈ D.carrier → b' = b.1 := by
    intro b
    by_cases hb : b.1 ∈ G
    · obtain ⟨D, n, θ, hc, hD⟩ := hG.hasStar b.1 hb
      obtain ⟨r, hr, hrD, hsub⟩ := D.exists_shrink_subset (U := (P \ {b.1})ᶜ)
        (hc ▸ (hP.sdiff.isClosed.isOpen_compl).mem_nhds (by simp))
      refine ⟨D.shrink r hr hrD, n, θ, fun _ => ⟨hc, hD.shrink hr hrD, fun b' hb' hm => ?_⟩⟩
      by_contra hne
      exact hsub r hr hrD le_rfl hm ⟨hb', hne⟩
    · obtain ⟨D, -⟩ := hline x hx
      exact ⟨D, 0, Fin.elim0, fun h => absurd h hb⟩
  choose S N Θ hS using hstar
  -- straight discs avoiding `P` around the other points
  have hstraight : ∀ y : ↥(G \ P), ∃ (D : Disc X) (t : ℝ), D.centrePt = y.1 ∧
      IsStar G D ![fun _ => t, fun _ => t + π] ∧ Disjoint D.carrier P := by
    intro y
    obtain ⟨D, t, hc, hD⟩ := hline y.1 y.2
    obtain ⟨r, hr, hrD, hsub⟩ := D.exists_shrink_subset (U := Pᶜ)
      (hc ▸ hP.isClosed.isOpen_compl.mem_nhds y.2.2)
    exact ⟨D.shrink r hr hrD, t, hc, hD.shrink hr hrD,
      disjoint_left.2 fun z hz hz' => hsub r hr hrD le_rfl hz hz'⟩
  choose W T hWc hWs hWP using hstraight
  have hlineC : ∀ y : ↥(G \ P), ∀ z ∈ (W y).carrier, z ∈ G → z ∈ C → G ∩ (W y).carrier ⊆ C := by
    intro y z hz hzG hzC
    refine hClass hzC ⟨hzG, hz⟩ ?_ fun w hw => ⟨hw.1, (hWP y).notMem_of_mem_left hw.2⟩
    rw [(hWs y).inter_carrier_eq, rays_straight (W y).radius_pos.le]
    exact (isPreconnected_Icc.image _ (Continuous.continuousOn (by fun_prop))).image _
      ((W y).continuousOn_coord_symm.mono (by
        rw [← rays_straight (W y).radius_pos.le]
        exact subset_inter (rays_subset_closedBall _ _ (W y).radius_pos.le)
          (hWs y).rays_subset_upper))
  have hrayC : ∀ b : P, b.1 ∈ G → ∀ (i : Fin (N b)) (ρ : ℝ), ρ ∈ Ioc 0 (S b).radius →
      (S b).rayCurve (Θ b) i ρ ∈ C → (S b).rayCurve (Θ b) i '' Ioc 0 (S b).radius ⊆ C := by
    intro b hb i ρ hρ hρC
    obtain ⟨hc, hD, hsep⟩ := hS b hb
    refine hClass hρC (mem_image_of_mem _ hρ) (isPreconnected_Ioc.image _
      ((hD.continuousOn_rayCurve i).mono Ioc_subset_Icc_self)) ?_
    rintro _ ⟨σ, hσ, rfl⟩
    refine ⟨(hD.rayCurve_mem (Ioc_subset_Icc_self hσ)).1, fun hP' => ?_⟩
    have he := congrArg (S b).coord
      ((hsep _ hP' (hD.rayCurve_mem (Ioc_subset_Icc_self hσ)).2).trans hc.symm)
    rw [hD.coord_rayCurve (Ioc_subset_Icc_self hσ), (S b).coord_centrePt] at he
    have hd := dist_polar (S b).centre σ (Θ b i σ)
    rw [he, dist_self, abs_of_pos hσ.1] at hd
    linarith [hσ.1]
  have hcl : closure C ⊆ C ∪ P := by
    intro y hy
    by_cases hyP : y ∈ P
    · exact Or.inr hyP
    have hyG : y ∈ G := hG.isClosed.closure_subset (closure_mono (hCsub.trans sdiff_subset) hy)
    obtain ⟨z, hz, hzC⟩ := mem_closure_iff.1 hy _ ((W ⟨y, hyG, hyP⟩).isOpen_openPart)
      (by have := (W ⟨y, hyG, hyP⟩).centrePt_mem_openPart; rwa [hWc] at this)
    refine Or.inl (hlineC _ z ((W _).openPart_subset_carrier hz) (hCsub hzC).1 hzC ⟨hyG, ?_⟩)
    have := (W ⟨y, hyG, hyP⟩).openPart_subset_carrier (W ⟨y, hyG, hyP⟩).centrePt_mem_openPart
    rwa [hWc] at this
  obtain ⟨a, haC, haP⟩ := hmeet
  have haG : a ∈ G := hG.isClosed.closure_subset (closure_mono (hCsub.trans sdiff_subset) haC)
  obtain ⟨hc, hD, hsep⟩ := hS ⟨a, haP⟩ haG
  set D := S ⟨a, haP⟩ with hDdef
  set θ := Θ ⟨a, haP⟩ with hθdef
  -- a ray at `a` in the component
  obtain ⟨j, hj⟩ : ∃ j, D.rayCurve θ j '' Ioc 0 D.radius ⊆ C := by
    obtain ⟨y, hy, hyC⟩ := mem_closure_iff.1 haC _ D.isOpen_openPart
      (by have := D.centrePt_mem_openPart; rwa [hc] at this)
    have hye : D.coord.symm (D.coord y) = y := D.coord.left_inv (D.coord_source.symm ▸ hy.1)
    rcases mem_insert_iff.1 ((hD.mem_iff (D.openPart_subset_carrier hy)).1 (hCsub hyC).1)
      with he | he
    · exact absurd (show y ∈ P by
        rw [(hye.symm.trans (congrArg D.coord.symm he)).trans hc]; exact haP) (hCsub hyC).2
    · obtain ⟨i, ρ, hρ, he⟩ := mem_iUnion.1 he
      have hyr : D.rayCurve θ i ρ = y := (congrArg D.coord.symm he).trans hye
      refine ⟨i, hrayC _ haG i ρ ⟨hρ.1.lt_of_ne fun h0 => (hCsub hyC).2 ?_, hρ.2⟩ (hyr ▸ hyC)⟩
      rwa [← hyr, ← h0, Disc.rayCurve, polar_zero,
        show D.coord.symm D.centre = a from hc]
  set μ := D.rayCurve θ j with hμ
  have hμ0 : μ 0 = a := by
    show D.coord.symm (polar D.centre 0 (θ j 0)) = a
    rw [polar_zero]
    exact hc
  have hμinj : InjOn μ (Icc 0 D.radius) := fun u hu v hv he => by
    rw [← (hD.arcChart j).left_inv u hu, ← (hD.arcChart j).left_inv v hv,
      show D.rayCurve θ j u = D.rayCurve θ j v from he]
  -- the arcs from `a` along the ray
  let Good : (ℝ → X) → Prop := fun γ => IsRegularArc γ ∧ γ 0 = a ∧ γ 1 ≠ a ∧
    (∀ s ∈ Ioc (0 : ℝ) 1, γ s ∈ C) ∧ μ '' Icc 0 D.radius ⊆ γ '' Icc 0 1 ∧
    γ 1 ∉ μ '' Ico 0 D.radius ∧ ∃ m > (0 : ℝ), MapsTo γ (Icc 0 m) (μ '' Icc 0 D.radius)
  have hstart : Good fun s => μ (s * D.radius) := by
    have hψ : ∀ s, HasDerivAt (fun s : ℝ => s * D.radius) D.radius s := fun s => by
      simpa using (hasDerivAt_id s).mul_const D.radius
    have hmap : MapsTo (fun s : ℝ => s * D.radius) (Icc 0 1) (Icc 0 D.radius) := fun s hs =>
      ⟨mul_nonneg hs.1 D.radius_pos.le, mul_le_of_le_one_left D.radius_pos.le hs.2⟩
    have hinj : InjOn (fun s => μ (s * D.radius)) (Icc 0 1) := fun s hs t ht he =>
      mul_right_cancel₀ D.radius_pos.ne' (hμinj (hmap hs) (hmap ht) he)
    refine ⟨⟨(hD.arcChart j).smooth.comp
      (contDiff_id.mul contDiff_const).contMDiff.contMDiffOn hmap, fun s hs => ?_,
      hinj.mono Ico_subset_Icc_self, hinj.mono Ioc_subset_Icc_self⟩, by simp [hμ0],
      fun he => ?_, fun s hs => hj ⟨_, ⟨mul_pos hs.1 D.radius_pos,
        mul_le_of_le_one_left D.radius_pos.le hs.2⟩, rfl⟩, ?_, ?_,
      1, one_pos, fun s hs => ⟨_, hmap hs, rfl⟩⟩
    · rw [show (fun s => μ (s * D.radius)) = μ ∘ fun s : ℝ => s * D.radius from rfl]
      intro hz
      exact (smul_eq_zero.1 ((mfderivWithin_comp_apply_one (μ := μ)
        (ψ := fun s : ℝ => s * D.radius) (((hD.arcChart j).smooth _ (hmap hs)).mdifferentiableWithinAt (by simp))
        (hψ s).hasDerivWithinAt (mem_of_superset self_mem_nhdsWithin hmap)
        (uniqueDiffOn_Icc zero_lt_one s hs)).symm.trans hz)).elim D.radius_pos.ne'
        ((hD.arcChart j).regular _ (hmap hs))
    · have := hμinj (right_mem_Icc.2 D.radius_pos.le) (left_mem_Icc.2 D.radius_pos.le)
        (by simpa [hμ0] using he)
      exact D.radius_pos.ne' this
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨u / D.radius, ⟨div_nonneg hu.1 D.radius_pos.le, div_le_one_of_le₀ hu.2
        D.radius_pos.le⟩, by simp [div_mul_cancel₀ _ D.radius_pos.ne']⟩
    · rintro ⟨u, hu, he⟩
      exact hu.2.ne (hμinj (Ico_subset_Icc_self hu) (right_mem_Icc.2 D.radius_pos.le)
        (by simpa using he))
  -- finitely many half discs cover the component away from `P`
  set K : Set X := closure C \ ⋃ b ∈ {b : P | b.1 ∈ G}, (S b).openPart with hK
  have hKC : K ⊆ C := by
    rintro y ⟨hy, hy'⟩
    refine (hcl hy).resolve_right fun hyP => hy' ?_
    have hyG : y ∈ G := hG.isClosed.closure_subset (closure_mono (hCsub.trans sdiff_subset) hy)
    refine mem_iUnion₂.2 ⟨⟨y, hyP⟩, hyG, ?_⟩
    have := (S ⟨y, hyP⟩).centrePt_mem_openPart
    rwa [(hS ⟨y, hyP⟩ hyG).1] at this
  let half : ↥(G \ P) → Disc X := fun y => (W y).shrink ((W y).radius / 2)
    (half_pos (W y).radius_pos) (half_le_self (W y).radius_pos.le)
  obtain ⟨F, hF⟩ := (isClosed_closure.sdiff (isOpen_biUnion fun b _ =>
    (S b).isOpen_openPart) : IsClosed K).isCompact.elim_finite_subcover
      (fun y => (half y).openPart) (fun y => (half y).isOpen_openPart) fun y hy => by
      refine mem_iUnion.2 ⟨⟨y, hCsub (hKC hy)⟩, ?_⟩
      have := (half ⟨y, hCsub (hKC hy)⟩).centrePt_mem_openPart
      rwa [show (half ⟨y, hCsub (hKC hy)⟩).centrePt = y from hWc _] at this
  let core : ↥(G \ P) → Set X := fun y => (fun u => (W y).coord.symm ((W y).centre +
    u • dir (T y))) '' Icc (-((W y).radius / 2)) ((W y).radius / 2)
  let open' : (ℝ → X) → Finset ↥(G \ P) := fun γ =>
    F.filter fun y => ¬ core y ⊆ γ '' Icc 0 1
  suffices key : ∀ k γ, Good γ → (open' γ).card = k → ∃ γ' : ℝ → X, IsRegularArc γ' ∧
      γ' 0 = a ∧ γ' 1 ∈ P ∧ ∀ s ∈ Ioo (0 : ℝ) 1, γ' s ∈ C by
    obtain ⟨γ, hγ, hγ0, hγ1, hγC⟩ := key _ _ hstart rfl
    refine ⟨γ, hγ, hγ0 ▸ haP, hγ1, Subset.antisymm (image_subset_iff.2 hγC) ?_⟩
    have hG' : ∀ s ∈ Ioc (0 : ℝ) 1, γ s = γ 1 ∨ γ s ∈ G := fun s hs => by
      rcases hs.2.eq_or_lt with rfl | h
      exacts [Or.inl rfl, Or.inr (hCsub (hγC s ⟨hs.1, h⟩)).1]
    have hγ1G : γ 1 ∈ G := hG.isClosed.closure_subset (closure_mono (hCsub.trans sdiff_subset)
      ((hγ.smooth.continuousOn 1 (right_mem_Icc.2 zero_le_one)).mono Ioo_subset_Icc_self
        |>.mem_closure (by rw [closure_Ioo zero_ne_one]; exact right_mem_Icc.2 zero_le_one)
          hγC))
    -- the inner part is open and closed in the component
    have hopen : ∀ y ∈ C, y ∈ γ '' Ioo 0 1 → γ '' Ioo 0 1 ∈ 𝓝[C] y := by
      rintro _ hy ⟨s, hs, rfl⟩
      have hchart := (hWs ⟨γ s, hCsub hy⟩).straightChart
      have hO : γ s ∈ (W ⟨γ s, hCsub hy⟩).openPart := by
        have := (W ⟨γ s, hCsub hy⟩).centrePt_mem_openPart
        rwa [hWc] at this
      have hmem := hchart.preimage_mem_nhds hγ
        (fun t ht => (hG' t ht).elim (fun e => e ▸ hγ1G) id) hs hO
      have hνc := ((hchart.smooth_inv.continuousOn _ hO).continuousAt
        (hchart.isOpen.mem_nhds hO)).preimage_mem_nhds hmem
      filter_upwards [mem_nhdsWithin_of_mem_nhds (inter_mem (hchart.isOpen.mem_nhds hO) hνc),
        self_mem_nhdsWithin] with z hz hzC
      obtain ⟨-, he, -⟩ := hchart.mem_iff.1 ⟨(hCsub hzC).1, hz.1⟩
      exact he ▸ hz.2
    have hclosed : ∀ y ∈ C, y ∈ closure (γ '' Ioo 0 1) → y ∈ γ '' Ioo 0 1 := by
      intro y hy hyc
      obtain ⟨s, hs, rfl⟩ := (isCompact_Icc.image_of_continuousOn hγ.smooth.continuousOn).isClosed
        |>.closure_eq.subset (closure_mono (image_mono Ioo_subset_Icc_self) hyc)
      refine ⟨s, ⟨hs.1.lt_of_ne fun h0 => (hCsub hy).2 (h0 ▸ hγ0 ▸ haP),
        hs.2.lt_of_ne fun h1 => (hCsub hy).2 (h1 ▸ hγ1)⟩, rfl⟩
    by_contra hnot
    obtain ⟨y, hyC, hy⟩ := not_subset.1 hnot
    obtain ⟨U, hU, hUe⟩ := (mem_nhdsSet_iff_exists (t := γ '' Ioo 0 1)
      (s := γ '' Ioo 0 1 ∪ Cᶜ)).1 (mem_nhdsSet_iff_forall.2 fun z hz => by
        obtain ⟨s, hs, rfl⟩ := hz
        filter_upwards [eventually_nhdsWithin_iff.1 (hopen _ (hγC s hs) ⟨s, hs, rfl⟩)] with w hw
        exact (em (w ∈ C)).elim (fun h => Or.inl (hw h)) Or.inr)
    obtain ⟨z, hzC, hzU, hzc⟩ := isPreconnected_connectedComponentIn U (closure (γ '' Ioo 0 1))ᶜ
      hU isClosed_closure.isOpen_compl
      (fun w hw => (em (w ∈ closure (γ '' Ioo 0 1))).elim
        (fun h => Or.inl (hUe.1 (hclosed w hw h))) Or.inr)
      ⟨γ (1 / 2), hγC _ ⟨by norm_num, by norm_num⟩, hUe.1 ⟨_, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
      ⟨y, hyC, fun h => hy (hclosed y hyC h)⟩
    exact hzc (subset_closure ((hUe.2 hzU).resolve_right fun h => h hzC))
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih => ?_
  rintro γ ⟨hγ, hγ0, hγ1, hγC, htail, hend, m, hm, hfirst⟩ hk
  have hne : γ 0 ≠ γ 1 := fun h => hγ1 (h.symm.trans hγ0)
  have hγG : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∈ G := fun s hs => (hCsub (hγC s hs)).1
  have hy₁ : γ 1 ∈ C := hγC 1 ⟨zero_lt_one, le_rfl⟩
  by_cases hyK : γ 1 ∈ K
  · -- the end lies in one of the half discs
    obtain ⟨y, hyF, hyy⟩ := mem_iUnion₂.1 (hF hyK)
    have hchart := (hWs y).straightChart
    have hsmall := ((hWs y).shrink (half_pos (W y).radius_pos)
      (half_le_self (W y).radius_pos.le)).straightChart
    obtain ⟨u₀, hu₀, he⟩ : γ 1 ∈ (fun u => (W y).coord.symm ((W y).centre + u • dir (T y))) ''
        Ioo (-((W y).radius / 2)) ((W y).radius / 2) := hsmall.inter_eq ▸ ⟨(hCsub hy₁).1, hyy⟩
    have h0 : γ 0 ∉ (W y).openPart := fun h =>
      (hWP y).notMem_of_mem_left ((W y).openPart_subset_carrier h) (hγ0 ▸ haP)
    obtain ⟨Γ, hΓ, hΓ0, hΓn, hΓm, hsub, hcore, himgsub, ⟨m', hm', hEq⟩, hΓG⟩ :=
      hchart.exists_continuation hγ hne hγG h0 (by linarith [(W y).radius_pos])
        (by linarith [(W y).radius_pos]) hu₀ he.symm
    have hΓ1C : Γ 1 ∈ C := by
      obtain ⟨u, hu, hue⟩ := hΓm
      have hu' : u ∈ Ioo (-(W y).radius) (W y).radius :=
        ⟨by linarith [hu.1, (W y).radius_pos], by linarith [hu.2, (W y).radius_pos]⟩
      rw [← hue]
      exact hlineC y (γ 1) ((W y).openPart_subset_carrier (show γ 1 ∈ (W y).openPart from
          ⟨hyy.1, ball_subset_ball (half_le_self (W y).radius_pos.le) hyy.2⟩)) (hCsub hy₁).1 hy₁
        ⟨(hchart.map_mem hu').1, (W y).openPart_subset_carrier (hchart.map_mem hu').2⟩
    have hΓC : ∀ s ∈ Ioc (0 : ℝ) 1, Γ s ∈ C := by
      intro s hs
      have hsubP : Γ '' Ioc 0 1 ⊆ G \ P := by
        rintro _ ⟨t, ht, rfl⟩
        refine ⟨hΓG t ht, fun htP => ?_⟩
        -- a point of the new part lies in the disc, one of the old part in the component
        have hmem : Γ t ∈ γ '' Icc 0 1 ∪ (W y).carrier := by
          refine (himgsub (mem_image_of_mem Γ ⟨ht.1.le, ht.2⟩)).imp_right ?_
          rintro ⟨u, hu, hue⟩
          rw [← hue]
          exact (W y).openPart_subset_carrier (hchart.map_mem
            ⟨by linarith [hu.1, (W y).radius_pos], by linarith [hu.2, (W y).radius_pos]⟩).2
        rcases hmem with ⟨r, hr, hre⟩ | hmem
        · rcases hr.1.eq_or_lt with rfl | hr0
          · have : Γ t = Γ 0 := by rw [← hre, hΓ0]
            rcases ht.2.eq_or_lt with rfl | ht1
            · exact hΓn ⟨0, hr, hre⟩
            · exact ht.1.ne' (hΓ.injOn_Ico ⟨ht.1.le, ht1⟩ ⟨le_rfl, one_pos⟩ this)
          · exact (hCsub (hγC r ⟨hr0, hr.2⟩)).2 (hre ▸ htP)
        · exact (hWP y).notMem_of_mem_left hmem htP
      exact hClass hΓ1C (mem_image_of_mem Γ (right_mem_Ioc.2 one_pos)) (isPreconnected_Ioc.image _
        (hΓ.smooth.continuousOn.mono Ioc_subset_Icc_self)) hsubP (mem_image_of_mem _ hs)
    refine ih _ ?_ Γ ⟨hΓ, hΓ0.trans hγ0, fun h => hΓn ⟨0, left_mem_Icc.2 zero_le_one,
      hγ0.trans h.symm⟩, hΓC, htail.trans hsub, fun h => hΓn (htail (image_mono Ico_subset_Icc_self h)),
      min m m', lt_min hm hm', fun s hs => by
        rw [hEq ⟨hs.1, hs.2.trans (min_le_right _ _)⟩]
        exact hfirst ⟨hs.1, hs.2.trans (min_le_left _ _)⟩⟩ rfl
    rw [← hk]
    refine Finset.card_lt_card ⟨fun z hz => ?_, fun h => ?_⟩
    · simp only [open', Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, fun h => hz.2 (h.trans hsub)⟩
    · have hy : y ∈ open' γ := by
        simp only [open', Finset.mem_filter]
        exact ⟨hyF, fun h => hΓn (h hΓm)⟩
      have := h hy
      simp only [open', Finset.mem_filter] at this
      exact this.2 hcore
  · -- the end lies on a ray
    obtain ⟨b, hbG, hbo⟩ := mem_iUnion₂.1 (not_not.1 fun h => hyK ⟨subset_closure hy₁, h⟩)
    obtain ⟨hbc, hbD, hbsep⟩ := hS b hbG
    have hye : (S b).coord.symm ((S b).coord (γ 1)) = γ 1 :=
      (S b).coord.left_inv ((S b).coord_source.symm ▸ hbo.1)
    obtain ⟨i, ρ, hρ, he⟩ : ∃ i, ∃ ρ ∈ Ioo 0 (S b).radius,
        (S b).rayCurve (Θ b) i ρ = γ 1 := by
      rcases mem_insert_iff.1 ((hbD.mem_iff ((S b).openPart_subset_carrier hbo)).1
        (hCsub hy₁).1) with hm | hm
      · exact absurd (show γ 1 ∈ P by
          rw [(hye.symm.trans (congrArg (S b).coord.symm hm)).trans hbc]; exact b.2) (hCsub hy₁).2
      · obtain ⟨i, ρ, hρ, he⟩ := mem_iUnion.1 hm
        have hyr : (S b).rayCurve (Θ b) i ρ = γ 1 := (congrArg (S b).coord.symm he).trans hye
        refine ⟨i, ρ, ⟨hρ.1.lt_of_ne fun h0 => (hCsub hy₁).2 ?_, ?_⟩, hyr⟩
        · rw [← hyr, ← h0, Disc.rayCurve, polar_zero, show (S b).coord.symm (S b).centre = b.1
            from hbc]
          exact b.2
        · have hd : dist ((S b).coord (γ 1)) (S b).centre < (S b).radius := hbo.2
          rwa [← hyr, hbD.coord_rayCurve hρ, dist_polar, abs_of_nonneg hρ.1] at hd
    have hchart := hbD.arcChart i
    have h0 : γ 0 ∉ (S b).rayDomain (Θ b) i := fun h => h.2 (Or.inl (by
      rw [mem_singleton_iff, hbc]
      exact hbsep _ (hγ0 ▸ haP) ((S b).openPart_subset_carrier h.1)))
    have hμb0 : (S b).rayCurve (Θ b) i 0 = b.1 := by
      rw [Disc.rayCurve, polar_zero]
      exact hbc
    rcases lt_or_gt_of_ne (hchart.deriv_ne_zero hγ hγG ⟨one_pos, le_rfl⟩
      (he ▸ (hchart.map_mem hρ).2)) with hd | hd
    · -- towards the centre: the segment is complete
      have hd' : 0 < derivWithin ((fun x => -dist ((S b).coord x) (S b).centre) ∘ γ)
          (Icc 0 1) 1 := by
        rw [show (fun x => -dist ((S b).coord x) (S b).centre) ∘ γ =
          fun s => -((fun x => dist ((S b).coord x) (S b).centre) ∘ γ) s from rfl,
          derivWithin.fun_neg]
        linarith
      obtain ⟨-, -, Γ, hΓ, hΓ0, hΓ1, himg, -, hΓG⟩ := hchart.neg.exists_extension hγ hne hγG h0
        (u₀ := -ρ) (u₁ := -0) ⟨neg_lt_neg hρ.2, neg_lt_neg hρ.1⟩ (by simpa using he.symm) hd'
        ⟨neg_lt_neg hρ.1, le_rfl⟩ fun _ ⟨s, hs, hse⟩ => (hCsub (hγC s hs)).2 (by
          rw [hse]; simp [hμb0])
      refine ⟨Γ, hΓ, hΓ0.trans hγ0, by rw [hΓ1]; simp [hμb0], fun s hs => ?_⟩
      have hsΓ : Γ s ∈ γ '' Icc 0 1 ∪
          (fun u => (S b).rayCurve (Θ b) i (-u)) '' Icc (-ρ) (-0) :=
        himg ▸ mem_image_of_mem _ (Ioo_subset_Icc_self hs)
      rcases hsΓ with ⟨r, hr, hre⟩ | ⟨u, hu, hue⟩
      · rcases hr.1.eq_or_lt with rfl | hr0
        · exact absurd (hΓ.injOn_Ico (Ioo_subset_Ico_self hs) ⟨le_rfl, one_pos⟩
            (hre.symm.trans hΓ0.symm)) hs.1.ne'
        · exact hre ▸ hγC r ⟨hr0, hr.2⟩
      · rcases eq_or_ne u 0 with rfl | hu0
        · exfalso
          have h1 : Γ s = Γ 1 := hue.symm.trans (by rw [hΓ1]; simp)
          exact hs.2.ne (hΓ.injOn_Ioc (Ioo_subset_Ioc_self hs) ⟨one_pos, le_rfl⟩ h1)
        · have hu' : u < 0 := lt_of_le_of_ne (by simpa using hu.2) hu0
          exact hue ▸ hrayC b hbG i ρ (Ioo_subset_Ioc_self hρ) (he.symm ▸ hy₁)
            ⟨-u, ⟨by linarith, by linarith [hu.1, hρ.2]⟩, rfl⟩
    · -- away from the centre: then this is the first ray
      exfalso
      obtain ⟨hl, -, -⟩ := hchart.exists_extension hγ hne hγG h0 hρ he.symm hd
        (u₁ := (ρ + (S b).radius) / 2) ⟨by linarith [hρ.2], by linarith [hρ.2]⟩
        fun h => absurd h (by linarith [hρ.2] : (ρ + (S b).radius) / 2 < (S b).radius).ne
      have hba : b.1 = a := by
        by_contra hba
        obtain ⟨s, hs, hse⟩ := (isCompact_Icc.image_of_continuousOn hγ.smooth.continuousOn).isClosed
          |>.closure_subset_iff.2 hl (show b.1 ∈ _ by
            rw [← hμb0]
            refine ((hbD.continuousOn_rayCurve i) 0 (left_mem_Icc.2 (S b).radius_pos.le)).mono
              (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hρ.2.le)) |>.mem_closure_image ?_
            rw [closure_Ioc hρ.1.ne]
            exact left_mem_Icc.2 hρ.1.le)
        rcases hs.1.eq_or_lt with rfl | hs0
        · exact hba (hse.symm.trans hγ0)
        · exact (hCsub (hγC s ⟨hs0, hs.2⟩)).2 (hse ▸ b.2)
      obtain rfl : b = ⟨a, haP⟩ := Subtype.ext hba
      by_cases hij : i = j
      · subst hij
        exact hend ⟨ρ, ⟨hρ.1.le, hρ.2⟩, he⟩
      -- points of the other ray near the centre are not on the first part of the arc
      have hfar : μ 0 ∉ γ '' Icc m 1 := by
        rintro ⟨s, hs, hse⟩
        exact (hCsub (hγC s ⟨hm.trans_le hs.1, hs.2⟩)).2 (by rw [hse, hμ0]; exact haP)
      have hcomp : IsClosed (γ '' Icc m 1) := (isCompact_Icc.image_of_continuousOn
        (hγ.smooth.continuousOn.mono (Icc_subset_Icc_left hm.le))).isClosed
      obtain ⟨σ, hσ, hσm⟩ : ∃ σ ∈ Ioc 0 ρ, D.rayCurve θ i σ ∉ γ '' Icc m 1 := by
        have h1 : D.rayCurve θ i 0 ∉ γ '' Icc m 1 := by
          rwa [show D.rayCurve θ i 0 = μ 0 by simp [hμ, Disc.rayCurve]]
        have h2 := ((hD.continuousOn_rayCurve i) 0 (left_mem_Icc.2 D.radius_pos.le)).mono
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hρ.2.le) :
            Ioc 0 ρ ⊆ Icc 0 D.radius)
        have hne' : (𝓝[Ioc 0 ρ] (0 : ℝ)).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hρ.1.ne]
          exact left_mem_Icc.2 hρ.1.le
        exact (((h2.tendsto.eventually (hcomp.isOpen_compl.mem_nhds h1)).and
          self_mem_nhdsWithin).exists).imp fun σ hσ => ⟨hσ.2, hσ.1⟩
      obtain ⟨s, hs, hse⟩ := hl ⟨σ, hσ, rfl⟩
      have hsm : s ≤ m := le_of_not_gt fun hgt => hσm ⟨s, ⟨hgt.le, hs.2⟩, hse⟩
      obtain ⟨u, hu, hue⟩ := hfirst ⟨hs.1, hsm⟩
      have hσI : σ ∈ Icc 0 D.radius := ⟨hσ.1.le, hσ.2.trans hρ.2.le⟩
      have h1 := congrArg D.coord (hue.trans hse)
      rw [hD.coord_rayCurve hu, hD.coord_rayCurve hσI] at h1
      have h2 : u = σ := by
        have h3 := congrArg (fun z => dist z D.centre) h1
        simpa [dist_polar, abs_of_nonneg hu.1, abs_of_nonneg hσ.1.le] using h3
      subst h2
      exact hij (hD.separated u hu
        (smul_right_injective Plane hσ.1.ne' (add_left_cancel h1))).symm

end

end DefectTQFT.Net
