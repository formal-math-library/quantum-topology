/-
The arcs of a tangle diagram off small discs around its crossings.
-/
import Canon.Lemmas.BarNatan.ArcPicture.RegionArcs
import Canon.Lemmas.BarNatan.TanglePicture.Marked
import Canon.Lemmas.Jordan.PlaneOneManifold
import Canon.Lemmas.TopManifold.FlatCurve

/-!
# The arcs of a tangle diagram

Small round discs around the crossings are removed from a tangle diagram.  What is left of the
strands is a compact one-manifold with its boundary on the circles.  So it consists of disjoint
closed curves and arcs, which form a picture of a planar arc diagram.

## Main results

* `BarNatan.TanglePicture.exists_arcs`: the closed curves and the arcs.
* `BarNatan.TanglePicture.exists_arcPicture`: the picture of a planar arc diagram.
-/

open Set Metric Filter Topology
open TopManifold (HasFlatChartAt)
open scoped Real

noncomputable section

namespace BarNatan

/-- A locally flat curve has a short arc around each of its points. -/
theorem exists_arc_of_hasFlatChartAt {C W : Set ℂ} {x : ℂ} (h : HasFlatChartAt 2 1 C x)
    (hx : x ∈ C) (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ g : ℝ → ℂ, ContinuousOn g (Icc (-1) 1) ∧ InjOn g (Icc (-1) 1) ∧ g 0 = x ∧
      MapsTo g (Icc (-1) 1) (C ∩ W) ∧ ∃ U ⊆ W, IsOpen U ∧ C ∩ U = g '' Ioo (-1) 1 := by
  obtain ⟨g, hg, t, ht⟩ := HasFlatChartAt.exists_isOpenEmbedding_real (x := (⟨x, hx⟩ : C)) h
  have hgc : Continuous fun s => (g s : ℂ) := continuous_subtype_val.comp hg.continuous
  obtain ⟨δ, hδ, hδW⟩ := nhds_basis_closedBall.mem_iff.1
    ((hW.preimage hgc).mem_nhds (show (g t : ℂ) ∈ W by rwa [ht]))
  have hm : ∀ s ∈ Icc (-1 : ℝ) 1, (g (t + δ * s) : ℂ) ∈ W := fun s hs => hδW (by
    rw [mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le (abs_le.2 hs))
  obtain ⟨U, hU, hUg⟩ := isOpen_induced_iff.1
    (hg.isOpenMap _ (isOpen_Ioo (a := t - δ) (b := t + δ)))
  refine ⟨fun s => g (t + δ * s), (hgc.comp (by fun_prop)).continuousOn, fun s _ s' _ e => ?_, ?_,
    fun s hs => ⟨(g _).2, hm s hs⟩, U ∩ W, inter_subset_right, hU.inter hW, ?_⟩
  · exact mul_left_cancel₀ hδ.ne' (add_left_cancel (hg.injective (Subtype.ext e)))
  · simp [ht]
  · ext z
    constructor
    · rintro ⟨hz, hzU, -⟩
      obtain ⟨s, hs, hsz⟩ : (⟨z, hz⟩ : C) ∈ g '' Ioo (t - δ) (t + δ) := hUg ▸ hzU
      refine ⟨(s - t) / δ, ⟨?_, ?_⟩, ?_⟩
      · rw [lt_div_iff₀ hδ]
        linarith [hs.1]
      · rw [div_lt_iff₀ hδ]
        linarith [hs.2]
      · beta_reduce
        rw [mul_div_cancel₀ _ hδ.ne', add_sub_cancel, hsz]
    · rintro ⟨s, hs, rfl⟩
      refine ⟨(g _).2, ?_, hm s (Ioo_subset_Icc_self hs)⟩
      have : g (t + δ * s) ∈ Subtype.val ⁻¹' U := hUg ▸ mem_image_of_mem g ⟨by nlinarith [hs.1],
        by nlinarith [hs.2]⟩
      exact this

namespace TanglePicture

variable {k : ℕ} (D : TanglePicture k)

/-- The strands have a short arc that begins at an end. -/
theorem exists_arc_of_end {p : ℂ} (hp : p ∈ D.curve ∩ sphere 0 1) {W : Set ℂ} (hW : IsOpen W)
    (hpW : p ∈ W) : ∃ g : ℝ → ℂ, ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧ g 0 = p ∧
      MapsTo g (Ioc 0 1) (D.curve ∩ ball 0 1) ∧ MapsTo g (Icc 0 1) W ∧
        ∃ U ⊆ W, IsOpen U ∧ D.curve ∩ U = g '' Ico 0 1 := by
  obtain ⟨e, hpe, he0, he⟩ := D.exists_halfAxis p hp
  obtain ⟨δ, hδ, hδW⟩ := nhds_basis_closedBall.mem_iff.1
    ((e.symm.isOpen_inter_preimage hW).mem_nhds (show (0 : ℂ) ∈ e.symm.source ∩ e.symm ⁻¹' W by
      refine ⟨he0 ▸ e.map_source hpe, ?_⟩
      rwa [mem_preimage, ← he0, e.left_inv hpe]))
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, (⟨0, δ * t⟩ : ℂ) ∈ closedBall 0 δ := fun t ht => by
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_zero, zero_add, abs_of_nonneg (mul_nonneg hδ.le ht.1)]
    exact mul_le_of_le_one_right hδ.le ht.2
  have hc : Continuous fun t : ℝ => (⟨0, δ * t⟩ : ℂ) := by
    have : (fun t : ℝ => (⟨0, δ * t⟩ : ℂ)) = fun t : ℝ => ((δ * t : ℝ) : ℂ) * Complex.I := by
      ext t
      apply Complex.ext <;> simp
    rw [this]
    fun_prop
  have hball : e.source ∩ e ⁻¹' {w | 0 < w.im} ⊆ ball 0 1 := by
    rw [← interior_closedBall (0 : ℂ) one_ne_zero]
    exact interior_maximal (fun z hz => ((he z hz.1).1).2 hz.2.le)
      (e.isOpen_inter_preimage (isOpen_lt continuous_const Complex.continuous_im))
  refine ⟨fun t => e.symm ⟨0, δ * t⟩, ?_, fun s hs t ht h => ?_, ?_, fun t ht => ?_,
    fun t ht => (hδW (hγ t ht)).2, e.source ∩ e ⁻¹' ball 0 δ, fun z hz => ?_,
    e.isOpen_inter_preimage isOpen_ball, ?_⟩
  · exact e.continuousOn_symm.comp hc.continuousOn fun t ht => (hδW (hγ t ht)).1
  · have := e.symm.injOn (hδW (hγ s hs)).1 (hδW (hγ t ht)).1 h
    exact mul_left_cancel₀ hδ.ne' (congrArg Complex.im this)
  · beta_reduce
    rw [mul_zero, show (⟨0, 0⟩ : ℂ) = 0 from rfl, ← he0, e.left_inv hpe]
  · have h1 := (hδW (hγ t (Ioc_subset_Icc_self ht))).1
    have h2 := e.map_target h1
    have h3 := e.right_inv h1
    refine ⟨(he _ h2).2.2 ?_, hball ⟨h2, ?_⟩⟩
    · rw [h3]
      exact ⟨mul_nonneg hδ.le ht.1.le, rfl⟩
    · rw [mem_preimage, h3]
      exact mul_pos hδ ht.1
  · have := (hδW (ball_subset_closedBall hz.2)).2
    rwa [mem_preimage, e.left_inv hz.1] at this
  · ext z
    constructor
    · rintro ⟨hz, hz1, hz2⟩
      obtain ⟨h1, h2⟩ := (he z hz1).2.1 hz
      have h3 : e z = ⟨0, (e z).im⟩ := Complex.ext h2 rfl
      have h4 : (e z).im < δ := (Complex.im_le_norm _).trans_lt (mem_ball_zero_iff.1 hz2)
      refine ⟨(e z).im / δ, ⟨div_nonneg h1 hδ.le, (div_lt_one hδ).2 h4⟩, ?_⟩
      beta_reduce
      rw [mul_div_cancel₀ _ hδ.ne', ← h3, e.left_inv hz1]
    · rintro ⟨t, ht, rfl⟩
      have h1 := (hδW (hγ t (Ico_subset_Icc_self ht))).1
      have h2 := e.map_target h1
      have h3 := e.right_inv h1
      refine ⟨(he _ h2).2.2 ?_, h2, ?_⟩
      · rw [h3]
        exact ⟨mul_nonneg hδ.le ht.1, rfl⟩
      · rw [mem_preimage, h3, mem_ball_zero_iff]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
        rw [abs_zero, zero_add, abs_of_nonneg (mul_nonneg hδ.le ht.1)]
        exact mul_lt_of_lt_one_right hδ ht.2

/-- The strands have a short arc that leaves a small disc around a crossing. -/
theorem exists_arc_of_hole {n : ℕ} {H : HoledDisc (Fin n)} {ε : ℝ} (hε : 0 < ε)
    (hD : ∀ i w, ‖w‖ ≤ 1 + ε → (H.coord i w ∈ D.curve ↔ w.re = w.im ∨ w.re = -w.im)) (i : Fin n)
    {u : ℂ} (hu : u ∈ circlePoints 4) :
    ∃ g : ℝ → ℂ, ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧ g 0 = H.coord i u ∧
      MapsTo g (Ioc 0 1) (D.curve ∩ H.inner) ∧
        ∃ U, IsOpen U ∧ D.curve ∩ H.surface ∩ U = g '' Ico 0 1 := by
  have hu1 : ‖u‖ = 1 := by
    obtain ⟨q, rfl⟩ := hu
    exact Circle.norm_coe _
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (hu1.trans_ne one_ne_zero)
  let γ (s : ℝ) : ℂ := H.coord i ((1 + s : ℝ) * u)
  have hγ : Continuous γ := by
    unfold γ HoledDisc.coord
    fun_prop
  have hn : ∀ s : ℝ, 0 ≤ s → ‖((1 + s : ℝ) * u : ℂ)‖ = 1 + s := fun s hs => by
    rw [norm_mul, hu1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hdiv : ∀ s : ℝ, 0 ≤ s → ((1 + s : ℝ) * u : ℂ) / ‖((1 + s : ℝ) * u : ℂ)‖ = u := fun s hs => by
    rw [hn s hs, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (by linarith))]
  have hne : ∀ s : ℝ, 0 ≤ s → ((1 + s : ℝ) * u : ℂ) ≠ 0 := fun s hs =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 (by linarith)) hu0
  have hx : H.coord i u ∈ range (H.circleMap (some i)) := by
    obtain ⟨q, rfl⟩ := hu
    rw [← H.range_point]
    exact ⟨_, H.point_eq_coord i _⟩
  -- the arc runs off the discs
  obtain ⟨δ, hδ, hδi⟩ : ∃ δ > 0, δ ≤ ε ∧ ∀ s ∈ Ioc 0 δ, γ s ∈ H.inner := by
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ H.inner ↔
        0 < HoledDisc.sense (some i) * (‖γ s - H.centre i‖ - H.radius i) := by
      exact (hγ.tendsto' 0 _ (by simp [γ])).eventually (H.eventually_mem_inner_iff hx)
    obtain ⟨δ, hδ, h2⟩ := nhds_basis_closedBall.eventually_iff.1 h1
    refine ⟨min δ ε, lt_min hδ hε, min_le_right _ _, fun s hs => (h2 ?_).2 ?_⟩
    · rw [mem_closedBall_zero_iff, Real.norm_of_nonneg hs.1.le]
      exact hs.2.trans (min_le_left _ _)
    · have h3 := H.dist_coord i ((1 + s : ℝ) * u)
      rw [dist_eq_norm, hn s hs.1.le] at h3
      change 0 < 1 * (‖H.coord i ((1 + s : ℝ) * u) - H.centre i‖ - H.radius i)
      rw [h3]
      nlinarith [H.radius_pos i, hs.1]
  obtain ⟨hδε, hδi⟩ := hδi
  have hcurve : ∀ s ∈ Icc 0 δ, γ s ∈ D.curve := fun s hs => by
    rw [hD i _ (by rw [hn s hs.1]; linarith [hs.2]), ← div_norm_mem_circlePoints_four (hne s hs.1),
      hdiv s hs.1]
    exact hu
  have hsurf : ∀ s ∈ Icc 0 δ, γ s ∈ H.surface := fun s hs => by
    rcases hs.1.eq_or_lt with rfl | h
    · refine H.range_circleMap_subset_surface (some i) ?_
      simpa [γ] using hx
    · exact H.inner_subset_surface (hδi s ⟨h, hs.2⟩)
  refine ⟨fun t => γ (δ * t), (hγ.comp (by fun_prop)).continuousOn, fun s hs t ht h => ?_, by
    simp [γ], fun t ht => ?_, H.coordHomeo i '' (ball 0 (1 + δ) ∩ (rays (circlePoints 4 \ {u}))ᶜ),
    (H.coordHomeo i).isOpenMap _ (isOpen_ball.inter
      (isClosed_rays ((finite_range _).subset sdiff_subset)).isOpen_compl), ?_⟩
  · have h1 := mul_right_cancel₀ hu0 (H.injective_coord i h)
    exact mul_left_cancel₀ hδ.ne' (add_left_cancel (Complex.ofReal_injective h1))
  · have h1 : δ * t ∈ Ioc 0 δ := ⟨mul_pos hδ ht.1, mul_le_of_le_one_right hδ.le ht.2⟩
    exact ⟨hcurve _ (Ioc_subset_Icc_self h1), hδi _ h1⟩
  · ext z
    constructor
    · rintro ⟨⟨hz, hzs⟩, w, ⟨hw, hw'⟩, rfl⟩
      rw [H.coordHomeo_apply] at hz hzs ⊢
      rw [mem_ball_zero_iff] at hw
      have h1 : 1 ≤ ‖w‖ := not_lt.1 fun h => (H.mem_surface_iff_coord.1 hzs).2 i w h rfl
      have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (by linarith)
      rw [hD i w (by linarith), ← div_norm_mem_circlePoints_four hw0] at hz
      rw [mem_compl_iff, mem_rays_iff hw0, Set.mem_sdiff, not_and_not_right] at hw'
      have h2 : w = ‖w‖ * u := by
        have := hw' hz
        rw [mem_singleton_iff, div_eq_iff (Complex.ofReal_ne_zero.2 (by linarith))] at this
        rwa [mul_comm]
      refine ⟨(‖w‖ - 1) / δ, ⟨div_nonneg (by linarith) hδ.le, (div_lt_one hδ).2 (by linarith)⟩, ?_⟩
      change H.coord i _ = _
      rw [mul_div_cancel₀ _ hδ.ne', add_sub_cancel, ← h2]
    · rintro ⟨t, ht, rfl⟩
      have h1 : δ * t ∈ Ico 0 δ := ⟨mul_nonneg hδ.le ht.1, mul_lt_of_lt_one_right hδ ht.2⟩
      have h2 := Ico_subset_Icc_self h1
      refine ⟨⟨hcurve _ h2, hsurf _ h2⟩, _, ⟨?_, fun h => ?_⟩, rfl⟩
      · rw [mem_ball_zero_iff, hn _ h1.1]
        linarith [h1.2]
      · rw [mem_rays_iff (hne _ h1.1), hdiv _ h1.1] at h
        exact h.2 rfl

/-- Off small discs around the crossings the strands are finitely many disjoint curves, each of
which is closed or joins two points of the circles and otherwise runs off the circles. -/
theorem exists_arcs {n : ℕ} (H : HoledDisc (Fin n)) {ε : ℝ} (hε : 0 < ε)
    (hH : range H.centre = D.crossings)
    (hD : ∀ i w, ‖w‖ ≤ 1 + ε → (H.coord i w ∈ D.curve ↔ w.re = w.im ∨ w.re = -w.im)) :
    ∃ 𝒜 : Set (Set ℂ), 𝒜.Finite ∧ 𝒜.PairwiseDisjoint id ∧ ⋃₀ 𝒜 = D.curve ∩ H.surface ∧
      ∀ A ∈ 𝒜, Jordan.IsJordanCurve A ∧ A ⊆ H.inner ∨
        ∃ x ∈ D.curve ∩ (sphere 0 1 ∪ ⋃ i, sphere (H.centre i) (H.radius i)),
          ∃ y ∈ D.curve ∩ (sphere 0 1 ∪ ⋃ i, sphere (H.centre i) (H.radius i)),
            Jordan.IsArc A x y ∧ A \ {x, y} ⊆ H.inner := by
  set B : Set ℂ := D.curve ∩ (sphere 0 1 ∪ ⋃ i, sphere (H.centre i) (H.radius i))
  have hsurf : IsClosed H.surface :=
    isClosed_closedBall.sdiff (isOpen_iUnion fun _ => isOpen_ball)
  have hopen : IsOpen H.inner :=
    isOpen_ball.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)
  have hhole : ∀ i, D.curve ∩ sphere (H.centre i) (H.radius i) ⊆ H.coord i '' circlePoints 4 := by
    rintro i z ⟨hz, hzi⟩
    obtain ⟨w, rfl⟩ := (H.coordHomeo i).surjective z
    rw [H.coordHomeo_apply] at hz hzi ⊢
    rw [mem_sphere, H.dist_coord, mul_eq_left₀ (H.radius_pos i).ne'] at hzi
    rw [hD i w (by linarith), ← div_norm_mem_circlePoints_four
      (norm_ne_zero_iff.1 (hzi.trans_ne one_ne_zero)), hzi, Complex.ofReal_one, div_one] at hz
    exact mem_image_of_mem _ hz
  have hinner : ∀ z ∈ D.curve ∩ H.surface, z ∉ B → z ∈ H.inner := fun z hz hzB => by
    refine (H.mem_inner_or_exists hz.2).resolve_right ?_
    rintro ⟨- | i, hc⟩
    · exact hzB ⟨hz.1, .inl (H.range_circleMap_none ▸ hc)⟩
    · exact hzB ⟨hz.1, .inr (mem_iUnion.2 ⟨i, H.range_circleMap_some i ▸ hc⟩)⟩
  have hinnerB : ∀ z ∈ H.inner, z ∉ B := by
    rintro z hz ⟨-, hz' | hz'⟩
    · exact (mem_ball.1 hz.1).ne (mem_sphere.1 hz')
    · exact hz.2 (iUnion_mono (fun _ => sphere_subset_closedBall) hz')
  have hflat : ∀ x ∈ (D.curve ∩ H.surface) \ B, ∃ g : ℝ → ℂ, ContinuousOn g (Icc (-1) 1) ∧
      InjOn g (Icc (-1) 1) ∧ g 0 = x ∧ MapsTo g (Icc (-1) 1) ((D.curve ∩ H.surface) \ B) ∧
        ∃ U, IsOpen U ∧ D.curve ∩ H.surface ∩ U = g '' Ioo (-1) 1 := fun x hx => by
    have hxi := hinner x hx.1 hx.2
    have hxc : x ∉ D.crossings := by
      rw [← hH]
      rintro ⟨i, rfl⟩
      exact hxi.2 (mem_iUnion.2 ⟨i, mem_closedBall_self (H.radius_pos i).le⟩)
    obtain ⟨g, hg1, hg2, hg3, hg4, U, hUW, hU, hUg⟩ := exists_arc_of_hasFlatChartAt
      (D.hasFlatChartAt x ⟨hx.1.1, hxi.1⟩ hxc) hx.1.1 hopen hxi
    refine ⟨g, hg1, hg2, hg3, fun t ht => ?_, U, hU, ?_⟩
    · have := hg4 ht
      exact ⟨⟨this.1, H.inner_subset_surface this.2⟩, hinnerB _ this.2⟩
    · rw [inter_assoc, inter_eq_right.2 (hUW.trans H.inner_subset_surface), hUg]
  have hend : ∀ x ∈ B, ∃ g : ℝ → ℂ, ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧ g 0 = x ∧
      MapsTo g (Ioc 0 1) ((D.curve ∩ H.surface) \ B) ∧
        ∃ U, IsOpen U ∧ D.curve ∩ H.surface ∩ U = g '' Ico 0 1 := by
    rintro x ⟨hxD, hx | hx⟩
    · have hxW : x ∈ (⋃ i, closedBall (H.centre i) (H.radius i))ᶜ := fun h => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact (mem_ball.1 (H.closedBall_subset i hi)).ne (mem_sphere.1 hx)
      obtain ⟨g, hg1, hg2, hg3, hg4, hg5, U, hUW, hU, hUg⟩ := D.exists_arc_of_end ⟨hxD, hx⟩
        (isClosed_iUnion_of_finite fun _ => isClosed_closedBall).isOpen_compl hxW
      refine ⟨g, hg1, hg2, hg3, fun t ht => ?_, U, hU, ?_⟩
      · have h5 : g t ∈ H.inner := ⟨(hg4 ht).2, hg5 (Ioc_subset_Icc_self ht)⟩
        exact ⟨⟨(hg4 ht).1, H.inner_subset_surface h5⟩, hinnerB _ h5⟩
      · rw [← hUg]
        ext z
        refine ⟨fun hz => ⟨hz.1.1, hz.2⟩,
          fun hz => ⟨⟨hz.1, D.curve_subset hz.1, fun h => ?_⟩, hz.2⟩⟩
        exact hUW hz.2 (iUnion_mono (fun _ => ball_subset_closedBall) h)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      obtain ⟨u, hu, rfl⟩ := hhole i ⟨hxD, hi⟩
      obtain ⟨g, hg1, hg2, hg3, hg4, hg5⟩ := D.exists_arc_of_hole hε hD i hu
      exact ⟨g, hg1, hg2, hg3, fun t ht => ⟨⟨(hg4 ht).1, H.inner_subset_surface (hg4 ht).2⟩,
        hinnerB _ (hg4 ht).2⟩, hg5⟩
  obtain ⟨𝒜, h1, h2, h3, h4⟩ := Jordan.exists_components
    ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (D.isClosed_curve.inter hsurf)
      (inter_subset_left.trans D.curve_subset)) hflat hend
  refine ⟨𝒜, h1, h2, h3, fun A hA => (h4 A hA).imp ?_ ?_⟩
  · rintro ⟨h5, h6⟩
    exact ⟨h5, fun z hz => hinner z (h3 ▸ mem_sUnion_of_mem hz hA) (disjoint_left.1 h6 hz)⟩
  · rintro ⟨x, hx, y, hy, h5, h6⟩
    exact ⟨x, hx, y, hy, h5, fun z hz => hinner z (h3 ▸ mem_sUnion_of_mem hz.1 hA)
      fun hzB => hz.2 (h6 ⟨hz.1, hzB⟩)⟩

/-- **The strands off small discs around the crossings** are the arcs of a picture of a planar arc
diagram. -/
theorem exists_arcPicture {n : ℕ} (H : HoledDisc (Fin n)) {ε : ℝ} (hε : 0 < ε)
    (h1 : H.start none = 1) (hH : range H.centre = D.crossings)
    (hD : ∀ i w, ‖w‖ ≤ 1 + ε → (H.coord i w ∈ D.curve ↔ w.re = w.im ∨ w.re = -w.im)) :
    ∃ Q : ArcPicture (Fin n) (fun _ => 4) k, Q.toHoledDisc = H ∧
      (∀ i p, Q.angle (.inr ⟨i, p⟩) = markAngle 4 p) ∧ ⋃₀ Q.arcs = D.curve ∩ H.surface := by
  obtain ⟨𝒜, h2, h3, h4, h5⟩ := D.exists_arcs H hε hH hD
  exact D.exists_arcPicture_of_arcs h1 (fun i w hw => hD i w (by linarith)) h2 h3 h4 h5

end TanglePicture

end BarNatan
