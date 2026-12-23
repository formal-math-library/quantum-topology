import Canon.Lemmas.BordismPresentation.StringNet.Cells.HalfBall
import Canon.Lemmas.BordismPresentation.StringNet.Cells.RimLine
import Canon.Lemmas.BordismPresentation.StringNet.Cells.Sides
import Canon.Lemmas.BordismPresentation.StringNet.Value.Convex

/-!
# A polygon lies to the left of each of its sides

Read in a positive chart at a point inside a side, the inside of the polygon near that side is in
the sector counterclockwise from the forward to the backward direction of the side.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s t

variable {u v w : ℂ}

/-- The vectors between two given ones counterclockwise form an open set. -/
theorem isOpen_ccwVec (u w : ℂ) : IsOpen {v | CcwVec u v w} := by
  have h : ∀ {f g : ℂ → ℂ}, Continuous f → Continuous g → IsOpen {v | 0 < cross (f v) (g v)} :=
    fun hf hg => isOpen_lt continuous_const (continuous_cross hf hg)
  have h1 := h (f := fun _ => u) (g := fun v => v) continuous_const continuous_id
  have h2 := h (f := fun v => v) (g := fun _ => w) continuous_id continuous_const
  have h3 := h (f := fun _ => w) (g := fun _ => u) continuous_const continuous_const
  exact (h1.inter h2).union ((h2.inter h3).union (h3.inter h1))

/-- A short step to the left of a point of the first of two directions is in the sector after
that direction. -/
theorem exists_ccwVec_step {q : ℂ} {r : ℝ} (hr : 0 < r) (hu : u ≠ 0) (hw : w ≠ 0)
    (huw : ¬ SameRay ℝ u w) (hq : 0 < cross u q) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), CcwVec u (r • u + h • q) w := by
  have hpos : ∀ h : ℝ, 0 < h → 0 < cross u (r • u + h • q) := fun h hh => by
    have : cross u (r • u + h • q) = h * cross u q := by
      simp only [cross, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul]
      ring
    rw [this]
    positivity
  rcases lt_trichotomy 0 (cross w u) with hc | hc | hc
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact .inr (.inr ⟨hc, hpos h hh⟩)
  · -- opposite directions
    have h0 : cross u w = 0 := by rw [cross_swap, ← hc, neg_zero]
    obtain ⟨k, rfl⟩ := exists_eq_smul_of_cross_eq_zero hu h0
    have hk : k < 0 := by
      by_contra hk
      exact huw (SameRay.sameRay_nonneg_smul_right u (not_lt.1 hk))
    filter_upwards [self_mem_nhdsWithin] with h hh
    refine .inl ⟨hpos h hh, ?_⟩
    have : cross (r • u + h • q) (k • u) = (-k) * (h * cross u q) := by
      simp only [cross, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul]
      ring
    rw [this]
    exact mul_pos (neg_pos.2 hk) (mul_pos hh hq)
  · have hcont : Continuous fun h : ℝ => cross (r • u + h • q) w :=
      by unfold cross; fun_prop
    have h0 : 0 < cross (r • u + (0 : ℝ) • q) w := by
      rw [zero_smul, add_zero, cross_smul_left, cross_swap w u]
      exact mul_pos hr (by linarith)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hcont.continuousAt.eventually (lt_mem_nhds h0))] with h hh hh'
    exact .inl ⟨hpos h hh, hh'⟩

/-- The open square is convex. -/
theorem convex_openUnitSquare : Convex ℝ openUnitSquare :=
  ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.reLm).inter
    ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.imLm)

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- Near a point inside a side a polygon is, in a positive chart, to the left of the side. -/
theorem exists_cell_side (Δ : CellDecomposition σ M base) {f : F}
    (j : Fin (_root_.StringNet.walk M (base.1 f)).length) {d : D}
    (hj : (_root_.StringNet.walk M (base.1 f)).get j = d) {e : OpenPartialHomeomorph S ℂ}
    (he : e ∈ σ.charts) {t δ : ℝ} (hδ : 0 < δ) (hδ0 : δ ≤ t) (hδ1 : t + δ ≤ 1) {u w : ℂ}
    (hu : u ≠ 0) (hw : w ≠ 0) (huw : ¬ SameRay ℝ u w)
    (hfwd : ∀ s ∈ Icc (0 : ℝ) δ, Δ.arc d (t + s) ∈ e.source ∧
      e (Δ.arc d (t + s)) = e (Δ.arc d t) + s • u)
    (hbwd : ∀ s ∈ Icc (0 : ℝ) δ, Δ.arc d (t - s) ∈ e.source ∧
      e (Δ.arc d (t - s)) = e (Δ.arc d t) + s • w) :
    ∃ ε > 0, ∀ z ∈ Metric.ball (rim ((j + t) / (_root_.StringNet.walk M (base.1 f)).length)) ε ∩
        openUnitSquare,
      Δ.cell f z ∈ e.source ∧ CcwVec u (e (Δ.cell f z) - e (Δ.arc d t)) w := by
  classical
  set n : ℝ := ((_root_.StringNet.walk M (base.1 f)).length : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast length_walk_pos (base := base) f
  have hjn : (j : ℝ) + 1 ≤ n := by rw [hn]; exact_mod_cast j.2
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hte : Δ.arc d t ∈ e.source := by simpa using (hfwd 0 ⟨le_rfl, hδ.le⟩).1
  set y := e (Δ.arc d t)
  set p := rim ((j + t) / n) with hp
  have hps : p ∈ unitSquare := (rim_mem (side_time_mem j htI)).1
  have hcp : Δ.cell f p = Δ.arc d t := by
    rw [hp, hn, Δ.cell_rim f j t htI, hj]
  -- the selection near `p`
  obtain ⟨N, hN, A, hA⟩ := (Δ.isPLMap_cell f).2 e (σ.subset_maximalAtlas he) ⟨p, hps⟩
    (show Δ.cell f p ∈ e.source by rw [hcp]; exact hte)
  rw [nhds_subtype_eq_comap, mem_comap] at hN
  obtain ⟨N', hN', hNN⟩ := hN
  -- a neighbourhood of `p` in the square, read in the chart
  set r := δ * min ‖u‖ ‖w‖ with hr
  have hr0 : 0 < r := mul_pos hδ (lt_min (norm_pos_iff.2 hu) (norm_pos_iff.2 hw))
  have hev : ∀ᶠ z in 𝓝[unitSquare] p,
      z ∈ N' ∧ Δ.cell f z ∈ e.source ∧ ‖e (Δ.cell f z) - y‖ < r := by
    have hcell : Tendsto (Δ.cell f) (𝓝[unitSquare] p) (𝓝 (Δ.arc d t)) :=
      hcp ▸ continuousOn_cell Δ f p hps
    refine Eventually.and (p := (· ∈ N')) (mem_nhdsWithin_of_mem_nhds hN')
      (Eventually.and (p := (Δ.cell f · ∈ e.source)) (hcell (e.open_source.mem_nhds hte)) ?_)
    have := ((e.continuousAt hte).tendsto.comp hcell).eventually (Metric.ball_mem_nhds y hr0)
    simpa [Metric.mem_ball, dist_eq_norm] using this
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  -- no point of the open square there is read on one of the two directions
  have hoff : ∀ z ∈ Metric.ball p ε ∩ openUnitSquare,
      Δ.cell f z ∈ e.source ∧ ¬ SameRay ℝ u (e (Δ.cell f z) - y) ∧
        ¬ SameRay ℝ (e (Δ.cell f z) - y) w := by
    intro z hz
    obtain ⟨-, hsrc, hnorm⟩ := hball (show z ∈ Metric.ball p ε ∩ unitSquare from
      ⟨hz.1, Ioo_subset_Icc_self hz.2.1, Ioo_subset_Icc_self hz.2.2⟩)
    have key : ∀ (x : ℂ) (g : ℝ → ℝ), x ≠ 0 → ‖x‖ ≥ min ‖u‖ ‖w‖ →
        (∀ s ∈ Icc (0 : ℝ) δ, g s ∈ Icc (0 : ℝ) 1 ∧ Δ.arc d (g s) ∈ e.source ∧
          e (Δ.arc d (g s)) = y + s • x) →
        ¬ SameRay ℝ x (e (Δ.cell f z) - y) := by
      intro x g hx hxm hg hs
      obtain ⟨s, hs0, hsx⟩ := hs.exists_nonneg_left hx
      have hsδ : s ≤ δ := by
        have h1 : s * ‖x‖ < r := by
          rw [← hsx, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0] at hnorm
          exact hnorm
        by_contra hc
        have h2 : r ≤ s * ‖x‖ := by
          rw [hr]
          exact mul_le_mul (not_le.1 hc).le hxm (le_min (norm_nonneg _) (norm_nonneg _)) hs0
        linarith
      obtain ⟨h01, hsrc', heq⟩ := hg s ⟨hs0, hsδ⟩
      have : Δ.cell f z = Δ.arc d (g s) := by
        refine e.injOn hsrc hsrc' ?_
        rw [heq, hsx]
        abel
      refine Δ.cell_notMem f z hz.2 ?_
      rw [this]
      exact .inr (mem_iUnion.2 ⟨d, g s, h01, rfl⟩)
    refine ⟨hsrc, key u (t + ·) hu (min_le_left _ _) fun s hs =>
      ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hfwd s hs⟩, fun h => ?_⟩
    exact key w (t - ·) hw (min_le_right _ _) (fun s hs =>
      ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, hbwd s hs⟩) h.symm
  -- the image is connected, so in one sector
  set φ : ℂ → ℂ := fun z => e (Δ.cell f z) - y
  have hφc : ContinuousOn φ (Metric.ball p ε ∩ unitSquare) :=
    (e.continuousOn.comp ((continuousOn_cell Δ f).mono inter_subset_right)
      fun z hz => (hball hz).2.1).sub continuousOn_const
  have hsub : openUnitSquare ⊆ unitSquare := fun z hz =>
    ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hpre : IsPreconnected (φ '' (Metric.ball p ε ∩ openUnitSquare)) :=
    ((convex_ball p ε).inter convex_openUnitSquare).isPreconnected.image
      φ (hφc.mono (inter_subset_inter_right _ hsub))
  have hcover : φ '' (Metric.ball p ε ∩ openUnitSquare) ⊆
      {v | CcwVec u v w} ∪ {v | CcwVec w v u} := by
    rintro - ⟨z, hz, rfl⟩
    obtain ⟨-, h1, h2⟩ := hoff z hz
    rcases CcwVec.total h1 h2 huw with h | h
    · exact .inl h
    · exact .inr h.rotate
  have hdisj : Disjoint {v | CcwVec u v w} {v | CcwVec w v u} :=
    disjoint_left.2 fun v h h' => h.asymm h'.rotate.rotate
  rcases hpre.subset_or_subset (isOpen_ccwVec u w) (isOpen_ccwVec w u) hdisj hcover with h | h
  · exact ⟨ε, hε, fun z hz => ⟨(hoff z hz).1, h ⟨z, hz, rfl⟩⟩⟩
  -- a point just left of the side is in the first sector
  exfalso
  have hlim : Tendsto (fun x => rim x) (𝓝 ((j + t) / n)) (𝓝 p) := continuous_rim.continuousAt
  obtain ⟨η, hη, hηball⟩ := Metric.eventually_nhds_iff.1
    (hlim.eventually (Metric.ball_mem_nhds p hε))
  set b := (j + t) / n + min (η / 2) (δ / n) with hb
  have hab : (j + t) / n < b := by
    rw [hb]; linarith [lt_min (half_pos hη) (div_pos hδ hn0)]
  have hb1 : b ≤ 1 := by
    have h1 : b ≤ ((j : ℝ) + t) / n + δ / n := by rw [hb]; linarith [min_le_right (η / 2) (δ / n)]
    have h2 : ((j : ℝ) + t) / n + δ / n ≤ 1 := by
      rw [← add_div, div_le_one hn0]; linarith
    linarith
  obtain ⟨a', b', ha', hab', hb', R, hR, hRrim, hRsq, hRopen⟩ :=
    exists_rim_eq_affine (side_time_mem j htI).1 hab hb1
  set x₀ := (a' + b') / 2 with hx₀
  have hx₀ball : R (x₀ : ℂ) ∈ Metric.ball p ε := by
    rw [hRrim x₀ ⟨by rw [hx₀]; linarith, by rw [hx₀]; linarith⟩]
    refine hηball ?_
    rw [Real.dist_eq, abs_lt]
    have := min_le_left (η / 2) (δ / n)
    constructor <;> (rw [hx₀]; linarith)
  obtain ⟨c, hc, hcball⟩ := Metric.eventually_nhds_iff.1
    ((AffineMap.continuous_of_finiteDimensional R).continuousAt.eventually
      (Metric.isOpen_ball.mem_nhds hx₀ball))
  obtain ⟨c', hc', hc8, hcc, hcl⟩ : ∃ c' > 0, c' ≤ 1 / 8 ∧ 2 * c' < c ∧ c' ≤ (b' - a') / 2 :=
    ⟨min (min (1 / 8) (c / 3)) ((b' - a') / 2),
      lt_min (lt_min (by norm_num) (by linarith)) (by linarith),
      (min_le_left _ _).trans (min_le_left _ _),
      by linarith [(min_le_left (min (1 / 8) (c / 3)) ((b' - a') / 2)).trans (min_le_right _ _)],
      min_le_right _ _⟩
  have hK : ∀ z ∈ Icc (x₀ - c') (x₀ + c') ×ℂ Icc 0 c',
      R z ∈ Metric.ball p ε ∩ unitSquare := by
    rintro z ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨hcball ?_, hRsq z ⟨⟨by linarith, by linarith⟩, h3, by linarith⟩⟩
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have h5 : |(z - x₀).re| ≤ c' := abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
    have h6 : |(z - x₀).im| ≤ c' := abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
    linarith
  have hKo : ∀ z ∈ Ioo (x₀ - c') (x₀ + c') ×ℂ Ioo 0 c',
      R z ∈ Metric.ball p ε ∩ openUnitSquare := by
    rintro z ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨(hK z ⟨⟨h1.le, h2.le⟩, h3.le, h4.le⟩).1,
      hRopen z ⟨⟨by linarith, by linarith⟩, h3, by linarith⟩⟩
  obtain ⟨x, hx, ρ, hρ, T, hT, hfT⟩ := exists_halfBall_affine
    (f := fun z => e (Δ.cell f (R z))) (show x₀ - c' < x₀ + c' by linarith) hc'
    (e.continuousOn.comp ((continuousOn_cell Δ f).comp
      (AffineMap.continuous_of_finiteDimensional R).continuousOn fun z hz => (hK z hz).2)
      fun z hz => (hball (hK z hz)).2.1)
    (A.image fun a => a.comp R)
    (fun z hz => by
      obtain ⟨a, ha, hfa⟩ := hA ⟨R z, (hK z hz).2⟩ (hNN (hball (hK z hz)).1)
      exact ⟨a.comp R, Finset.mem_image_of_mem _ ha, hfa⟩)
    (fun z hz => by
      obtain ⟨N₂, hN₂, B, hB, hBsel⟩ :=
        Δ.cell_positive f (R z) (hKo z hz).2 e he (hoff _ (hKo z hz)).1
      refine ⟨R ⁻¹' N₂,
        (AffineMap.continuous_of_finiteDimensional R).continuousAt.preimage_mem_nhds hN₂,
        B.image fun a => a.comp R, fun a ha => ?_, fun z' hz' => ?_⟩
      · obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
        have := hB a ha'
        simp only [Units.val_one, Int.cast_one, one_mul] at this ⊢
        rw [AffineMap.comp_linear, LinearMap.det_comp]
        positivity
      · obtain ⟨a, ha', hfa⟩ := hBsel (R z') hz'
        exact ⟨a.comp R, Finset.mem_image_of_mem _ ha', hfa⟩)
  -- the single map on the axis is the side
  have hax : ∀ x' ∈ Icc (x₀ - c') (x₀ + c'),
      e (Δ.cell f (R (x' : ℝ))) = y + (x' * n - j - t) • u ∧ x' * n - j - t ∈ Icc 0 δ := by
    intro x' hx'
    have h1 : x' ∈ Icc a' b' := ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    have h2 : (j : ℝ) + t ≤ x' * n := (div_le_iff₀ hn0).1 (ha'.trans h1.1)
    have h3 : x' * n ≤ j + t + δ := by
      have : x' ≤ ((j : ℝ) + t) / n + δ / n := by
        have := min_le_right (η / 2) (δ / n)
        linarith [h1.2]
      rw [← add_div, le_div_iff₀ hn0] at this
      linarith
    refine ⟨?_, by linarith, by linarith⟩
    have hs := hfwd (x' * n - j - t) ⟨by linarith, by linarith⟩
    rw [hRrim x' h1, show x' = ((j : ℝ) + (x' * n - j)) / n by field_simp; ring,
      Δ.cell_rim f j (x' * n - j) ⟨by linarith, by linarith⟩, hj]
    rw [show t + (x' * n - j - t) = x' * n - j by ring] at hs
    rw [hs.2]
    congr 2
    field_simp
    ring
  set s₀ := x * n - j - t
  obtain ⟨hTx, hs₀⟩ : T (x : ℂ) = y + s₀ • u ∧ 0 < s₀ := by
    refine ⟨(hfT x (by simpa using hρ) (by simp)).symm.trans (hax x (Ioo_subset_Icc_self hx)).1, ?_⟩
    have h1 := (hax (x₀ - c') ⟨le_rfl, by linarith⟩).2.1
    have h2 : (x₀ - c') * n < x * n := mul_lt_mul_of_pos_right hx.1 hn0
    linarith
  have hT1 : T.linear 1 = n • u := by
    obtain ⟨h, hh, hh'⟩ : ∃ h > 0, h < ρ ∧ x + h ≤ x₀ + c' :=
      ⟨min (ρ / 2) (x₀ + c' - x), lt_min (half_pos hρ) (by linarith [hx.2]),
        by linarith [min_le_left (ρ / 2) (x₀ + c' - x)],
        by linarith [min_le_right (ρ / 2) (x₀ + c' - x)]⟩
    have h1 := hfT ((x + h : ℝ) : ℂ)
      (by push_cast; simpa [abs_of_pos hh] using hh'.1) (by simp)
    rw [(hax (x + h) ⟨by linarith [hx.1], hh'.2⟩).1,
      show ((x + h : ℝ) : ℂ) = h • (1 : ℂ) +ᵥ (x : ℂ) by simp [vadd_eq_add]; ring,
      T.map_vadd, vadd_eq_add, map_smul, hTx] at h1
    have h2 : h • (T.linear 1 - n • u) = 0 := by
      linear_combination (norm := (match_scalars <;> ring)) -h1
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left hh.ne')
  have hq : 0 < cross u (T.linear Complex.I) := by
    rw [det_eq_cross, hT1, cross_smul_left] at hT
    exact pos_of_mul_pos_right hT hn0.le
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h < ρ ∧ h < c' := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hc')] with h h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨h', hgood, h'0, h'ρ, h'c⟩ :=
    ((exists_ccwVec_step hs₀ hu hw huw hq).and hsmall).exists
  have hz : R (h' • Complex.I +ᵥ (x : ℂ)) ∈ Metric.ball p ε ∩ openUnitSquare :=
    hKo _ ⟨by simpa [vadd_eq_add] using hx, by simp [vadd_eq_add, h'0, h'c]⟩
  have hval : φ (R (h' • Complex.I +ᵥ (x : ℂ))) = s₀ • u + h' • T.linear Complex.I := by
    simp only [φ]
    rw [hfT _ (by simpa [vadd_eq_add, abs_of_pos h'0] using h'ρ) (by simp [vadd_eq_add, h'0.le]),
      T.map_vadd, vadd_eq_add, map_smul, hTx]
    abel
  exact hgood.asymm (hval ▸ (h ⟨_, hz, rfl⟩)).rotate.rotate

end BordismPresentation.StringNets
