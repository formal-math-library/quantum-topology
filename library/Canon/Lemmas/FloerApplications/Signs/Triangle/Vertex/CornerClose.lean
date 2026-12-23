/-
Maps near a triangle spliced with a disc at its middle vertex, read in the glued chart family.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.CornerChart
import Canon.Lemmas.FloerAnalysis.GLUA.ChartUniform
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartUniform

/-!
# Readings near the splice at the middle vertex

In chart families joined at the middle vertex a triangle and a disc are sections, that of the
triangle tending to zero at the vertex.  The glued family reads the disc at the deep point, whose
time is that of the coordinates of the strip turned to the vertex and whose abscissa differs from
theirs by an amount that tends to zero deep at the vertex.  So for high joining levels and late
necks maps uniformly near the triangle above the level `-T` and the disc moved down by `2 T` below
it have readings in the glued family uniformly near the section of the triangle above that level
and that of the disc below it.

## Main results

* `FarFloer.Signs.exists_dist_chart_abscissa_le`: a disc family is uniformly continuous in the
  abscissa.
* `FarFloer.Signs.IsJoinedCorner.exists_dist_cornerSplice_le`: maps near the splice.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Complex FloerAnalysis
open HeegaardFloer (strip realVectors)
open FarFloer.ContactIndependence (cornerPoint cornerCoordinate halfPlanePoint)

noncomputable section

namespace FarFloer.Signs

/-- Deep at the middle vertex the abscissas of the two coordinates there are close. -/
theorem exists_level_cornerShift_fst_le {η : ℝ} (hη : 0 < η) :
    ∃ L, 1 ≤ L ∧ ∀ p : ℝ × ℝ, (cornerCoord p).2 < -L → |(cornerShift p).1| ≤ η := by
  have hc : ContinuousAt (fun z : ℂ => (Complex.log (1 + z)).im / Real.pi) 1 :=
    (Complex.continuous_im.continuousAt.comp
      ((continuousAt_const.add continuousAt_id).clog (Or.inl (by norm_num)))).div_const _
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hc η hη
  refine ⟨max 1 (-(Real.log δ / Real.pi)), le_max_left _ _, fun p hp => ?_⟩
  have hp1 : (cornerCoord p).2 < -1 := hp.trans_le (neg_le_neg (le_max_left _ _))
  set z := equivRealProdCLM.symm p with hz
  have he : cornerExp 0 z = halfPlanePoint p := by
    rw [cornerExp, ContactIndependence.halfPlanePoint]
    congr 1
    simp [hz, equivRealProdCLM_symm_apply]
    ring
  have hlt : ‖halfPlanePoint p - 1‖ < δ := by
    rcases (norm_nonneg (halfPlanePoint p - 1)).eq_or_lt with h0 | h0
    · rwa [← h0]
    refine (Real.log_lt_log_iff h0 hδ).1 ?_
    have hlog : Real.log ‖halfPlanePoint p - 1‖ / Real.pi < Real.log δ / Real.pi := by
      rw [← he]
      refine (im_cornerMap (c := 0) z).symm.trans_lt (hp.trans_le ?_)
      linarith [le_max_right 1 (-(Real.log δ / Real.pi))]
    exact (div_lt_div_iff_of_pos_right Real.pi_pos).1 hlog
  have h := hδ' (show dist (halfPlanePoint p) 1 < δ by rwa [dist_eq_norm])
  rw [Real.dist_eq, show (Complex.log (1 + 1)).im = 0 from ?_, zero_div, sub_zero] at h
  · exact h.le
  · rw [Complex.log_im, show (1 : ℂ) + 1 = ((2 : ℝ) : ℂ) by norm_num,
      Complex.arg_ofReal_of_nonneg zero_le_two]

variable {d : ℕ} {X : Type*}

section

variable [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ Tγ : Set X} {x y' y v : X}
  {ρ R N T : ℝ} {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {O : Set (ℝ × ℝ)}
  {g : ℝ × ℝ → ℝ × ℝ}

/-- Deep at the vertex the deep point is in the strip, at the time of the turned strip, and its
abscissa is within the shift of that of the turned strip. -/
theorem IsJoinedCorner.deepPoint_mem
    (h : IsJoinedCorner Tα Tβ Tγ x y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ O g ρ R)
    {p : ℝ × ℝ} (hp : p ∈ FloerAnalysis.triangleStrip) (hp1 : (cornerCoord p).2 < -1) :
    cornerCoordinate p + (0, 2 * T) ∈ strip ∧ deepPoint N T g p ∈ strip ∧
      (deepPoint N T g p).2 = (cornerCoord p).2 + (cornerShift p).2 + 2 * T ∧
      (cornerCoordinate p + (0, 2 * T)).2 = (cornerCoord p).2 + (cornerShift p).2 + 2 * T ∧
      |(deepPoint N T g p).1 - (cornerCoordinate p + (0, 2 * T)).1| ≤ |(cornerShift p).1| := by
  have e := cornerCoordinate_eq_add_cornerShift hp hp1
  have h1 := cornerCoord_fst_mem hp
  have h2 := (cornerCoordinate_mem hp
    (cornerZone_subset le_rfl (show p ∈ cornerZone 1 from ⟨hp, hp1⟩)).1).1.1
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  rw [Prod.fst_add] at e1
  rw [Prod.snd_add] at e2
  set b := deepWeight N T (cornerCoord p).2 with hb
  have hb0 : 0 ≤ b := mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hb1 : b ≤ 1 := mul_le_one₀ (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  have hfst : (deepPoint N T g p).1 = (cornerCoord p).1 + b * (cornerShift p).1 := by
    rw [deepPoint, h.eq_coordinate hp]
  refine ⟨⟨by simpa using h2, mem_univ _⟩, ⟨?_, mem_univ _⟩, by rw [deepPoint, h.eq_coordinate hp],
    by simp [e2], ?_⟩
  · rw [hfst]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  · rw [hfst, Prod.fst_add, e1, show (cornerCoord p).1 + b * (cornerShift p).1 -
      ((cornerCoord p).1 + (cornerShift p).1 + 0) = -((1 - b) * (cornerShift p).1) by ring,
      abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.2 hb1)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)

end

variable [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- A chart family along a disc is uniformly continuous in the abscissa on a closed ball inside its
radius. -/
theorem exists_dist_chart_abscissa_le {Tα Tβ : Set X} {x y : X}
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hr : r < ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, |s - s'| < η →
      ∀ t : ℝ, ∀ v ∈ closedBall (0 : Fin d → ℂ) r, dist (Φ ((s, t), v)) (Φ ((s', t), v)) ≤ ε := by
  have hsub := GLUA.clampPoint_prod_subset h hr
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.1
    (((isCompact_Icc.prod isCompact_Icc).prod
      (isCompact_closedBall (0 : Fin d → ℂ) r)).uniformContinuousOn_of_continuous
        (h.contMDiffOn.continuousOn.mono hsub)) ε hε
  refine ⟨δ, hδ, fun s hs s' hs' hss t v hv => ?_⟩
  have hm : ∀ a ∈ Icc (0 : ℝ) 1,
      (GLUA.clampPoint R ((a, t) : ℝ × ℝ), v) ∈
        (Icc (0 : ℝ) 1 ×ˢ Icc (-(R + 1)) (R + 1)) ×ˢ closedBall (0 : Fin d → ℂ) r :=
    fun a ha => ⟨GLUA.clampPoint_mem h.time_nonneg ⟨ha, mem_univ _⟩, hv⟩
  rw [(GLUA.chart_clampPoint h (hsub (hm s hs))).2, (GLUA.chart_clampPoint h (hsub (hm s' hs'))).2]
  refine (H _ (hm s hs) _ (hm s' hs') ?_).le
  simp only [GLUA.clampPoint, Prod.dist_eq, dist_self, Real.dist_eq]
  exact max_lt (max_lt hss hδ) hδ

namespace IsJoinedCorner

variable {Tα Tβ Tγ : Set X} {x y' y v : X} {ρ R r : ℝ}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {O : Set (ℝ × ℝ)}
  {g : ℝ × ℝ → ℝ × ℝ} {ξ₁ ξ₂ : ℝ × ℝ → Fin d → ℂ} {w f : ℝ × ℝ → X}

/-- Maps near the splice of the triangle and the disc have chart values uniformly near the section
of the triangle above the level `-T` and that of the disc below it. -/
theorem exists_dist_cornerSplice_le
    (h : IsJoinedCorner Tα Tβ Tγ x y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ O g ρ R) (hr : r < ρ)
    (hb₁ : ∀ p ∈ FloerAnalysis.triangleStrip, ‖ξ₁ p‖ ≤ r) (hb₂ : ∀ q ∈ strip, ‖ξ₂ q‖ ≤ r)
    (hs₁ : ∀ δ > 0, ∃ R', ∀ p ∈ FloerAnalysis.triangleStrip,
      (cornerCoord p).2 ≤ -R' → ‖ξ₁ p‖ ≤ δ)
    (hf : ∀ p ∈ FloerAnalysis.triangleStrip, f p = Φ₁ (p, ξ₁ p))
    (hw : ∀ q ∈ strip, w q = Φ₂ (q, ξ₂ q)) {m : ℝ} (hm : 0 < m) :
    ∃ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∃ T₀, ∀ T > T₀, ∀ u : ℝ × ℝ → X,
      (∀ p ∈ FloerAnalysis.triangleStrip, dist (u p)
        (if -T ≤ (cornerCoord p).2 then f p else w (cornerCoordinate p + (0, 2 * T))) ≤ ε) →
      ∀ p ∈ FloerAnalysis.triangleStrip, (p, u p) ∈ glueCornerSet O R N T g W₁ W₂ ∧
        glueCornerChart N T g Φ₁ Φ₂ (p, glueCornerChart N T g Ψ₁ Ψ₂ (p, u p)) = u p ∧
        ‖glueCornerChart N T g Ψ₁ Ψ₂ (p, u p) -
          if -T ≤ (cornerCoord p).2 then ξ₁ p
          else ξ₂ (cornerCoordinate p + (0, 2 * T))‖ ≤ m := by
  have hR := h.fst.time_nonneg
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hb₁ (1, 0)
    ⟨⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩, by simp [Prod.ext_iff]⟩)
  obtain ⟨ε₁, hε₁, H₁⟩ := h.fst.exists_dist_inverse_le hr (half_pos hm)
  obtain ⟨ε₂, hε₂, H₂⟩ := GLUA.exists_dist_inverse_le h.snd hr (half_pos hm)
  obtain ⟨δ₁, hδ₁, G₁⟩ := h.fst.exists_dist_chart_le hr (half_pos hε₂)
  obtain ⟨η, hη, G₂⟩ := exists_dist_chart_abscissa_le h.snd hr (half_pos hε₂)
  obtain ⟨R', hR'⟩ := hs₁ (min (δ₁ / 2) (m / 2)) (lt_min (half_pos hδ₁) (half_pos hm))
  obtain ⟨L, hL1, hL⟩ := exists_level_cornerShift_fst_le (half_pos hη)
  refine ⟨min ε₁ (ε₂ / 2), lt_min hε₁ (half_pos hε₂), max (max R' (R + 1)) 1, fun N hN => ?_⟩
  obtain ⟨hNR', hNR, hN1⟩ : R' ≤ N ∧ R + 1 ≤ N ∧ 1 ≤ N :=
    ⟨((le_max_left _ _).trans (le_max_left _ _)).trans hN,
      ((le_max_right _ _).trans (le_max_left _ _)).trans hN, (le_max_right _ _).trans hN⟩
  refine ⟨max L (N + 2 + R), fun T hT u hu p hp => ?_⟩
  obtain ⟨hTL, hTN⟩ := max_lt_iff.1 hT
  have hd := hu p hp
  obtain ⟨vd, vu⟩ := h.glue_spec (N := N) (T := T) (by linarith) (by linarith) h.agree
  obtain ⟨wd, wu⟩ := h.glue_spec (N := N) (T := T) (by linarith) (by linarith)
    fun a ha hg t ht z => h.agree_inverse ha hg ht z
  have hO := h.subset_extension hp
  by_cases hup : -(N + 1) < (cornerCoord p).2
  · -- above the joining level
    have hg : 1 / 4 < |p.2| ∨ p ∈ O ∧ -(N + 1) < (g p).2 :=
      Or.inr ⟨hO, by rwa [h.eq_coordinate hp]⟩
    have hTp : -T ≤ (cornerCoord p).2 := by linarith
    rw [if_pos hTp, hf p hp] at hd
    obtain ⟨hW, hv⟩ := H₁ p hp _ (mem_closedBall_zero_iff.2 (hb₁ p hp)) _
      (hd.trans (min_le_left _ _))
    rw [wu (p, u p) hW hg, vu _ (h.fst.right_inv _ hW).1 hg, if_pos hTp]
    rw [dist_eq_norm] at hv
    exact ⟨Or.inr ⟨hW, hg⟩, (h.fst.right_inv _ hW).2, by linarith⟩
  rw [not_lt] at hup
  have hp1 : (cornerCoord p).2 < -1 := by linarith
  have hgR : (g p).2 < -R := by rw [h.eq_coordinate hp]; linarith
  obtain ⟨hc, hdp, hd2, hc2, habs⟩ := h.deepPoint_mem (N := N) (T := T) hp hp1
  obtain ⟨-, hs, hs', -⟩ := cornerShift_small (norm_halfPlanePoint_sub_one_lt hp1)
  set a := deepPoint N T g p with ha
  set b : Fin d → ℂ := if -T ≤ (cornerCoord p).2 then ξ₁ p
    else ξ₂ (cornerCoordinate p + (0, 2 * T)) with hbd
  -- a vector near the target whose image at the deep point is near the map
  obtain ⟨z, hz, hzb, hdz⟩ : ∃ z ∈ closedBall (0 : Fin d → ℂ) r,
      ‖z - b‖ ≤ m / 2 ∧ dist (u p) (Φ₂ (a, z)) ≤ ε₂ := by
    by_cases hTp : -T ≤ (cornerCoord p).2
    · rw [if_pos hTp, hf p hp] at hd
      have hb := hR' p hp (show (cornerCoord p).2 ≤ -R' by linarith)
      refine ⟨0, mem_closedBall_self hr0, ?_, ?_⟩
      · rw [hbd, if_pos hTp, zero_sub, norm_neg]
        exact hb.trans (min_le_right _ _)
      · have hy : Φ₂ (a, 0) = y := h.snd.zero_pos a
          (h.snd.subset_source ⟨hdp, mem_ball_self h.fst.radius_pos⟩) (by rw [hd2]; linarith)
        have hy' : Φ₁ (p, 0) = y := h.fst.zero_corner p hp (by linarith)
        have h3 := G₁ p hp _ (mem_closedBall_zero_iff.2 (hb₁ p hp)) _ (mem_closedBall_self hr0)
          (by rw [dist_zero_right]; linarith [min_le_left (δ₁ / 2) (m / 2)])
        rw [hy'] at h3
        rw [hy]
        linarith [dist_triangle (u p) (Φ₁ (p, ξ₁ p)) y, min_le_right ε₁ (ε₂ / 2)]
    · rw [if_neg hTp, hw _ hc] at hd
      refine ⟨ξ₂ (cornerCoordinate p + (0, 2 * T)), mem_closedBall_zero_iff.2 (hb₂ _ hc), ?_, ?_⟩
      · rw [hbd, if_neg hTp, sub_self, norm_zero]
        exact (half_pos hm).le
      · have hsh := hL p (by linarith [not_le.1 hTp])
        have h3 := G₂ _ hc.1 _ hdp.1 (by rw [abs_sub_comm]; linarith)
          a.2 _ (mem_closedBall_zero_iff.2 (hb₂ _ hc))
        have e : ((cornerCoordinate p + (0, 2 * T)).1, a.2) = cornerCoordinate p + (0, 2 * T) :=
          Prod.ext rfl (hd2.trans hc2.symm)
        simp only [Prod.mk.eta, e] at h3
        linarith [dist_triangle (u p) (Φ₂ (cornerCoordinate p + (0, 2 * T),
          ξ₂ (cornerCoordinate p + (0, 2 * T)))) (Φ₂ (a, ξ₂ (cornerCoordinate p + (0, 2 * T)))),
          min_le_right ε₁ (ε₂ / 2)]
  obtain ⟨hW, hv⟩ := H₂ a hdp z hz _ hdz
  rw [wd (p, u p) hO hgR hW, vd _ hO hgR (h.snd.right_inv _ hW).1]
  refine ⟨Or.inl ⟨hO, hgR, hW⟩, (h.snd.right_inv _ hW).2, ?_⟩
  rw [dist_eq_norm] at hv
  exact (norm_sub_le_norm_sub_add_norm_sub _ z _).trans (by linarith)

end IsJoinedCorner

end FarFloer.Signs

end
