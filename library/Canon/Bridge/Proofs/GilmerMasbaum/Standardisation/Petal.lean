/-
The disc of a loop of a planar spine and the places of the other pieces.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Gauge
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.LoopDisc

/-!
# Petals

The petal of a loop is the middle part `|s| ≤ 3 / 2` of its band with the region of its square
between the two gauges.  When the middle of the square is inside the outer curve and the point of
the loop inside the inner one, the closed inside of the outer curve is the petal and the inside of
the inner curve, which has the inner curve in the inside of the outer one.  In an unnested spine
the other pieces and petals are off this disc.

## Main results

* `Standardisation.PlanarSpine.insideInner_subset`, `closure_insideOuter_eq`.
* `Standardisation.PlanarSpine.disjoint_petal_insideInner`.
* `Standardisation.PlanarSpine.IsUnnested.band_disjoint_disc`, `square_disjoint_disc`,
  `disc_disjoint`.
-/

noncomputable section

open Set Filter Complex Metric
open scoped Topology ContDiff

namespace Standardisation

/-- The part of the square of the vertex of a loop between the two gauges. -/
def leafRegion : Set ℂ := {z | z ∈ stdSquare ∧ outerGauge z ≤ 1 ∧ 1 ≤ innerGauge z}

/-- The middle part `|s| ≤ 3 / 2` of a band. -/
def bandMiddle : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc (-(3 / 2) : ℝ) (3 / 2)

/-- The middle of a band is in its rectangle. -/
theorem bandMiddle_subset : bandMiddle ⊆ bandRect := by
  intro z hz
  rw [bandMiddle, mem_reProdIm] at hz
  rw [bandRect, mem_reProdIm]
  exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩

/-- A smooth loop is in the closure of its outside. -/
theorem range_subset_closure_outside {c : ℝ → ℂ} (hc : Canon.PlaneCurves.IsLoop c) :
    range c ⊆ closure (Jordan.outside (range c)) := by
  obtain ⟨D, hD⟩ := exists_disc_param hc
  rw [← image_sphere_of_param hD]
  rintro _ ⟨z, hz, rfl⟩
  rw [image_sphere_of_param hD]
  have hmem : z ∈ closure (closedBall (0 : ℂ) 1)ᶜ := by
    rw [closure_compl, interior_closedBall _ one_ne_zero, mem_compl_iff, mem_ball_zero_iff,
      mem_sphere_zero_iff_norm.1 hz]
    exact lt_irrefl _
  refine map_mem_closure D.continuous hmem fun y hy => mem_outside_range_of_param hD ?_
  simpa using hy

/-- A smooth loop with its inside is the closure of its inside. -/
theorem closure_inside_range {c : ℝ → ℂ} (hc : Canon.PlaneCurves.IsLoop c) :
    closure (Jordan.inside (range c)) = Jordan.inside (range c) ∪ range c := by
  obtain ⟨D, hD⟩ := exists_disc_param hc
  rw [closure_inside_range_of_param hD, inside_range_of_param hD, ← image_sphere_of_param hD,
    ← image_union, ball_union_sphere]

/-- The inside of a smooth loop is connected. -/
theorem isConnected_inside {c : ℝ → ℂ} (hc : Canon.PlaneCurves.IsLoop c) :
    IsConnected (Jordan.inside (range c)) := by
  obtain ⟨D, hD⟩ := exists_disc_param hc
  rw [inside_range_of_param hD]
  exact (isConnected_ball one_pos).image _ D.continuous.continuousOn

/-- A map of the plane with non-zero Jacobian at a point is open there. -/
theorem map_nhds_of_det_ne_zero {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z)
    (hd : (fderiv ℝ f z).det ≠ 0) : map f (𝓝 z) = 𝓝 (f z) :=
  HasStrictFDerivAt.map_nhds_eq_of_equiv
    (f' := (fderiv ℝ f z).toContinuousLinearEquivOfDetNeZero hd)
    (by simpa using hf.hasStrictFDerivAt (by simp))

namespace PlanarSpine

variable {nV nE g : ℕ} (S : PlanarSpine nV nE g) (i : Fin g)

/-- The second coordinate of the outer curve in the band of a loop. -/
def side : ℝ := outerSide (S.slot (S.loop i) false)

/-- The petal of a loop. -/
def petal : Set ℂ :=
  S.band (S.loop i) '' bandMiddle ∪ S.chart (S.leaf i) '' leafRegion

/-- The inside of the inner curve of a loop. -/
def hole : Set ℂ := Jordan.inside (S.innerCurve i)

/-- The closed inside of the outer curve of a loop. -/
def disc : Set ℂ := closure (Jordan.inside (S.outerCurve i))

/-- The side is `3 / 2` or its opposite. -/
theorem side_cases : S.side i = 3 / 2 ∨ S.side i = -(3 / 2) := by
  rw [side, outerSide]
  split_ifs <;> simp

/-- Where a band of a loop meets its square. -/
theorem loop_window {z : ℂ} (hz : z ∈ bandRect) {b : Bool} (hb : z.re = if b then 1 else 0) :
    ∃ w ∈ stdSquare, S.band (S.loop i) z = S.chart (S.leaf i) w ∧ w.im = 1 ∧
      |w.re| = 1 / 2 + S.side i * z.im / 15 := by
  have hv : S.ends (S.loop i) b = S.leaf i := by
    cases b
    · rfl
    · exact S.ends_loop i
  have he := (S.band_eq (S.loop i) b z hz hb).eq_of_nhds
  rw [hv] at he
  obtain ⟨-, h2⟩ := mem_reProdIm.1 hz
  have key : (arm (S.slot (S.loop i) b) b z).im = 1 ∧
      |(arm (S.slot (S.loop i) b) b z).re| = 1 / 2 + S.side i * z.im / 15 := by
    rw [side, outerSide]
    rcases S.slot_loop_cases i with h | h <;> cases b <;> simp [h.1, h.2, arm, slotX, slotSign, hb]
    all_goals
      first
        | rw [abs_of_nonneg (by linarith [h2.1, h2.2])]; ring
        | rw [abs_of_nonpos (by linarith [h2.1, h2.2])]; ring
  refine ⟨_, ?_, he, key⟩
  have h3 : |S.side i * z.im / 15| ≤ 1 / 5 := by
    rw [abs_le]
    rcases S.side_cases i with h | h <;> rw [h] <;> constructor <;> linarith [h2.1, h2.2]
  rw [stdSquare, mem_reProdIm, key.1]
  exact ⟨abs_le.1 (by rw [key.2]; linarith [(abs_le.1 h3).2]), by norm_num⟩

/-- A point of the band of a loop that is in a square is at a window of the vertex of the loop. -/
theorem eq_window {z : ℂ} (hz : z ∈ bandRect) {w : ℂ} (hw : w ∈ stdSquare)
    (he : S.band (S.loop i) z = S.chart (S.leaf i) w) :
    w.im = 1 ∧ |w.re| = 1 / 2 + S.side i * z.im / 15 := by
  obtain ⟨b, -, hb⟩ := S.band_inter_square _ _ z hz ⟨w, hw, he.symm⟩
  obtain ⟨w', -, he', h⟩ := S.loop_window i hz hb
  rwa [(S.chart (S.leaf i)).injective (he.symm.trans he')]

/-- The gauges at a window. -/
theorem gauge_window {w : ℂ} (h : w.im = 1) {s : ℝ} (hw : |w.re| = 1 / 2 + S.side i * s / 15) :
    outerGauge w = (15 / 2 + S.side i * s) / (39 / 4) ∧
      innerGauge w = (15 / 2 + S.side i * s) / (21 / 4) := by
  rw [outerGauge_of_im_nonneg (by linarith), innerGauge_of_le_im (by linarith), hw]
  constructor <;> field_simp <;> ring

/-- The outer curve lies in the band at the side and in the square on the outer level. -/
theorem band_mem_outerCurve {z : ℂ} (hz : z ∈ bandRect) :
    S.band (S.loop i) z ∈ S.outerCurve i ↔ z.im = S.side i := by
  refine ⟨fun h => ?_, fun h => Or.inl ⟨z, mem_reProdIm.2 ⟨(mem_reProdIm.1 hz).1, h⟩, rfl⟩⟩
  rcases h with ⟨y, hy, he⟩ | ⟨w, hw, he⟩
  · rw [mem_reProdIm, mem_singleton_iff] at hy
    obtain ⟨O, -, hRO, -, hi, -⟩ := S.band_embedded (S.loop i)
    have hy' : y ∈ bandRect := mem_reProdIm.2 ⟨hy.1, by
      rw [hy.2, outerSide]; split_ifs <;> norm_num⟩
    rw [← hi (hRO hy') (hRO hz) he]
    exact hy.2
  · obtain ⟨hb, -⟩ := outerGauge_le_one_bounds hw.2.le
    obtain ⟨h1, h2⟩ := S.eq_window i hz (w := w) (by
      have := outerGauge_le_one_bounds hw.2.le
      rw [stdSquare, mem_reProdIm]
      exact ⟨abs_le.1 (this.1.trans (by norm_num)), by linarith [this.2], hw.1⟩) he.symm
    have h3 := (S.gauge_window i h1 h2).1
    rw [hw.2] at h3
    rcases S.side_cases i with hs | hs <;> rw [hs] at h3 ⊢ <;> field_simp at h3 <;> linarith

/-- The inner curve in the band. -/
theorem band_mem_innerCurve {z : ℂ} (hz : z ∈ bandRect) :
    S.band (S.loop i) z ∈ S.innerCurve i ↔ z.im = -S.side i := by
  refine ⟨fun h => ?_, fun h => Or.inl ⟨z, mem_reProdIm.2 ⟨(mem_reProdIm.1 hz).1, h⟩, rfl⟩⟩
  rcases h with ⟨y, hy, he⟩ | ⟨w, hw, he⟩
  · rw [mem_reProdIm, mem_singleton_iff] at hy
    obtain ⟨O, -, hRO, -, hi, -⟩ := S.band_embedded (S.loop i)
    have hy' : y ∈ bandRect := mem_reProdIm.2 ⟨hy.1, by
      rw [hy.2, outerSide]; split_ifs <;> norm_num⟩
    rw [← hi (hRO hy') (hRO hz) he]
    exact hy.2
  · obtain ⟨h1, h2⟩ := S.eq_window i hz (w := w) (by
      have := innerGauge_le_one_bounds hw.2.le
      rw [stdSquare, mem_reProdIm]
      exact ⟨abs_le.1 (this.1.trans (by norm_num)), by linarith [this.2], hw.1⟩) he.symm
    have h3 := (S.gauge_window i h1 h2).2
    rw [hw.2] at h3
    rcases S.side_cases i with hs | hs <;> rw [hs] at h3 ⊢ <;> field_simp at h3 <;> linarith

/-- The outer curve in the square. -/
theorem chart_mem_outerCurve {w : ℂ} (hw : w ∈ stdSquare) :
    S.chart (S.leaf i) w ∈ S.outerCurve i ↔ outerGauge w = 1 := by
  refine ⟨fun h => ?_, fun h => Or.inr ⟨w, ⟨(mem_reProdIm.1 hw).2.2, h⟩, rfl⟩⟩
  rcases h with ⟨y, hy, he⟩ | ⟨v, hv, he⟩
  · rw [mem_reProdIm, mem_singleton_iff] at hy
    obtain ⟨h1, h2⟩ := S.eq_window i (mem_reProdIm.2 ⟨hy.1, by
      rw [hy.2, outerSide]; split_ifs <;> norm_num⟩) hw he
    rw [(S.gauge_window i h1 h2).1, hy.2, ← side]
    rcases S.side_cases i with hs | hs <;> rw [hs] <;> norm_num
  · rw [← (S.chart (S.leaf i)).injective he]
    exact hv.2

/-- The inner curve in the square. -/
theorem chart_mem_innerCurve {w : ℂ} (hw : w ∈ stdSquare) :
    S.chart (S.leaf i) w ∈ S.innerCurve i ↔ innerGauge w = 1 := by
  refine ⟨fun h => ?_, fun h => Or.inr ⟨w, ⟨(mem_reProdIm.1 hw).2.2, h⟩, rfl⟩⟩
  rcases h with ⟨y, hy, he⟩ | ⟨v, hv, he⟩
  · rw [mem_reProdIm, mem_singleton_iff] at hy
    obtain ⟨h1, h2⟩ := S.eq_window i (mem_reProdIm.2 ⟨hy.1, by
      rw [hy.2, outerSide]; split_ifs <;> norm_num⟩) hw he
    rw [(S.gauge_window i h1 h2).2, hy.2, ← side]
    rcases S.side_cases i with hs | hs <;> rw [hs] <;> norm_num
  · rw [← (S.chart (S.leaf i)).injective he]
    exact hv.2

/-- Below the outer level and the top edge is in the square. -/
theorem mem_stdSquare_of_outerGauge {w : ℂ} (h : outerGauge w ≤ 1) (him : w.im ≤ 1) :
    w ∈ stdSquare := by
  obtain ⟨h1, h2⟩ := outerGauge_le_one_bounds h
  rw [stdSquare, mem_reProdIm]
  exact ⟨abs_le.1 (h1.trans (by norm_num)), by linarith, him⟩

/-- The curves are in the petal. -/
theorem curves_subset_petal : S.outerCurve i ⊆ S.petal i ∧ S.innerCurve i ⊆ S.petal i := by
  constructor
  · rintro x (⟨z, hz, rfl⟩ | ⟨w, hw, rfl⟩)
    · rw [mem_reProdIm, mem_singleton_iff] at hz
      refine Or.inl ⟨z, mem_reProdIm.2 ⟨hz.1, ?_⟩, rfl⟩
      rw [hz.2, outerSide]
      split_ifs <;> norm_num
    · refine Or.inr ⟨w, ⟨mem_stdSquare_of_outerGauge hw.2.le hw.1, hw.2.le, ?_⟩, rfl⟩
      exact le_of_not_gt fun h => (outerGauge_lt_one_of_innerGauge_le_one h.le).ne hw.2
  · rintro x (⟨z, hz, rfl⟩ | ⟨w, hw, rfl⟩)
    · rw [mem_reProdIm, mem_singleton_iff] at hz
      refine Or.inl ⟨z, mem_reProdIm.2 ⟨hz.1, ?_⟩, rfl⟩
      rw [hz.2, outerSide]
      split_ifs <;> norm_num
    · have h := (outerGauge_lt_one_of_innerGauge_le_one hw.2.le).le
      exact Or.inr ⟨w, ⟨mem_stdSquare_of_outerGauge h hw.1, h, hw.2.ge⟩, rfl⟩

/-- The petal is compact. -/
theorem isCompact_petal : IsCompact (S.petal i) := by
  obtain ⟨O, -, hRO, hb, -, -⟩ := S.band_embedded (S.loop i)
  refine ((isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn
    (hb.continuousOn.mono (bandMiddle_subset.trans hRO))).union ?_
  have hc : Continuous outerGauge := continuous_uGauge (by norm_num) (by norm_num)
  have hc' : Continuous innerGauge :=
    (continuous_uGauge (by norm_num) (by norm_num)).comp (continuous_id.sub continuous_const)
  exact ((isCompact_Icc.reProdIm isCompact_Icc).inter_right
    ((isClosed_le hc continuous_const).inter (isClosed_le continuous_const hc'))).image
      (S.chart _).continuous

/-- A part of the band of a loop and a part of its square that share a window are connected. -/
theorem isPreconnected_band_union_chart {J : Set ℝ} (hJ : IsPreconnected J)
    (hJs : J ⊆ Icc (-2) 2) {R : Set ℂ} (hR : IsPreconnected R) {s : ℝ} (hs : s ∈ J)
    (hmeet : ∀ w : ℂ, w.im = 1 → |w.re| = 1 / 2 + S.side i * s / 15 → w ∈ R) :
    IsPreconnected (S.band (S.loop i) '' (Icc (0 : ℝ) 1 ×ℂ J) ∪ S.chart (S.leaf i) '' R) := by
  obtain ⟨O, -, hRO, hb, -, -⟩ := S.band_embedded (S.loop i)
  have hsub : Icc (0 : ℝ) 1 ×ℂ J ⊆ bandRect := fun z hz =>
    mem_reProdIm.2 ⟨(mem_reProdIm.1 hz).1, hJs (mem_reProdIm.1 hz).2⟩
  have hpre : IsPreconnected (Icc (0 : ℝ) 1 ×ℂ J) := by
    have e : Icc (0 : ℝ) 1 ×ℂ J = equivRealProdCLM.symm '' (Icc (0 : ℝ) 1 ×ˢ J) := by
      ext z
      simp only [mem_reProdIm, mem_image, Prod.exists, mem_prod]
      constructor
      · exact fun h => ⟨z.re, z.im, h, Complex.ext (by simp) (by simp)⟩
      · rintro ⟨a, b, h, rfl⟩
        simpa using h
    rw [e]
    exact (isPreconnected_Icc.prod hJ).image _ equivRealProdCLM.symm.continuous.continuousOn
  have hp : (⟨0, s⟩ : ℂ) ∈ Icc (0 : ℝ) 1 ×ℂ J := mem_reProdIm.2 ⟨by norm_num, hs⟩
  obtain ⟨w, -, he, h1, h2⟩ := S.loop_window i (b := false) (hsub hp) rfl
  exact IsPreconnected.union (S.band (S.loop i) ⟨0, s⟩) ⟨_, hp, rfl⟩
    ⟨w, hmeet w h1 h2, he.symm⟩ (hpre.image _ (hb.continuousOn.mono (hsub.trans hRO)))
    (hR.image _ (S.chart _).continuous.continuousOn)

/-- The second coordinates where a linear form is less than a bound form an interval. -/
theorem isPreconnected_side (a c : ℝ) :
    IsPreconnected {s : ℝ | s ∈ Icc (-2 : ℝ) 2 ∧ a * s < c} :=
  ((convex_Icc (-2 : ℝ) 2).inter
    (convex_halfSpace_lt ((LinearMap.mulLeft ℝ a).isLinear) c)).isPreconnected

/-- A connected set off a curve with a point inside is inside. -/
theorem subset_inside {K T : Set ℂ} (hT : IsPreconnected T) (hd : ∀ x ∈ T, x ∉ K) {x : ℂ}
    (hx : x ∈ T) (hi : x ∈ Jordan.inside K) : T ⊆ Jordan.inside K :=
  (hT.subset_connectedComponentIn hx hd).trans (Jordan.connectedComponentIn_subset_inside hi)

/-- A connected set off a curve with a point outside is outside. -/
theorem subset_outside {K T : Set ℂ} (hT : IsPreconnected T) (hd : ∀ x ∈ T, x ∉ K) {x : ℂ}
    (hx : x ∈ T) (hi : x ∈ Jordan.outside K) : T ⊆ Jordan.outside K :=
  (hT.subset_connectedComponentIn hx hd).trans (Jordan.connectedComponentIn_subset_outside hi)

variable {S i}

/-- The band on the inner side of the outer curve and the square below the outer level are
inside the outer curve. -/
theorem band_square_subset_insideOuter
    (hc : S.chart (S.leaf i) 0 ∈ Jordan.inside (S.outerCurve i)) :
    (∀ z ∈ bandRect, S.side i * z.im < 9 / 4 →
      S.band (S.loop i) z ∈ Jordan.inside (S.outerCurve i)) ∧
    ∀ w : ℂ, w.im ≤ 1 → outerGauge w < 1 →
      S.chart (S.leaf i) w ∈ Jordan.inside (S.outerCurve i) := by
  have hpre := S.isPreconnected_band_union_chart i (isPreconnected_side (S.side i) (9 / 4))
    (fun s hs => hs.1) isPreconnected_outerRegion (s := 0) ⟨by norm_num, by simp⟩
    (fun w h1 h2 => ⟨h1.le, by rw [(S.gauge_window i h1 h2).1]; norm_num⟩)
  have h := subset_inside hpre (fun x hx => ?_)
    (Or.inr ⟨0, ⟨by simp, by simp [outerGauge, uGauge_zero]⟩, rfl⟩) hc
  · exact ⟨fun z hz hs => h (Or.inl ⟨z, mem_reProdIm.2 ⟨(mem_reProdIm.1 hz).1,
      (mem_reProdIm.1 hz).2, hs⟩, rfl⟩), fun w h1 h2 => h (Or.inr ⟨w, ⟨h1, h2⟩, rfl⟩)⟩
  · rcases hx with ⟨z, hz, rfl⟩ | ⟨w, hw, rfl⟩
    · have hz' : z ∈ bandRect :=
        mem_reProdIm.2 ⟨(mem_reProdIm.1 hz).1, (mem_reProdIm.1 hz).2.1⟩
      rw [S.band_mem_outerCurve i hz']
      intro h
      have := (mem_reProdIm.1 hz).2.2
      rw [h] at this
      rcases S.side_cases i with hs | hs <;> rw [hs] at this <;> norm_num at this
    · rw [S.chart_mem_outerCurve i (mem_stdSquare_of_outerGauge hw.2.le hw.1)]
      exact hw.2.ne

/-- The inner curve is inside the outer one. -/
theorem innerCurve_subset_insideOuter
    (hc : S.chart (S.leaf i) 0 ∈ Jordan.inside (S.outerCurve i)) :
    S.innerCurve i ⊆ Jordan.inside (S.outerCurve i) := by
  obtain ⟨h1, h2⟩ := band_square_subset_insideOuter hc
  rintro x (⟨z, hz, rfl⟩ | ⟨w, hw, rfl⟩)
  · rw [mem_reProdIm, mem_singleton_iff, ← side] at hz
    refine h1 z (mem_reProdIm.2 ⟨hz.1, ?_⟩) ?_ <;> rw [hz.2] <;>
      rcases S.side_cases i with hs | hs <;> rw [hs] <;> norm_num
  · exact h2 w hw.1 (outerGauge_lt_one_of_innerGauge_le_one hw.2.le)

/-- **The inner inside is in the outer one**, and the outer curve is outside the inner one. -/
theorem insideInner_subset (hc : S.chart (S.leaf i) 0 ∈ Jordan.inside (S.outerCurve i)) :
    S.hole i ⊆ Jordan.inside (S.outerCurve i) ∧
      S.outerCurve i ⊆ Jordan.outside (S.innerCurve i) := by
  obtain ⟨c, hl, hr⟩ := S.exists_isLoop_outerCurve i
  obtain ⟨d, hl', hr'⟩ := S.exists_isLoop_innerCurve i
  have hin := innerCurve_subset_insideOuter hc
  have hK : IsCompact (S.outerCurve i) := by
    obtain ⟨D, hD⟩ := exists_disc_param hl
    rw [← hr, ← image_sphere_of_param hD]
    exact (isCompact_sphere _ _).image D.continuous
  have hK' : IsCompact (S.innerCurve i) := by
    obtain ⟨D, hD⟩ := exists_disc_param hl'
    rw [← hr', ← image_sphere_of_param hD]
    exact (isCompact_sphere _ _).image D.continuous
  -- the unbounded side of the outer curve is on that of the inner one
  have hout : Jordan.outside (S.outerCurve i) ⊆ Jordan.outside (S.innerCurve i) := by
    have hoff : ∀ x ∈ Jordan.outside (S.outerCurve i), x ∉ S.innerCurve i := fun x hx hx' =>
      disjoint_left.1 (Jordan.disjoint_inside_outside _) (hin hx') hx
    intro x hx
    refine ⟨hoff x hx, fun hb => Jordan.not_isBounded_outside hK (hb.subset ?_)⟩
    exact (Jordan.isPreconnected_outside hK).subset_connectedComponentIn hx hoff
  have hdis : Disjoint (S.hole i) (S.outerCurve i) := by
    rw [disjoint_left]
    intro x hx hx'
    rw [← hr] at hx'
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 (range_subset_closure_outside hl hx') _
      (Jordan.isOpen_inside hK'.isClosed) hx
    rw [hr] at hy'
    exact disjoint_left.1 (Jordan.disjoint_inside_outside _) hy (hout hy')
  refine ⟨?_, fun x hx => (Jordan.mem_inside_or_mem_outside fun h =>
    Jordan.disjoint_inside _ |>.le_bot ⟨hin h, hx⟩).resolve_left
      fun h => disjoint_left.1 hdis h hx⟩
  -- a point of the inside near the inner curve
  obtain ⟨p, hp⟩ : (S.innerCurve i).Nonempty := hr' ▸ range_nonempty d
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1
    (show p ∈ closure (S.hole i) by
      rw [hole, ← hr', closure_inside_range hl', hr']
      exact Or.inr hp) _ (Jordan.isOpen_inside hK.isClosed) (hin hp)
  refine subset_inside ?_ (fun x hx => disjoint_left.1 hdis hx) hy' hy
  rw [hole, ← hr']
  exact (isConnected_inside hl').isPreconnected

/-- The band on the outer side of the inner curve and the square above the inner level are
outside the inner curve. -/
theorem band_square_subset_outsideInner
    (hc : S.chart (S.leaf i) 0 ∈ Jordan.inside (S.outerCurve i)) :
    (∀ z ∈ bandRect, -(9 / 4) < S.side i * z.im →
      S.band (S.loop i) z ∈ Jordan.outside (S.innerCurve i)) ∧
    ∀ w ∈ stdSquare, 1 < innerGauge w →
      S.chart (S.leaf i) w ∈ Jordan.outside (S.innerCurve i) := by
  have hpre := S.isPreconnected_band_union_chart i (isPreconnected_side (-S.side i) (9 / 4))
    (fun s hs => hs.1) isPreconnected_innerComplement (s := 0) ⟨by norm_num, by simp⟩
    (fun w h1 h2 => ⟨by
      rw [stdSquare, mem_reProdIm, h1]
      exact ⟨abs_le.1 (by rw [h2]; norm_num), by norm_num⟩,
      by rw [(S.gauge_window i h1 h2).2]; norm_num⟩)
  have hside : S.side i ∈ {s : ℝ | s ∈ Icc (-2 : ℝ) 2 ∧ -S.side i * s < 9 / 4} := by
    rcases S.side_cases i with hs | hs <;> rw [hs] <;> norm_num
  have hp : (⟨0, S.side i⟩ : ℂ) ∈ bandRect := mem_reProdIm.2 ⟨by norm_num, hside.1⟩
  have h := subset_outside hpre (fun x hx => ?_)
    (Or.inl ⟨⟨0, S.side i⟩, mem_reProdIm.2 ⟨by norm_num, hside⟩, rfl⟩)
    ((insideInner_subset hc).2 ((S.band_mem_outerCurve i hp).2 rfl))
  · exact ⟨fun z hz hs => h (Or.inl ⟨z, mem_reProdIm.2 ⟨(mem_reProdIm.1 hz).1,
      (mem_reProdIm.1 hz).2, by linarith⟩, rfl⟩), fun w h1 h2 => h (Or.inr ⟨w, ⟨h1, h2⟩, rfl⟩)⟩
  · rcases hx with ⟨z, hz, rfl⟩ | ⟨w, hw, rfl⟩
    · have hz' : z ∈ bandRect :=
        mem_reProdIm.2 ⟨(mem_reProdIm.1 hz).1, (mem_reProdIm.1 hz).2.1⟩
      rw [S.band_mem_innerCurve i hz']
      intro h
      have := (mem_reProdIm.1 hz).2.2
      rw [h] at this
      rcases S.side_cases i with hs | hs <;> rw [hs] at this <;> norm_num at this
    · rw [S.chart_mem_innerCurve i hw.1]
      exact hw.2.ne'

/-- **The petal is off the hole.** -/
theorem disjoint_petal_insideInner
    (hc : S.chart (S.leaf i) 0 ∈ Jordan.inside (S.outerCurve i)) :
    Disjoint (S.petal i) (S.hole i) := by
  obtain ⟨h1, h2⟩ := band_square_subset_outsideInner hc
  rw [disjoint_left]
  rintro x (⟨z, hz, rfl⟩ | ⟨w, hw, rfl⟩) hx
  · obtain ⟨-, hz2⟩ := mem_reProdIm.1 hz
    by_cases he : z.im = -S.side i
    · exact Jordan.disjoint_inside _ |>.le_bot
        ⟨hx, (S.band_mem_innerCurve i (bandMiddle_subset hz)).2 he⟩
    · refine disjoint_left.1 (Jordan.disjoint_inside_outside _) hx
        (h1 z (bandMiddle_subset hz) ?_)
      rcases S.side_cases i with hs | hs <;> rw [hs] at he ⊢
      · have := lt_of_le_of_ne hz2.1 (Ne.symm he)
        linarith
      · have := lt_of_le_of_ne hz2.2 (by rwa [neg_neg] at he)
        linarith
  · rcases hw.2.2.lt_or_eq with h | h
    · exact disjoint_left.1 (Jordan.disjoint_inside_outside _) hx (h2 w hw.1 h)
    · exact Jordan.disjoint_inside _ |>.le_bot ⟨hx, (S.chart_mem_innerCurve i hw.1).2 h.symm⟩

/-- The band beyond the inner curve and the square below the inner level are in the hole. -/
theorem band_square_subset_hole (hc : S.chart (S.leaf i) 0 ∈ Jordan.inside (S.outerCurve i)) :
    (∀ z ∈ bandRect, S.side i * z.im < -(9 / 4) → S.band (S.loop i) z ∈ S.hole i) ∧
    ∀ w : ℂ, w.im ≤ 1 → innerGauge w < 1 → S.chart (S.leaf i) w ∈ S.hole i := by
  obtain ⟨d, hl', hr'⟩ := S.exists_isLoop_innerCurve i
  obtain ⟨O, hO, hRO, hb, hbi, hbd⟩ := S.band_embedded (S.loop i)
  have hsq : ∀ w : ℂ, w.im ≤ 1 → innerGauge w < 1 → w ∈ stdSquare := fun w h1 h2 =>
    mem_stdSquare_of_outerGauge (outerGauge_lt_one_of_innerGauge_le_one h2.le).le h1
  have hpre := S.isPreconnected_band_union_chart i (isPreconnected_side (S.side i) (-(9 / 4)))
    (fun s hs => hs.1) isPreconnected_innerRegion (s := -(7 / 6) * S.side i)
    (by rcases S.side_cases i with hs | hs <;> rw [hs] <;> norm_num)
    (fun w h1 h2 => ⟨h1.le, by
      rw [(S.gauge_window i h1 h2).2]
      rcases S.side_cases i with hs | hs <;> rw [hs] <;> norm_num⟩)
  have hoff : ∀ x ∈ S.band (S.loop i) '' (Icc (0 : ℝ) 1 ×ℂ
      {s : ℝ | s ∈ Icc (-2 : ℝ) 2 ∧ S.side i * s < -(9 / 4)}) ∪
      S.chart (S.leaf i) '' {z : ℂ | z.im ≤ 1 ∧ innerGauge z < 1}, x ∉ S.innerCurve i := by
    rintro x (⟨z, hz, rfl⟩ | ⟨w, hw, rfl⟩)
    · have hz' : z ∈ bandRect :=
        mem_reProdIm.2 ⟨(mem_reProdIm.1 hz).1, (mem_reProdIm.1 hz).2.1⟩
      rw [S.band_mem_innerCurve i hz']
      intro h
      have := (mem_reProdIm.1 hz).2.2
      rw [h] at this
      rcases S.side_cases i with hs | hs <;> rw [hs] at this <;> norm_num at this
    · rw [S.chart_mem_innerCurve i (hsq w hw.1 hw.2)]
      exact hw.2.ne
  -- a point of the hole beside the middle of the band
  set p : ℂ := ⟨1 / 2, -S.side i⟩ with hp
  set W : Set ℂ := Ioo (0 : ℝ) 1 ×ℂ Ioo (-S.side i - 1 / 2) (-S.side i + 1 / 2) with hW
  have hWR : W ⊆ bandRect := by
    intro z hz
    rw [hW, mem_reProdIm] at hz
    refine mem_reProdIm.2 ⟨Ioo_subset_Icc_self hz.1, ?_⟩
    rcases S.side_cases i with hs | hs <;> rw [hs] at hz <;>
      exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hpW : p ∈ W := by
    rw [hW, mem_reProdIm]
    norm_num [hp]
  have hnhds : S.band (S.loop i) '' W ∈ 𝓝 (S.band (S.loop i) p) := by
    rw [← map_nhds_of_det_ne_zero (hb.contDiffAt (hO.mem_nhds (hRO (hWR hpW))))
      (hbd _ (hRO (hWR hpW))).ne']
    exact image_mem_map (((isOpen_Ioo.preimage continuous_re).inter
      (isOpen_Ioo.preimage continuous_im)).mem_nhds hpW)
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1
    (show S.band (S.loop i) p ∈ closure (S.hole i) by
      rw [hole, ← hr', closure_inside_range hl', hr']
      exact Or.inr ((S.band_mem_innerCurve i (hWR hpW)).2 rfl)) _ hnhds
  obtain ⟨z, hz, rfl⟩ := hy
  have hzs : S.side i * z.im < -(9 / 4) := by
    by_contra hn
    rw [not_lt] at hn
    rcases hn.lt_or_eq with h | h
    · exact disjoint_left.1 (Jordan.disjoint_inside_outside _) hy'
        ((band_square_subset_outsideInner hc).1 z (hWR hz) h)
    · refine Jordan.disjoint_inside _ |>.le_bot
        ⟨hy', (S.band_mem_innerCurve i (hWR hz)).2 ?_⟩
      rcases S.side_cases i with hs | hs <;> rw [hs] at h ⊢ <;> linarith
  have h := subset_inside hpre hoff
    (Or.inl ⟨z, mem_reProdIm.2 ⟨(mem_reProdIm.1 (hWR hz)).1, (mem_reProdIm.1 (hWR hz)).2, hzs⟩,
      rfl⟩) hy'
  exact ⟨fun z hz hs => h (Or.inl ⟨z, mem_reProdIm.2 ⟨(mem_reProdIm.1 hz).1,
    (mem_reProdIm.1 hz).2, hs⟩, rfl⟩), fun w h1 h2 => h (Or.inr ⟨w, ⟨h1, h2⟩, rfl⟩)⟩

/-- A point of the petal off the outer curve has a neighbourhood in the petal and the hole. -/
theorem petal_union_hole_mem_nhds (hc : S.chart (S.leaf i) 0 ∈ Jordan.inside (S.outerCurve i))
    {x : ℂ} (hx : x ∈ S.petal i) (hxo : x ∉ S.outerCurve i) :
    S.petal i ∪ S.hole i ∈ 𝓝 x := by
  obtain ⟨hb1, hb2⟩ := band_square_subset_hole hc
  obtain ⟨O, hO, hRO, hb, hbi, hbd⟩ := S.band_embedded (S.loop i)
  -- band coordinates near the middle
  have hband : ∀ z ∈ bandRect, S.side i * z.im < 9 / 4 →
      S.band (S.loop i) z ∈ S.petal i ∪ S.hole i := by
    intro z hz hs
    by_cases hm : z ∈ bandMiddle
    · exact Or.inl (Or.inl ⟨z, hm, rfl⟩)
    · refine Or.inr (hb1 z hz ?_)
      simp only [bandMiddle, mem_reProdIm, (mem_reProdIm.1 hz).1, true_and, mem_Icc,
        not_and_or, not_le] at hm
      rcases S.side_cases i with h | h <;> rw [h] at hs ⊢ <;> rcases hm with hm | hm <;> linarith
  have hsquare : ∀ w : ℂ, w.im ≤ 1 → outerGauge w < 1 →
      S.chart (S.leaf i) w ∈ S.petal i ∪ S.hole i := fun w h1 h2 => by
    rcases lt_or_ge (innerGauge w) 1 with h | h
    · exact Or.inr (hb2 w h1 h)
    · exact Or.inl (Or.inr ⟨w, ⟨mem_stdSquare_of_outerGauge h2.le h1, h2.le, h⟩, rfl⟩)
  -- near the windows
  have hwin : ∀ z ∈ bandRect, ∀ b : Bool, z.re = (if b then 1 else 0) →
      S.side i * z.im < 9 / 4 → z.im ∈ Icc (-(3 / 2) : ℝ) (3 / 2) →
      S.petal i ∪ S.hole i ∈ 𝓝 (S.band (S.loop i) z) := by
    intro z hz b hzb hs hmid
    have hv : S.ends (S.loop i) b = S.leaf i := by
      cases b
      · rfl
      · exact S.ends_loop i
    set k := S.slot (S.loop i) b
    have hk : slotSign k = 1 := by
      have := S.slot_loop i b
      generalize hj : k = j
      rw [show S.slot (S.loop i) b = j from hj] at this
      fin_cases j <;> simp [slotSign] at this ⊢
    have he := S.band_eq (S.loop i) b z hz hzb
    rw [hv] at he
    have he' := he.eq_of_nhds
    obtain ⟨w₀, -, hw₀, him, hre⟩ := S.loop_window i hz hzb
    have hw : arm k b z = w₀ := (S.chart _).injective (he'.symm.trans hw₀)
    -- the inverse of the arm
    set inv : ℂ → ℂ := fun w =>
      ⟨if b then 2 - w.im else w.im - 1,
        (if b then (1 : ℝ) else -1) * 10 * (w.re - slotX k)⟩ with hinv
    have hinvc : Continuous inv := by
      have hfun : inv = fun w : ℂ => equivRealProdCLM.symm
          ((if b then 2 - w.im else w.im - 1),
            (if b then (1 : ℝ) else -1) * 10 * (w.re - slotX k)) :=
        funext fun w => Complex.ext (by simp [hinv]) (by simp [hinv])
      rw [hfun]
      refine equivRealProdCLM.symm.continuous.comp (Continuous.prodMk ?_ (by fun_prop))
      cases b <;> simp <;> fun_prop
    have hinvl : ∀ y, inv (arm k b y) = y := fun y => by
      cases b <;> apply Complex.ext <;> simp [hinv, arm, hk] <;> ring
    have hinvr : ∀ w, arm k b (inv w) = w := fun w => by
      cases b <;> apply Complex.ext <;> simp [hinv, arm, hk] <;> ring
    have hiw : inv w₀ = z := by rw [← hw, hinvl]
    have hz3 : z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Ioo (-2 : ℝ) 2 :=
      ⟨(mem_reProdIm.1 hz).1, by linarith [hmid.1], by linarith [hmid.2]⟩
    have hgauge : outerGauge w₀ < 1 := by
      rw [(S.gauge_window i him hre).1, div_lt_one (by norm_num)]
      linarith
    have hev : ∀ᶠ w in 𝓝 w₀, (S.band (S.loop i) (inv w) = S.chart (S.leaf i) (arm k b (inv w))) ∧
        (|(inv w).re - z.re| < 1 / 2 ∧ (inv w).im ∈ Ioo (-2 : ℝ) 2 ∧
          S.side i * (inv w).im < 9 / 4) ∧ outerGauge w < 1 := by
      have h1 := hinvc.continuousAt.tendsto (x := w₀)
      rw [hiw] at h1
      have hop : IsOpen {y : ℂ | |y.re - z.re| < 1 / 2 ∧ y.im ∈ Ioo (-2 : ℝ) 2 ∧
          S.side i * y.im < 9 / 4} :=
        (isOpen_lt (continuous_re.sub continuous_const).abs continuous_const).inter
          ((isOpen_Ioo.preimage continuous_im).inter
            (isOpen_lt (continuous_const.mul continuous_im) continuous_const))
      have hP := h1.eventually (hop.mem_nhds ⟨by simp, hz3.2, hs⟩)
      have hG : ∀ᶠ w in 𝓝 w₀, outerGauge w < 1 :=
        ((continuous_uGauge (by norm_num) (by norm_num)).tendsto w₀).eventually
          (Iio_mem_nhds hgauge)
      filter_upwards [h1.eventually he, hP, hG] with w ha hb hc using ⟨ha, hb, hc⟩
    have hmem : ∀ᶠ w in 𝓝 w₀, S.chart (S.leaf i) w ∈ S.petal i ∪ S.hole i := by
      filter_upwards [hev] with w ⟨hw1, ⟨hw2, hw3, hw4⟩, hw5⟩
      rcases le_or_gt w.im 1 with h | h
      · exact hsquare w h hw5
      · rw [← hinvr w, ← hw1]
        refine hband _ (mem_reProdIm.2 ⟨?_, Ioo_subset_Icc_self hw3⟩) hw4
        rw [abs_lt, hzb] at hw2
        cases b <;> simp [hinv] at hw2 ⊢ <;> constructor <;> linarith [hw2.1, hw2.2]
    rw [hw₀]
    have := image_mem_map (m := S.chart (S.leaf i)) hmem
    rw [show map (S.chart (S.leaf i)) (𝓝 w₀) = 𝓝 (S.chart (S.leaf i) w₀) from
      (S.chart (S.leaf i)).toHomeomorph.map_nhds_eq w₀] at this
    exact mem_of_superset this (image_subset_iff.2 fun w hw => hw)
  rcases hx with ⟨z, hz, rfl⟩ | ⟨w, hw, rfl⟩
  · have hz' := bandMiddle_subset hz
    obtain ⟨hz1, hz2⟩ := mem_reProdIm.1 hz
    have hs : S.side i * z.im < 9 / 4 := by
      have hne : z.im ≠ S.side i := fun h => hxo ((S.band_mem_outerCurve i hz').2 h)
      rcases S.side_cases i with h | h <;> rw [h] at hne ⊢
      · have := lt_of_le_of_ne hz2.2 hne
        linarith
      · have := lt_of_le_of_ne hz2.1 hne.symm
        linarith
    rcases hz1.1.lt_or_eq with h0 | h0
    · rcases hz1.2.lt_or_eq with h1 | h1
      · have hop : IsOpen ((Ioo (0 : ℝ) 1 ×ℂ Ioo (-2 : ℝ) 2) ∩ {y | S.side i * y.im < 9 / 4}) :=
          ((isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)).inter
            (isOpen_lt (continuous_const.mul continuous_im) continuous_const)
        have hmem : z ∈ (Ioo (0 : ℝ) 1 ×ℂ Ioo (-2 : ℝ) 2) ∩ {y | S.side i * y.im < 9 / 4} :=
          ⟨mem_reProdIm.2 ⟨⟨h0, h1⟩, by linarith [hz2.1], by linarith [hz2.2]⟩, hs⟩
        rw [← map_nhds_of_det_ne_zero (hb.contDiffAt (hO.mem_nhds (hRO hz'))) (hbd _ (hRO hz')).ne']
        refine mem_map.2 (mem_of_superset (hop.mem_nhds hmem) fun y hy => hband y
          (mem_reProdIm.2 ⟨Ioo_subset_Icc_self (mem_reProdIm.1 hy.1).1,
            Ioo_subset_Icc_self (mem_reProdIm.1 hy.1).2⟩) hy.2)
      · exact hwin z hz' true h1 hs hz2
    · exact hwin z hz' false h0.symm hs hz2
  · have hlt : outerGauge w < 1 :=
      lt_of_le_of_ne hw.2.1 fun h => hxo ((S.chart_mem_outerCurve i hw.1).2 h)
    have him := (mem_reProdIm.1 hw.1).2.2
    rcases him.lt_or_eq with h1 | h1
    · have hop : IsOpen {y : ℂ | y.im < 1 ∧ outerGauge y < 1} :=
        (isOpen_lt continuous_im continuous_const).inter
          (isOpen_lt (continuous_uGauge (by norm_num) (by norm_num)) continuous_const)
      have := image_mem_map (m := S.chart (S.leaf i)) (hop.mem_nhds ⟨h1, hlt⟩)
      rw [show map (S.chart (S.leaf i)) (𝓝 w) = 𝓝 (S.chart (S.leaf i) w) from
        (S.chart (S.leaf i)).toHomeomorph.map_nhds_eq w] at this
      refine mem_of_superset this ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hsquare y hy.1.le hy.2
    · -- a window
      have ho := hlt
      have hi := hw.2.2
      rw [outerGauge_of_im_nonneg (by linarith), div_lt_one (by norm_num)] at ho
      rw [innerGauge_of_le_im (by linarith), one_le_div (by norm_num)] at hi
      obtain ⟨b, hb'⟩ : ∃ b, (0 < w.re ↔ S.slot (S.loop i) b = 1) := by
        rcases S.slot_loop_cases i with h | h <;> by_cases hre : 0 < w.re
        · exact ⟨false, by simp [hre, h.1]⟩
        · exact ⟨true, by simp [hre, h.2]⟩
        · exact ⟨true, by simp [hre, h.2]⟩
        · exact ⟨false, by simp [hre, h.1]⟩
      set k := S.slot (S.loop i) b
      set z : ℂ := ⟨if b then 1 else 0, (if b then (1 : ℝ) else -1) * 10 * (w.re - slotX k)⟩ with hz
      have hk : slotSign k = 1 ∧ |w.re - slotX k| ≤ 3 / 20 := by
        have := S.slot_loop i b
        generalize hj : k = j at hb' ⊢
        rw [show S.slot (S.loop i) b = j from hj] at this
        fin_cases j
        · exact absurd rfl this
        · simp at hb'
          rw [abs_of_pos hb'] at ho hi
          simp [slotSign, slotX, abs_le]
          constructor <;> linarith
        · simp at hb'
          rw [abs_of_nonpos hb'] at ho hi
          simp [slotSign, slotX, abs_le]
          constructor <;> linarith
      obtain ⟨hk1, hk2⟩ := hk
      rw [abs_le] at hk2
      have hzm : z.im ∈ Icc (-(3 / 2) : ℝ) (3 / 2) := by
        cases b <;> simp [hz] <;> constructor <;> linarith [hk2.1, hk2.2]
      have hzr : z ∈ bandRect := mem_reProdIm.2
        ⟨by cases b <;> simp [hz], by linarith [hzm.1], by linarith [hzm.2]⟩
      have hv : S.ends (S.loop i) b = S.leaf i := by
        cases b
        · rfl
        · exact S.ends_loop i
      have hzb : z.re = if b then 1 else 0 := rfl
      have hq : S.band (S.loop i) z = S.chart (S.leaf i) w := by
        rw [(S.band_eq (S.loop i) b z hzr hzb).eq_of_nhds, hv]
        show S.chart (S.leaf i) (arm k b z) = _
        congr 1
        apply Complex.ext
        · cases b <;> simp [hz, arm, hk1]
        · cases b <;> simp [hz, arm, hk1, h1]
      rw [← hq]
      refine hwin z hzr b hzb ?_ hzm
      have h3 := (S.gauge_window i (S.eq_window i hzr hw.1 hq).1 (S.eq_window i hzr hw.1 hq).2).1
      rw [h3, div_lt_one (by norm_num)] at hlt
      linarith

/-- **The disc of a loop is its petal and its hole.** -/
theorem closure_insideOuter_eq (hc : S.chart (S.leaf i) 0 ∈ Jordan.inside (S.outerCurve i)) :
    S.disc i = S.petal i ∪ S.hole i := by
  obtain ⟨c, hl, hr⟩ := S.exists_isLoop_outerCurve i
  obtain ⟨d, hl', hr'⟩ := S.exists_isLoop_innerCurve i
  have hcl : IsClosed (S.petal i ∪ S.hole i) := by
    have : S.petal i ∪ S.hole i = S.petal i ∪ closure (S.hole i) := by
      rw [hole, ← hr', closure_inside_range hl', hr', ← union_assoc]
      exact (union_eq_self_of_subset_right ((S.curves_subset_petal i).2.trans
        subset_union_left)).symm
    rw [this]
    exact (S.isCompact_petal i).isClosed.union isClosed_closure
  have hsub : Jordan.inside (S.outerCurve i) ⊆ S.petal i ∪ S.hole i := by
    have hpre : IsPreconnected (Jordan.inside (S.outerCurve i)) := by
      rw [← hr]
      exact (isConnected_inside hl).isPreconnected
    have hint : ∀ x ∈ Jordan.inside (S.outerCurve i), x ∈ S.petal i ∪ S.hole i →
        x ∈ interior (S.petal i ∪ S.hole i) := fun x hx h => by
      rw [mem_interior_iff_mem_nhds]
      rcases h with h | h
      · exact petal_union_hole_mem_nhds hc h fun h' => Jordan.disjoint_inside _ |>.le_bot ⟨hx, h'⟩
      · refine mem_of_superset ((Jordan.isOpen_inside ?_).mem_nhds h) subset_union_right
        obtain ⟨D, hD⟩ := exists_disc_param hl'
        rw [← hr', ← image_sphere_of_param hD]
        exact ((isCompact_sphere _ _).image D.continuous).isClosed
    refine (hpre.subset_of_closure_inter_subset isOpen_interior ?_ ?_).trans interior_subset
    · refine ⟨_, hc, hint _ hc (Or.inl (Or.inr ⟨0, ⟨?_, ?_, ?_⟩, rfl⟩))⟩
      · simp [stdSquare, mem_reProdIm]
      · simp [outerGauge, uGauge_zero]
      · refine le_of_not_gt fun h => ?_
        have := (innerGauge_le_one_bounds h.le).2
        norm_num at this
    · rintro x ⟨hx, hx'⟩
      exact hint x hx' (closure_minimal interior_subset hcl hx)
  refine Subset.antisymm (closure_minimal hsub hcl) ?_
  rw [disc, ← hr, closure_inside_range hl, hr]
  obtain ⟨hi1, hi2⟩ := band_square_subset_insideOuter hc
  rintro x ((⟨z, hz, rfl⟩ | ⟨w, hw, rfl⟩) | hx)
  · obtain ⟨-, hz2⟩ := mem_reProdIm.1 hz
    by_cases he : z.im = S.side i
    · exact Or.inr ((S.band_mem_outerCurve i (bandMiddle_subset hz)).2 he)
    · refine Or.inl (hi1 z (bandMiddle_subset hz) ?_)
      rcases S.side_cases i with hs | hs <;> rw [hs] at he ⊢
      · have := lt_of_le_of_ne hz2.2 he
        linarith
      · have := lt_of_le_of_ne hz2.1 (Ne.symm he)
        linarith
  · rcases hw.2.1.lt_or_eq with h | h
    · exact Or.inl (hi2 w (mem_reProdIm.1 hw.1).2.2 h)
    · exact Or.inr ((S.chart_mem_outerCurve i hw.1).2 h)
  · exact Or.inl ((insideInner_subset hc).1 hx)

/-- Above the outer level the square of a loop is off its disc. -/
theorem chart_notMem_disc (hc : S.chart (S.leaf i) 0 ∈ Jordan.inside (S.outerCurve i)) {w : ℂ}
    (hw : w ∈ stdSquare) (h : 1 < outerGauge w) : S.chart (S.leaf i) w ∉ S.disc i := by
  rw [closure_insideOuter_eq hc]
  rintro ((⟨z, hz, he⟩ | ⟨v, hv, he⟩) | hx)
  · have h' := S.eq_window i (bandMiddle_subset hz) hw he
    rw [(S.gauge_window i h'.1 h'.2).1, one_lt_div (by norm_num)] at h
    obtain ⟨-, h2⟩ := mem_reProdIm.1 hz
    rcases S.side_cases i with hs | hs <;> rw [hs] at h <;> linarith [h2.1, h2.2]
  · rw [(S.chart (S.leaf i)).injective he] at hv
    linarith [hv.2.1]
  · refine disjoint_left.1 (Jordan.disjoint_inside_outside _) hx
      ((band_square_subset_outsideInner hc).2 w hw (lt_of_not_ge fun h' => ?_))
    linarith [outerGauge_lt_one_of_innerGauge_le_one h']

namespace IsUnnested

/-- The bands of the other edges are off the disc of a loop. -/
theorem band_disjoint_disc (hS : S.IsUnnested) {e : Fin nE} (he : e ≠ S.loop i) :
    Disjoint (S.band e '' bandRect) (S.disc i) := by
  obtain ⟨c, hl, hr⟩ := S.exists_isLoop_outerCurve i
  rw [disc, ← hr, closure_inside_range hl, hr]
  refine (hS.band_notMem i e he).union_right (disjoint_left.2 ?_)
  rintro _ ⟨z, hz, rfl⟩ (⟨y, hy, hye⟩ | ⟨w, hw, hwe⟩)
  · refine disjoint_left.1 (S.disjoint_band e (S.loop i) he) ⟨z, hz, rfl⟩ ⟨y, ?_, hye⟩
    rw [mem_reProdIm, mem_singleton_iff] at hy
    refine mem_reProdIm.2 ⟨hy.1, ?_⟩
    rw [hy.2, outerSide]
    split_ifs <;> norm_num
  · obtain ⟨b, hv, hb⟩ := S.band_inter_square e (S.leaf i) z hz
      ⟨w, mem_stdSquare_of_outerGauge hw.2.le hw.1, hwe⟩
    have h := (S.band_eq e b z hz hb).eq_of_nhds
    rw [hv, ← hwe, S.slot_eq_zero_of_ends_leaf hv he] at h
    have h' : w.im = -1 := by
      rw [(S.chart _).injective h]
      cases b <;> simp [arm, slotSign, hb]
    linarith [(outerGauge_le_one_bounds hw.2.le).2]

/-- The squares of the other vertices are off the disc of a loop. -/
theorem square_disjoint_disc (hS : S.IsUnnested) {v : Fin nV} (hv : v ≠ S.leaf i) :
    Disjoint (S.chart v '' stdSquare) (S.disc i) := by
  obtain ⟨c, hl, hr⟩ := S.exists_isLoop_outerCurve i
  rw [disc, ← hr, closure_inside_range hl, hr]
  refine (hS.square_notMem i v hv).union_right (disjoint_left.2 ?_)
  rintro x hx (⟨y, hy, hye⟩ | ⟨w, hw, hwe⟩)
  · rw [mem_reProdIm, mem_singleton_iff] at hy
    obtain ⟨b, hb, -⟩ := S.band_inter_square (S.loop i) v y (mem_reProdIm.2 ⟨hy.1, by
      rw [hy.2, outerSide]; split_ifs <;> norm_num⟩) (hye.symm ▸ hx)
    cases b
    · exact hv hb.symm
    · exact hv (hb.symm.trans (S.ends_loop i))
  · exact disjoint_left.1 (S.disjoint_square v (S.leaf i) hv) hx
      ⟨w, mem_stdSquare_of_outerGauge hw.2.le hw.1, hwe⟩

/-- **The discs of two loops are disjoint.** -/
theorem disc_disjoint (hS : S.IsUnnested) {j : Fin g} (hij : i ≠ j) :
    Disjoint (S.disc i) (S.disc j) := by
  obtain ⟨c, hl, hr⟩ := S.exists_isLoop_outerCurve i
  obtain ⟨d, hl', hr'⟩ := S.exists_isLoop_outerCurve j
  have hcurve : ∀ k l : Fin g, k ≠ l → Disjoint (S.outerCurve l) (S.disc k) := by
    intro k l hkl
    rw [disjoint_left]
    rintro x (⟨z, hz, rfl⟩ | ⟨w, hw, rfl⟩)
    · refine disjoint_left.1 (hS.band_disjoint_disc fun h => hkl (S.loop_injective h).symm)
        ⟨z, ?_, rfl⟩
      rw [mem_reProdIm, mem_singleton_iff] at hz
      refine mem_reProdIm.2 ⟨hz.1, ?_⟩
      rw [hz.2, outerSide]
      split_ifs <;> norm_num
    · exact disjoint_left.1 (hS.square_disjoint_disc fun h => hkl (S.leaf_injective h).symm)
        ⟨w, mem_stdSquare_of_outerGauge hw.2.le hw.1, rfl⟩
  -- the inside of one outer curve is outside the other
  have hpre : IsPreconnected (S.disc i) := by
    rw [disc, ← hr]
    exact (isConnected_inside hl).isPreconnected.closure
  have hoff : ∀ x ∈ S.disc i, x ∉ S.outerCurve j := fun x hx hx' =>
    disjoint_left.1 (hcurve i j hij) hx' hx
  have hmem : S.chart (S.leaf i) 0 ∈ Jordan.outside (S.outerCurve j) := by
    refine (Jordan.mem_inside_or_mem_outside ?_).resolve_left fun h => ?_
    · exact hoff _ (subset_closure (hS.centre_mem i))
    · exact disjoint_left.1 (hS.square_notMem j _ fun h' => hij (S.leaf_injective h'))
        ⟨0, by simp [stdSquare, mem_reProdIm], rfl⟩ h
  have hout := subset_outside hpre hoff (subset_closure (hS.centre_mem i)) hmem
  rw [disjoint_left]
  intro x hx hx'
  rw [disc, ← hr', closure_inside_range hl', hr'] at hx'
  rcases hx' with h | h
  · exact disjoint_left.1 (Jordan.disjoint_inside_outside _) h (hout hx)
  · exact hoff x hx h

/-- The point of a loop is in its disc. -/
theorem puncture_mem_hole (hS : S.IsUnnested) : S.puncture i ∈ S.hole i := hS.puncture_mem i

end IsUnnested

end PlanarSpine

end Standardisation
