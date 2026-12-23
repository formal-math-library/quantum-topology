/-
The map to the surface of a family of sections of a model.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Model

/-!
# The map of a family of sections

A vector at a point of the source stands, in a chart of the cover, for the point of the surface
whose reading along the centre it is.  For small vectors the changes of frame carry these points to
each other, so a family of sections with small values gives one map of the source to the surface.

## Main definitions

* `BorderedFloer.Strips.CurveModel.point`: the point of a vector in a chart.
* `BorderedFloer.Strips.CurveModel.curve`: the map of a family of sections.
* `BorderedFloer.Strips.CurveModel.IsChangeRadius`: a bound below which changes of frame keep
  points.

## Main results

* `BorderedFloer.Strips.CurveModel.fibreReading_point`,
  `BorderedFloer.Strips.CurveModel.point_fibreReading`: it is inverse to the reading.
* `BorderedFloer.Strips.CurveModel.exists_point_change`: changes of frame keep the points.
* `BorderedFloer.Strips.CurveModel.IsChangeRadius.curve_eq`: the map in every chart.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Strips.CurveModel

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)

open scoped Classical in
/-- The point of the surface with the reading `w` along the centre at `q` in the chart `i`. -/
def point (i : Fin M.cover.size) (q : X) (w : Fin 1 → ℂ) : H.Surface :=
  if Disjoint (M.cover.nbhd i) E then
    (M.cover.readingChart i).symm (M.expMap i (M.cover.readingChart i (M.centre q))
      (M.cover.readingFactor M.centre i q * scalarEquiv w))
  else H.endChart.symm (H.endChart (M.centre q) * Complex.exp (scalarEquiv w))

/-- A chart away from east infinity reads with a factor of length one. -/
theorem norm_factor_mul {i : Fin M.cover.size} (hi : Disjoint (M.cover.nbhd i) E) (q : X)
    (w : Fin 1 → ℂ) : ‖M.cover.readingFactor M.centre i q * scalarEquiv w‖ = ‖w‖ := by
  rw [SourceCover.readingFactor, if_pos hi, norm_frame_mul]

/-- In a chart at east infinity the centre is small in the chart at the puncture. -/
theorem norm_endChart_centre {i : Fin M.cover.size} (hi : ¬ Disjoint (M.cover.nbhd i) E) {q : X}
    (hq : q ∈ M.cover.nbhd i) :
    M.centre q ∈ H.endChart.source ∧ ‖H.endChart (M.centre q)‖ < M.size := by
  have hne := not_disjoint_iff_nonempty_inter.1 hi
  rw [M.isCentre.eqOn_east i hne hq]
  exact M.cover.image_east i hne hq

/-- A small logarithm keeps a point of a chart at east infinity in the chart at the puncture. -/
theorem east_value {i : Fin M.cover.size} (hi : ¬ Disjoint (M.cover.nbhd i) E) {q : X}
    (hq : q ∈ M.cover.nbhd i) {w : Fin 1 → ℂ} (hw : ‖w‖ < M.radius) :
    H.endChart (M.centre q) * Complex.exp (scalarEquiv w) ∈ H.endChart.target ∧
      ‖H.endChart (M.centre q) * Complex.exp (scalarEquiv w)‖ < M.size * Real.exp M.radius := by
  obtain ⟨-, hlt⟩ := M.norm_endChart_centre hi hq
  have hw' : (scalarEquiv w).re < M.radius :=
    ((Complex.re_le_norm _).trans (norm_le_pi_norm w 0)).trans_lt hw
  have h : ‖H.endChart (M.centre q) * Complex.exp (scalarEquiv w)‖ <
      M.size * Real.exp M.radius := by
    rw [norm_mul, Complex.norm_exp]
    exact mul_lt_mul' hlt.le (Real.exp_lt_exp.2 hw') (Real.exp_pos _).le
      ((norm_nonneg _).trans_lt hlt)
  refine ⟨?_, h⟩
  rw [H.endChart_spec.2.2.1, mem_ball_zero_iff]
  exact h.trans M.east_spec.2.2.1

/-- The point of a small vector lies in the reading chart. -/
theorem point_mem {i : Fin M.cover.size} {q : X} (hq : q ∈ (M.cover.chart i).source)
    {w : Fin 1 → ℂ} (hw : ‖w‖ < M.radius) :
    M.point i q w ∈ (M.cover.readingChart i).source := by
  by_cases hi : Disjoint (M.cover.nbhd i) E
  · rw [point, if_pos hi]
    have hd : M.cover.readingFactor M.centre i q * scalarEquiv w ∈ ball (0 : ℂ) M.radius :=
      mem_ball_zero_iff.2 ((M.norm_factor_mul hi q w).trans_lt hw)
    exact OpenPartialHomeomorph.map_target _ (M.expMap_spec i hi q hq _ hd).2.1
  · rw [point, if_neg hi, M.cover.readingChart_east hi]
    exact H.endChart.map_target (M.east_value hi (M.cover.mem_nbhd hq) hw).1

/-- Off east infinity the point of a small vector is not the puncture. -/
theorem point_ne_puncture {i : Fin M.cover.size} {q : X} (hq : q ∈ (M.cover.chart i).source)
    (hqE : q ∉ E) {w : Fin 1 → ℂ} (hw : ‖w‖ < M.radius) : M.point i q w ≠ H.puncture := by
  by_cases hi : Disjoint (M.cover.nbhd i) E
  · exact fun h => (M.cover.isFlatChart_readingChart hi).puncture_notMem
      (h ▸ M.point_mem hq hw)
  · intro h
    rw [point, if_neg hi] at h
    have hne := FlatSystem.endChart_ne_zero
      (M.norm_endChart_centre hi (M.cover.mem_nbhd hq)).1 (M.centre_ne_puncture hqE)
    have h' := congrArg H.endChart h
    rw [H.endChart.right_inv (M.east_value hi (M.cover.mem_nbhd hq) hw).1,
      H.endChart_spec.2.1] at h'
    exact mul_ne_zero hne (Complex.exp_ne_zero _) h'

/-- At east infinity the point is the puncture. -/
theorem point_of_east {i : Fin M.cover.size} {q : X} (hq : q ∈ (M.cover.chart i).source)
    (hqE : q ∈ E) (w : Fin 1 → ℂ) : M.point i q w = H.puncture := by
  have hi : ¬ Disjoint (M.cover.nbhd i) E :=
    not_disjoint_iff.2 ⟨q, M.cover.mem_nbhd hq, hqE⟩
  rw [point, if_neg hi, (M.isCentre.eq_puncture_iff q).2 hqE, H.endChart_spec.2.1, zero_mul,
    ← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1]

/-- **The reading of the point of a vector is the vector.** -/
theorem fibreReading_point {i : Fin M.cover.size} {q : X} (hq : q ∈ (M.cover.chart i).source)
    (hqE : q ∉ E) {w : Fin 1 → ℂ} (hw : ‖w‖ < M.radius) :
    M.cover.fibreReading M.system M.centre i q (M.point i q w) = w := by
  have hn := M.cover.mem_nbhd hq
  by_cases hi : Disjoint (M.cover.nbhd i) E
  · have hd : M.cover.readingFactor M.centre i q * scalarEquiv w ∈ ball (0 : ℂ) M.radius :=
      mem_ball_zero_iff.2 ((M.norm_factor_mul hi q w).trans_lt hw)
    have hne := SourceCover.readingFactor_ne_zero (u₀ := M.centre) (M.mapsTo_centre i hn)
      (M.centre_ne_puncture hqE)
    rw [SourceCover.fibreReading, point, if_pos hi, (M.expMap_spec i hi q hq _ hd).2.2.2.1,
      ← mul_assoc, inv_mul_cancel₀ hne, one_mul, ContinuousLinearEquiv.symm_apply_apply]
  · have h0 := FlatSystem.endChart_ne_zero (M.norm_endChart_centre hi hn).1
      (M.centre_ne_puncture hqE)
    have him : |(scalarEquiv w).im| < Real.pi :=
      (((Complex.abs_im_le_norm _).trans (norm_le_pi_norm w 0)).trans_lt hw).trans M.east_spec.2.1
    rw [M.east_spec.2.2.2.2 i hi q hn (M.centre_ne_puncture hqE), point, if_neg hi,
      H.endChart.right_inv (M.east_value hi hn hw).1, mul_div_cancel_left₀ _ h0,
      Complex.log_exp (abs_lt.1 him).1 (abs_lt.1 him).2.le,
      ContinuousLinearEquiv.symm_apply_apply]

/-- **A point is that of its reading**, near the centre, at east infinity in the chart at the
puncture. -/
theorem point_fibreReading (i : Fin M.cover.size) : ∃ η > (0 : ℝ),
    ∀ q ∈ (M.cover.chart i).source, q ∉ E → ∀ z ∈ (M.cover.readingChart i).source,
      z ≠ H.puncture → (Disjoint (M.cover.nbhd i) E →
        ‖M.cover.readingChart i z - M.cover.readingChart i (M.centre q)‖ < η) →
      M.point i q (M.cover.fibreReading M.system M.centre i q z) = z := by
  by_cases hi : Disjoint (M.cover.nbhd i) E
  · obtain ⟨η, hη, h⟩ := M.expMap_near i hi M.radius M.radius_pos
    refine ⟨η, hη, fun q hq hqE z hz _ hclose => ?_⟩
    obtain ⟨-, -, -, h4⟩ := h q hq _ (hclose hi)
    rw [(M.cover.readingChart i).left_inv hz] at h4
    have hne := SourceCover.readingFactor_ne_zero (u₀ := M.centre)
      (M.mapsTo_centre i (M.cover.mem_nbhd hq)) (M.centre_ne_puncture hqE)
    rw [point, if_pos hi, SourceCover.fibreReading, ContinuousLinearEquiv.apply_symm_apply,
      ← mul_assoc, mul_inv_cancel₀ hne, one_mul, h4, (M.cover.readingChart i).left_inv hz]
  · refine ⟨1, one_pos, fun q hq hqE z hz hzne _ => ?_⟩
    rw [M.cover.readingChart_east hi] at hz
    have hn := M.cover.mem_nbhd hq
    have h0 := FlatSystem.endChart_ne_zero (M.norm_endChart_centre hi hn).1
      (M.centre_ne_puncture hqE)
    have hz0 := FlatSystem.endChart_ne_zero hz hzne
    rw [point, if_neg hi, M.east_spec.2.2.2.2 i hi q hn (M.centre_ne_puncture hqE),
      ContinuousLinearEquiv.apply_symm_apply, Complex.exp_log (div_ne_zero hz0 h0),
      mul_div_cancel₀ _ h0, H.endChart.left_inv hz]

/-- Uniformly, points of small vectors are near the centre in every chart. -/
theorem exists_point_near (i j : Fin M.cover.size) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ q ∈ (M.cover.chart i).source ∩ (M.cover.chart j).source, ∀ w : Fin 1 → ℂ,
      ‖w‖ < δ → M.point i q w ∈ (M.cover.readingChart j).source ∧
        ‖M.cover.readingChart j (M.point i q w) - M.cover.readingChart j (M.centre q)‖ < ε := by
  obtain ⟨Ki, hKi, hKis, hmi⟩ := M.centre_compact i
  obtain ⟨Kj, hKj, hKjs, hmj⟩ := M.centre_compact j
  set c := M.cover.readingChart i with hc
  set d := M.cover.readingChart j with hd
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have hK : IsCompact (c '' (Ki ∩ Kj)) :=
    (hKi.inter_right hKj.isClosed).image_of_continuousOn
      (c.continuousOn.mono (inter_subset_left.trans hKis))
  set T := c.symm.trans d with hT
  have hKT : c '' (Ki ∩ Kj) ⊆ T.source := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨c.map_source (hKis ha.1), show c.symm (c a) ∈ d.source by
      rw [c.left_inv (hKis ha.1)]; exact hKjs ha.2⟩
  obtain ⟨η, hη, hclose⟩ : ∃ η > (0 : ℝ), ∀ a ∈ c '' (Ki ∩ Kj), ∀ y : ℂ, ‖y - a‖ < η →
      y ∈ T.source ∧ ‖T y - T a‖ < ε := by
    have hu := hK.uniformContinuousAt_of_continuousAt (T : ℂ → ℂ)
      (fun a ha => T.continuousOn.continuousAt (T.open_source.mem_nhds (hKT ha)))
      (dist_mem_uniformity hε)
    obtain ⟨η₁, hη₁, h1⟩ := mem_uniformity_dist.1 hu
    obtain ⟨η₂, hη₂, h2⟩ := hK.exists_thickening_subset_open T.open_source hKT
    refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun a ha y hy => ⟨h2 (mem_thickening_iff.2
      ⟨a, ha, (dist_eq_norm y a).trans_lt (hy.trans_le (min_le_right _ _))⟩), ?_⟩⟩
    have h := h1 (a := a) (b := y) (by
      rw [dist_comm, dist_eq_norm]; exact hy.trans_le (min_le_left _ _)) ha
    rwa [mem_ofPred_eq, dist_comm, dist_eq_norm] at h
  have hc0 : ∀ q ∈ (M.cover.chart i).source ∩ (M.cover.chart j).source,
      c (M.centre q) ∈ c '' (Ki ∩ Kj) ∧ T (c (M.centre q)) = d (M.centre q) := fun q hq => by
    have h1 := hmi (M.cover.mem_nbhd hq.1)
    refine ⟨⟨_, ⟨h1, hmj (M.cover.mem_nbhd hq.2)⟩, rfl⟩, ?_⟩
    show d (c.symm (c (M.centre q))) = _
    rw [c.left_inv (hKis h1)]
  suffices hy : ∃ δ > (0 : ℝ), δ ≤ M.radius ∧
      ∀ q ∈ (M.cover.chart i).source ∩ (M.cover.chart j).source, ∀ w : Fin 1 → ℂ,
        ‖w‖ < δ → ‖c (M.point i q w) - c (M.centre q)‖ < η by
    obtain ⟨δ, hδ, hδr, hy⟩ := hy
    refine ⟨δ, hδ, fun q hq w hw => ?_⟩
    obtain ⟨hmem, hlt⟩ := hclose _ (hc0 q hq).1 _ (hy q hq w hw)
    have hs : M.point i q w ∈ c.source := M.point_mem hq.1 (hw.trans_le hδr)
    have hds : c.symm (c (M.point i q w)) ∈ d.source := hmem.2
    rw [c.left_inv hs] at hds
    refine ⟨hds, ?_⟩
    rw [(hc0 q hq).2] at hlt
    rwa [show T (c (M.point i q w)) = d (M.point i q w) from congrArg d (c.left_inv hs)] at hlt
  by_cases hi : Disjoint (M.cover.nbhd i) E
  · obtain ⟨δ, hδ, hsmall⟩ := M.expMap_small i hi η hη
    refine ⟨min δ M.radius, lt_min hδ M.radius_pos, min_le_right _ _, fun q hq w hw => ?_⟩
    have hd' : M.cover.readingFactor M.centre i q * scalarEquiv w ∈ ball (0 : ℂ) M.radius :=
      mem_ball_zero_iff.2 ((M.norm_factor_mul hi q w).trans_lt (hw.trans_le (min_le_right _ _)))
    rw [point, if_pos hi, c.right_inv (M.expMap_spec i hi q hq.1 _ hd').2.1]
    exact hsmall q hq.1 _ (mem_ball_zero_iff.2
      ((M.norm_factor_mul hi q w).trans_lt (hw.trans_le (min_le_left _ _))))
  · have hsize : (0 : ℝ) < M.size ∨ ∀ q, q ∉ (M.cover.chart i).source := by
      by_cases h : ∃ q, q ∈ (M.cover.chart i).source
      · obtain ⟨q, hq⟩ := h
        exact .inl ((norm_nonneg _).trans_lt
          (M.norm_endChart_centre hi (M.cover.mem_nbhd hq)).2)
      · exact .inr fun q hq => h ⟨q, hq⟩
    rcases hsize with hsize | hempty
    swap
    · exact ⟨M.radius, M.radius_pos, le_rfl, fun q hq => absurd hq.1 (hempty q)⟩
    refine ⟨min M.radius (min 1 (η / (2 * M.size))),
      lt_min M.radius_pos (lt_min one_pos (by positivity)), min_le_left _ _, fun q hq w hw => ?_⟩
    obtain ⟨hw1, hw2⟩ := lt_min_iff.1 hw
    obtain ⟨hw2, hw3⟩ := lt_min_iff.1 hw2
    have hn := M.cover.mem_nbhd hq.1
    have hce : c = H.endChart := M.cover.readingChart_east hi
    rw [point, if_neg hi, hce, H.endChart.right_inv (M.east_value hi hn hw1).1]
    have hs : ‖scalarEquiv w‖ ≤ ‖w‖ := norm_le_pi_norm w 0
    have hexp := Complex.norm_exp_sub_one_le (x := scalarEquiv w) (hs.trans hw2.le)
    calc ‖H.endChart (M.centre q) * Complex.exp (scalarEquiv w) - H.endChart (M.centre q)‖
        = ‖H.endChart (M.centre q)‖ * ‖Complex.exp (scalarEquiv w) - 1‖ := by
          rw [← norm_mul]; ring_nf
      _ ≤ M.size * (2 * ‖w‖) := mul_le_mul (M.norm_endChart_centre hi hn).2.le
          (hexp.trans (by linarith)) (norm_nonneg _) hsize.le
      _ < η := by
          calc M.size * (2 * ‖w‖) < M.size * (2 * (η / (2 * M.size))) := by gcongr
            _ = η := by field_simp

/-- **Changes of frame keep the points.** -/
theorem exists_point_change : ∃ δ > (0 : ℝ), δ ≤ M.radius ∧ ∀ i j,
    ∀ q ∈ (M.cover.chart i).source ∩ (M.cover.chart j).source, q ∉ E → ∀ w : Fin 1 → ℂ,
      ‖w‖ < δ → M.point j q (M.cover.frameChange M.centre j i q w) = M.point i q w := by
  choose η hη hinv using M.point_fibreReading
  choose δ hδ hnear using fun a : Fin M.cover.size × Fin M.cover.size =>
    M.exists_point_near a.1 a.2 (hη a.2)
  obtain ⟨m, hm, hmle⟩ : ∃ m > (0 : ℝ), ∀ a, m ≤ δ a := by
    have hev : ∀ᶠ m : ℝ in 𝓝[>] 0, ∀ a, m ≤ δ a := eventually_all.2 fun a =>
      nhdsWithin_le_nhds (eventually_le_nhds (hδ a))
    exact (hev.and self_mem_nhdsWithin).exists.imp fun m h => ⟨h.2, h.1⟩
  refine ⟨min m M.radius, lt_min hm M.radius_pos, min_le_right _ _,
    fun i j q hq hqE w hw => ?_⟩
  have hwr := hw.trans_le (min_le_right _ _)
  obtain ⟨hs, hlt⟩ := hnear (i, j) q hq w (hw.trans_le ((min_le_left _ _).trans (hmle _)))
  have hi := M.mapsTo_centre i (M.cover.mem_nbhd hq.1)
  have hj := M.mapsTo_centre j (M.cover.mem_nbhd hq.2)
  conv_lhs => rw [← M.fibreReading_point hq.1 hqE hwr]
  rw [SourceCover.frameChange_fibreReading hj hi (M.centre_ne_puncture hqE)]
  exact hinv j q hq.2 hqE _ hs (M.point_ne_puncture hq.1 hqE hwr) fun _ => hlt

/-- Below `δ`, which is at most the radius, changes of frame keep points.  Bounds in terms of such a
`δ`, not of some threshold, can be met by the curve of a model, whose readings are below one. -/
structure IsChangeRadius (δ : ℝ) : Prop where
  /-- The bound is positive. -/
  pos : 0 < δ
  /-- It is at most the radius. -/
  le_radius : δ ≤ M.radius
  /-- Changes of frame keep the points of smaller vectors. -/
  point_change : ∀ i j, ∀ q ∈ (M.cover.chart i).source ∩ (M.cover.chart j).source, q ∉ E →
    ∀ w : Fin 1 → ℂ, ‖w‖ < δ →
      M.point j q (M.cover.frameChange M.centre j i q w) = M.point i q w

/-- There is such a bound. -/
theorem exists_isChangeRadius : ∃ δ, M.IsChangeRadius δ :=
  M.exists_point_change.imp fun _ h => ⟨h.1, h.2.1, h.2.2⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

open scoped Classical in
/-- **The map of a family of sections**: in a chart, the point of the value of the family in the
frame of the chart. -/
def curve (η : Fin M.cover.size → TR.StripSections 1 p) (q : X) : H.Surface :=
  if h : ∃ i, q ∈ (M.cover.chart i).source ∧ M.cover.psi i q ≠ 0 then
    M.point h.choose q (M.cover.patch (M.cover.frameChange M.centre) η h.choose q)
  else u q

/-- At the punctures at the ends the map is the curve. -/
theorem curve_of_puncture (η : Fin M.cover.size → TR.StripSections 1 p) {q : X}
    (hq : q ∈ Pm ∪ Pp) : M.curve η q = u q := by
  rw [curve, dif_neg]
  rintro ⟨i, hi, -⟩
  exact disjoint_left.1 (M.cover.disjoint_source i) hi hq

variable [BorderedRiemannSurface X]

variable {M} in
/-- **The map in every chart.**  If the values are below a change radius where the cut-offs do not
vanish, the map is in every chart the point of the value in its frame. -/
theorem IsChangeRadius.curve_eq {δ : ℝ} (hδ : M.IsChangeRadius δ) (hv : IsStripMap v Pm Pp)
    (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
    {η : Fin M.cover.size → TR.StripSections 1 p}
    (hη : ∀ i, ∀ q ∈ (M.cover.chart i).source, M.cover.psi i q ≠ 0 →
      ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ < δ)
    (i : Fin M.cover.size) {q : X} (hq : q ∈ (M.cover.chart i).source) :
    M.curve η q = M.point i q (M.cover.patch (M.cover.frameChange M.centre) η i q) := by
  have hchange := hδ.point_change
  have hqP : q ∉ Pm ∪ Pp := fun h => disjoint_left.1 (M.cover.disjoint_source i) hq h
  have hex : ∃ l, q ∈ (M.cover.chart l).source ∧ M.cover.psi l q ≠ 0 := by
    obtain ⟨l, hl⟩ : ∃ l, M.cover.psi l q ≠ 0 := by
      by_contra h
      push Not at h
      have h1 := M.cover.psi.sum_eq_one (mem_univ q)
      rw [finsum_eq_sum_of_fintype, Finset.sum_eq_zero fun l _ => h l] at h1
      exact zero_ne_one h1
    exact ⟨l, (M.cover.source_eq l).symm.subset
      ⟨M.cover.psi_subset l (subset_tsupport _ hl), hqP⟩, hl⟩
  rw [curve, dif_pos hex]
  obtain ⟨hl, hψ⟩ := hex.choose_spec
  by_cases hqE : q ∈ E
  · rw [M.point_of_east hl hqE, M.point_of_east hq hqE]
  · rw [← SourceCover.frame_patch M.cover (M.isFrame hbd hv) η hq hl]
    exact (hchange _ i q ⟨hl, hq⟩ hqE _ (hη _ q hl hψ)).symm

end BorderedFloer.Strips.CurveModel
