/-
Volumes in coordinates of the product of the line with a three-manifold.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Boxes
import Canon.Lemmas.Manifold.SobolevEmbedding.ChartNorm
import Canon.Lemmas.Manifold.FrameVolumeFinite

/-!
# Coordinates near a point and volumes

Near each point of the product of the line with a three-manifold there are coordinates in which an
invariant almost complex structure is nearly the standard one, and in which volumes are at most a
multiple of those for a frame.

## Main results

* `EmbeddedContact.IsInvariantStructure.exists_isBox_volume_le`: these coordinates.
* `EmbeddedContact.IsBox.exists_isNearlyStandard_of_lt`: the structure in the coordinates is
  Lipschitz.
-/

open Complex Metric MeasureTheory Module Set Filter Topology FarFloer.Taubes
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

namespace EmbeddedContact

/-- A point of a product in terms of a chart of the second factor. -/
private theorem exists_prod_symm_eq {N : Type*} (φ : PartialEquiv N Space) {x : ℝ × N}
    (hx : x.2 ∈ φ.source) : ∃ a : ℝ × Space, a.2 ∈ φ.target ∧ (a.1, φ.symm a.2) = x :=
  ⟨(x.1, φ x.2), φ.map_source hx, Prod.ext rfl (φ.left_inv hx)⟩

/-- The centre of affine coordinates. -/
private theorem prod_apply_smul_zero {N : Type*} (ψ : Space → N) {F : ℂ × ℂ → ℝ × Space}
    {a : ℝ × Space} {L : (ℂ × ℂ) ≃L[ℝ] ℝ × Space} (hF : ∀ p, F p = a + L p) (r : ℝ) {x : ℝ × N}
    (hx : (a.1, ψ a.2) = x) :
    ((F (r • (0 : ℂ × ℂ))).1, ψ (F (r • (0 : ℂ × ℂ))).2) = x := by
  have h : F (r • (0 : ℂ × ℂ)) = a := by
    rw [hF]
    simp
  rw [h, hx]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {X : M → ℝ × Space →L[ℝ] ℝ × Space}

/-- **The structure in coordinates** is nearly standard on a smaller ball. -/
theorem IsBox.exists_isNearlyStandard_of_lt (hX : IsInvariantStructure X) {Φ : ℂ × ℂ → ℝ × M}
    {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {R s : ℝ} (h : IsBox X (ball 0 R) Φ J) (hs : s < R)
    (h1 : ∀ q ∈ ball (0 : ℂ × ℂ) R, ∀ v, ‖J q v - I • v‖ ≤ ‖v‖ / 8) :
    ∃ K, IsNearlyStandard J K (ball 0 s) := by
  have hsR : closedBall (0 : ℂ × ℂ) s ⊆ ball 0 R := closedBall_subset_ball hs
  obtain ⟨K, hK⟩ := (h.contDiffOn.mono hsR).exists_lipschitzOnWith (by simp)
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  refine ⟨K, fun p hp x => ?_, fun p hp => h1 p (hsR (ball_subset_closedBall hp)),
    fun p q hp hq => ?_⟩
  · have hp' := hsR (ball_subset_closedBall hp)
    refine h.injective_boxDeriv p hp' ?_
    rw [h.boxDeriv_apply p hp', h.boxDeriv_apply p hp', hX.apply_apply, map_neg]
  · have h2 := hK.dist_le_mul p (ball_subset_closedBall hp) q (ball_subset_closedBall hq)
    rwa [dist_eq_norm, dist_eq_norm] at h2

set_option maxHeartbeats 4000000 in
/-- Complex coordinates for a linear complex structure. -/
private theorem exists_equiv_I_smul {T : ℝ × Space →L[ℝ] ℝ × Space}
    (hJ : ∀ w, T (T w) = -w) : ∃ L : (ℂ × ℂ) ≃L[ℝ] ℝ × Space,
      ∀ v : ℂ × ℂ, L (I • v) = T (L v) := by
  obtain ⟨w, L, hL⟩ := exists_equiv_coprod (J := T) (D := complexSpan T (1, 0)) (by simp) hJ
    (fun h => by simpa [complexSpan_apply] using DFunLike.congr_fun h 1) (complexSpan_I_mul hJ _)
  have h1 (v : ℂ × ℂ) : L v = complexSpan T (1, 0) v.1 + complexSpan T w v.2 :=
    DFunLike.congr_fun hL v
  refine ⟨L, fun v => ?_⟩
  rw [h1, h1, map_add, ← complexSpan_I_mul hJ, ← complexSpan_I_mul hJ]
  all_goals rfl

/-- Changes of coordinates in opposite directions cancel. -/
private theorem lineChange_cancel {a b p : M} (ha : p ∈ (extChartAt (𝓡 3) a).source)
    (hb : p ∈ (extChartAt (𝓡 3) b).source) (u : ℝ × Space) :
    lineChange a b p (lineChange b a p u) = u := by
  have h1 (v : Space) :
      tangentCoordChange (𝓡 3) a b p (tangentCoordChange (𝓡 3) b a p v) = v := by
    rw [tangentCoordChange_comp ⟨⟨hb, ha⟩, hb⟩, tangentCoordChange_self hb]
  obtain ⟨s, v⟩ := u
  simp only [lineChange, ContinuousLinearMap.coe_prodMap', Prod.map,
    ContinuousLinearMap.coe_id', id_eq, h1]

set_option maxHeartbeats 4000000 in
/-- Complex coordinates for the structure at a point of a chart. -/
private theorem exists_equiv_chartStructure (hX : IsInvariantStructure X) {x₀ : M} {y : Space}
    (hy : y ∈ (extChartAt (𝓡 3) x₀).target) : ∃ L : (ℂ × ℂ) ≃L[ℝ] ℝ × Space,
      ∀ v : ℂ × ℂ, L (I • v) = chartStructure X x₀ y (L v) := by
  have h : ∀ w : ℝ × Space, chartStructure X x₀ y (chartStructure X x₀ y w) = -w := by
    intro w
    have hp := (extChartAt (𝓡 3) x₀).map_target hy
    have hp' := mem_extChartAt_source (I := 𝓡 3) ((extChartAt (𝓡 3) x₀).symm y)
    simp only [chartStructure, ContinuousLinearMap.comp_apply]
    rw [lineChange_cancel hp hp', hX.apply_apply, map_neg, lineChange_cancel hp' hp]
  generalize chartStructure X x₀ y = T at h ⊢
  exact exists_equiv_I_smul h

set_option maxHeartbeats 4000000 in
/-- A continuous map takes small balls into an open set. -/
private theorem eventually_smul_mem {G : ℂ × ℂ → Space} (hG : Continuous G) {U : Set Space}
    (hU : IsOpen U) (h0 : G 0 ∈ U) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≠ 0 ∧ ∀ q ∈ closedBall (0 : ℂ × ℂ) 1, G (r • q) ∈ U := by
  obtain ⟨ε, hε, hGε⟩ := Metric.isOpen_iff.1 (hU.preimage hG) 0 h0
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  refine ⟨hr.1.ne', fun q hq => ?_⟩
  have h6 : r • q ∈ ball (0 : ℂ × ℂ) ε := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.1.le]
    exact (mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.1 hq)).trans_lt hr.2
  exact hGε h6

set_option maxHeartbeats 4000000 in
/-- Small affine coordinates of a chart are a box. -/
private theorem eventually_isBox (hX : IsInvariantStructure X) {x₀ : M} {a : ℝ × Space}
    (ha : a.2 ∈ (extChartAt (𝓡 3) x₀).target) {L : (ℂ × ℂ) ≃L[ℝ] ℝ × Space}
    (hL : ∀ v : ℂ × ℂ, L (I • v) = chartStructure X x₀ a.2 (L v)) {W : Set (ℝ × M)}
    (hW : W ∈ 𝓝 (a.1, (extChartAt (𝓡 3) x₀).symm a.2)) {F : ℂ × ℂ → ℝ × Space}
    (hFe : F = fun p => a + L p) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ,
      IsBox X (ball 0 3)
        (fun q : ℂ × ℂ => ((F (r • q)).1, (extChartAt (𝓡 3) x₀).symm (F (r • q)).2)) J ∧
      MapsTo (fun q : ℂ × ℂ => ((F (r • q)).1, (extChartAt (𝓡 3) x₀).symm (F (r • q)).2))
        (ball 0 3) W ∧
      (∀ v, J 0 v = I • v) ∧ ∀ q ∈ ball (0 : ℂ × ℂ) 3, ∀ v, ‖J q v - I • v‖ ≤ ‖v‖ / 9 := by
  have hF0 : F 0 = a := by simp [hFe]
  have h2 := hX.exists_isBox_of_equiv (x₀ := x₀) (L := L) (W := W) (F := F)
    (by
      rw [hFe]
      exact .of_forall fun _ => (contDiff_const.add L.contDiff).contDiffAt)
    (by rwa [hF0])
    (by
      rw [hFe]
      exact L.hasFDerivAt.const_add _)
    (fun v => by
      rw [hF0, hL])
    (by rwa [hF0])
  refine h2.mono fun r hr => ?_
  obtain ⟨J, h3, h4, h5⟩ := hr
  exact ⟨J, h3, h4, h5.1, h5.2⟩

set_option maxHeartbeats 4000000 in
/-- Small affine coordinates stay in a chart. -/
private theorem eventually_mem_target {x₀ : M} {a : ℝ × Space}
    (ha : a.2 ∈ (extChartAt (𝓡 3) x₀).target) {F : ℂ × ℂ → ℝ × Space} (hF : Continuous F)
    (hF0 : F 0 = a) : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≠ 0 ∧
      ∀ q ∈ closedBall (0 : ℂ × ℂ) 1, (F (r • q)).2 ∈ (extChartAt (𝓡 3) x₀).target := by
  have hG : Continuous fun p => (F p).2 := continuous_snd.comp hF
  have h0 : (F 0).2 ∈ (extChartAt (𝓡 3) x₀).target := by
    rw [hF0]
    exact ha
  exact eventually_smul_mem hG (isOpen_extChartAt_target (I := 𝓡 3) x₀) h0

set_option maxHeartbeats 4000000 in
/-- Near a point, the structure is nearly the standard one in affine coordinates of a chart. -/
private theorem exists_isBox_affine (hX : IsInvariantStructure X) {x₀ : M} {a : ℝ × Space}
    (ha : a.2 ∈ (extChartAt (𝓡 3) x₀).target) {W : Set (ℝ × M)}
    (hW : W ∈ 𝓝 (a.1, (extChartAt (𝓡 3) x₀).symm a.2)) :
    ∃ (L : (ℂ × ℂ) ≃L[ℝ] ℝ × Space) (r : ℝ) (F : ℂ × ℂ → ℝ × Space)
      (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ), r ≠ 0 ∧ (∀ p, F p = a + L p) ∧
      (∀ q ∈ closedBall (0 : ℂ × ℂ) 1, (F (r • q)).2 ∈ (extChartAt (𝓡 3) x₀).target) ∧
      IsBox X (ball 0 3)
        (fun q : ℂ × ℂ => ((F (r • q)).1, (extChartAt (𝓡 3) x₀).symm (F (r • q)).2)) J ∧
      MapsTo (fun q : ℂ × ℂ => ((F (r • q)).1, (extChartAt (𝓡 3) x₀).symm (F (r • q)).2))
        (ball 0 3) W ∧
      (∀ v, J 0 v = I • v) ∧ ∀ q ∈ ball (0 : ℂ × ℂ) 3, ∀ v, ‖J q v - I • v‖ ≤ ‖v‖ / 9 := by
  obtain ⟨L, hL⟩ := exists_equiv_chartStructure hX ha
  obtain ⟨F, hFe⟩ : ∃ F : ℂ × ℂ → ℝ × Space, F = fun p => a + L p := ⟨_, rfl⟩
  have hF : ∀ p, F p = a + L p := fun p => by rw [hFe]
  have hF0 : F 0 = a := by simp [hFe]
  have hFc : Continuous F := by
    rw [hFe]
    exact continuous_const.add L.continuous
  have h1 := eventually_isBox hX ha hL hW hFe
  have h2 := eventually_mem_target ha hFc hF0
  obtain ⟨r, h3, h4⟩ := (h1.and h2).exists
  obtain ⟨J, h5, h6, h7, h8⟩ := h3
  exact ⟨L, r, F, J, h4.1, hF, h4.2, h5, h6, h7, h8⟩

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- The volume in a chart is at most a multiple of the volume of a frame, on compact sets. -/
theorem exists_map_extChartAt_symm_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (x₀ : M) {K : Set Space}
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt (𝓡 3) x₀).target) : ∃ (C : ℝ≥0) (g : Space → M),
      Measurable g ∧ EqOn g (extChartAt (𝓡 3) x₀).symm K ∧
        ((finBasis ℝ Space).addHaar.restrict K).map g ≤ C • Manifold.frameVolume e := by
  classical
  set φ := extChartAt (𝓡 3) x₀
  set S := φ.symm '' K
  have hS : IsCompact S := hK.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hKT)
  have hS' : S ⊆ (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).source := by
    rintro _ ⟨y, hy, rfl⟩
    simpa [φ] using φ.map_target (hKT hy)
  obtain ⟨C, hC⟩ := Manifold.SobolevEmbedding.exists_eLpNorm_chartExtend (V := ℝ) he x₀ hS hS'
    ENNReal.one_ne_top
  let g := K.piecewise φ.symm fun _ => x₀
  have hg : Measurable g := ContinuousOn.measurable_piecewise
    ((continuousOn_extChartAt_symm x₀).mono hKT) continuousOn_const hK.measurableSet
  refine ⟨C, g, hg, piecewise_eqOn _ _ _, Measure.le_iff.2 fun B hB => ?_⟩
  have h1 := (hC ((B ∩ S).indicator fun _ => 1)
    (aestronglyMeasurable_const.indicator (hB.inter hS.measurableSet))
    fun x hx => indicator_of_notMem (fun h => hx h.2) _).2.1
  have h2 : Manifold.SobolevEmbedding.chartExtend (𝓡 3) x₀ ((B ∩ S).indicator fun _ => (1 : ℝ)) =
      (g ⁻¹' B ∩ K).indicator fun _ => 1 := by
    funext y
    have hy : y ∈ φ.target → φ.symm y ∈ S → y ∈ K := by
      rintro hy ⟨y', hy', h⟩
      rwa [← φ.symm.injOn (hKT hy') hy h]
    have hy' : y ∈ K → g y = φ.symm y := fun hy => piecewise_eqOn _ _ _ hy
    simp only [Manifold.SobolevEmbedding.chartExtend, indicator_apply, mem_inter_iff, mem_preimage,
      Function.comp_apply]
    by_cases h : y ∈ K
    · have h3 : φ.symm y ∈ S := mem_image_of_mem _ h
      refine (if_pos (hKT h)).trans ?_
      simp only [φ] at h3
      simp only [h, hy' h, h3, φ, and_true]
    · simp only [h, and_false, if_false]
      split_ifs with h3 h4
      exacts [absurd (hy h3 h4.2) h, rfl, rfl]
  rw [h2, eLpNorm_indicator_const ((hg hB).inter hK.measurableSet) one_ne_zero ENNReal.one_ne_top,
    eLpNorm_indicator_const (hB.inter hS.measurableSet) one_ne_zero ENNReal.one_ne_top] at h1
  simp only [enorm_one, one_mul, ENNReal.toReal_one, div_one, ENNReal.rpow_one] at h1
  rw [Measure.map_apply hg hB, Measure.restrict_apply (hg hB)]
  exact h1.trans (mul_le_mul_right (measure_mono inter_subset_left) _)

set_option maxHeartbeats 4000000 in
/-- An affine isomorphism multiplies volumes by a constant. -/
private theorem exists_map_add_smul_eq (L : (ℂ × ℂ) ≃L[ℝ] ℝ × Space) (a : ℝ × Space) {r : ℝ}
    (hr : r ≠ 0) : ∃ c : ℝ≥0,
      (MeasureTheory.volume : Measure (ℂ × ℂ)).map (fun q => a + L (r • q)) =
        c • (MeasureTheory.volume : Measure ℝ).prod (finBasis ℝ Space).addHaar := by
  have : (MeasureTheory.volume : Measure (ℂ × ℂ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨L', hL'⟩ : ∃ L' : (ℂ × ℂ) ≃L[ℝ] ℝ × Space, ∀ q, L' q = L (r • q) :=
    ⟨(ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 r hr)).trans L, fun _ => rfl⟩
  have h6 : (fun q : ℂ × ℂ => a + L (r • q)) = (fun y => a + y) ∘ L' := by
    funext q
    rw [Function.comp_apply, hL']
  have : ((MeasureTheory.volume : Measure ℝ).prod (finBasis ℝ Space).addHaar).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  rw [h6, ← Measure.map_map (measurable_const_add _) L'.continuous.measurable,
    map_add_left_eq_self]
  exact ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩

set_option maxHeartbeats 4000000 in
/-- Volumes in coordinates from a chart are at most a multiple of those on the manifold. -/
private theorem exists_volume_ball_inter_le [CompactSpace M]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (x₀ : M)
    {A : ℂ × ℂ → ℝ × Space} (hA : Continuous A) {c : ℝ≥0}
    (hc : (MeasureTheory.volume : Measure (ℂ × ℂ)).map A =
      c • (MeasureTheory.volume : Measure ℝ).prod (finBasis ℝ Space).addHaar)
    (h : ∀ q ∈ closedBall (0 : ℂ × ℂ) 1, (A q).2 ∈ (extChartAt (𝓡 3) x₀).target) :
    ∃ C : ℝ≥0, ∀ S : Set (ℝ × M), MeasurableSet S →
      MeasureTheory.volume (ball (0 : ℂ × ℂ) 1 ∩ (fun q : ℂ × ℂ =>
        ((A q).1, (extChartAt (𝓡 3) x₀).symm (A q).2)) ⁻¹' S) ≤
        C * (MeasureTheory.volume : Measure ℝ).prod (Manifold.frameVolume e) S := by
  obtain ⟨K, hKe⟩ : ∃ K : Set Space, K = (fun q => (A q).2) '' closedBall 0 1 := ⟨_, rfl⟩
  have hK : IsCompact K := by
    rw [hKe]
    exact (isCompact_closedBall _ _).image (continuous_snd.comp hA)
  have hKT : K ⊆ (extChartAt (𝓡 3) x₀).target := by
    rw [hKe]
    rintro _ ⟨q, hq, rfl⟩
    exact h q hq
  obtain ⟨C, g, hg, hgK, hC⟩ := exists_map_extChartAt_symm_le he x₀ hK hKT
  refine ⟨c * C, fun S hS => ?_⟩
  have := Manifold.isLocallyFiniteMeasure_frameVolume he
  have hg' : Measurable (Prod.map id g : ℝ × Space → ℝ × M) := measurable_id.prodMap hg
  have h6 : ball (0 : ℂ × ℂ) 1 ∩ (fun q : ℂ × ℂ =>
      ((A q).1, (extChartAt (𝓡 3) x₀).symm (A q).2)) ⁻¹' S ⊆
      A ⁻¹' (Prod.map id g ⁻¹' S ∩ univ ×ˢ K) := by
    rintro q ⟨hq, hqS⟩
    have h7 : (A q).2 ∈ K := by
      rw [hKe]
      exact ⟨q, ball_subset_closedBall hq, rfl⟩
    refine ⟨?_, mem_univ _, h7⟩
    rw [mem_preimage, Prod.map, hgK h7]
    exact hqS
  refine (measure_mono h6).trans ?_
  rw [← Measure.map_apply hA.measurable ((hg' hS).inter (MeasurableSet.univ.prod hK.measurableSet)),
    hc, Measure.smul_apply, ← Measure.restrict_apply (hg' hS), ← Measure.prod_restrict,
    Measure.restrict_univ, ← Measure.map_apply hg' hS, ← Measure.map_prod_map _ _ measurable_id hg,
    Measure.map_id, ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul_right ((Measure.prod_mono le_rfl hC S).trans_eq ?_) _
  rw [Measure.prod_smul_right]
  rfl

set_option maxHeartbeats 4000000 in
/-- **Coordinates near a point** in which the structure is nearly the standard one and volumes are
at most a multiple of those on the manifold. -/
theorem IsInvariantStructure.exists_isBox_volume_le [CompactSpace M] (hX : IsInvariantStructure X)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (x : ℝ × M) {W : Set (ℝ × M)}
    (hW : W ∈ 𝓝 x) : ∃ (C : ℝ≥0) (Φ : ℂ × ℂ → ℝ × M) (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ),
      IsBox X (ball 0 3) Φ J ∧ MapsTo Φ (ball 0 3) W ∧ Φ 0 = x ∧ (∀ v, J 0 v = I • v) ∧
      (∀ q ∈ ball (0 : ℂ × ℂ) 3, ∀ v, ‖J q v - I • v‖ ≤ ‖v‖ / 9) ∧
      ∀ S, MeasurableSet S → MeasureTheory.volume (ball 0 1 ∩ Φ ⁻¹' S) ≤
        C * (MeasureTheory.volume : Measure ℝ).prod (Manifold.frameVolume e) S := by
  obtain ⟨a, ha, hax⟩ := exists_prod_symm_eq (extChartAt (𝓡 3) x.2)
    (mem_extChartAt_source (I := 𝓡 3) x.2)
  have hW' : W ∈ 𝓝 (a.1, (extChartAt (𝓡 3) x.2).symm a.2) := by
    rw [hax]
    exact hW
  obtain ⟨L, r, F, J, hr, hF, hT, h1, h2, h4, h5⟩ := exists_isBox_affine hX ha hW'
  have h3 := prod_apply_smul_zero (extChartAt (𝓡 3) x.2).symm hF r hax
  have hFL : (fun q : ℂ × ℂ => F (r • q)) = fun q : ℂ × ℂ => a + L (r • q) :=
    funext fun q => hF (r • q)
  obtain ⟨c, hc⟩ := exists_map_add_smul_eq L a hr
  have hc' : (MeasureTheory.volume : Measure (ℂ × ℂ)).map (fun q : ℂ × ℂ => F (r • q)) =
      c • (MeasureTheory.volume : Measure ℝ).prod (finBasis ℝ Space).addHaar := by
    rw [hFL]
    exact hc
  have hL : Continuous fun q : ℂ × ℂ => L (r • q) := L.continuous.comp (continuous_const_smul r)
  have hA : Continuous fun q : ℂ × ℂ => F (r • q) := by
    rw [hFL]
    exact continuous_const.add hL
  obtain ⟨C, hC⟩ := exists_volume_ball_inter_le he x.2 hA hc' hT
  exact ⟨C, fun q : ℂ × ℂ => ((F (r • q)).1, (extChartAt (𝓡 3) x.2).symm (F (r • q)).2), J, h1, h2,
    h3, h4, h5, hC⟩

end EmbeddedContact
