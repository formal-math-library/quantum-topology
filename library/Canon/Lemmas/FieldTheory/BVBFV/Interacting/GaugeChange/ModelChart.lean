/-
Forms on pairs of points near the diagonal in the model coordinates of a chart.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeChange.ChartLift
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeChange.PairModel
import Canon.Lemmas.Manifold.LocalCohomology.ChartForm

/-!
# The model coordinates in a chart

Over a set of base points in a chart the forms smooth on the blown-up pairs are the forms smooth
on the model domain, pulled back by the coordinates of a pair.

## Main definitions

* `BVBFV.baseRegion`: the pairs with base point in a given set and small separation.
* `BVBFV.nearbyModel`: the model coordinates with given coordinates of nearby pairs.
* `BVBFV.pairFormOfModel`: the form on pairs with given model form.

## Main results

* `BVBFV.isSmoothOnTwoPointsIn_pairFormOfModel`, `BVBFV.extDeriv_pairFormOfModel`.
* `BVBFV.exists_modelReading`: the model form of a form smooth on the blown-up pairs.
* `BVBFV.eq_of_eq_at_interior`: forms which agree at interior pairs agree.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ}

/-- The pairs in the chart at `x₀` with base point in `U` and separation less than `ε` times its
height, with no bound on the separation if `1 < ε`. -/
def baseRegion (P : PolarisedManifold n) (x₀ : P.M) (U : Set (Coord n)) (ε : ℝ) :
    Set (P.M × P.M) :=
  {p | p.1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source ∧ p.2 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source ∧
    extChartAt (𝓡∂ (n + 1)) x₀ p.1 +
      ‖extChartAt (𝓡∂ (n + 1)) x₀ p.2 - extChartAt (𝓡∂ (n + 1)) x₀ p.1‖ • normalVector n ∈ U ∧
    (‖extChartAt (𝓡∂ (n + 1)) x₀ p.2 - extChartAt (𝓡∂ (n + 1)) x₀ p.1‖ <
      ε * (extChartAt (𝓡∂ (n + 1)) x₀ p.1 0 +
        ‖extChartAt (𝓡∂ (n + 1)) x₀ p.2 - extChartAt (𝓡∂ (n + 1)) x₀ p.1‖) ∨ 1 < ε)}

/-- The model coordinates with given coordinates of nearby pairs. -/
def nearbyModel (c : NearbyPair n) : ModelPoint n :=
  ((horizontalLift n c.1 + c.2.1 • c.2.2.1 +
      (c.2.1 * (c.2.2.2.1 * ‖c.2.2.2.2‖)) • normalVector n,
    c.2.2.2.1 * ‖c.2.2.2.2‖ / (c.2.2.1 0 + c.2.2.2.1 * ‖c.2.2.2.2‖)),
    NormedSpace.normalize c.2.2.2.2)

/-- The form on the pairs of a chart with given model form. -/
def pairFormOfModel (P : PolarisedManifold n) (x₀ : P.M) {q : ℕ}
    (G : ModelPoint n → ModelPoint n [⋀^Fin q]→L[ℝ] ℝ) : P.PairForm q :=
  Manifold.LocalCohomology.chartForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀)
    (pullForm pairModel G)

/-- The denominator of the model coordinates of a point of `nearbyScales` is positive. -/
theorem nearbyModel_denominator_pos {c : NearbyPair n} (hc : c ∈ nearbyScales n) :
    0 < c.2.2.1 0 + c.2.2.2.1 * ‖c.2.2.2.2‖ := by
  obtain ⟨-, hr, hw, hp, -, h | h⟩ := hc
  · exact add_pos_of_pos_of_nonneg h (mul_nonneg hr (norm_nonneg _))
  · exact add_pos_of_nonneg_of_pos hp (mul_pos h (norm_pos_iff.2 hw))

/-- The model coordinates are smooth in those of nearby pairs. -/
theorem contDiffAt_nearbyModel {c : NearbyPair n} (hc : c ∈ nearbyScales n) :
    ContDiffAt ℝ ∞ (nearbyModel (n := n)) c := by
  have hw : c.2.2.2.2 ≠ 0 := hc.2.2.1
  have hrW : ContDiffAt ℝ ∞ (fun c : NearbyPair n => c.2.2.2.1 * ‖c.2.2.2.2‖) c :=
    contDiff_snd.snd.snd.fst.contDiffAt.mul (contDiff_snd.snd.snd.snd.contDiffAt.norm ℝ hw)
  have hp0 : ContDiffAt ℝ ∞ (fun c : NearbyPair n => c.2.2.1 0) c :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff.comp
      contDiff_snd.snd.fst).contDiffAt
  exact (((((horizontalLift n).contDiff.comp contDiff_fst).contDiffAt.add
    (contDiff_snd.fst.contDiffAt.smul contDiff_snd.snd.fst.contDiffAt)).add
      ((contDiff_snd.fst.contDiffAt.mul hrW).smul contDiffAt_const)).prodMk
    (hrW.div (hp0.add hrW) (nearbyModel_denominator_pos hc).ne')).prodMk
    (ContDiffAt.comp (g := NormedSpace.normalize) c (PuncturedSpaceForms.contDiffAt_normalize hw)
      contDiff_snd.snd.snd.snd.contDiffAt)

/-- At positive scales they are the coordinates of the pair. -/
theorem pairModel_nearbyPairMap {c : NearbyPair n} (ht : 0 < c.2.1) (hr : 0 < c.2.2.2.1) :
    pairModel (nearbyPairMap c) = nearbyModel c := by
  have hsub : (nearbyPairMap c).2 - (nearbyPairMap c).1 =
      (c.2.1 * c.2.2.2.1) • c.2.2.2.2 := by
    rw [nearbyPairMap_eq]
    simp only [smul_add, smul_smul]
    abel
  have hn : ‖(nearbyPairMap c).2 - (nearbyPairMap c).1‖ =
      c.2.1 * (c.2.2.2.1 * ‖c.2.2.2.2‖) := by
    rw [hsub, norm_smul, Real.norm_of_nonneg (mul_pos ht hr).le, mul_assoc]
  have h0 : (nearbyPairMap c).1 0 = c.2.1 * c.2.2.1 0 := by
    rw [nearbyPairMap_eq]
    simp [horizontalLift_apply_zero]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp only [pairModel, nearbyModel, hn]
    simp only [nearbyPairMap_eq]
  · simp only [pairModel, nearbyModel, hn, h0]
    rw [← mul_add, mul_div_mul_left _ _ ht.ne']
  · simp only [pairModel, nearbyModel, hsub]
    exact NormedSpace.normalize_smul_of_pos (mul_pos ht hr) _

/-- In the interior of the model domain the pair consists of two distinct interior points. -/
theorem interior_modelSet {B : Set (Coord n)} (hB : B ⊆ range (𝓡∂ (n + 1))) {ε : ℝ}
    {c : ModelPoint n} (hc : c ∈ interior (modelSet B ε)) :
    0 < c.1.1 0 ∧ 0 < c.1.2 ∧ c.1.2 < 1 ∧ 0 < (1 - c.1.2) * ‖c.2‖ + c.1.2 * c.2 0 := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  have hmove : ∀ v : ModelPoint n, ‖v‖ < r → c + v ∈ modelSet B ε := fun v hv =>
    interior_subset (hsub (by simpa [mem_ball_iff_norm] using hv))
  obtain ⟨hb, -, -, -, hu, hq⟩ := interior_subset hc
  have hκ : ∀ s : ℝ, |s| < r → ((c.1.1, c.1.2 + s), c.2) ∈ modelSet B ε := fun s hs => by
    have := hmove ((0, s), 0) (by simpa [Prod.norm_def, hr] using hs)
    rwa [show c + ((0, s), 0) = ((c.1.1, c.1.2 + s), c.2) from
      Prod.ext (Prod.ext (add_zero _) rfl) (add_zero _)] at this
  have h2 : |r / 2| < r := by rw [abs_of_pos (half_pos hr)]; linarith
  have h2' : |-(r / 2)| < r := by rwa [abs_neg]
  obtain ⟨-, ha1, -, -, -, hq1⟩ := hκ _ h2'
  obtain ⟨-, -, hb1, -, -, hq2⟩ := hκ _ h2
  simp only at ha1 hb1 hq1 hq2
  refine ⟨?_, by linarith, by linarith, ?_⟩
  · have hz := hmove (((-(r / 2)) • normalVector n, 0), 0)
      (by simp [Prod.norm_def, norm_smul, hr, abs_of_pos hr])
    have h0 := hB hz.1
    rw [range_modelWithCornersEuclideanHalfSpace] at h0
    have h0' : 0 ≤ (c.1.1 + (-(r / 2)) • normalVector n) 0 := h0
    simp at h0'
    linarith
  · refine lt_of_le_of_ne hq fun h => ?_
    have hslope : c.2 0 = ‖c.2‖ := by nlinarith
    rw [hslope] at h
    have := norm_pos_iff.2 hu
    nlinarith

variable {P : PolarisedManifold n} {x₀ : P.M} {U : Set (Coord n)} {ε : ℝ} {q : ℕ}

/-- The region lies over the chart. -/
theorem baseRegion_subset_source (p : P.M × P.M) (hp : p ∈ baseRegion P x₀ U ε) :
    p.1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source ∧ p.2 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source :=
  ⟨hp.1, hp.2.1⟩

/-- The region is open. -/
theorem isOpen_baseRegion (hU : IsOpen U) : IsOpen (baseRegion P x₀ U ε) := by
  set φ := extChartAt (𝓡∂ (n + 1)) x₀
  have hsrc : IsOpen (φ.source ×ˢ φ.source) :=
    (isOpen_extChartAt_source x₀).prod (isOpen_extChartAt_source x₀)
  have h1 : ContinuousOn (fun p : P.M × P.M => φ p.1) (φ.source ×ˢ φ.source) :=
    (continuousOn_extChartAt x₀).comp continuous_fst.continuousOn fun p hp => hp.1
  have h2 : ContinuousOn (fun p : P.M × P.M => φ p.2) (φ.source ×ˢ φ.source) :=
    (continuousOn_extChartAt x₀).comp continuous_snd.continuousOn fun p hp => hp.2
  have hf : ContinuousOn (fun p : P.M × P.M => (φ p.1, φ p.2)) (φ.source ×ˢ φ.source) :=
    h1.prodMk h2
  have hS : IsOpen {z : Coord n × Coord n | z.1 + ‖z.2 - z.1‖ • normalVector n ∈ U ∧
      (‖z.2 - z.1‖ < ε * (z.1 0 + ‖z.2 - z.1‖) ∨ 1 < ε)} := by
    rw [ofPred_and, ofPred_or]
    refine (hU.preimage ?_).inter ((isOpen_lt ?_ ?_).union isOpen_const) <;> fun_prop
  convert hf.isOpen_inter_preimage hsrc hS using 1
  ext p
  simp [baseRegion, φ, and_assoc]

/-- The model coordinates send the nearby pairs of the region into the model domain. -/
theorem mapsTo_nearbyModel : MapsTo (nearbyModel (n := n))
    (regionDomain P (baseRegion P x₀ U ε) x₀) (modelSet (U ∩ range (𝓡∂ (n + 1))) ε) := by
  intro c hc
  obtain ⟨hcd, -, -, hbase, hε⟩ := hc
  obtain ⟨ht, hr, hw, hp, hq, hor, h1, h2⟩ := hcd
  have hden := nearbyModel_denominator_pos (c := c) ⟨ht, hr, hw, hp, hq, hor⟩
  have hrW : 0 ≤ c.2.2.2.1 * ‖c.2.2.2.2‖ := mul_nonneg hr (norm_nonneg _)
  have hκ : c.2.2.2.1 * ‖c.2.2.2.2‖ / (c.2.2.1 0 + c.2.2.2.1 * ‖c.2.2.2.2‖) ≤ 1 := by
    rw [div_le_one hden]; linarith
  have hn : ‖(nearbyPairMap c).2 - (nearbyPairMap c).1‖ =
      c.2.1 * (c.2.2.2.1 * ‖c.2.2.2.2‖) := by
    rw [show (nearbyPairMap c).2 - (nearbyPairMap c).1 = (c.2.1 * c.2.2.2.1) • c.2.2.2.2 by
      rw [nearbyPairMap_eq]; simp only [smul_add, smul_smul]; abel, norm_smul,
      Real.norm_of_nonneg (mul_nonneg ht hr), mul_assoc]
  have h0 : (nearbyPairMap c).1 0 = c.2.1 * c.2.2.1 0 := by
    rw [nearbyPairMap_eq]
    simp [horizontalLift_apply_zero]
  simp only [nearbyPoints, (extChartAt (𝓡∂ (n + 1)) x₀).right_inv h1,
    (extChartAt (𝓡∂ (n + 1)) x₀).right_inv h2, hn, h0] at hbase hε
  refine ⟨⟨?_, ?_⟩, div_nonneg hrW hden.le, hκ, ?_, by simpa [nearbyModel] using hw, ?_⟩
  · show horizontalLift n c.1 + c.2.1 • c.2.2.1 + _ ∈ U
    simpa [nearbyPairMap_eq] using hbase
  · rw [range_modelWithCornersEuclideanHalfSpace]
    show 0 ≤ (horizontalLift n c.1 + c.2.1 • c.2.2.1 +
      (c.2.1 * (c.2.2.2.1 * ‖c.2.2.2.2‖)) • normalVector n) 0
    simp [horizontalLift_apply_zero]
    positivity
  · show c.2.2.2.1 * ‖c.2.2.2.2‖ / (c.2.2.1 0 + c.2.2.2.1 * ‖c.2.2.2.2‖) < ε
    rcases hε with h | h
    · rw [div_lt_iff₀ hden]
      rw [← mul_add, mul_left_comm ε] at h
      exact lt_of_mul_lt_mul_left h ht
    · linarith
  · show 0 ≤ (1 - _) * ‖NormedSpace.normalize c.2.2.2.2‖ +
      _ * NormedSpace.normalize c.2.2.2.2 0
    have hq' : 0 ≤ c.2.2.1 0 + c.2.2.2.1 * c.2.2.2.2 0 := by simpa using hq
    have hW : 0 < ‖c.2.2.2.2‖ := norm_pos_iff.2 hw
    simp only [nearbyModel]
    rw [NormedSpace.norm_normalize hw, normalize_apply_zero,
      show (1 - c.2.2.2.1 * ‖c.2.2.2.2‖ / (c.2.2.1 0 + c.2.2.2.1 * ‖c.2.2.2.2‖)) * 1 +
          c.2.2.2.1 * ‖c.2.2.2.2‖ / (c.2.2.1 0 + c.2.2.2.1 * ‖c.2.2.2.2‖) *
            (‖c.2.2.2.2‖⁻¹ * c.2.2.2.2 0) =
        (c.2.2.1 0 + c.2.2.2.1 * c.2.2.2.2 0) /
          (c.2.2.1 0 + c.2.2.2.1 * ‖c.2.2.2.2‖) by field_simp; ring]
    exact div_nonneg hq' hden.le

/-- Distinct points of the region have coordinates in the model domain, where they are smooth. -/
theorem pairModel_chart_mem {p : P.M × P.M} (hp : p ∈ baseRegion P x₀ U ε) (hne : p.1 ≠ p.2) :
    pairModel (extChartAt (𝓡∂ (n + 1)) x₀ p.1, extChartAt (𝓡∂ (n + 1)) x₀ p.2) ∈
      modelSet (U ∩ range (𝓡∂ (n + 1))) ε ∧
    0 < extChartAt (𝓡∂ (n + 1)) x₀ p.1 0 +
      ‖extChartAt (𝓡∂ (n + 1)) x₀ p.2 - extChartAt (𝓡∂ (n + 1)) x₀ p.1‖ ∧
    extChartAt (𝓡∂ (n + 1)) x₀ p.1 ≠ extChartAt (𝓡∂ (n + 1)) x₀ p.2 := by
  obtain ⟨hs1, hs2, hbase, hε⟩ := hp
  set φ := extChartAt (𝓡∂ (n + 1)) x₀
  have hX : ∀ x ∈ φ.source, 0 ≤ φ x 0 := fun x hx => by
    have := extChartAt_target_subset_range x₀ (φ.map_source hx)
    rwa [range_modelWithCornersEuclideanHalfSpace] at this
  have hne' : φ p.1 ≠ φ p.2 := fun h => hne (φ.injOn hs1 hs2 h)
  set X := φ p.1
  set Y := φ p.2
  have hN : 0 < ‖Y - X‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne'))
  have hX0 : 0 ≤ X 0 := hX _ hs1
  have hY0 : 0 ≤ Y 0 := hX _ hs2
  have hden : 0 < X 0 + ‖Y - X‖ := by linarith
  refine ⟨⟨⟨hbase, ?_⟩, div_nonneg hN.le hden.le, (div_le_one hden).2 (by linarith), ?_, ?_, ?_⟩,
    hden, hne'⟩
  · rw [range_modelWithCornersEuclideanHalfSpace]
    show 0 ≤ (X + ‖Y - X‖ • normalVector n) 0
    simp
    linarith
  · show ‖Y - X‖ / (X 0 + ‖Y - X‖) < ε
    rcases hε with h | h
    · rwa [div_lt_iff₀ hden]
    · exact lt_of_le_of_lt ((div_le_one hden).2 (by linarith)) h
  · simpa [pairModel] using sub_ne_zero.2 (Ne.symm hne')
  · show 0 ≤ (1 - ‖Y - X‖ / (X 0 + ‖Y - X‖)) * ‖NormedSpace.normalize (Y - X)‖ +
      ‖Y - X‖ / (X 0 + ‖Y - X‖) * NormedSpace.normalize (Y - X) 0
    rw [NormedSpace.norm_normalize (sub_ne_zero.2 (Ne.symm hne')), normalize_apply_zero,
      show (Y - X) 0 = Y 0 - X 0 from rfl,
      show (1 - ‖Y - X‖ / (X 0 + ‖Y - X‖)) * 1 +
          ‖Y - X‖ / (X 0 + ‖Y - X‖) * (‖Y - X‖⁻¹ * (Y 0 - X 0)) =
        Y 0 / (X 0 + ‖Y - X‖) by field_simp; ring]
    exact div_nonneg hY0 hden.le

variable {G : ModelPoint n → ModelPoint n [⋀^Fin q]→L[ℝ] ℝ}

/-- The pairs of the chart near coordinates of a pair of the region are in the region. -/
theorem eventually_symm_mem_baseRegion (hU : IsOpen U) {p : P.M × P.M}
    (hp : p ∈ baseRegion P x₀ U ε) (hne : p.1 ≠ p.2) :
    ∀ᶠ z in 𝓝[range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))]
        extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) p,
      z ∈ (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀)).target ∧
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀)).symm z ∈
        baseRegion P x₀ U ε ∩ {z | z.1 ≠ z.2} := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set e := extChartAt II (x₀, x₀)
  have hps : p ∈ e.source := by
    rw [show e = extChartAt II (x₀, x₀) from rfl, extChartAt_prod]
    exact baseRegion_subset_source p hp
  have ht := extChartAt_target_mem_nhdsWithin' (I := II) hps
  refine Filter.Eventually.and (eventually_of_mem ht fun _ h => h) ?_
  have hc : ContinuousWithinAt e.symm (range II) (e p) :=
    (continuousOn_extChartAt_symm (x₀, x₀) _ (e.map_source hps)).mono_of_mem_nhdsWithin ht
  exact hc.tendsto.eventually (by
    rw [e.left_inv hps]
    exact ((isOpen_baseRegion hU).inter isClosed_diagonal.isOpen_compl).mem_nhds ⟨hp, hne⟩)

/-- The pulled back model form is smooth at the coordinates of distinct points of the region. -/
theorem contDiffWithinAt_pullForm_pairModel (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G (modelSet (U ∩ range (𝓡∂ (n + 1))) ε)) {p : P.M × P.M}
    (hp : p ∈ baseRegion P x₀ U ε) (hne : p.1 ≠ p.2) :
    ContDiffWithinAt ℝ ∞ (pullForm pairModel G) (range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))))
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) p) := by
  obtain ⟨hmem, hden, hne'⟩ := pairModel_chart_mem hp hne
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set φ := extChartAt (𝓡∂ (n + 1)) x₀
  set z : Coord n × Coord n := extChartAt II (x₀, x₀) p
  have hz : z = (φ p.1, φ p.2) := by
    rw [show z = extChartAt II (x₀, x₀) p from rfl, extChartAt_prod]
    rfl
  set S : Set (Coord n × Coord n) := range II ∩
    {z | z ∈ (extChartAt II (x₀, x₀)).target ∧
      (extChartAt II (x₀, x₀)).symm z ∈ baseRegion P x₀ U ε ∩ {z | z.1 ≠ z.2}}
  refine ContDiffWithinAt.mono_of_mem_nhdsWithin (s := S) ?_
    (inter_mem self_mem_nhdsWithin (eventually_symm_mem_baseRegion hU hp hne))
  refine contDiffWithinAt_pullForm (T := modelSet (U ∩ range (𝓡∂ (n + 1))) ε)
    (contDiffAt_pairModel (by rw [hz]; exact hne') (by rw [hz]; exact hden.ne'))
    (hG _ (by rw [hz]; exact hmem)) ?_
  rintro w ⟨-, hwt, hwO, hwne⟩
  rw [extChartAt_prod] at hwt hwO hwne
  have h := (pairModel_chart_mem hwO hwne).1
  simp only [PartialEquiv.prod_symm, PartialEquiv.prod_coe] at h
  rwa [φ.right_inv hwt.1, φ.right_inv hwt.2] at h

/-- **The form with a smooth model form is smooth on the blown-up pairs.** -/
theorem isSmoothOnTwoPointsIn_pairFormOfModel (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G (modelSet (U ∩ range (𝓡∂ (n + 1))) ε)) :
    IsSmoothOnTwoPointsIn P (baseRegion P x₀ U ε) (pairFormOfModel P x₀ G) := by
  refine isSmoothOnTwoPointsIn_of_chart (x₀ := x₀) (isOpen_baseRegion hU)
    baseRegion_subset_source (fun p hp => ?_) (F := pullForm nearbyModel G) ?_ ?_
  · refine Manifold.LocalCohomology.contDiffWithinAt_chartForm ?_
      (contDiffWithinAt_pullForm_pairModel hU hG hp.1 hp.2)
    rw [extChartAt_prod]
    exact baseRegion_subset_source p hp.1
  · intro c hc
    exact contDiffWithinAt_pullForm
      (contDiffAt_nearbyModel ⟨hc.1.1, hc.1.2.1, hc.1.2.2.1, hc.1.2.2.2.1, hc.1.2.2.2.2.1,
        hc.1.2.2.2.2.2.1⟩) (hG _ (mapsTo_nearbyModel hc)) mapsTo_nearbyModel
  · intro c hc ht hr
    rw [nearbyReading, pairFormOfModel,
      Manifold.LocalCohomology.formInChartB_chartForm _ _ (nearbyPairMap_mem_target hc.1)]
    have hev : nearbyModel (n := n) =ᶠ[𝓝 c] pairModel ∘ nearbyPairMap := by
      filter_upwards [(isOpen_lt continuous_const
        (continuous_snd.fst : Continuous fun d : NearbyPair n => d.2.1)).mem_nhds ht,
        (isOpen_lt continuous_const
          (continuous_snd.snd.snd.fst : Continuous fun d : NearbyPair n => d.2.2.2.1)).mem_nhds hr]
        with d h1 h2
      exact (pairModel_nearbyPairMap h1 h2).symm
    have hsub : (nearbyPairMap c).2 - (nearbyPairMap c).1 =
        (c.2.1 * c.2.2.2.1) • c.2.2.2.2 := by
      rw [nearbyPairMap_eq]
      simp only [smul_add, smul_smul]
      abel
    have hne : (nearbyPairMap c).1 ≠ (nearbyPairMap c).2 := fun h => by
      rw [h, sub_self] at hsub
      exact hc.1.2.2.1 ((smul_eq_zero.1 hsub.symm).resolve_left (mul_pos ht hr).ne')
    rw [pullForm_congr G hev, ← pullForm_comp G ?_
      (contDiff_nearbyPairMap.differentiable (by simp) c)]
    · rfl
    refine (contDiffAt_pairModel hne ?_).differentiableAt (by simp)
    rw [hsub, norm_smul, Real.norm_of_nonneg (mul_pos ht hr).le]
    have h0 : (nearbyPairMap c).1 0 = c.2.1 * c.2.2.1 0 := by
      rw [nearbyPairMap_eq]
      simp [horizontalLift_apply_zero]
    rw [h0, mul_assoc, ← mul_add]
    exact (mul_pos ht (nearbyModel_denominator_pos ⟨hc.1.1, hc.1.2.1, hc.1.2.2.1, hc.1.2.2.2.1,
      hc.1.2.2.2.2.1, hc.1.2.2.2.2.2.1⟩)).ne'

/-- The coordinates of a pair of interior points of the region are interior in the model
domain. -/
theorem pairModel_chart_mem_interior (hU : IsOpen U) {p : P.M × P.M}
    (hp : p ∈ baseRegion P x₀ U ε) (hne : p.1 ≠ p.2)
    (h1 : 0 < extChartAt (𝓡∂ (n + 1)) x₀ p.1 0) (h2 : 0 < extChartAt (𝓡∂ (n + 1)) x₀ p.2 0) :
    pairModel (extChartAt (𝓡∂ (n + 1)) x₀ p.1, extChartAt (𝓡∂ (n + 1)) x₀ p.2) ∈
      interior (modelSet (U ∩ range (𝓡∂ (n + 1))) ε) := by
  obtain ⟨⟨⟨hbU, -⟩, -, -, hε, hu, -⟩, hden, hne'⟩ := pairModel_chart_mem hp hne
  set X := extChartAt (𝓡∂ (n + 1)) x₀ p.1
  set Y := extChartAt (𝓡∂ (n + 1)) x₀ p.2
  have hN : 0 < ‖Y - X‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne'))
  refine mem_interior.2 ⟨{c | c.1.1 ∈ U ∧ 0 < c.1.1 0 ∧ 0 < c.1.2 ∧ c.1.2 < 1 ∧ c.1.2 < ε ∧
    c.2 ≠ 0 ∧ 0 < (1 - c.1.2) * ‖c.2‖ + c.1.2 * c.2 0}, ?_, ?_, hbU, ?_, div_pos hN hden, ?_,
    hε, hu, ?_⟩
  · rintro c ⟨a1, a2, a3, a4, a5, a6, a7⟩
    refine ⟨⟨a1, ?_⟩, a3.le, a4.le, a5, a6, a7.le⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact a2.le
  · have hb : Continuous fun c : ModelPoint n => c.1.1 := continuous_fst.fst
    have hk : Continuous fun c : ModelPoint n => c.1.2 := continuous_fst.snd
    have hb0 : Continuous fun c : ModelPoint n => c.1.1 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.comp hb
    have hu0 : Continuous fun c : ModelPoint n => c.2 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.comp continuous_snd
    exact (hU.preimage hb).inter ((isOpen_lt continuous_const hb0).inter
      ((isOpen_lt continuous_const hk).inter ((isOpen_lt hk continuous_const).inter
        ((isOpen_lt hk continuous_const).inter ((isOpen_ne_fun continuous_snd continuous_const).inter
          (isOpen_lt continuous_const (((continuous_const.sub hk).mul continuous_snd.norm).add
            (hk.mul hu0))))))))
  · show 0 < (X + ‖Y - X‖ • normalVector n) 0
    simp
    linarith
  · exact (div_lt_one hden).2 (by linarith)
  · show 0 < (1 - ‖Y - X‖ / (X 0 + ‖Y - X‖)) * ‖NormedSpace.normalize (Y - X)‖ +
      ‖Y - X‖ / (X 0 + ‖Y - X‖) * NormedSpace.normalize (Y - X) 0
    rw [NormedSpace.norm_normalize (sub_ne_zero.2 (Ne.symm hne')), normalize_apply_zero,
      show (Y - X) 0 = Y 0 - X 0 from rfl,
      show (1 - ‖Y - X‖ / (X 0 + ‖Y - X‖)) * 1 +
          ‖Y - X‖ / (X 0 + ‖Y - X‖) * (‖Y - X‖⁻¹ * (Y 0 - X 0)) =
        Y 0 / (X 0 + ‖Y - X‖) by field_simp; ring]
    exact div_pos h2 hden

/-- A pair of points with positive heights is inside the range of the product model. -/
theorem range_prod_mem_nhds {z : Coord n × Coord n} (h1 : 0 < z.1 0) (h2 : 0 < z.2 0) :
    range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∈ 𝓝 z := by
  have hint : ∀ a : Coord n, 0 < a 0 → range (𝓡∂ (n + 1)) ∈ 𝓝 a := fun a ha =>
    mem_interior_iff_mem_nhds.1 (by
      rw [interior_range_modelWithCornersEuclideanHalfSpace]
      exact ha)
  rw [ModelWithCorners.range_prod]
  exact prod_mem_nhds (hint _ h1) (hint _ h2)

/-- **The derivative at pairs of interior points.** -/
theorem extDeriv_pairFormOfModel (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G (modelSet (U ∩ range (𝓡∂ (n + 1))) ε)) {p : P.M × P.M}
    (hp : p ∈ baseRegion P x₀ U ε) (hne : p.1 ≠ p.2)
    (h1 : 0 < extChartAt (𝓡∂ (n + 1)) x₀ p.1 0) (h2 : 0 < extChartAt (𝓡∂ (n + 1)) x₀ p.2 0) :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (pairFormOfModel P x₀ G) p =
      pairFormOfModel P x₀ (extDeriv G) p := by
  obtain ⟨-, hden, hne'⟩ := pairModel_chart_mem hp hne
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  have hps : p ∈ (extChartAt II (x₀, x₀)).source := by
    rw [extChartAt_prod]
    exact baseRegion_subset_source p hp
  rw [pairFormOfModel, Manifold.LocalCohomology.extDeriv_chartForm hps
    (contDiffWithinAt_pullForm_pairModel hU hG hp hne)]
  have hz : extChartAt II (x₀, x₀) p =
      (extChartAt (𝓡∂ (n + 1)) x₀ p.1, extChartAt (𝓡∂ (n + 1)) x₀ p.2) := by
    rw [extChartAt_prod]
    rfl
  have hnb := range_prod_mem_nhds (n := n) (z := extChartAt II (x₀, x₀) p)
    (by rw [hz]; exact h1) (by rw [hz]; exact h2)
  have hGd : DifferentiableAt ℝ G (pairModel (extChartAt II (x₀, x₀) p)) := by
    rw [hz]
    exact ((hG.differentiableOn (by simp)).differentiableAt
      (mem_interior_iff_mem_nhds.1 (pairModel_chart_mem_interior hU hp hne h1 h2)))
  have hd : extDerivWithin (pullForm pairModel G) (range II) (extChartAt II (x₀, x₀) p) =
      pullForm pairModel (extDeriv G) (extChartAt II (x₀, x₀) p) := by
    rw [extDerivWithin, fderivWithin_of_mem_nhds hnb, ← extDeriv]
    exact extDeriv_pullForm (contDiffAt_pairModel (by rw [hz]; exact hne')
      (by rw [hz]; exact hden.ne')) hGd
  rw [pairFormOfModel, Manifold.LocalCohomology.chartForm, Manifold.LocalCohomology.chartForm, hd]

/-- **The model form of a form smooth on the blown-up pairs.** -/
theorem exists_modelReading
    (hfit : ∀ c ∈ modelSet (U ∩ range (𝓡∂ (n + 1))) ε,
      (modelPair c).1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target ∧
      (modelPair c).2 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    (hε : 1 < ε ∨ ∀ b ∈ U ∩ range (𝓡∂ (n + 1)), 0 < b 0) {O : Set (P.M × P.M)}
    (hO : baseRegion P x₀ U ε ⊆ O) {δ : P.PairForm q} (hδ : IsSmoothOnTwoPointsIn P O δ) :
    ∃ G : ModelPoint n → ModelPoint n [⋀^Fin q]→L[ℝ] ℝ,
      ContDiffOn ℝ ∞ G (modelSet (U ∩ range (𝓡∂ (n + 1))) ε) ∧
      (∀ c ∈ modelSet (U ∩ range (𝓡∂ (n + 1))) ε,
        G c = pullForm (fun c : ModelPoint n => (c.1, NormedSpace.normalize c.2)) G c) ∧
      ∀ c ∈ modelSet (U ∩ range (𝓡∂ (n + 1))) ε, 0 < c.1.1 0 → 0 < c.1.2 →
        G c = pullForm modelPair (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (x₀, x₀) δ) c := by
  obtain ⟨F, hF, hFe⟩ := hδ.2 x₀
  set φ := extChartAt (𝓡∂ (n + 1)) x₀
  have hmaps : MapsTo (toNearby (n := n)) (modelSet (U ∩ range (𝓡∂ (n + 1))) ε)
      (regionDomain P O x₀) := by
    intro c hc
    obtain ⟨hbU, hbr⟩ := hc.1
    obtain ⟨-, hκ0, hκ1, hκε, hu, hq⟩ := hc
    obtain ⟨hT1, hT2⟩ := hfit c ⟨⟨hbU, hbr⟩, hκ0, hκ1, hκε, hu, hq⟩
    have hb0 : 0 ≤ c.1.1 0 := by
      rw [range_modelWithCornersEuclideanHalfSpace] at hbr
      exact hbr
    have hn := NormedSpace.norm_normalize hu
    have hw : NormedSpace.normalize c.2 ≠ 0 := fun h => by rw [h, norm_zero] at hn; linarith
    have hp : ((1 - c.1.2) • normalVector n : Coord n) 0 = 1 - c.1.2 := by simp
    have hq' : 0 ≤ ((1 - c.1.2) • normalVector n + c.1.2 • NormedSpace.normalize c.2 : Coord n) 0 := by
      rw [show ((1 - c.1.2) • normalVector n + c.1.2 • NormedSpace.normalize c.2 : Coord n) 0 =
          1 - c.1.2 + c.1.2 * (‖c.2‖⁻¹ * c.2 0) by simp [normalize_apply_zero],
        show 1 - c.1.2 + c.1.2 * (‖c.2‖⁻¹ * c.2 0) =
          ((1 - c.1.2) * ‖c.2‖ + c.1.2 * c.2 0) / ‖c.2‖ by
            have := norm_pos_iff.2 hu
            field_simp]
      exact div_nonneg hq (norm_nonneg _)
    have hor : 0 < ((1 - c.1.2) • normalVector n : Coord n) 0 ∨ 0 < c.1.2 := by
      rw [hp]
      rcases eq_or_lt_of_le hκ0 with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr h
    refine ⟨⟨hb0, hκ0, hw, le_of_le_of_eq (by linarith) hp.symm, hq', hor, ?_, ?_⟩, hO ?_⟩
    · rw [nearbyPairMap_toNearby]; exact hT1
    · rw [nearbyPairMap_toNearby]; exact hT2
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [nearbyPoints, nearbyPairMap_toNearby]
      exact φ.map_target hT1
    · simp only [nearbyPoints, nearbyPairMap_toNearby]
      exact φ.map_target hT2
    all_goals
      simp only [nearbyPoints, nearbyPairMap_toNearby]
      rw [φ.right_inv hT1, φ.right_inv hT2]
      have hz : (modelPair c).2 - (modelPair c).1 =
          (c.1.1 0 * c.1.2) • NormedSpace.normalize c.2 := by simp [modelPair]
      have hN : ‖(modelPair c).2 - (modelPair c).1‖ = c.1.1 0 * c.1.2 := by
        rw [hz, norm_smul, hn, mul_one, Real.norm_of_nonneg (mul_nonneg hb0 hκ0)]
      rw [hN]
    · simpa [modelPair] using hbU
    · rcases hε with h | h
      · exact Or.inr h
      · left
        rw [show (modelPair c).1 0 + c.1.1 0 * c.1.2 = c.1.1 0 by simp [modelPair], mul_comm ε]
        exact mul_lt_mul_of_pos_left hκε (h _ ⟨hbU, hbr⟩)
  refine ⟨pullForm toNearby F, fun c hc => ?_, fun c hc => ?_, fun c hc hb hκ => ?_⟩
  · exact contDiffWithinAt_pullForm (contDiffAt_toNearby hc.2.2.2.2.1) (hF _ (hmaps hc)) hmaps
  · have hu : c.2 ≠ 0 := hc.2.2.2.2.1
    have hσ : ContDiffAt ℝ ∞ (fun c : ModelPoint n => (c.1, NormedSpace.normalize c.2)) c :=
      contDiffAt_fst.prodMk
        ((PuncturedSpaceForms.contDiffAt_normalize hu).comp c contDiffAt_snd)
    have hcomp : (toNearby (n := n)) ∘ (fun c : ModelPoint n => (c.1, NormedSpace.normalize c.2)) =
        toNearby := by
      funext c
      simp [toNearby]
    rw [pullForm_comp (f := fun c : ModelPoint n => (c.1, NormedSpace.normalize c.2))
      (g := toNearby) F ((contDiffAt_toNearby (c := ((c.1, NormedSpace.normalize c.2)))
      (by simpa using hu)).differentiableAt (by simp)) (hσ.differentiableAt (by simp)), hcomp]
  · have hu : c.2 ≠ 0 := hc.2.2.2.2.1
    rw [pullForm_congr_form toNearby (H' := pullForm nearbyPairMap
      (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) δ))
      (hFe _ (hmaps hc) hb hκ), pullForm_comp _ (contDiff_nearbyPairMap.differentiable (by simp) _)
        ((contDiffAt_toNearby hu).differentiableAt (by simp))]
    rw [show nearbyPairMap ∘ toNearby (n := n) = modelPair from funext nearbyPairMap_toNearby]

/-- **Forms which agree at pairs of interior points** agree at all distinct pairs of the region. -/
theorem eq_of_eq_at_interior (hU : IsOpen U) {η η' : P.PairForm q}
    (hη : Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (baseRegion P x₀ U ε ∩ {z | z.1 ≠ z.2}) η)
    (hη' : Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (baseRegion P x₀ U ε ∩ {z | z.1 ≠ z.2}) η')
    (h : ∀ p ∈ baseRegion P x₀ U ε, p.1 ≠ p.2 → 0 < extChartAt (𝓡∂ (n + 1)) x₀ p.1 0 →
      0 < extChartAt (𝓡∂ (n + 1)) x₀ p.2 0 → η p = η' p)
    {p : P.M × P.M} (hp : p ∈ baseRegion P x₀ U ε) (hne : p.1 ≠ p.2) : η p = η' p := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set e := extChartAt II (x₀, x₀)
  have hps : p ∈ e.source := by
    rw [show e = extChartAt II (x₀, x₀) from rfl, extChartAt_prod]
    exact baseRegion_subset_source p hp
  have hsmooth : ∀ θ : P.PairForm q,
      Manifold.IsSmoothFormOn II (baseRegion P x₀ U ε ∩ {z | z.1 ≠ z.2}) θ →
      ContinuousWithinAt (Manifold.formInChartB II (x₀, x₀) θ) (range II) (e p) := fun θ hθ =>
    (Manifold.contDiffWithinAt_formInChart (x₀, x₀) (e.map_source hps)
      (by rw [e.left_inv hps]; exact hθ p ⟨hp, hne⟩)).continuousWithinAt
  set z := e p
  have hzr : z ∈ range II := extChartAt_target_subset_range _ (e.map_source hps)
  rw [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace] at hzr
  -- approach from inside
  set γ : ℝ → Coord n × Coord n := fun s =>
    (z.1 + s • normalVector n, z.2 + s • normalVector n)
  have hγpos : ∀ s : ℝ, 0 < s → 0 < (γ s).1 0 ∧ 0 < (γ s).2 0 := fun s hs => by
    have a1 : 0 ≤ z.1 0 := hzr.1
    have a2 : 0 ≤ z.2 0 := hzr.2
    constructor <;> simp [γ] <;> linarith
  have hγ : Tendsto γ (𝓝[>] 0) (𝓝[range II] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_of_mem self_mem_nhdsWithin fun s hs => ?_⟩
    · have : Continuous γ := by fun_prop
      have := this.tendsto 0
      simp only [γ, zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · exact mem_of_mem_nhds (range_prod_mem_nhds (hγpos s hs).1 (hγpos s hs).2)
  have hkey : ∀ᶠ s in 𝓝[>] (0 : ℝ), Manifold.formInChartB II (x₀, x₀) η (γ s) =
      Manifold.formInChartB II (x₀, x₀) η' (γ s) := by
    filter_upwards [hγ.eventually (eventually_symm_mem_baseRegion hU hp hne),
      self_mem_nhdsWithin] with s hs hspos
    obtain ⟨ht, hsO, hsne⟩ := hs
    have hpos := hγpos s hspos
    simp only [Manifold.formInChartB]
    rw [h _ hsO hsne ?_ ?_]
    all_goals
      rw [extChartAt_prod] at ht ⊢
      simp only [PartialEquiv.prod_symm, PartialEquiv.prod_coe]
    · rw [(extChartAt (𝓡∂ (n + 1)) x₀).right_inv ht.1]; exact hpos.1
    · rw [(extChartAt (𝓡∂ (n + 1)) x₀).right_inv ht.2]; exact hpos.2
  have heq : Manifold.formInChartB II (x₀, x₀) η z = Manifold.formInChartB II (x₀, x₀) η' z :=
    tendsto_nhds_unique (((hsmooth η hη).tendsto.comp hγ).congr' hkey)
      ((hsmooth η' hη').tendsto.comp hγ)
  rw [← Manifold.LocalCohomology.chartForm_formInChartB (x₀, x₀) η hps,
    ← Manifold.LocalCohomology.chartForm_formInChartB (x₀, x₀) η' hps]
  simp only [Manifold.LocalCohomology.chartForm]
  rw [show extChartAt II (x₀, x₀) p = z from rfl, heq]

end BVBFV
