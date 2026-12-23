/-
Square integrable products of powers of the distance to a link and of the normal coordinate.
-/
import Canon.Gauge.NahmPole.Knot.WeightedSpaces.Sanity
import Canon.Lemmas.FurtherTheory.NahmPole.KnotDistance
import Canon.Lemmas.FurtherTheory.NahmPole.StraightChart
import Canon.Lemmas.Gauge.NahmPole.Refine.Bounds
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.KernelTransfer
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Global.LogWeight
import Canon.FurtherNotions.NahmPole.KnotKernelElement.Witnesses.AxisWeights

/-!
# Weights along a link

On a compact four-manifold with a link in its boundary a power `R^a` of the distance to the link
times a power `y^b` is square integrable in all charts of an atlas for certain exponents only.

## Main results

* `KapustinWitten.LinkWeights.memLp_weight_iff`: these exponents.
* `KapustinWitten.LinkWeights.memLp_smul_dxZero_iff`: the same for the form `dx⁰` of a ball.
-/

open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten.LinkWeights

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {𝒰 : Atlas P o} {k : ℕ} {K : Fin k → Set W} {ρ : W → ℝ} {a b : ℝ}

/-- The function `R^a y^b` in the coordinates of a chart. -/
def weight (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (ρ : W → ℝ) (a b : ℝ) (z : Coord) :
    ℝ :=
  ρ (param φ z) ^ a * z 3 ^ b

theorem continuousOn_weight (hρ : IsKnotDistance K ρ) (c : Fin 𝒰.size) :
    ContinuousOn (weight (𝒰.chart c) ρ a b) (𝒰.region c) :=
  (WeightedSpacesSanity.continuousOn_radialPower hρ a c).mul
    ((continuous_apply 3).continuousOn.rpow_const fun _ hz => .inl (ne_of_gt hz.2))

omit [IsManifold (𝓡∂ 4) ∞ W] in
theorem weight_nonneg (hρ : IsKnotDistance K ρ) {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    {z : Coord} (hz : 0 < z 3) : 0 ≤ weight φ ρ a b z :=
  mul_nonneg (Real.rpow_nonneg (hρ.2.1 _) _) (Real.rpow_nonneg hz.le _)

/-- The normal coordinate of a chart is at most a multiple of the distance to the link. -/
theorem exists_le_distance (hρ : IsKnotDistance K ρ) (c : Fin 𝒰.size) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ 𝒰.region c, z 3 ≤ B * ρ (param (𝒰.chart c) z) := by
  set φ := 𝒰.chart c
  have hφ := (𝒰.isOrientedChart c).1
  have hL : IsCompact (coords φ '' closure (𝒰.core c)) :=
    (𝒰.isCompact_closure_core c).image_of_continuousOn
      ((contMDiffOn_coords hφ).continuousOn.mono (𝒰.closure_core_subset c))
  have hLd : coords φ '' closure (𝒰.core c) ⊆ domain φ := by
    rintro _ ⟨x, hx, rfl⟩
    exact coords_mem_domain (𝒰.closure_core_subset c hx)
  obtain ⟨B, hB, h⟩ := hL.induction_on
    (p := fun S => ∃ B : ℝ, 0 < B ∧ ∀ z ∈ S, z 3 ≤ B * ρ (param φ z))
    ⟨1, one_pos, fun z hz => hz.elim⟩
    (fun s t hst ⟨B, hB, h⟩ => ⟨B, hB, fun z hz => h z (hst hz)⟩)
    (fun s t ⟨B, hB, h⟩ ⟨B', hB', h'⟩ => ⟨B + B', by positivity, fun z hz => by
      have a := hρ.2.1 (param φ z)
      rcases hz with hz | hz
      · nlinarith [h z hz]
      · nlinarith [h' z hz]⟩)
    fun q hq => by
      have hqd := hLd hq
      have hsub := nhdsWithin_mono q hLd
      by_cases h0 : ρ (param φ q) = 0
      · obtain ⟨B, hB, hev⟩ := exists_le_knotDistance hρ hφ hqd h0 (h := fun z => z 3)
          (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn fun z hz hz0 => by
            by_contra hne
            exact (hρ.pos_of_mem_domain hφ hz
              (lt_of_le_of_ne (nonneg_of_mem_domain hz) (Ne.symm hne))).ne' hz0
        exact ⟨_, hsub hev, B + 1, by linarith, fun z hz => (le_abs_self _).trans
          (le_trans hz (by nlinarith [hρ.2.1 (param φ z)]))⟩
      · have hp : 0 < ρ (param φ q) := (hρ.2.1 _).lt_of_ne (Ne.symm h0)
        have h1 : ContinuousWithinAt (fun z => ρ (param φ z)) (domain φ) q :=
          hρ.1.continuousAt.comp_continuousWithinAt ((contMDiffOn_param hφ).continuousOn q hqd)
        have h2 : ContinuousWithinAt (fun z : Coord => z 3) (domain φ) q :=
          (continuous_apply 3).continuousWithinAt
        refine ⟨_, hsub ((h1.eventually (lt_mem_nhds (half_lt_self hp))).and
          (h2.eventually (gt_mem_nhds (lt_add_one (q 3))))), (q 3 + 1) / (ρ (param φ q) / 2),
          div_pos (by linarith [nonneg_of_mem_domain hqd]) (half_pos hp), fun z hz => ?_⟩
        rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos hp)]
        exact mul_le_mul hz.2.le hz.1.le (half_pos hp).le
          (by linarith [nonneg_of_mem_domain hqd])
  exact ⟨B, hB, fun z hz => h z ⟨param φ z, subset_closure hz.1.2, coords_param hz.1.1⟩⟩

/-- Square integrability in one chart passes to the part of another that lies over it. -/
theorem memLp_overlap (hρ : IsKnotDistance K ρ) (c d : Fin 𝒰.size)
    (h : MemLp (weight (𝒰.chart d) ρ a b) 2 (volume.restrict (𝒰.region d))) :
    MemLp (weight (𝒰.chart c) ρ a b) 2 (volume.restrict (𝒰.overlap c d)) := by
  obtain ⟨M, -, hM⟩ := 𝒰.exists_setIntegral_comp_change_le (V := ℝ) c d
  obtain ⟨lo, hi, ε, hlo, hle, -, hb⟩ := 𝒰.exists_bound_ratio c d
  have hm := (𝒰.isOpen_overlap c d).measurableSet
  refine ((hM _ h).1.const_mul (max (hi⁻¹ ^ b) (lo⁻¹ ^ b))).mono
    (((continuousOn_weight hρ c).mono inter_subset_left).aestronglyMeasurable hm) ?_
  filter_upwards [ae_restrict_mem hm] with z hz
  obtain ⟨⟨h1, h2⟩, -, -⟩ := hb z hz
  have hy : 0 < z 3 := hz.1.2
  have hp : param (𝒰.chart d) (𝒰.change c d z) = param (𝒰.chart c) z := 𝒰.param_change hz
  have hy' : 0 < 𝒰.change c d z 3 := by
    have := hlo.trans_le h1
    rwa [lt_div_iff₀ hy, zero_mul] at this
  have hz3 : z 3 ^ b ≤ max (hi⁻¹ ^ b) (lo⁻¹ ^ b) * 𝒰.change c d z 3 ^ b := by
    refine WeightedSpacesSanity.rpow_le_mul_rpow (inv_pos.2 (hlo.trans_le hle)) hy' ?_ ?_ b
    · rw [inv_mul_le_iff₀ (hlo.trans_le hle)]
      rwa [div_le_iff₀ hy] at h2
    · rw [← div_eq_inv_mul, le_div_iff₀ hlo, mul_comm]
      rwa [le_div_iff₀ hy] at h1
  rw [Real.norm_of_nonneg (weight_nonneg hρ hy), Real.norm_of_nonneg (mul_nonneg
    (le_max_of_le_left (Real.rpow_nonneg (inv_nonneg.2 (hlo.trans_le hle).le) _))
      (weight_nonneg hρ hy'))]
  simp only [weight, hp]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hz3 (Real.rpow_nonneg (hρ.2.1 _) _)

/-- The points with `y > 0` of a chart over a set. -/
def regionOver (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (S : Set W) : Set Coord :=
  domain φ ∩ param φ ⁻¹' S ∩ {z | 0 < z 3}

variable {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {i : P.ι} {S : Set W}

/-- Square integrability over a small set passes from one chart to the charts of an atlas. -/
theorem memLp_of_chart (hρ : IsKnotDistance K ρ) (hφ : IsOrientedChart o φ)
    (hi : φ.source ⊆ P.baseSet i) (hS : IsOpen S) (hSc : IsCompact (closure S))
    (hSφ : closure S ⊆ φ.source) (h : MemLp (weight φ ρ a b) 2 (volume.restrict (regionOver φ S)))
    (c : Fin 𝒰.size) : MemLp (weight (𝒰.chart c) ρ a b) 2
      (volume.restrict (𝒰.region c ∩ param (𝒰.chart c) ⁻¹' S)) := by
  have h' := memLp_overlap (𝒰 := StatementNotions.addChart 𝒰 hφ hi hS hSc hSφ) (a := a) (b := b) hρ
    c.castSucc (Fin.last 𝒰.size)
  simpa [StatementNotions.addChart, Atlas.overlap, Atlas.region, regionOver] using h' (by
    simpa [StatementNotions.addChart, Atlas.region, regionOver] using h)

/-- Conversely it passes from a chart of the atlas to another chart over a part of its core. -/
theorem memLp_chart_of (hρ : IsKnotDistance K ρ) (hφ : IsOrientedChart o φ)
    (hi : φ.source ⊆ P.baseSet i) (hS : IsOpen S) (hSc : IsCompact (closure S))
    (hSφ : closure S ⊆ φ.source) {c : Fin 𝒰.size} (hSU : S ⊆ 𝒰.core c)
    (h : MemLp (weight (𝒰.chart c) ρ a b) 2 (volume.restrict (𝒰.region c))) :
    MemLp (weight φ ρ a b) 2 (volume.restrict (regionOver φ S)) := by
  have h' := memLp_overlap (𝒰 := StatementNotions.addChart 𝒰 hφ hi hS hSc hSφ) (a := a) (b := b) hρ
    (Fin.last 𝒰.size) c.castSucc
  have hs : regionOver φ S ∩ param φ ⁻¹' 𝒰.core c = regionOver φ S :=
    inter_eq_left.2 fun z hz => hSU hz.1.2
  rw [← hs]
  simpa [StatementNotions.addChart, Atlas.overlap, Atlas.region, regionOver] using h' (by
    simpa [StatementNotions.addChart, Atlas.region] using h)

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- The points of a chart over an open set are cut out of the half-space by an open set. -/
theorem exists_isOpen_regionOver (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hS : IsOpen S) :
    ∃ D, IsOpen D ∧ domain φ ∩ param φ ⁻¹' S = D ∩ {z | 0 ≤ z 3} := by
  obtain ⟨φ', -, hs, hc, hp⟩ := KnotLink.exists_restr hφ hS
  obtain ⟨D, hD, hDe⟩ := exists_isOpen_domain_eq φ'
  refine ⟨D, hD, hDe ▸ Subset.antisymm (fun z hz => ?_) fun z hz => ?_⟩
  · rw [← coords_param hz.1, ← hc]
    exact coords_mem_domain (hs ▸ ⟨param_mem_source hz.1, hz.2⟩)
  · have h := param_mem_source hz
    rw [hs, hp] at h
    refine ⟨?_, h.2⟩
    rw [← coords_param hz, hc, hp]
    exact coords_mem_domain h.1

omit [IsManifold (𝓡∂ 4) ∞ W] in
theorem isOpen_regionOver (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hS : IsOpen S) :
    IsOpen (regionOver φ S) := by
  obtain ⟨D, hD, hDe⟩ := exists_isOpen_regionOver hφ hS
  have hsub : {z : Coord | 0 < z 3} ⊆ {z | 0 ≤ z 3} := fun z hz => show 0 ≤ z 3 from le_of_lt hz
  rw [regionOver, hDe, inter_assoc, inter_eq_right.2 hsub]
  exact hD.inter (isOpen_lt continuous_const (continuous_apply 3))

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- The points over a relatively compact set lie in a half box about any point of the axis. -/
theorem exists_subset_halfBox (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hSc : IsCompact (closure S)) (hSφ : closure S ⊆ φ.source) (a₀ : ℝ) :
    ∃ r, 0 < r ∧ regionOver φ S ⊆ AxisPower.halfBox a₀ r := by
  have hbd : Bornology.IsBounded (regionOver φ S) :=
    ((hSc.image_of_continuousOn ((contMDiffOn_coords hφ).continuousOn.mono hSφ)).isBounded).subset
      fun z hz => ⟨param φ z, subset_closure hz.1.2, coords_param hz.1.1⟩
  obtain ⟨r, hr, hbig⟩ := hbd.subset_ball_lt 0 (Fin.cons a₀ 0 : Coord)
  refine ⟨r, hr, fun z hz => ?_⟩
  have hn := hbig hz
  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr] at hn
  have h0 := abs_lt.1 (hn 0)
  simp only [Pi.sub_apply, Fin.cons_zero] at h0
  refine ⟨⟨by linarith, by linarith⟩, (pi_norm_lt_iff hr).2 fun n => ?_, hz.2⟩
  simpa [Fin.tail] using hn n.succ

theorem continuousOn_weight_regionOver (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hρ : IsKnotDistance K ρ) : ContinuousOn (weight φ ρ a b) (regionOver φ S) :=
  ((hρ.1.comp_continuousOn ((contMDiffOn_param hφ).continuousOn.mono
    fun _ hz => hz.1.1)).rpow_const fun _ hz => .inl (hρ.pos_of_mem_interior
      ((param_mem_interior_iff hφ hz.1.1).2 hz.2)).ne').mul
    ((continuous_apply 3).continuousOn.rpow_const fun _ hz => .inl (ne_of_gt hz.2))

/-- **Near a point of the link** the exponents are those at an axis. -/
theorem memLp_chart_iff (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hρ : IsKnotDistance K ρ)
    (hφK : IsStraightAlong φ (⋃ j, K j)) (hS : IsOpen S) (hSc : IsCompact (closure S))
    (hSφ : closure S ⊆ φ.source) {x : W} (hx : x ∈ ⋃ j, K j) (hxS : x ∈ S) {m M : ℝ} (hm : 0 < m)
    (hM : 0 < M)
    (hb : ∀ y ∈ S, m * axisDist (coords φ y) ≤ ρ y ∧ ρ y ≤ M * axisDist (coords φ y)) :
    MemLp (weight φ ρ a b) 2 (volume.restrict (regionOver φ S)) ↔
      -(1 / 2) < b ∧ -(3 / 2) < a + b := by
  set z₀ := coords φ x
  have hxφ := hSφ (subset_closure hxS)
  have ht : Fin.tail z₀ = 0 := by
    obtain ⟨h1, h2, h3⟩ := (hφK x hxφ).1 hx
    funext j
    fin_cases j <;> simp [Fin.tail, z₀, h1, h2, h3]
  obtain ⟨D, hD, hDe⟩ := exists_isOpen_regionOver hφ hS
  have hRm := (isOpen_regionOver hφ hS).measurableSet
  have hz₀ : z₀ ∈ D := (hDe.subset ⟨coords_mem_domain hxφ, by
    rwa [mem_preimage, param_coords hxφ]⟩).1
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hD.mem_nhds hz₀)
  have hsmall : AxisPower.halfBox (z₀ 0) r ⊆ regionOver φ S := fun z hz => by
    obtain ⟨h1, h2⟩ := WeightedSpacesSanity.halfBox_subset_ball ht hr hz
    exact ⟨hDe.symm.subset ⟨hball h1, show 0 ≤ z 3 from le_of_lt h2⟩, h2⟩
  obtain ⟨r', hr', hlarge⟩ := exists_subset_halfBox hφ hSc hSφ (z₀ 0)
  have hcmp : ∀ z ∈ regionOver φ S, m * AxisPower.axisDistance z ≤ ρ (param φ z) ∧
      ρ (param φ z) ≤ 2 * M * AxisPower.axisDistance z := fun z hz => by
    obtain ⟨h1, h2⟩ := hb _ hz.1.2
    rw [coords_param hz.1.1] at h1 h2
    obtain ⟨a1, a2⟩ := axisDist_le_norm_tail z
    refine ⟨(mul_le_mul_of_nonneg_left a2 hm.le).trans h1, ?_⟩
    calc ρ (param φ z) ≤ M * axisDist z := h2
      _ ≤ M * (2 * ‖Fin.tail z‖) := mul_le_mul_of_nonneg_left a1 hM.le
      _ = 2 * M * ‖Fin.tail z‖ := by ring
  have hM2 : 0 < 2 * M := by linarith
  constructor
  · intro h
    refine (AxisPower.memLp_axisDistance_mul_iff (z₀ 0) hr a b).1 ?_
    refine ((h.mono_measure (Measure.restrict_mono hsmall le_rfl)).const_mul
      (max ((2 * M)⁻¹ ^ a) (m⁻¹ ^ a))).mono
      ((AxisPower.continuous_axisDistance.measurable.pow_const a).mul
        ((measurable_pi_apply 3).pow_const b)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (AxisPower.measurableSet_halfBox (z₀ 0) r)] with z hz
    have hzR := hsmall hz
    obtain ⟨h1, h2⟩ := hcmp z hzR
    have hd := AxisPower.axisDistance_pos hzR.2
    have hle := WeightedSpacesSanity.rpow_le_mul_rpow (inv_pos.2 hM2)
      ((mul_pos hm hd).trans_le h1) ((inv_mul_le_iff₀ hM2).2 h2)
      (by rw [← div_eq_inv_mul, le_div_iff₀ hm, mul_comm]; exact h1) a
    have hy := Real.rpow_nonneg (le_of_lt hzR.2) b
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hd.le a) hy), norm_mul]
    refine (mul_le_mul_of_nonneg_right hle hy).trans ?_
    rw [mul_assoc, weight]
    exact mul_le_mul (le_abs_self _) (le_abs_self _)
      (mul_nonneg (Real.rpow_nonneg (hρ.2.1 _) a) hy) (norm_nonneg _)
  · intro h
    refine ((((AxisPower.memLp_axisDistance_mul_iff (z₀ 0) hr' a b).2 h).mono_measure
      (Measure.restrict_mono hlarge le_rfl)).const_mul (max (m ^ a) ((2 * M) ^ a))).mono
      ((continuousOn_weight_regionOver hφ hρ).aestronglyMeasurable hRm) ?_
    filter_upwards [ae_restrict_mem hRm] with z hz
    obtain ⟨h1, h2⟩ := hcmp z hz
    have hd := AxisPower.axisDistance_pos hz.2
    have hle := WeightedSpacesSanity.rpow_le_mul_rpow hm hd h1 h2 a
    have hy := Real.rpow_nonneg (le_of_lt hz.2) b
    rw [Real.norm_of_nonneg (weight_nonneg hρ hz.2), norm_mul]
    refine (mul_le_mul_of_nonneg_right hle hy).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self _) (le_abs_self _)
      (mul_nonneg (Real.rpow_nonneg hd.le a) hy) (norm_nonneg _)

/-- A point of the link has small neighbourhoods where the exponents are those at an axis. -/
theorem exists_chart_link [CompactSpace W] [T2Space W] (P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G)
    (o : Manifold.Orientation (𝓡∂ 4) W) (hρ : IsKnotDistance K ρ) {x : W} (hx : x ∈ ⋃ j, K j)
    {V : Set W} (hV : V ∈ 𝓝 x) :
    ∃ (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι) (S : Set W),
      IsOrientedChart o φ ∧ φ.source ⊆ P.baseSet i ∧ IsOpen S ∧ IsCompact (closure S) ∧
      closure S ⊆ φ.source ∧ x ∈ S ∧ S ⊆ V ∧ ∀ a b : ℝ,
        MemLp (weight φ ρ a b) 2 (volume.restrict (regionOver φ S)) ↔
          -(1 / 2) < b ∧ -(3 / 2) < a + b := by
  obtain ⟨φ₀, hφ₀, -, -, hx₀, hs₀, -, -⟩ := hρ.2.2.2 x hx
  obtain ⟨i, hi⟩ := P.exists_mem x
  obtain ⟨φ₁, hφ₁, hsrc, hco, -⟩ := KnotLink.exists_restr hφ₀ (P.isOpen_baseSet i)
  obtain ⟨φ, hφ, hxφ, hsub, hs⟩ := exists_isOrientedChart_isStraightAlong o hφ₁
    (S := ⋃ j, K j) (x := x) (fun y hy => by
      rw [hco]
      exact hs₀ y (hsrc.subset hy).1) (hsrc.symm.subset ⟨hx₀, hi⟩)
  obtain ⟨m, M, hm, hM, hev⟩ := hρ.eventually_bounds hφ.1 hs hx hxφ
  obtain ⟨O, hOsub, hO, hxO⟩ := mem_nhds_iff.1 (inter_mem hV (inter_mem hev
    (φ.open_source.mem_nhds hxφ)))
  obtain ⟨S, hS, hxS, hSO, hSc⟩ := exists_open_between_and_isCompact_closure isCompact_singleton hO
    (singleton_subset_iff.2 hxO)
  have hSO' := subset_closure.trans (hSO.trans hOsub)
  exact ⟨φ, i, S, hφ, fun y hy => (hsrc.subset (hsub hy)).2, hS, hSc,
    fun y hy => (hOsub (hSO hy)).2.2, singleton_subset_iff.1 hxS, fun y hy => (hSO' hy).1,
    fun a b => memLp_chart_iff hφ.1 hρ hs hS hSc (fun y hy => (hOsub (hSO hy)).2.2) hx
      (singleton_subset_iff.1 hxS) hm hM fun y hy => (hSO' hy).2.1⟩

/-- Round every point there is a small set over which the weight is square integrable in a chart. -/
theorem exists_memLp_chart [CompactSpace W] [T2Space W] (P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G)
    (o : Manifold.Orientation (𝓡∂ 4) W) (hρ : IsKnotDistance K ρ) (hb : -(1 / 2) < b)
    (hab : -(3 / 2) < a + b) (x : W) :
    ∃ (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι) (S : Set W),
      IsOrientedChart o φ ∧ φ.source ⊆ P.baseSet i ∧ IsOpen S ∧ IsCompact (closure S) ∧
      closure S ⊆ φ.source ∧ x ∈ S ∧
      MemLp (weight φ ρ a b) 2 (volume.restrict (regionOver φ S)) := by
  by_cases hx : x ∈ ⋃ j, K j
  · obtain ⟨φ, i, S, hφ, hi, hS, hSc, hSφ, hxS, -, h⟩ := exists_chart_link P o hρ hx univ_mem
    exact ⟨φ, i, S, hφ, hi, hS, hSc, hSφ, hxS, (h a b).2 ⟨hb, hab⟩⟩
  have hpos : 0 < ρ x := (hρ.2.1 x).lt_of_ne fun h => hx ((hρ.2.2.1 x).1 h.symm)
  obtain ⟨i, hi⟩ := P.exists_mem x
  obtain ⟨φ, hxφ, hsub, hφ⟩ := exists_isOrientedChart_subset o (inter_mem
    ((P.isOpen_baseSet i).mem_nhds hi) (hρ.1.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (show ρ x / 2 < ρ x by linarith) (show ρ x < 2 * ρ x by linarith))))
  obtain ⟨S, hS, hxS, hSφ, hSc⟩ := exists_open_between_and_isCompact_closure isCompact_singleton
    φ.open_source (singleton_subset_iff.2 hxφ)
  refine ⟨φ, i, S, hφ, fun y hy => (hsub hy).1, hS, hSc, hSφ, singleton_subset_iff.1 hxS, ?_⟩
  obtain ⟨r, hr, hbig⟩ := exists_subset_halfBox hφ.1 hSc hSφ 0
  refine ((((AxisPower.memLp_axisDistance_mul_iff 0 hr 0 b).2 ⟨hb, by linarith⟩).mono_measure
    (Measure.restrict_mono hbig le_rfl)).const_mul (max ((ρ x / 2) ^ a) ((2 * ρ x) ^ a))).mono
    ((continuousOn_weight_regionOver hφ.1 hρ).aestronglyMeasurable
      (isOpen_regionOver hφ.1 hS).measurableSet) ?_
  filter_upwards [ae_restrict_mem (isOpen_regionOver hφ.1 hS).measurableSet] with z hz
  obtain ⟨-, h1, h2⟩ := hsub (param_mem_source hz.1.1)
  have hy := Real.rpow_nonneg (le_of_lt hz.2) b
  rw [Real.norm_of_nonneg (weight_nonneg hρ hz.2), Real.rpow_zero, one_mul, norm_mul,
    Real.norm_of_nonneg hy]
  exact mul_le_mul_of_nonneg_right ((WeightedSpacesSanity.rpow_le_max (half_pos hpos) h1.le h2.le
    a).trans (le_abs_self _)) hy

/-- **A power of the distance to a link times a power of `y`** is square integrable in all charts
exactly when the exponent of `y` is above `-1/2` and the sum of both above `-3/2`. -/
theorem memLp_weight_iff [CompactSpace W] [T2Space W] (hρ : IsKnotDistance K ρ)
    (hK : (⋃ j, K j).Nonempty) :
    (∀ c, MemLp (weight (𝒰.chart c) ρ a b) 2 (volume.restrict (𝒰.region c))) ↔
      -(1 / 2) < b ∧ -(3 / 2) < a + b := by
  refine ⟨fun h => ?_, fun h c => ?_⟩
  · obtain ⟨x, hx⟩ := hK
    obtain ⟨c, hxc⟩ := 𝒰.exists_mem_core x
    obtain ⟨φ, i, S, hφ, hi, hS, hSc, hSφ, -, hSU, hiff⟩ := exists_chart_link P o hρ hx
      ((𝒰.isOpen_core c).mem_nhds hxc)
    exact (hiff a b).1 (memLp_chart_of hρ hφ hi hS hSc hSφ hSU (h c))
  · choose φ i S hφ hi hS hSc hSφ hxS hm using exists_memLp_chart P o hρ h.1 h.2
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover S hS fun x _ => mem_iUnion.2 ⟨x, hxS x⟩
    have hr := (𝒰.isOpen_region c).measurableSet
    have hcont := continuousOn_weight (𝒰 := 𝒰) (a := a) (b := b) hρ c
    refine (memLp_two_iff_integrable_sq (hcont.aestronglyMeasurable hr)).2 ?_
    have hcov : 𝒰.region c = ⋃ x ∈ t, 𝒰.region c ∩ param (𝒰.chart c) ⁻¹' S x := by
      rw [← inter_iUnion₂, eq_comm, inter_eq_left]
      intro z _
      simpa using ht (mem_univ (param (𝒰.chart c) z))
    rw [hcov]
    refine (integrableOn_finset_iUnion).2 fun x _ => ?_
    exact (memLp_of_chart hρ (hφ x) (hi x) (hS x) (hSc x) (hSφ x) (hm x) c).integrable_sq

section Ball

open BallModel EdgeSobolevSanity

variable {ρ₁ : Ball → ℝ} (𝒱 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4))

/-- The form `dx⁰` of the ball is bounded above and below in the charts of an atlas. -/
theorem exists_bounds_dxZero (e : Fin 𝒱.size) :
    ∃ m M : ℝ, 0 < m ∧ ∀ z ∈ 𝒱.region e, m ≤ ‖dxZero 𝒱 e z‖ ∧ ‖dxZero 𝒱 e z‖ ≤ M := by
  have hφ := (𝒱.isOrientedChart e).1
  have hL : IsCompact (coords (𝒱.chart e) '' closure (𝒱.core e)) :=
    (𝒱.isCompact_closure_core e).image_of_continuousOn
      ((contMDiffOn_coords hφ).continuousOn.mono (𝒱.closure_core_subset e))
  have hLd : coords (𝒱.chart e) '' closure (𝒱.core e) ⊆ domain (𝒱.chart e) := by
    rintro _ ⟨x, hx, rfl⟩
    exact coords_mem_domain (𝒱.closure_core_subset e hx)
  have hRL : ∀ z ∈ 𝒱.region e, z ∈ coords (𝒱.chart e) '' closure (𝒱.core e) := fun z hz =>
    ⟨param (𝒱.chart e) z, subset_closure hz.1.2, coords_param hz.1.1⟩
  have hJ : ∀ μ, ContinuousOn (fun z => ambientDeriv (𝒱.chart e) z μ 0) (domain (𝒱.chart e)) :=
    fun μ => (continuousOn_pi.1 (((contDiffOn_ambient hφ).continuousOn_fderivWithin
      (uniqueDiffOn_domain _) (by simp)).clm_apply
        (continuousOn_const (c := (Pi.single μ 1 : Coord)))) 0).congr fun z hz =>
      ambientDeriv_eq hφ hz μ 0
  have hc : ContinuousOn (dxZero 𝒱 e) (coords (𝒱.chart e) '' closure (𝒱.core e)) :=
    ((continuousOn_pi.2 hJ).prodMk continuousOn_const).mono hLd
  obtain ⟨M, hM⟩ := hL.exists_bound_of_continuousOn hc
  have hne : ∀ z ∈ coords (𝒱.chart e) '' closure (𝒱.core e), 0 < ‖dxZero 𝒱 e z‖ := fun z hz =>
    norm_pos_iff.2 fun h0 => det_ambientDeriv_ne_zero (𝒱.isOrientedChart e) (hLd hz)
      (Matrix.det_eq_zero_of_column_eq_zero 0 fun μ => congrFun (congrArg Prod.fst h0) μ)
  obtain ⟨m, hm, hm'⟩ := hL.exists_forall_le' hc.norm hne
  exact ⟨m, M, hm, fun z hz => ⟨hm' z (hRL z hz), hM z (hRL z hz)⟩⟩

/-- **The form `R^a y^b dx⁰`** on the ball with a circle in its boundary is square integrable in all
charts exactly when `b` is above `-1/2` and `a + b` above `-3/2`. -/
theorem memLp_smul_dxZero_iff (hρ₁ : IsKnotDistance ![ballCircle] ρ₁) (a b : ℝ) :
    (∀ e, MemLp (fun z => 𝒱.radialPower ρ₁ a e z • z 3 ^ b • dxZero 𝒱 e z) 2
      (volume.restrict (𝒱.region e))) ↔ -(1 / 2) < b ∧ -(3 / 2) < a + b := by
  have hK : (⋃ j, (![ballCircle] : Fin 1 → Set Ball) j).Nonempty := by
    obtain ⟨-, hn⟩ := KnotCircles.isCompact_circle (one_pos (α := ℝ))
    obtain ⟨q, hq⟩ := hn.nonempty
    exact ⟨_, by rw [WeightedSpacesSanity.iUnion_ballCircle]; exact ⟨q, hq, rfl⟩⟩
  have hn : ∀ e z, ‖𝒱.radialPower ρ₁ a e z • z 3 ^ b • dxZero 𝒱 e z‖ =
      ‖weight (𝒱.chart e) ρ₁ a b z‖ * ‖dxZero 𝒱 e z‖ := fun e z => by
    rw [smul_smul, norm_smul]
    rfl
  rw [← memLp_weight_iff (𝒰 := 𝒱) hρ₁ hK]
  refine forall_congr' fun e => ?_
  obtain ⟨m, M, hm, hb⟩ := exists_bounds_dxZero 𝒱 e
  have hR := (𝒱.isOpen_region e).measurableSet
  have hw : AEStronglyMeasurable (weight (𝒱.chart e) ρ₁ a b)
      (volume.restrict (𝒱.region e)) :=
    (continuousOn_weight hρ₁ e).aestronglyMeasurable hR
  constructor <;> intro h
  · refine (h.norm.const_mul m⁻¹).mono hw ?_
    filter_upwards [ae_restrict_mem hR] with z hz
    rw [norm_mul, norm_norm, hn e z, norm_inv, Real.norm_of_nonneg hm.le, mul_left_comm]
    exact le_mul_of_one_le_right (norm_nonneg _) ((one_le_inv_mul₀ hm).2 (hb z hz).1)
  · refine (h.norm.const_mul M).mono ?_ ?_
    · exact (hw.smul ((contDiffOn_dxZero 𝒱 e).continuousOn.aestronglyMeasurable hR)).congr
        (Eventually.of_forall fun z =>
          mul_smul (𝒱.radialPower ρ₁ a e z) (z 3 ^ b) (dxZero 𝒱 e z))
    · filter_upwards [ae_restrict_mem hR] with z hz
      rw [norm_mul, norm_norm, hn e z, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hb z hz).2.trans (le_abs_self M)) (norm_nonneg _)

end Ball

end KapustinWitten.LinkWeights

end
