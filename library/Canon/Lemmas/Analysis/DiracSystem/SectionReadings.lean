/-
The smooth sections of a metric bundle over a closed manifold through their readings.
-/
import Canon.Lemmas.Analysis.DiracSystem.RegularReadings
import Canon.Lemmas.Analysis.DiracSystem.Sections

/-!
# Readings of smooth sections

The inner product space of smooth sections has readings in the charts of the partition of unity:
the compact supports of the weights are the cores, test functions are sections, and limits in the
charts are glued as sums of sections supported there. An operator that is in every chart a
symmetric system is symmetric, and one that is of order zero is bounded.

## Main results

* `DiracSystem.SectionCharts.readings`: the readings.
* `DiracSystem.SectionCharts.sectionInner_apply_eq`: symmetry from symmetry in the charts.
* `DiracSystem.SectionCharts.exists_norm_le`: operators of order zero are bounded.
-/

open MeasureTheory Filter Topology Set Module Function
open scoped RealInnerProductSpace ContDiff Manifold

noncomputable section

namespace DiracSystem

namespace SectionCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (X : SectionCharts I M W F) (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The coefficient of the density in the chart at `c`. -/
def chartDensity (c : M) (y : E) : ℝ :=
  Manifold.chartJac I c ((extChartAt I c).symm y) * X.density ((extChartAt I c).symm y)

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  [FiniteDimensional ℝ E] in
/-- A section made from a function has that reading in the chart. -/
theorem reading_ofReading (c : M) (f : E → F) {y : E} (hy : y ∈ (extChartAt I c).target) :
    X.reading c (X.ofReading c f) y = f y := by
  have hx := (extChartAt I c).map_target hy
  rw [reading, ofReading, if_pos hx, X.coord_vector c _ hx, (extChartAt I c).right_inv hy]

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  [FiniteDimensional ℝ E] in
/-- Only the values in the image of the chart matter for the section made from a function. -/
theorem ofReading_congr (c : M) {f g : E → F} (h : EqOn f g (extChartAt I c).target) :
    X.ofReading c f = X.ofReading c g := by
  funext x
  simp only [ofReading]
  split_ifs with hx
  · rw [h ((extChartAt I c).map_source hx)]
  · rfl

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  [FiniteDimensional ℝ E] in
/-- Making a section from a function is compatible with differences. -/
theorem ofReading_sub (c : M) (f g : E → F) :
    X.ofReading c f - X.ofReading c g = X.ofReading c fun y => f y - g y := by
  funext x
  simp only [ofReading, Pi.sub_apply]
  split_ifs
  · rw [map_sub]
  · exact sub_zero _

omit [MeasurableSpace E] [BorelSpace E] in
/-- A weight read in its chart, cut off near the support of the weight, is smooth and does not
change the section made from a function. -/
theorem exists_weight (c : M) {U : Set E} (hU : IsOpen U)
    (hsub : extChartAt I c '' tsupport ((Manifold.chartPartition I M).1 c) ⊆ U)
    (hUt : U ⊆ (extChartAt I c).target) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∀ f : E → F, X.ofReading c (fun y => χ y • f y) = X.ofReading c fun y =>
        (Manifold.chartPartition I M).1 c ((extChartAt I c).symm y) • f y := by
  set ρ := (Manifold.chartPartition I M).1 c with hρ
  have hK : IsCompact (extChartAt I c '' tsupport ρ) :=
    (isClosed_tsupport ρ).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt (I := I) c).mono (tsupport_chartPartition c))
  obtain ⟨χ, hχ, hs, hsU, -, O, -, hO, hO1⟩ := exists_cutoff hK hU hsub
  have hρd : ContDiffOn ℝ ∞ (fun y => ρ ((extChartAt I c).symm y)) (extChartAt I c).target :=
    (ρ.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn
  refine ⟨fun y => χ y • ρ ((extChartAt I c).symm y),
    contDiff_smul_of_contDiffOn (isOpen_extChartAt_target c) hχ (hsU.trans hUt) hρd,
    hs.mono fun y hy => ?_, (closure_mono fun y hy => ?_).trans hsU,
    fun f => X.ofReading_congr c fun y hy => ?_⟩
  · contrapose! hy
    simp [notMem_support.1 hy]
  · contrapose! hy
    simp [notMem_support.1 hy]
  · by_cases h0 : ρ ((extChartAt I c).symm y) = 0
    · simp only [h0, smul_eq_mul, mul_zero, zero_smul]
    · have hmem : y ∈ extChartAt I c '' tsupport ρ :=
        ⟨_, subset_tsupport _ h0, (extChartAt I c).right_inv hy⟩
      simp [hO1 y (hO hmem)]

/-- The inner product of a section with itself made from a function is the integral of the
density times the square of the function. -/
theorem sectionInner_ofReading_self (c : M) {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (hU : tsupport f ⊆ (extChartAt I c).target) :
    X.sectionInner μ (X.ofReading c f) (X.ofReading c f) =
      ∫ y, X.chartDensity c y * ‖f y‖ ^ 2 ∂μ := by
  rw [X.sectionInner_ofReading μ ⟨_, X.ofReading_mem c hf hs hU⟩ c hf hs hU]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show _ = X.chartDensity c y * ‖f y‖ ^ 2
  by_cases hy : y ∈ (extChartAt I c).target
  · simp only [X.reading_ofReading c f hy, chartDensity, real_inner_self_eq_norm_sq]
  · simp only [image_eq_zero_of_notMem_tsupport fun h => hy (hU h), inner_zero_right, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]

omit [I.Boundaryless] in
/-- The readings in the cores bound the inner product of a section with itself. -/
theorem exists_sectionInner_self_le :
    ∃ C, ∀ p : X.sections, X.sectionInner μ p.1 p.1 ≤
      C * ∑ c : chartIndex I M, ∫ y in extChartAt I (c : M) ''
        tsupport ((Manifold.chartPartition I M).1 c), ‖X.reading c p.1 y‖ ^ 2 ∂μ := by
  set ρ := (Manifold.chartPartition I M).1
  have hK : ∀ c, IsCompact (extChartAt I c '' tsupport (ρ c)) := fun c =>
    (isClosed_tsupport (ρ c)).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt (I := I) c).mono (tsupport_chartPartition c))
  have hKt : ∀ c, extChartAt I c '' tsupport (ρ c) ⊆ (extChartAt I c).target := fun c =>
    image_subset_iff.mpr fun x hx => (extChartAt I c).map_source (tsupport_chartPartition c hx)
  have hw : ∀ c, ∃ B, ∀ y ∈ extChartAt I c '' tsupport (ρ c),
      ρ c ((extChartAt I c).symm y) * X.chartDensity c y ≤ B := fun c => by
    obtain ⟨B, hB⟩ := (hK c).exists_bound_of_continuousOn
      ((((ρ c).contMDiff.continuous.comp_continuousOn (continuousOn_extChartAt_symm (I := I) c)).mul
        (X.contDiffOn_density c).continuousOn).mono (hKt c))
    exact ⟨B, fun y hy => (le_abs_self _).trans (hB y hy)⟩
  choose B hB using hw
  refine ⟨∑ c : chartIndex I M, |B c|, fun p => ?_⟩
  rw [sectionInner, ← Finset.sum_coe_sort, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun c : chartIndex I M => |B c|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ c)) (integral_nonneg fun y => sq_nonneg _))
  rw [Manifold.chartIntegral, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (Manifold.measurableSet_extChartAt_target I (c : M)) (hKt c) fun y hy => ?_,
    ← integral_const_mul]
  swap
  · have h0 : ρ c ((extChartAt I (c : M)).symm y) = 0 := by_contra fun h =>
      hy.2 ⟨_, subset_tsupport _ h, (extChartAt I (c : M)).right_inv hy.1⟩
    simp only [ρ] at h0
    rw [h0, zero_mul, zero_smul]
  refine setIntegral_mono_on ((X.integrableOn_innerDensity μ p p c (ρ c).contMDiff.continuous
      (tsupport_chartPartition _)).mono_set (hKt c))
    ((((p.2.2 c).continuousOn.mono (hKt c)).norm.pow 2).integrableOn_compact (hK c) |>.const_mul _)
    (hK c).measurableSet fun y hy => ?_
  have hx := (extChartAt I (c : M)).map_target (hKt c hy)
  rw [X.innerDensity_eq p.2.1 p.2.1 hx, smul_eq_mul, real_inner_self_eq_norm_sq]
  calc _ = (ρ c ((extChartAt I (c : M)).symm y) * X.chartDensity c y) *
        ‖X.reading c p.1 y‖ ^ 2 := by simp only [chartDensity, reading, ρ]; ring
    _ ≤ |B c| * ‖X.reading c p.1 y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right ((hB c y hy).trans (le_abs_self _)) (sq_nonneg _)

/-- The inner product of a section with itself bounds its reading on compact sets. -/
theorem exists_setIntegral_reading_le (c : M) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt I c).target) :
    ∃ C, ∀ p : X.sections, ∫ y in K, ‖X.reading c p.1 y‖ ^ 2 ∂μ ≤
      C * X.sectionInner μ p.1 p.1 := by
  obtain ⟨χ, hχ, hs, hsU, hχr, O, -, hO, hO1⟩ :=
    exists_cutoff hK (isOpen_extChartAt_target c) hKt
  obtain ⟨m, hm, hmK⟩ : ∃ m > (0 : ℝ), ∀ y ∈ K, m ≤ X.chartDensity c y := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨z, hz, hmin⟩ :=
      hK.exists_isMinOn h ((X.contDiffOn_density c).continuousOn.mono hKt)
    exact ⟨_, X.density_pos c _ ((extChartAt I c).map_target (hKt hz)), fun y hy => hmin hy⟩
  refine ⟨m⁻¹, fun p => ?_⟩
  let _ := X.normedAddCommGroup μ
  let _ := X.innerProductSpace μ
  set f := fun y => χ y • X.reading c p.1 y with hf
  have hfs : ContDiff ℝ ∞ f :=
    contDiff_smul_of_contDiffOn (isOpen_extChartAt_target c) hχ hsU (p.2.2 c)
  have hfc : HasCompactSupport f :=
    hs.mono fun y hy => by contrapose! hy; simp [hf, notMem_support.1 hy]
  have hfU : tsupport f ⊆ (extChartAt I c).target :=
    (closure_mono fun y hy => by contrapose! hy; simp [hf, notMem_support.1 hy]).trans hsU
  set q : X.SmoothSection := ⟨X.ofReading c f, X.ofReading_mem c hfs hfc hfU⟩
  set A := ∫ y, X.chartDensity c y * (χ y * ‖X.reading c p.1 y‖ ^ 2) ∂μ
  have hpq : ⟪(p : X.SmoothSection), q⟫ = A := by
    refine (X.sectionInner_ofReading μ p c hfs hfc hfU).trans
      (integral_congr_ae (ae_of_all _ fun y => ?_))
    simp only [hf, real_inner_smul_right, real_inner_self_eq_norm_sq, chartDensity]
  have hqq : ⟪q, q⟫ ≤ A := by
    refine (X.sectionInner_ofReading_self μ c hfs hfc hfU).trans_le ?_
    refine integral_mono_of_nonneg (ae_of_all _ fun y => ?_) ?_ (ae_of_all _ fun y => ?_)
    · by_cases hy : y ∈ (extChartAt I c).target
      · exact mul_nonneg (X.density_pos c _ ((extChartAt I c).map_target hy)).le (sq_nonneg _)
      · simp [hf, image_eq_zero_of_notMem_tsupport fun h => hy (hsU h)]
    · refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · refine continuous_iff_continuousAt.mpr fun y => ?_
        by_cases hy : y ∈ (extChartAt I c).target
        · exact ((X.contDiffOn_density c).continuousOn.mul (hχ.continuous.continuousOn.mul
            ((p.2.2 c).continuousOn.norm.pow 2))).continuousAt
              ((isOpen_extChartAt_target c).mem_nhds hy)
        · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => hy (hsU h)] with z hz
          simp [image_eq_zero_of_notMem_tsupport hz]
      · exact hs.mono fun y hy => by contrapose! hy; simp [notMem_support.1 hy]
    · by_cases hy : y ∈ (extChartAt I c).target
      · refine mul_le_mul_of_nonneg_left ?_
          (X.density_pos c _ ((extChartAt I c).map_target hy)).le
        simp only [hf, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        exact mul_le_mul_of_nonneg_right (by nlinarith [(hχr y).1, (hχr y).2]) (sq_nonneg _)
      · simp [hf, image_eq_zero_of_notMem_tsupport fun h => hy (hsU h)]
  have hA0 : 0 ≤ A := real_inner_self_nonneg.trans hqq
  have hcs := real_inner_mul_inner_self_le (p : X.SmoothSection) q
  rw [hpq] at hcs
  have hA : A ≤ X.sectionInner μ p.1 p.1 := by
    have hp0 : (0 : ℝ) ≤ X.sectionInner μ p.1 p.1 :=
      real_inner_self_nonneg (x := (p : X.SmoothSection))
    rcases hA0.eq_or_lt with h | h
    · exact h ▸ hp0
    · exact le_of_mul_le_mul_right (hcs.trans (mul_le_mul_of_nonneg_left hqq hp0)) h
  rw [inv_mul_eq_div, le_div_iff₀ hm]
  refine le_trans ?_ hA
  rw [mul_comm, ← integral_const_mul]
  have hint : Integrable (fun y => X.chartDensity c y * (χ y * ‖X.reading c p.1 y‖ ^ 2)) μ := by
    refine Continuous.integrable_of_hasCompactSupport ?_
      (hs.mono fun y hy => by contrapose! hy; simp [notMem_support.1 hy])
    refine continuous_iff_continuousAt.mpr fun y => ?_
    by_cases hy : y ∈ (extChartAt I c).target
    · exact ((X.contDiffOn_density c).continuousOn.mul (hχ.continuous.continuousOn.mul
        ((p.2.2 c).continuousOn.norm.pow 2))).continuousAt
          ((isOpen_extChartAt_target c).mem_nhds hy)
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => hy (hsU h)] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
  refine le_trans (setIntegral_mono_on
    ((((p.2.2 c).continuousOn.mono hKt).norm.pow 2).integrableOn_compact hK |>.const_mul _)
    hint.integrableOn hK.measurableSet fun y hy => ?_) (setIntegral_le_integral hint
      (ae_of_all _ fun y => ?_))
  · rw [hO1 y (hO hy), one_mul]
    exact mul_le_mul_of_nonneg_right (hmK y hy) (sq_nonneg _)
  · by_cases hy : y ∈ (extChartAt I c).target
    · exact mul_nonneg (X.density_pos c _ ((extChartAt I c).map_target hy)).le
        (mul_nonneg (hχr y).1 (sq_nonneg _))
    · simp [image_eq_zero_of_notMem_tsupport fun h => hy (hsU h)]

/-- A Cauchy sequence of sections whose readings tend to smooth functions near the cores
converges to the sum of the sections these functions give. -/
theorem exists_tendsto_of_reading (u : ℕ → X.sections)
    (h : ∀ c : chartIndex I M, ∃ (V : Set E) (w : E → F), IsOpen V ∧
      extChartAt I (c : M) '' tsupport ((Manifold.chartPartition I M).1 c) ⊆ V ∧
      V ⊆ (extChartAt I (c : M)).target ∧ ContDiffOn ℝ ∞ w V ∧
        (∀ n, IntegrableOn (fun y => ‖X.reading c (u n).1 y - w y‖ ^ 2) V μ) ∧
        Tendsto (fun n => ∫ y in V, ‖X.reading c (u n).1 y - w y‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    letI := X.normedAddCommGroup μ
    letI := X.innerProductSpace μ
    ∃ a : X.SmoothSection, Tendsto (fun n => (u n : X.SmoothSection)) atTop (𝓝 a) := by
  let _ := X.normedAddCommGroup μ
  let _ := X.innerProductSpace μ
  choose V w hV hsub hVt hw hint hlim using h
  choose χ hχ hs hsV hρ using fun c : chartIndex I M =>
    X.exists_weight (c : M) (hV c) (hsub c) (hVt c)
  set f := fun (c : chartIndex I M) (n : ℕ) y => χ c y • X.reading c (u n).1 y
  set g := fun (c : chartIndex I M) y => χ c y • w c y
  have hsupp : ∀ c (q : E → F), tsupport (fun y => χ c y • q y) ⊆ (extChartAt I (c : M)).target :=
    fun c q => (closure_mono fun y hy => by contrapose! hy; simp [notMem_support.1 hy]).trans
      ((hsV c).trans (hVt c))
  have hcpt : ∀ c (q : E → F), HasCompactSupport fun y => χ c y • q y := fun c q =>
    (hs c).mono fun y hy => by contrapose! hy; simp [notMem_support.1 hy]
  have hfs : ∀ c n, ContDiff ℝ ∞ (f c n) := fun c n =>
    contDiff_smul_of_contDiffOn (isOpen_extChartAt_target _) (hχ c) ((hsV c).trans (hVt c))
      ((u n).2.2 _)
  have hgs : ∀ c, ContDiff ℝ ∞ (g c) := fun c =>
    contDiff_smul_of_contDiffOn (hV c) (hχ c) (hsV c) (hw c)
  set P : chartIndex I M → ℕ → X.SmoothSection := fun c n =>
    ⟨_, X.ofReading_mem c (hfs c n) (hcpt c _) (hsupp c _)⟩
  set G : chartIndex I M → X.SmoothSection := fun c =>
    ⟨_, X.ofReading_mem c (hgs c) (hcpt c _) (hsupp c _)⟩
  have hsum : ∀ n, (u n : X.SmoothSection) = ∑ c, P c n := fun n => by
    refine Subtype.ext ?_
    rw [Submodule.coe_sum, ← X.sum_ofReading (u n), ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun c _ => (hρ c _).symm
  refine ⟨∑ c, G c, ?_⟩
  simp only [hsum]
  refine tendsto_finsetSum _ fun c _ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hd : ContinuousOn (fun y => χ c y ^ 2 * X.chartDensity c y)
      (extChartAt I (c : M)).target :=
    (hχ c).continuous.pow 2 |>.continuousOn.mul (X.contDiffOn_density c).continuousOn
  obtain ⟨B, hB⟩ := (hs c).isCompact.exists_bound_of_continuousOn
    (hd.mono ((hsV c).trans (hVt c)))
  have hle : ∀ n, ‖P c n - G c‖ ^ 2 ≤
      |B| * ∫ y in V c, ‖X.reading c (u n).1 y - w c y‖ ^ 2 ∂μ := by
    intro n
    have hdiff : ContDiff ℝ ∞ fun y => f c n y - g c y := (hfs c n).sub (hgs c)
    have hdc : HasCompactSupport fun y => f c n y - g c y :=
      (hs c).mono fun y hy => by contrapose! hy; simp [f, g, notMem_support.1 hy]
    have hdU : tsupport (fun y => f c n y - g c y) ⊆ (extChartAt I (c : M)).target :=
      (closure_mono fun y hy => by contrapose! hy; simp [f, g, notMem_support.1 hy]).trans
        ((hsV c).trans (hVt c))
    have hval : ((P c n - G c : X.SmoothSection) : ∀ x, W x) =
        X.ofReading c fun y => f c n y - g c y := X.ofReading_sub _ _ _
    rw [← real_inner_self_eq_norm_sq]
    show X.sectionInner μ _ _ ≤ _
    rw [hval, X.sectionInner_ofReading_self μ c hdiff hdc hdU, ← integral_const_mul,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V c) fun y hy => by
        simp [f, g, image_eq_zero_of_notMem_tsupport fun h => hy (hsV c h)]]
    refine setIntegral_mono_on ?_ ((hint c n).const_mul _) (hV c).measurableSet fun y hy => ?_
    · exact ((Continuous.integrable_of_hasCompactSupport (μ := μ) (continuous_iff_continuousAt.mpr
        fun y => by
          by_cases hy : y ∈ (extChartAt I (c : M)).target
          · exact ((X.contDiffOn_density c).continuousOn.mul
              ((hdiff.continuous.norm.pow 2).continuousOn)).continuousAt
                ((isOpen_extChartAt_target _).mem_nhds hy)
          · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
            filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds fun h => hy (hdU h)]
              with z hz
            simp only [image_eq_zero_of_notMem_tsupport hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
              not_false_eq_true, zero_pow, mul_zero])
        (hdc.mono fun y hy => by contrapose! hy; simp [notMem_support.1 hy])).integrableOn)
    · by_cases hyc : y ∈ tsupport (χ c)
      · calc X.chartDensity c y * ‖f c n y - g c y‖ ^ 2 =
            (χ c y ^ 2 * X.chartDensity c y) * ‖X.reading c (u n).1 y - w c y‖ ^ 2 := by
              simp only [f, g, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
              ring
          _ ≤ |B| * ‖X.reading c (u n).1 y - w c y‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (((le_abs_self _).trans (hB y hyc)).trans (le_abs_self _))
                (sq_nonneg _)
      · simp only [f, g, image_eq_zero_of_notMem_tsupport hyc, zero_smul, sub_self, norm_zero,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
        exact mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have h0 := ((hlim c).const_mul |B|).sqrt
  rw [mul_zero, Real.sqrt_zero] at h0
  exact squeeze_zero (fun n => norm_nonneg _)
    (fun n => Real.le_sqrt_of_sq_le (hle n)) h0

/-- The readings of the smooth sections in the charts of the partition of unity. -/
def readings :
    letI := X.normedAddCommGroup μ
    letI := X.innerProductSpace μ
    Readings F X.SmoothSection (chartIndex I M) μ :=
  letI := X.normedAddCommGroup μ
  letI := X.innerProductSpace μ
  { domain := fun c => (extChartAt I (c : M)).target
    isOpen_domain := fun c => isOpen_extChartAt_target _
    core := fun c => extChartAt I (c : M) '' tsupport ((Manifold.chartPartition I M).1 c)
    isCompact_core := fun c => (isClosed_tsupport _).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt (I := I) _).mono (tsupport_chartPartition _))
    core_subset := fun c => image_subset_iff.mpr fun x hx =>
      (extChartAt I (c : M)).map_source (tsupport_chartPartition _ hx)
    density := fun c => X.chartDensity c
    contDiffOn_density := fun c => X.contDiffOn_density c
    density_pos := fun c y hy => X.density_pos c _ ((extChartAt I (c : M)).map_target hy)
    read := fun c => X.readingLinear c
    contDiffOn_read := fun c p => p.2.2 c
    norm_sq_le := by
      obtain ⟨C, hC⟩ := X.exists_sectionInner_self_le μ
      exact ⟨C, fun p => (real_inner_self_eq_norm_sq p).symm.trans_le (hC p)⟩
    setIntegral_le := fun c K hK hKt => by
      obtain ⟨C, hC⟩ := X.exists_setIntegral_reading_le μ c hK hKt
      exact ⟨C, fun p => (hC p).trans_eq (congrArg _ (real_inner_self_eq_norm_sq p))⟩
    exists_inner_eq := fun c f hf hs hU =>
      ⟨⟨_, X.ofReading_mem c hf hs hU⟩, fun p => X.sectionInner_ofReading μ p c hf hs hU⟩
    exists_tendsto_of_local := fun u _ h => X.exists_tendsto_of_reading μ u h }

/-- A linear map of sections that is in each chart a symmetric system is symmetric. -/
theorem sectionInner_apply_eq {ι : Type*} [Fintype ι] (v : ι → E)
    (T : X.sections →ₗ[ℝ] X.sections) {a : M → ι → E → F →L[ℝ] F} {b : M → E → F →L[ℝ] F}
    (hread : ∀ (c : M) (p : X.sections), ∀ y ∈ (extChartAt I c).target,
      X.reading c (T p).1 y =
        (∑ i, a c i y (fderiv ℝ (X.reading c p.1) y (v i))) + b c y (X.reading c p.1 y))
    (hsymm : ∀ (c : M) (f g : E → F), ContDiffOn ℝ ∞ f (extChartAt I c).target → ContDiff ℝ ∞ g →
      HasCompactSupport g → tsupport g ⊆ (extChartAt I c).target →
      ∫ y, X.chartDensity c y * ⟪(∑ i, a c i y (fderiv ℝ f y (v i))) + b c y (f y), g y⟫ ∂μ =
        ∫ y, X.chartDensity c y * ⟪f y, (∑ i, a c i y (fderiv ℝ g y (v i))) + b c y (g y)⟫ ∂μ)
    (p q : X.sections) :
    X.sectionInner μ (T p).1 q.1 = X.sectionInner μ p.1 (T q).1 := by
  let _ := X.normedAddCommGroup μ
  let _ := X.innerProductSpace μ
  have key : ∀ (c : M) (f : E → F) (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
      (hU : tsupport f ⊆ (extChartAt I c).target),
      ⟪(T p : X.SmoothSection), (⟨_, X.ofReading_mem c hf hs hU⟩ : X.SmoothSection)⟫ =
        ⟪(p : X.SmoothSection), (T ⟨_, X.ofReading_mem c hf hs hU⟩ : X.SmoothSection)⟫ := by
    intro c f hf hs hU
    set φ := extChartAt I c
    set q₀ : X.sections := ⟨_, X.ofReading_mem c hf hs hU⟩ with hq₀
    set Lf := X.reading c (T q₀).1
    have hfd : ∀ y ∈ φ.target, X.reading c q₀.1 =ᶠ[𝓝 y] f := fun y hy =>
      ((isOpen_extChartAt_target c).eventually_mem hy).mono fun z hz => X.reading_ofReading c f hz
    have hLf : ∀ y ∈ φ.target, Lf y =
        (∑ i, a c i y (fderiv ℝ f y (v i))) + b c y (f y) := fun y hy => by
      rw [show Lf y = _ from hread c q₀ y hy, (hfd y hy).fderiv_eq, (hfd y hy).self_of_nhds]
    have hLf0 : ∀ y ∈ φ.target, y ∉ tsupport f → Lf y = 0 := fun y hy hn => by
      simp [hLf y hy, fderiv_of_notMem_tsupport ℝ hn, image_eq_zero_of_notMem_tsupport hn]
    obtain ⟨χ, hχ, hχs, hχU, -, O, -, hO, hO1⟩ := exists_cutoff hs (isOpen_extChartAt_target c) hU
    set L := fun y => χ y • Lf y with hL
    have hLs : ContDiff ℝ ∞ L :=
      contDiff_smul_of_contDiffOn (isOpen_extChartAt_target c) hχ hχU ((T q₀).2.2 c)
    have hLc : HasCompactSupport L :=
      hχs.mono fun y hy => by contrapose! hy; simp [hL, notMem_support.1 hy]
    have hLU : tsupport L ⊆ φ.target :=
      (closure_mono fun y hy => by contrapose! hy; simp [hL, notMem_support.1 hy]).trans hχU
    have hLeq : ∀ y ∈ φ.target, L y = Lf y := fun y hy => by
      by_cases hn : y ∈ tsupport f
      · simp [hL, hO1 y (hO hn)]
      · simp [hL, hLf0 y hy hn]
    -- the image of the section made from `f` is made from its reading
    have hTq : (T q₀).1 = X.ofReading c L := by
      funext x
      by_cases hx : x ∈ φ.source
      · rw [ofReading, if_pos hx, hLeq _ (φ.map_source hx)]
        show _ = X.vector c x (X.coord c _ _)
        rw [φ.left_inv hx]
        exact (X.vector_coord c x hx _ ((T q₀).2.1 x)).symm
      · have hK : IsClosed (φ.symm '' tsupport f) := (hs.image_of_continuousOn
          ((continuousOn_extChartAt_symm (I := I) c).mono hU)).isClosed
        have hxK : x ∉ φ.symm '' tsupport f := by
          rintro ⟨z, hz, rfl⟩
          exact hx (φ.map_target (hU hz))
        set ψ := extChartAt I x
        have hz : X.reading x q₀.1 =ᶠ[𝓝 (ψ x)] fun _ => 0 := by
          have hc : ContinuousAt ψ.symm (ψ x) := continuousAt_extChartAt_symm (I := I) x
          have hn := hc.preimage_mem_nhds
            (t := (φ.symm '' tsupport f)ᶜ) (by
              rw [ψ.left_inv (mem_extChartAt_source x)]; exact hK.isOpen_compl.mem_nhds hxK)
          filter_upwards [hn] with z hz
          simp only [reading, hq₀, ofReading]
          split_ifs with hzs
          · rw [image_eq_zero_of_notMem_tsupport fun h' => hz ⟨_, h', φ.left_inv hzs⟩, map_zero,
              map_zero]
          · rw [map_zero]
        have h1 := hread x q₀ (ψ x) (mem_extChartAt_target x)
        rw [hz.fderiv_eq, hz.self_of_nhds] at h1
        simp only [fderiv_const_apply, zero_apply, map_zero, Finset.sum_const_zero,
          add_zero, reading] at h1
        rw [ψ.left_inv (mem_extChartAt_source x)] at h1
        rw [ofReading, if_neg hx, ← X.vector_coord x x (mem_extChartAt_source x) _ ((T q₀).2.1 x),
          h1, map_zero]
    refine (X.sectionInner_ofReading μ (T p) c hf hs hU).trans (Eq.trans ?_
      ((congrArg (X.sectionInner μ p.1) hTq).trans
        (X.sectionInner_ofReading μ p c hLs hLc hLU)).symm)
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
      ((hsymm c _ f (p.2.2 c) hf hs hU).trans (integral_congr_ae (ae_of_all _ fun y => ?_)))
    · by_cases hy : y ∈ φ.target
      · simp only [chartDensity, hread c p y hy]
      · simp [image_eq_zero_of_notMem_tsupport fun h => hy (hU h)]
    · by_cases hy : y ∈ φ.target
      · simp only [chartDensity, hLeq y hy, hLf y hy]
      · simp [image_eq_zero_of_notMem_tsupport fun h => hy (hU h),
          image_eq_zero_of_notMem_tsupport fun h => hy (hLU h),
          fderiv_of_notMem_tsupport ℝ fun h => hy (hU h)]
  choose χ hχ hs hsU hρ using fun c : chartIndex I M =>
    X.exists_weight (c : M) (isOpen_extChartAt_target (c : M))
      (image_subset_iff.mpr fun x hx =>
        (extChartAt I (c : M)).map_source (tsupport_chartPartition _ hx)) subset_rfl
  set f := fun (c : chartIndex I M) y => χ c y • X.reading c q.1 y
  have hfs : ∀ c, ContDiff ℝ ∞ (f c) := fun c =>
    contDiff_smul_of_contDiffOn (isOpen_extChartAt_target _) (hχ c) (hsU c) (q.2.2 _)
  have hfc : ∀ c, HasCompactSupport (f c) := fun c =>
    (hs c).mono fun y hy => by contrapose! hy; simp [f, notMem_support.1 hy]
  have hfU : ∀ c : chartIndex I M, tsupport (f c) ⊆ (extChartAt I (c : M)).target := fun c =>
    (closure_mono fun y hy => by contrapose! hy; simp [f, notMem_support.1 hy]).trans (hsU c)
  have hq : (q : X.SmoothSection) =
      ∑ c : chartIndex I M, (⟨_, X.ofReading_mem c (hfs c) (hfc c) (hfU c)⟩ : X.SmoothSection) := by
    refine Subtype.ext ?_
    rw [Submodule.coe_sum, ← X.sum_ofReading q, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun c _ => (hρ c _).symm
  show ⟪(T p : X.SmoothSection), (q : X.SmoothSection)⟫ = ⟪(p : X.SmoothSection), T q⟫
  rw [hq, map_sum, inner_sum, inner_sum]
  exact Finset.sum_congr rfl fun c _ => key c (f c) (hfs c) (hfc c) (hfU c)

/-- A linear map of sections of order zero, with continuous coefficients, is bounded. -/
theorem exists_norm_le (P : X.sections →ₗ[ℝ] X.sections) {β : M → E → F →L[ℝ] F}
    (hβ : ∀ c, ContinuousOn (β c) (extChartAt I c).target)
    (hread : ∀ (c : M) (p : X.sections), ∀ y ∈ (extChartAt I c).target,
      X.reading c (P p).1 y = β c y (X.reading c p.1 y)) :
    letI := X.normedAddCommGroup μ
    letI := X.innerProductSpace μ
    ∃ C, ∀ p : X.SmoothSection, ‖(P p : X.SmoothSection)‖ ≤ C * ‖p‖ := by
  let _ := X.normedAddCommGroup μ
  let _ := X.innerProductSpace μ
  obtain ⟨C, hC⟩ := X.exists_sectionInner_self_le μ
  set K := fun c : chartIndex I M =>
    extChartAt I (c : M) '' tsupport ((Manifold.chartPartition I M).1 c)
  have hKt : ∀ c, K c ⊆ (extChartAt I (c : M)).target := fun c =>
    image_subset_iff.mpr fun x hx => (extChartAt I (c : M)).map_source (tsupport_chartPartition _ hx)
  have hK : ∀ c, IsCompact (K c) := fun c => (isClosed_tsupport _).isCompact.image_of_continuousOn
    ((continuousOn_extChartAt (I := I) _).mono (tsupport_chartPartition _))
  choose B hB using fun c : chartIndex I M =>
    (hK c).exists_bound_of_continuousOn ((hβ c).mono (hKt c))
  choose D hD using fun c : chartIndex I M =>
    X.exists_setIntegral_reading_le μ (c : M) (hK c) (hKt c)
  refine ⟨√(|C| * ∑ c, B c ^ 2 * |D c|), fun p => ?_⟩
  have h1 : ‖(P p : X.SmoothSection)‖ ^ 2 ≤ |C| * (∑ c, B c ^ 2 * |D c|) * ‖p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq p]
    refine ((hC (P p)).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (Finset.sum_nonneg fun c _ => integral_nonneg fun y => sq_nonneg _))).trans ?_
    rw [mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) (abs_nonneg C)
    calc ∫ y in K c, ‖X.reading c (P p).1 y‖ ^ 2 ∂μ
        ≤ ∫ y in K c, B c ^ 2 * ‖X.reading c p.1 y‖ ^ 2 ∂μ := by
          refine setIntegral_mono_on
            (((((P p).2.2 c).continuousOn.mono (hKt c)).norm.pow 2).integrableOn_compact (hK c))
            ((((p.2.2 c).continuousOn.mono (hKt c)).norm.pow 2).integrableOn_compact (hK c)
              |>.const_mul _) (hK c).measurableSet fun y hy => ?_
          rw [hread c p y (hKt c hy), ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (((β c y).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hB c y hy) (norm_nonneg _))) 2
      _ ≤ B c ^ 2 * |D c| * X.sectionInner μ p.1 p.1 := by
          rw [integral_const_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left ((hD c p).trans (mul_le_mul_of_nonneg_right
            (le_abs_self _) (real_inner_self_nonneg (x := (p : X.SmoothSection))))) (sq_nonneg _)
  refine (Real.le_sqrt_of_sq_le h1).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

end SectionCharts

end DiracSystem
