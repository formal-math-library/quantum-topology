/-
Products of functions of one variable span a dense subspace of Schwartz space.
-/
import Canon.Lemmas.Analysis.SchwartzTests
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Products of test functions are dense in Schwartz space

A tempered distribution on `ι → ℝ` which vanishes on all products of compactly supported smooth
functions of the single coordinates vanishes.  A test function supported near the origin is
approximated, with all its derivatives, by its convolutions with Landau's kernels, which are
polynomials near the origin, and these times a product of cut-offs are sums of such products.

## Main results

* `SchwartzMap.eq_zero_of_forall_prod`
-/

noncomputable section

open MeasureTheory Filter Topology Metric
open scoped SchwartzMap ContDiff

namespace SchwartzDensity

/-- Landau's kernel before normalisation. -/
def landauBase (N : ℕ) : ℝ → ℝ :=
  (Set.Icc (-1 : ℝ) 1).indicator fun t => (1 - t ^ 2) ^ N

/-- Landau's kernel: `(1 - t ^ 2) ^ N` on `[-1, 1]` divided by its integral. -/
def landau (N : ℕ) (t : ℝ) : ℝ :=
  (∫ s, landauBase N s)⁻¹ * landauBase N t

theorem integrable_landauBase (N : ℕ) : Integrable (landauBase N) :=
  (Continuous.integrableOn_Icc (by fun_prop)).integrable_indicator measurableSet_Icc

theorem landauBase_nonneg (N : ℕ) (t : ℝ) : 0 ≤ landauBase N t :=
  Set.indicator_nonneg (fun s hs => pow_nonneg (by nlinarith [hs.1, hs.2]) N) t

theorem integral_landauBase_ge (N : ℕ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    δ * (1 - δ ^ 2 / 4) ^ N ≤ ∫ s, landauBase N s := by
  refine le_trans ?_ (setIntegral_le_integral (s := Set.Icc (-(δ / 2)) (δ / 2))
    (integrable_landauBase N) (Eventually.of_forall (landauBase_nonneg N)))
  refine le_of_eq_of_le ?_ (setIntegral_mono_on (f := fun _ => (1 - δ ^ 2 / 4) ^ N)
    (continuousOn_const.integrableOn_Icc) (integrable_landauBase N).integrableOn
    measurableSet_Icc fun s hs => ?_)
  · simp [Real.volume_real_Icc, h0.le]
  · rw [landauBase, Set.indicator_of_mem (by constructor <;> linarith [hs.1, hs.2])]
    exact pow_le_pow_left₀ (by nlinarith) (by nlinarith [hs.1, hs.2]) N

theorem integral_landauBase_pos (N : ℕ) : 0 < ∫ s, landauBase N s :=
  lt_of_lt_of_le (by norm_num) (integral_landauBase_ge N one_pos le_rfl)

theorem landau_nonneg (N : ℕ) (t : ℝ) : 0 ≤ landau N t :=
  mul_nonneg (inv_nonneg.2 (integral_landauBase_pos N).le) (landauBase_nonneg N t)

theorem integrable_landau (N : ℕ) : Integrable (landau N) :=
  (integrable_landauBase N).const_mul _

theorem integral_landau (N : ℕ) : ∫ t, landau N t = 1 := by
  simp only [landau]
  rw [integral_const_mul, inv_mul_cancel₀ (integral_landauBase_pos N).ne']

theorem landau_eq_of_abs_le (N : ℕ) {t : ℝ} (h : |t| ≤ 1) :
    landau N t = (∫ s, landauBase N s)⁻¹ * (1 - t ^ 2) ^ N := by
  rw [landau, landauBase, Set.indicator_of_mem (by simpa [abs_le] using h)]

/-- The mass of Landau's kernels escapes from every neighbourhood of the origin to zero. -/
theorem tendsto_landau_tail {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N => ∫ t, {s : ℝ | δ ≤ |s|}.indicator (landau N) t) atTop (𝓝 0) := by
  set d := min δ 1
  have d0 : 0 < d := lt_min hδ one_pos
  have d1 : d ≤ 1 := min_le_right _ _
  have hq0 : 0 ≤ (1 - d ^ 2) / (1 - d ^ 2 / 4) := div_nonneg (by nlinarith) (by nlinarith)
  have hq : (1 - d ^ 2) / (1 - d ^ 2 / 4) < 1 := by
    rw [div_lt_one (by nlinarith)]
    nlinarith
  refine squeeze_zero (fun N => integral_nonneg fun t =>
    Set.indicator_nonneg (fun s _ => landau_nonneg N s) t) (fun N => ?_)
    (g := fun N => 2 / d * ((1 - d ^ 2) / (1 - d ^ 2 / 4)) ^ N)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).const_mul (2 / d))
  have hm : MeasurableSet {s : ℝ | δ ≤ |s|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hc := integral_landauBase_ge N d0 d1
  have hpos : 0 < d * (1 - d ^ 2 / 4) ^ N := mul_pos d0 (pow_pos (by nlinarith) N)
  calc ∫ t, {s : ℝ | δ ≤ |s|}.indicator (landau N) t
      ≤ ∫ t, (Set.Icc (-1 : ℝ) 1).indicator
          (fun _ => (d * (1 - d ^ 2 / 4) ^ N)⁻¹ * (1 - d ^ 2) ^ N) t := by
        refine integral_mono ((integrable_landau N).indicator hm)
          ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc) fun t => ?_
        by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
        · rw [Set.indicator_of_mem ht]
          by_cases hs : t ∈ {s : ℝ | δ ≤ |s|}
          · rw [Set.indicator_of_mem hs, landau_eq_of_abs_le N (abs_le.2 ht)]
            have : d ^ 2 ≤ t ^ 2 := by
              rw [← sq_abs t]
              exact pow_le_pow_left₀ d0.le ((min_le_left _ _).trans hs) 2
            exact mul_le_mul (inv_anti₀ hpos hc)
              (pow_le_pow_left₀ (by nlinarith [ht.1, ht.2]) (by linarith) N)
              (pow_nonneg (by nlinarith [ht.1, ht.2]) N) (inv_nonneg.2 hpos.le)
          · rw [Set.indicator_of_notMem hs]
            exact mul_nonneg (inv_nonneg.2 hpos.le) (pow_nonneg (by nlinarith) N)
        · simp [landau, landauBase, Set.indicator]
          split_ifs <;> simp_all
    _ = 2 / d * ((1 - d ^ 2) / (1 - d ^ 2 / 4)) ^ N := by
        rw [integral_indicator_const _ measurableSet_Icc]
        simp only [Real.volume_real_Icc, smul_eq_mul]
        rw [div_pow]
        field_simp
        norm_num
        ring

variable {ι : Type*} [Fintype ι]

/-- The product of Landau's kernels of the coordinates. -/
def landauPi (N : ℕ) (z : ι → ℝ) : ℝ :=
  ∏ i, landau N (z i)

theorem landauPi_nonneg (N : ℕ) (z : ι → ℝ) : 0 ≤ landauPi N z :=
  Finset.prod_nonneg fun _ _ => landau_nonneg N _

theorem integrable_landauPi (N : ℕ) : Integrable (landauPi N : (ι → ℝ) → ℝ) :=
  Integrable.fintype_prod fun _ => integrable_landau N

theorem integral_landauPi (N : ℕ) : ∫ z : ι → ℝ, landauPi N z = 1 := by
  unfold landauPi
  rw [integral_fintype_prod_volume_eq_prod (fun _ : ι => landau N)]
  simp [integral_landau]

/-- The mass outside a cube of the product kernels tends to zero. -/
theorem tendsto_landauPi_tail {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N => ∫ z : ι → ℝ, {y | δ ≤ ‖y‖}.indicator (landauPi N) z) atTop (𝓝 0) := by
  classical
  have hm : MeasurableSet {y : ι → ℝ | δ ≤ ‖y‖} := measurableSet_le measurable_const measurable_norm
  set a : ℕ → ι → ι → ℝ → ℝ := fun N i j =>
    if j = i then {s : ℝ | δ ≤ |s|}.indicator (landau N) else landau N
  have ha : ∀ N i j, Integrable (a N i j) := fun N i j => by
    simp only [a]
    split_ifs
    · exact (integrable_landau N).indicator
        (measurableSet_le measurable_const continuous_abs.measurable)
    · exact integrable_landau N
  have hae : ∀ N i, ∫ z : ι → ℝ, ∏ j, a N i j (z j) =
      ∫ t, {s : ℝ | δ ≤ |s|}.indicator (landau N) t := fun N i => by
    rw [integral_fintype_prod_volume_eq_prod (a N i), Finset.prod_eq_single i (fun j _ hj => ?_)
      (fun h => absurd (Finset.mem_univ i) h)]
    · simp [a]
    · simp [a, hj, integral_landau]
  have ha0 : ∀ N i (z : ι → ℝ), 0 ≤ ∏ j, a N i j (z j) := fun N i z =>
      Finset.prod_nonneg fun j _ => by
    simp only [a]
    split_ifs
    · exact Set.indicator_nonneg (fun s _ => landau_nonneg N s) _
    · exact landau_nonneg N _
  refine squeeze_zero (fun N => integral_nonneg fun z =>
    Set.indicator_nonneg (fun y _ => landauPi_nonneg N y) z) (fun N => ?_)
    (g := fun N => ∑ _i : ι, ∫ t, {s : ℝ | δ ≤ |s|}.indicator (landau N) t)
    (by simpa using tendsto_finsetSum (Finset.univ : Finset ι) fun _ _ => tendsto_landau_tail hδ)
  have hint : ∀ i, Integrable fun z : ι → ℝ => ∏ j, a N i j (z j) := fun i =>
    Integrable.fintype_prod (ha N i)
  refine le_of_le_of_eq ?_ (Finset.sum_congr rfl fun i _ => hae N i)
  rw [← integral_finsetSum _ fun i _ => hint i]
  refine integral_mono ((integrable_landauPi N).indicator hm)
    (integrable_finsetSum _ fun i _ => hint i) fun z => ?_
  by_cases hz : z ∈ {y : ι → ℝ | δ ≤ ‖y‖}
  · rw [Set.indicator_of_mem hz]
    obtain ⟨i, hi⟩ : ∃ i, δ ≤ |z i| := by
      by_contra! h
      exact absurd ((pi_norm_lt_iff hδ).2 h) (not_lt.2 hz)
    refine le_of_eq_of_le (Finset.prod_congr rfl fun j _ => ?_)
      (Finset.single_le_sum (fun k _ => ha0 N k z) (Finset.mem_univ i))
    simp only [a]
    split_ifs with h
    · subst h
      rw [Set.indicator_of_mem (by exact hi)]
    · rfl
  · rw [Set.indicator_of_notMem hz]
    exact Finset.sum_nonneg fun i _ => ha0 N i z

set_option maxSynthPendingDepth 3 in
/-- A convolution with an integrable function is differentiated under the integral. -/
theorem contDiff_integral_smul_translate {f : (ι → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f)
    (hb : ∀ n, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C) {K : (ι → ℝ) → ℝ} (hK : Integrable K) :
    ContDiff ℝ ∞ (fun x => ∫ z, K z • f (x - z)) ∧
      ∀ n x, iteratedFDeriv ℝ n (fun x => ∫ z, K z • f (x - z)) x =
        ∫ z, K z • iteratedFDeriv ℝ n f (x - z) := by
  set g : (ι → ℝ) → ℂ := fun x => ∫ z, K z • f (x - z)
  have hm : ∀ n x, AEStronglyMeasurable (fun z => K z • iteratedFDeriv ℝ n f (x - z)) volume :=
    fun n x => hK.aestronglyMeasurable.smul
      ((hf.continuous_iteratedFDeriv (mod_cast le_top)).comp (by fun_prop)).aestronglyMeasurable
  have hi : ∀ n x, Integrable (fun z => K z • iteratedFDeriv ℝ n f (x - z)) := fun n x => by
    obtain ⟨C, hC⟩ := hb n
    exact (hK.norm.mul_const C).mono' (hm n x) (Eventually.of_forall fun z => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
  have hmd : ∀ n x, AEStronglyMeasurable
      (fun z => K z • fderiv ℝ (iteratedFDeriv ℝ n f) (x - z)) volume := fun n x =>
    hK.aestronglyMeasurable.smul ((Continuous.comp
      ((hf.iteratedFDeriv_right (m := ∞) (mod_cast le_top)).continuous_fderiv (by simp))
      (by fun_prop))).aestronglyMeasurable
  have hid : ∀ n x, Integrable (fun z => K z • fderiv ℝ (iteratedFDeriv ℝ n f) (x - z)) :=
    fun n x => by
      obtain ⟨C, hC⟩ := hb (n + 1)
      exact (hK.norm.mul_const C).mono' (hmd n x) (Eventually.of_forall fun z => by
        rw [norm_smul, norm_fderiv_iteratedFDeriv]
        exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
  have key : ∀ n x₀, HasFDerivAt (fun x => ∫ z, K z • iteratedFDeriv ℝ n f (x - z))
      (∫ z, K z • fderiv ℝ (iteratedFDeriv ℝ n f) (x₀ - z)) x₀ := by
    intro n x₀
    obtain ⟨C, hC⟩ := hb (n + 1)
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun z => ‖K z‖ * C)
      (F' := fun x z => K z • fderiv ℝ (iteratedFDeriv ℝ n f) (x - z))
      univ_mem (Eventually.of_forall (hm n)) (hi n x₀) (hmd n x₀)
      (Eventually.of_forall fun z x _ => ?_) (hK.norm.mul_const C)
      (Eventually.of_forall fun z x _ => ?_)
    · rw [norm_smul, norm_fderiv_iteratedFDeriv]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
    · have h := ((hf.differentiable_iteratedFDeriv (m := n) (mod_cast ENat.natCast_lt_top n))
        (x - z)).hasFDerivAt
      exact (h.comp x ((hasFDerivAt_id x).sub_const z)).const_smul (K z)
  have hind : ∀ n, iteratedFDeriv ℝ n g =
      fun x => ∫ z, K z • iteratedFDeriv ℝ n f (x - z) := by
    intro n
    induction n with
    | zero =>
      funext x
      ext m
      rw [iteratedFDeriv_zero_apply, ContinuousMultilinearMap.integral_apply (hi 0 x)]
      simp [g]
    | succ n ih =>
      funext x
      ext m
      rw [iteratedFDeriv_succ_apply_left, ih, (key n x).fderiv,
        ContinuousLinearMap.integral_apply (hid n x),
        ContinuousMultilinearMap.integral_apply ((hid n x).apply_continuousLinearMap (m 0)),
        ContinuousMultilinearMap.integral_apply (hi (n + 1) x)]
      exact integral_congr_ae (Eventually.of_forall fun z => by
        simp [iteratedFDeriv_succ_apply_left])
  refine ⟨contDiff_of_differentiable_iteratedFDeriv fun m _ => ?_, fun n x => congrFun (hind n) x⟩
  rw [hind]
  exact fun x => (key m x).differentiableAt

/-- A uniformly continuous bounded function is the uniform limit of its convolutions with the
product kernels. -/
theorem eventually_norm_integral_landauPi_sub_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {G : (ι → ℝ) → F} (hu : UniformContinuous G) {M : ℝ}
    (hM : ∀ x, ‖G x‖ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ x, ‖(∫ z, landauPi N z • G (x - z)) - G x‖ ≤ ε := by
  obtain ⟨δ, hδ, hG⟩ := Metric.uniformContinuous_iff.1 hu (ε / 2) (half_pos hε)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have ht := (tendsto_landauPi_tail (ι := ι) hδ).eventually
    (eventually_le_nhds (show (0 : ℝ) < ε / (4 * M + 1) by positivity))
  filter_upwards [ht] with N hN x
  have hm : MeasurableSet {y : ι → ℝ | δ ≤ ‖y‖} := measurableSet_le measurable_const measurable_norm
  have hi : Integrable fun z => landauPi N z • G (x - z) :=
    ((integrable_landauPi N).norm.mul_const M).mono'
      ((integrable_landauPi N).aestronglyMeasurable.smul
        (hu.continuous.comp (by fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun z => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))
  have hc : Integrable fun z : ι → ℝ => landauPi N z • G x := (integrable_landauPi N).smul_const _
  have hGx : G x = ∫ z : ι → ℝ, landauPi N z • G x := by
    rw [integral_smul_const, integral_landauPi, one_smul]
  rw [hGx, ← integral_sub hi hc]
  refine (norm_integral_le_of_norm_le (((integrable_landauPi N).mul_const (ε / 2)).add
    (((integrable_landauPi N).indicator hm).mul_const (2 * M)))
    (Eventually.of_forall fun z => ?_)).trans
    ?_
  · simp only [Pi.add_apply]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (landauPi_nonneg N z)]
    by_cases hz : z ∈ {y : ι → ℝ | δ ≤ ‖y‖}
    · rw [Set.indicator_of_mem hz]
      refine le_add_of_nonneg_of_le (mul_nonneg (landauPi_nonneg N z) (half_pos hε).le) ?_
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (by linarith [hM (x - z), hM x])) (landauPi_nonneg N z)
    · rw [Set.indicator_of_notMem hz, zero_mul, add_zero]
      refine mul_le_mul_of_nonneg_left ?_ (landauPi_nonneg N z)
      rw [← dist_eq_norm]
      refine (hG ?_).le
      simpa [dist_eq_norm] using hz
  · rw [integral_add' ((integrable_landauPi N).mul_const _)
      (((integrable_landauPi N).indicator hm).mul_const _), integral_mul_const, integral_mul_const,
      integral_landauPi, one_mul]
    have h := mul_le_mul_of_nonneg_right hN (show (0 : ℝ) ≤ 2 * M by linarith)
    have : ε / (4 * M + 1) * (2 * M) ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith

/-- The cut-off of one coordinate. -/
def coordCutoff : ContDiffBump (0 : ℝ) :=
  ⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩

/-- The product of the cut-offs of the coordinates. -/
def cubeCutoff (x : ι → ℝ) : ℂ :=
  ∏ i, ((coordCutoff (x i) : ℝ) : ℂ)

theorem contDiff_cubeCutoff : ContDiff ℝ ∞ (cubeCutoff : (ι → ℝ) → ℂ) :=
  contDiff_prod fun i _ =>
    Complex.ofRealCLM.contDiff.comp (coordCutoff.contDiff.comp (contDiff_apply ℝ ℝ i))

theorem cubeCutoff_eq_zero {x : ι → ℝ} (h : 1 / 2 < ‖x‖) : cubeCutoff x = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, 1 / 2 < |x i| := by
    by_contra! hh
    exact absurd ((pi_norm_le_iff_of_nonneg (by norm_num)).2 hh) (not_le.2 h)
  refine Finset.prod_eq_zero (Finset.mem_univ i) (Complex.ofReal_eq_zero.2 ?_)
  exact coordCutoff.zero_of_le_dist (by simpa [coordCutoff, Real.dist_eq] using hi.le)

theorem cubeCutoff_eq_one {x : ι → ℝ} (h : ‖x‖ ≤ 1 / 4) : cubeCutoff x = 1 := by
  refine Finset.prod_eq_one fun i _ => Complex.ofReal_eq_one.2 ?_
  refine coordCutoff.one_of_mem_closedBall ?_
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  have h1 := norm_le_pi_norm x i
  rw [Real.norm_eq_abs] at h1
  show |x i| ≤ 3 / 8
  linarith

theorem hasCompactSupport_cubeCutoff_mul (g : (ι → ℝ) → ℂ) :
    HasCompactSupport fun x => cubeCutoff x * g x :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ι → ℝ) (1 / 2)) fun x hx => by
    rw [cubeCutoff_eq_zero (by simpa using hx), zero_mul]

/-- A product of cut-offs times a convolution with a product kernel is, near the origin, a sum of
products of functions of the coordinates. -/
theorem eq_zero_of_landauPi (T : 𝓢(ι → ℝ, ℂ) →L[ℂ] ℂ)
    (hT : ∀ g : ι → ℝ → ℂ, (∀ i, ContDiff ℝ ∞ (g i)) → (∀ i, HasCompactSupport (g i)) →
      ∀ φ : 𝓢(ι → ℝ, ℂ), (∀ x, φ x = ∏ i, g i (x i)) → T φ = 0)
    {f : (ι → ℝ) → ℂ} (hf : Continuous f) (hsupp : ∀ x, 1 / 4 < ‖x‖ → f x = 0) (N : ℕ)
    (ψ : 𝓢(ι → ℝ, ℂ)) (hψ : ∀ x, ψ x = cubeCutoff x * ∫ z, landauPi N z • f (x - z)) :
    T ψ = 0 := by
  classical
  set c : ℂ := ((∫ s, landauBase N s : ℝ) : ℂ)⁻¹
  set A : Finset (ι → ℕ × ℕ) :=
    Fintype.piFinset fun _ => Finset.range (N + 1) ×ˢ Finset.range (2 * N + 1)
  set q : ℕ × ℕ → ℂ := fun m =>
    c * (N.choose m.1 : ℂ) * (-1) ^ m.1 * ((2 * m.1).choose m.2 : ℂ)
  have hexp : ∀ u v : ℝ, c * ((1 - (u - v) ^ 2 : ℝ) : ℂ) ^ N =
      ∑ m ∈ Finset.range (N + 1) ×ˢ Finset.range (2 * N + 1),
        q m * (u : ℂ) ^ m.2 * (-(v : ℂ)) ^ (2 * m.1 - m.2) := by
    intro u v
    rw [Finset.sum_product]
    push_cast
    rw [show (1 : ℂ) - ((u : ℂ) - v) ^ 2 = -((u : ℂ) + -v) ^ 2 + 1 by ring, add_pow,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hj
    rw [one_pow, mul_one, neg_pow, ← pow_mul, add_pow ((u : ℂ)) (-(v : ℂ)) (2 * j)]
    rw [← Finset.sum_subset (Finset.range_mono (show 2 * j + 1 ≤ 2 * N + 1 by omega))
      fun l _ hl => by
        simp only [Finset.mem_range, not_lt] at hl
        simp [q, Nat.choose_eq_zero_of_lt (show 2 * j < l by omega)]]
    simp only [Finset.mul_sum, Finset.sum_mul, q]
    exact Finset.sum_congr rfl fun l _ => by ring
  set a : (ι → ℕ × ℕ) → ℂ := fun m =>
    (∏ i, q (m i)) * ∫ y : ι → ℝ, (∏ i, (-(y i : ℂ)) ^ (2 * (m i).1 - (m i).2)) * f y
  set e : (ι → ℕ × ℕ) → ι → ℝ → ℂ := fun m i t =>
    ((coordCutoff t : ℝ) : ℂ) * (t : ℂ) ^ (m i).2
  have hes : ∀ m i, ContDiff ℝ ∞ (e m i) := fun m i =>
    (Complex.ofRealCLM.contDiff.comp coordCutoff.contDiff).mul (Complex.ofRealCLM.contDiff.pow _)
  have hec : ∀ m i, HasCompactSupport (e m i) := fun m i =>
    (coordCutoff.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have hpe : ∀ m (x : ι → ℝ), ∏ i, e m i (x i) =
      cubeCutoff x * ∏ i, (x i : ℂ) ^ (m i).2 := fun m x => Finset.prod_mul_distrib
  have hps : ∀ m, ContDiff ℝ ∞ fun x : ι → ℝ => ∏ i, e m i (x i) := fun m =>
    contDiff_prod fun i _ => (hes m i).comp (contDiff_apply ℝ ℝ i)
  have hpc : ∀ m, HasCompactSupport fun x : ι → ℝ => ∏ i, e m i (x i) := fun m => by
    simp only [hpe]
    exact hasCompactSupport_cubeCutoff_mul _
  have hfc : HasCompactSupport f :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ι → ℝ) (1 / 4)) fun x hx =>
      hsupp x (by simpa using hx)
  have : ψ = ∑ m ∈ A, a m • (hpc m).toSchwartzMap (hps m) := by
    ext x
    simp only [sum_apply, smul_apply, smul_eq_mul]
    change ψ x = ∑ m ∈ A, a m * ∏ i, e m i (x i)
    simp only [hpe]
    rw [hψ]
    rcases lt_or_ge (1 / 2) ‖x‖ with hx | hx
    · simp [cubeCutoff_eq_zero hx]
    have key : ∀ y, landauPi N (x - y) • f y =
        ∑ m ∈ A, (∏ i, q (m i)) * (∏ i, (x i : ℂ) ^ (m i).2) *
          ((∏ i, (-(y i : ℂ)) ^ (2 * (m i).1 - (m i).2)) * f y) := by
      intro y
      rcases eq_or_ne (f y) 0 with hy | hy
      · simp [hy]
      have hy' : ‖y‖ ≤ 1 / 4 := not_lt.1 fun h => hy (hsupp y h)
      have hl : ∀ i, ((landau N ((x - y) i) : ℝ) : ℂ) = c * ((1 - (x i - y i) ^ 2 : ℝ) : ℂ) ^ N :=
          by
        intro i
        rw [Pi.sub_apply, landau_eq_of_abs_le N ((abs_sub _ _).trans ?_)]
        · simp [c]
        · have h1 : |x i| ≤ 1 / 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).1 hx i
          have h2 : |y i| ≤ 1 / 4 := (pi_norm_le_iff_of_nonneg (by norm_num)).1 hy' i
          linarith
      rw [Complex.real_smul, landauPi, Complex.ofReal_prod,
        Finset.prod_congr rfl fun i _ => (hl i).trans (hexp _ _),
        Finset.prod_univ_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => by
        simp only [Finset.prod_mul_distrib]
        ring
    have hz : ∫ z, landauPi N z • f (x - z) = ∫ y, landauPi N (x - y) • f y := by
      rw [← integral_sub_left_eq_self (fun y => landauPi N y • f (x - y)) volume x]
      simp
    rw [hz, funext key, integral_finsetSum _ fun m _ => ?_, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [integral_const_mul]
      simp only [a]
      ring
    · exact ((Continuous.mul (by fun_prop) hf).integrable_of_hasCompactSupport
        hfc.mul_left).const_mul _
  rw [this, map_sum]
  exact Finset.sum_eq_zero fun m _ => by
    rw [map_smul, hT (e m) (hes m) (hec m) _ fun x => rfl, smul_zero]

/-- A distribution killing products kills test functions supported near the origin. -/
theorem eq_zero_of_support_small (T : 𝓢(ι → ℝ, ℂ) →L[ℂ] ℂ)
    (hT : ∀ g : ι → ℝ → ℂ, (∀ i, ContDiff ℝ ∞ (g i)) → (∀ i, HasCompactSupport (g i)) →
      ∀ φ : 𝓢(ι → ℝ, ℂ), (∀ x, φ x = ∏ i, g i (x i)) → T φ = 0)
    (f : 𝓢(ι → ℝ, ℂ)) (hsupp : ∀ x, 1 / 4 < ‖x‖ → f x = 0) : T f = 0 := by
  have hb : ∀ n, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C := fun n =>
    ⟨_, f.norm_iteratedFDeriv_le_seminorm ℝ n⟩
  have hfc : HasCompactSupport f :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ι → ℝ) (1 / 4)) fun x hx =>
      hsupp x (by simpa using hx)
  have hg := fun N => contDiff_integral_smul_translate (f.smooth ⊤) hb
    (integrable_landauPi (ι := ι) N)
  set g : ℕ → (ι → ℝ) → ℂ := fun N x => ∫ z, landauPi N z • f (x - z)
  set ψ : ℕ → 𝓢(ι → ℝ, ℂ) := fun N =>
    (hasCompactSupport_cubeCutoff_mul (g N)).toSchwartzMap (contDiff_cubeCutoff.mul (hg N).1)
  have hlim : Tendsto ψ atTop (𝓝 f) := by
    rw [(schwartz_withSeminorms ℂ (ι → ℝ) ℂ).tendsto_nhds]
    rintro ⟨k, n⟩ ε hε
    have hcc : HasCompactSupport (cubeCutoff : (ι → ℝ) → ℂ) := by
      simpa using hasCompactSupport_cubeCutoff_mul (fun _ : ι → ℝ => (1 : ℂ))
    choose B hB using fun i : ℕ => (hcc.iteratedFDeriv (𝕜 := ℝ) i).exists_bound_of_continuous
      (contDiff_cubeCutoff.continuous_iteratedFDeriv (mod_cast le_top))
    set S := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B i
    have hB0 : ∀ i, 0 ≤ B i := fun i => (norm_nonneg _).trans (hB i 0)
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hB0 i)
    have hev : ∀ᶠ N in atTop, ∀ j ∈ Finset.range (n + 1), ∀ x,
        ‖(∫ z, landauPi N z • iteratedFDeriv ℝ j f (x - z)) - iteratedFDeriv ℝ j f x‖ ≤
          ε / (2 * (S + 1)) := by
      rw [Filter.eventually_all_finset]
      intro j _
      exact eventually_norm_integral_landauPi_sub_le
        ((hfc.iteratedFDeriv j).uniformContinuous_of_continuous
          ((f.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top)))
        (hb j).choose_spec (by positivity)
    filter_upwards [hev] with N hN
    refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℂ k n _ (M := ε / 2) (by positivity)
      fun x => ?_) (half_lt_self hε)
    have hd : ⇑(ψ N - f) = fun x => cubeCutoff x * (g N x - f x) := funext fun y => by
      change cubeCutoff y * g N y - f y = _
      rcases le_or_gt ‖y‖ (1 / 4) with h | h
      · rw [cubeCutoff_eq_one h]; ring
      · rw [hsupp y h]; ring
    rw [hd]
    rcases le_or_gt ‖x‖ (1 / 2) with hx | hx
    · have hs : ContDiff ℝ ∞ fun y => g N y - f y := (hg N).1.sub (f.smooth ⊤)
      refine le_trans (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (by linarith))) ?_
      refine (norm_iteratedFDeriv_mul_le contDiff_cubeCutoff hs x (mod_cast le_top)).trans ?_
      calc _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B i * (ε / (2 * (S + 1))) := by
            refine Finset.sum_le_sum fun i hi => ?_
            refine mul_le_mul (mul_le_mul_of_nonneg_left (hB i x) (by positivity)) ?_
              (norm_nonneg _) (mul_nonneg (by positivity) (hB0 i))
            have h1 : ContDiffAt ℝ ((n - i : ℕ) : ℕ∞ω) (g N) x :=
              ((hg N).1.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
            have h2 : ContDiffAt ℝ ((n - i : ℕ) : ℕ∞ω) f x :=
              ((f.smooth ⊤).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
            rw [show (fun y => g N y - f y) = g N - ⇑f from rfl,
              iteratedFDeriv_sub_apply h1 h2, (hg N).2]
            exact hN _ (Finset.mem_range.2 (by simp only [Finset.mem_range] at hi; omega)) x
        _ = S * (ε / (2 * (S + 1))) := (Finset.sum_mul _ _ _).symm
        _ ≤ ε / 2 := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
    · have h0 : iteratedFDeriv ℝ n (fun y => cubeCutoff y * (g N y - f y)) x = 0 := by
        have he : (fun y => cubeCutoff y * (g N y - f y)) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
          rw [cubeCutoff_eq_zero hy, zero_mul]
        rw [he.iteratedFDeriv ℝ n |>.eq_of_nhds]
        simp
      rw [h0, norm_zero, mul_zero]
      positivity
  refine tendsto_nhds_unique ((T.continuous.tendsto f).comp hlim) ?_
  refine tendsto_const_nhds.congr fun N => (eq_zero_of_landauPi T hT f.continuous hsupp N (ψ N)
    fun x => rfl).symm

end SchwartzDensity

namespace SchwartzMap

open SchwartzDensity

variable {ι : Type*} [Fintype ι]

/-- A tempered distribution which vanishes on products of compactly supported smooth functions of
the coordinates vanishes. -/
theorem eq_zero_of_forall_prod (T : 𝓢(ι → ℝ, ℂ) →L[ℂ] ℂ)
    (hT : ∀ g : ι → ℝ → ℂ, (∀ i, ContDiff ℝ ∞ (g i)) → (∀ i, HasCompactSupport (g i)) →
      ∀ φ : 𝓢(ι → ℝ, ℂ), (∀ x, φ x = ∏ i, g i (x i)) → T φ = 0) : T = 0 := by
  ext f
  set χ : ℕ → (ι → ℝ) → ℂ := fun j z =>
    (((MeasureTheory.unitCutoff (ι → ℝ)) (((2 : ℝ) ^ j)⁻¹ • z) : ℝ) : ℂ)
  have hχs : ∀ j, ContDiff ℝ ∞ (χ j) := fun j =>
    Complex.ofRealCLM.contDiff.comp
      ((MeasureTheory.unitCutoff (ι → ℝ)).contDiff.comp (contDiff_const_smul _))
  have hχc : ∀ j, HasCompactSupport (χ j) := fun j =>
    ((MeasureTheory.unitCutoff (ι → ℝ)).hasCompactSupport.comp_smul (by positivity)).comp_left
      Complex.ofReal_zero
  have hχ1 : ∀ j (z : ι → ℝ), ‖z‖ ≤ 2 ^ j → χ j z = 1 := fun j z hz => by
    simp only [χ]
    rw [(MeasureTheory.unitCutoff (ι → ℝ)).one_of_mem_closedBall, Complex.ofReal_one]
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    simpa [MeasureTheory.unitCutoff] using hz
  set F : ℕ → 𝓢(ι → ℝ, ℂ) := fun j =>
    ((hχc j).mul_right (f' := f)).toSchwartzMap ((hχs j).mul (f.smooth ⊤))
  have hlim : Tendsto F atTop (𝓝 f) := by
    rw [(schwartz_withSeminorms ℂ (ι → ℝ) ℂ).tendsto_nhds]
    rintro ⟨k, n⟩ ε hε
    choose B hB0 hB using fun i => MeasureTheory.exists_bound_unitCutoff_dilation
      (E := ι → ℝ) 0 i
    set S := ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * (B i + 1) * SchwartzMap.seminorm ℂ (k + 1) (n - i) f
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (by positivity) (by linarith [hB0 i])) (apply_nonneg _ _)
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually
      (eventually_gt_atTop (2 * S / ε))] with j hj
    refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℂ k n _ (M := S / 2 ^ j) (by positivity)
      fun x => ?_) ?_
    · have hd : ⇑(F j - f) = fun y => (χ j y - 1) * f y := funext fun y => by
        change χ j y * f y - f y = _
        ring
      rw [hd]
      rcases lt_or_ge ‖x‖ (2 ^ j) with hx | hx
      · have he : (fun y => (χ j y - 1) * f y) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
          rw [hχ1 j y (le_of_lt hy), sub_self, zero_mul]
        rw [he.iteratedFDeriv ℝ n |>.eq_of_nhds]
        simp [iteratedFDeriv_fun_zero]
        positivity
      · refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le
          ((hχs j).sub contDiff_const) (f.smooth ⊤) x (mod_cast le_top)) (by positivity)).trans ?_
        simp only [S, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_le_sum fun i _ => ?_
        have hx0 : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx
        have h1 : ‖iteratedFDeriv ℝ i (fun y => χ j y - 1) x‖ ≤ B i + 1 := by
          rw [show (fun y => χ j y - 1) = χ j - fun _ => (1 : ℂ) from rfl,
            iteratedFDeriv_sub_apply ((hχs j).of_le (mod_cast le_top)).contDiffAt
              contDiff_const.contDiffAt]
          refine (norm_sub_le _ _).trans (add_le_add (by simpa using hB i j x) ?_)
          rcases Nat.eq_zero_or_pos i with rfl | hi
          · rw [norm_iteratedFDeriv_zero, norm_one]
          · rw [iteratedFDeriv_const_of_ne hi.ne']
            simp
        have h2 : ‖x‖ ^ k * ‖iteratedFDeriv ℝ (n - i) f x‖ ≤
            SchwartzMap.seminorm ℂ (k + 1) (n - i) f / 2 ^ j := by
          rw [le_div_iff₀ (by positivity)]
          refine le_trans ?_ (f.le_seminorm ℂ (k + 1) (n - i) x)
          rw [pow_succ, mul_right_comm _ ‖x‖]
          exact mul_le_mul_of_nonneg_left hx (by positivity)
        calc _ = (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => χ j y - 1) x‖ *
              (‖x‖ ^ k * ‖iteratedFDeriv ℝ (n - i) f x‖) := by ring
          _ ≤ (n.choose i : ℝ) * (B i + 1) *
              (SchwartzMap.seminorm ℂ (k + 1) (n - i) f / 2 ^ j) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity)
              (mul_nonneg (by positivity) (by linarith [hB0 i]))
          _ = _ := by ring
    · rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hj
      nlinarith
  refine tendsto_nhds_unique ((T.continuous.tendsto f).comp hlim)
    (tendsto_const_nhds.congr fun j => ?_)
  set c : ℝ := 2 ^ (j + 3)
  have hc : c ≠ 0 := pow_ne_zero _ two_ne_zero
  set L : (ι → ℝ) ≃L[ℝ] (ι → ℝ) := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
  have hLx : ∀ x, L x = c • x := fun x => rfl
  have hLs : ∀ x, L.symm x = c⁻¹ • x := fun x => by
    rw [L.symm_apply_eq, hLx, smul_inv_smul₀ hc]
  set A : 𝓢(ι → ℝ, ℂ) →L[ℂ] 𝓢(ι → ℝ, ℂ) := compCLMOfContinuousLinearEquiv ℂ L.symm
  set B : 𝓢(ι → ℝ, ℂ) →L[ℂ] 𝓢(ι → ℝ, ℂ) := compCLMOfContinuousLinearEquiv ℂ L
  have hT' : ∀ g : ι → ℝ → ℂ, (∀ i, ContDiff ℝ ∞ (g i)) → (∀ i, HasCompactSupport (g i)) →
      ∀ φ : 𝓢(ι → ℝ, ℂ), (∀ x, φ x = ∏ i, g i (x i)) → (T.comp A) φ = 0 := by
    intro g hg hgc φ hφ
    have h1 : ∀ i, ContDiff ℝ ∞ fun t : ℝ => g i (c⁻¹ * t) := fun i =>
      (hg i).comp (contDiff_const.mul contDiff_id)
    have h2 : ∀ i, HasCompactSupport fun t : ℝ => g i (c⁻¹ * t) := fun i => by
      simpa [smul_eq_mul] using (hgc i).comp_smul (inv_ne_zero hc)
    refine hT (fun i t => g i (c⁻¹ * t)) h1 h2 (A φ) fun x => ?_
    have : A φ x = φ (L.symm x) := rfl
    rw [this, hLs, hφ]
    simp only [Pi.smul_apply, smul_eq_mul]
  have hsupp : ∀ x, 1 / 4 < ‖x‖ → B (F j) x = 0 := by
    intro x hx
    have h0 : B (F j) x = F j (L x) := rfl
    have hF : ∀ y, F j y = χ j y * f y := fun y => rfl
    rw [h0, hLx, hF]
    have : χ j (c • x) = 0 := Complex.ofReal_eq_zero.2 <| by
      refine (MeasureTheory.unitCutoff (ι → ℝ)).zero_of_le_dist ?_
      rw [dist_zero_right, smul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
      change (2 : ℝ) ≤ _
      simp only [c, pow_add]
      field_simp
      linarith
    rw [this, zero_mul]
  have key := eq_zero_of_support_small (T.comp A) hT' (B (F j)) hsupp
  have hcomp : A (B (F j)) = F j := by
    ext x
    have h0 : A (B (F j)) x = F j (L (L.symm x)) := rfl
    rw [h0, ContinuousLinearEquiv.apply_symm_apply]
  rw [ContinuousLinearMap.comp_apply, hcomp] at key
  exact key.symm

end SchwartzMap

end
