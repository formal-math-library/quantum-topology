/-
Static operators with walls in thin layers.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripTerms
import Canon.Lemmas.SeibergWitten.DiscSurface.ThinLayers

/-!
# Walls in thin layers

The operator `-i d/ds`, for functions on an interval around `[0, 1]`, may have large terms, walls,
in the thin layers off `[0, 1]`. Its inverse is near that of the operator on `[0, 1]`.

## Main definitions

* `FloerAnalysis.IsThinWall`: coefficients of a wall.
* `FloerAnalysis.wallMap m c`: the linear map with these coefficients.

## Main results

* `FloerAnalysis.exists_layers_le`: solutions of the equation with a wall.
* `FloerAnalysis.exists_wall_le`
-/

open MeasureTheory Set Filter Complex
open scoped Topology BoundedContinuousFunction RealInnerProductSpace ComplexConjugate

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis

/-- The coefficients `m` and `c` of a wall in the layers `[α, 0]` and `[1, β]`. -/
structure IsThinWall (K r α β : ℝ) (B : Set ℝ) (m c : ℝ → ℝ) : Prop where
  measurableSet : MeasurableSet B
  volume_le : volume B ≤ ENNReal.ofReal (K * r)
  page {s : ℝ} (hs : s ∈ Icc 0 1) : m s = 0 ∧ c s = 0
  left {s : ℝ} (hs : s ∈ Icc α 0) : -B.indicator (fun _ => K / r) s ≤ m s
  right {s : ℝ} (hs : s ∈ Icc 1 β) : m s ≤ B.indicator (fun _ => K / r) s
  shear {s : ℝ} (hs : s ∈ Icc α β) : |c s| ≤ B.indicator (fun _ => K / r) s

variable {d : ℕ} {α β K r : ℝ} {B : Fin d → Set ℝ} {m c : Fin d → ℝ → ℝ}

/-- The linear map with the coefficients `m` and `c` of a wall. -/
def wallMap (m c : Fin d → ℝ) : EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun a := WithLp.toLp 2 fun j => I * (m j * conj (a j) - 2 * c j * (a j).im)
      map_add' a b := by
        ext j
        simp
        ring
      map_smul' x a := by
        ext j
        simp
        ring }

theorem wallMap_apply (m c : Fin d → ℝ) (a : EuclideanSpace ℂ (Fin d)) (j : Fin d) :
    wallMap m c a j = I * (m j * conj (a j) - 2 * c j * (a j).im) := rfl

/-- Functions on the unit interval are the sum of one with real ends and a rotation. -/
private theorem exists_rotation (a b : EuclideanSpace ℂ (Fin d)) :
    ∃ z : ℝ → EuclideanSpace ℂ (Fin d),
      (∀ s, HasDerivAt z (-(I * intervalMass 0 1 : ℂ) • z s) s) ∧
        conjVector d (a - z 0) = a - z 0 ∧ conjVector d (b - z 1) = b - z 1 ∧
          ∀ s, ‖z s‖ ^ 2 = ∑ j, ((a j).im ^ 2 + (b j).im ^ 2) := by
  let w : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 fun j => -(b j).im + (a j).im * I
  refine ⟨fun s => conj (intervalPhase 0 1 s) • w, fun s => ?_, ?_, ?_, fun s => ?_⟩
  · have h1 : HasDerivAt (fun s => conj (intervalPhase 0 1 s))
        (conj (intervalMass 0 1 * I * intervalPhase 0 1 s)) s :=
      (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_intervalPhase 0 1 s)
    refine (h1.smul_const w).congr_deriv ?_
    rw [smul_smul]
    congr 1
    simp only [map_mul, conj_ofReal, conj_I]
    ring
  · ext j
    simp only [intervalPhase_left, map_one, one_smul, conjVector_apply, PiLp.sub_apply]
    apply Complex.ext <;> simp [w]
  · ext j
    simp only [intervalPhase_right one_pos, conj_I, conjVector_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    apply Complex.ext <;> simp [w]
  · rw [norm_smul, RCLike.norm_conj, norm_intervalPhase, one_mul, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp [w]
    ring

/-- The norm of a function on an interval. -/
private theorem norm_sq_eq_integral (hαβ : α ≤ β) {h : IntervalFunctions d α β}
    {F : ℝ → EuclideanSpace ℂ (Fin d)} (hF : h =ᵐ[volume.restrict (Icc α β)] F) :
    ‖h‖ ^ 2 = ∫ s in α..β, ‖F s‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le hαβ, ← integral_Icc_eq_integral_Ioc,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF] with s h1
  rw [h1, real_inner_self_eq_norm_sq]

/-- Functions on the thin layers and the unit interval. -/
private theorem integral_layers {α β : ℝ} (hα : α ≤ 0) (hβ : 1 ≤ β) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ s in α..β, (if s ∈ Icc (0 : ℝ) 1 then g s else f s) =
      (∫ s in 0..1, g s) + ((∫ s in α..0, f s) + ∫ s in 1..β, f s) := by
  have h1 : ∀ᵐ s : ℝ, s ≠ 0 ∧ s ≠ 1 := by
    filter_upwards [(countable_singleton (0 : ℝ)).ae_notMem volume,
      (countable_singleton (1 : ℝ)).ae_notMem volume] with s h h'
    exact ⟨h, h'⟩
  have h2 : ∀ᵐ s : ℝ, s ∈ uIoc α 0 → f s = if s ∈ Icc (0 : ℝ) 1 then g s else f s := by
    filter_upwards [h1] with s h hs
    rw [uIoc_of_le hα] at hs
    rw [if_neg fun h3 => h.1 (le_antisymm hs.2 h3.1)]
  have h3 : ∀ᵐ s : ℝ, s ∈ uIoc 1 β → f s = if s ∈ Icc (0 : ℝ) 1 then g s else f s := by
    filter_upwards with s hs
    rw [uIoc_of_le hβ] at hs
    rw [if_neg fun h3 => hs.1.not_ge h3.2]
  have h4 : ∀ᵐ s : ℝ, s ∈ uIoc 0 1 → g s = if s ∈ Icc (0 : ℝ) 1 then g s else f s := by
    filter_upwards with s hs
    rw [uIoc_of_le zero_le_one] at hs
    rw [if_pos (Ioc_subset_Icc_self hs)]
  have h5 := (hf.intervalIntegrable α 0).congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 h2)
  have h6 := (hf.intervalIntegrable 1 β).congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 h3)
  have h7 := (hg.intervalIntegrable 0 1).congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 h4)
  rw [intervalIntegral.integral_congr_ae h2, intervalIntegral.integral_congr_ae h3,
    intervalIntegral.integral_congr_ae h4, ← intervalIntegral.integral_add_adjacent_intervals h5
      (h7.trans h6), ← intervalIntegral.integral_add_adjacent_intervals h7 h6]
  ring

/-- The weight of a wall is integrable. -/
theorem intervalIntegrable_weight {B : Set ℝ} {k : ℝ} {m f : ℝ → ℝ} (hB : MeasurableSet B)
    (hm : Continuous m) (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable (fun s => (|m s| + B.indicator (fun _ => k) s) * f s) volume a b := by
  have h1 : IntervalIntegrable (fun s => k * f s) volume a b :=
    (continuous_const.mul hf).intervalIntegrable a b
  refine (((hm.abs.mul hf).intervalIntegrable a b).add (g := B.indicator fun s => k * f s)
    ⟨h1.1.indicator hB, h1.2.indicator hB⟩).congr fun s _ => ?_
  by_cases hs : s ∈ B
  · simp only [Pi.mul_apply, indicator_of_mem hs, add_mul]
  · simp only [Pi.mul_apply, indicator_of_notMem hs, add_zero]

/-- **Slices of a strip with thin walls**: the solution `u` of the equation with a wall is nearly
real in the layers off `[0, 1]`, and small in mean there. -/
theorem exists_layers_le {d : ℕ} {K : ℝ} (hK : 0 < K) : ∃ C > 0, ∀ {r L α β : ℝ}
    {B : Fin d → Set ℝ} {m c : Fin d → ℝ →ᵇ ℝ} {u T : ℝ → EuclideanSpace ℂ (Fin d)}, 0 < r → L ≤ 1 →
    α ∈ Icc (-L) 0 → β ∈ Icc 1 (1 + L) → (∀ j, IsThinWall K r α β (B j) (m j) (c j)) →
    ContDiff ℝ 1 u → Continuous T → (∀ s ∈ Icc α β, deriv u s =
      T s - I • wallMap (fun j => m j s) (fun j => c j s) (u s)) →
    conjVector d (u α) = u α → conjVector d (u β) = u β →
      let E := ∫ s in α..β, ‖T s‖ ^ 2
      let N := ∫ s in α..β, ‖u s‖ ^ 2
      let w (f : Fin d → ℝ → ℝ) (s : ℝ) :=
        ∑ j, (|m j s| + (B j).indicator (fun _ => K / r) s) * f j s ^ 2
      (∑ j, ((u 0 j).im ^ 2 + (u 1 j).im ^ 2)) +
        ((∫ s in α..0, ‖u s‖ ^ 2) + ∫ s in 1..β, ‖u s‖ ^ 2) ≤ C * (L * (E + N)) ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, (∫ s in α..0, w (fun j s => ‖u s j‖) s) +
        ∫ s in 1..β, w (fun j s => ‖u s j‖) s ≤ C * ((L + ε) * E + ε⁻¹ * N)) ∧
      (∫ s in α..0, w (fun j s => (u s j).im) s) + ∫ s in 1..β, w (fun j s => (u s j).im) s ≤
        C * (L * E) ∧
      ∀ s ∈ Icc 0 1, ∑ j, (u s j).im ^ 2 ≤ C * ((L + min s (1 - s)) * E) ∧
        ‖u s‖ ^ 2 ≤ C * (E + N) := by
  obtain ⟨C₁, hC₁, h⟩ := SeibergWitten.DiscSurface.exists_layers_le hK
  obtain ⟨C₂, hC₂, h'⟩ := SeibergWitten.DiscSurface.exists_layers_im_le hK
  refine ⟨max C₁ C₂, by positivity, fun {r L α β B m c u T} hr hL hα hβ hw hu hT hd hua hub => ?_⟩
  have hL0 : 0 ≤ L := by linarith [hα.1, hα.2]
  have hαβ : α ≤ β := hα.2.trans (zero_le_one.trans hβ.1)
  let π (j : Fin d) : EuclideanSpace ℂ (Fin d) →L[ℝ] ℂ :=
    (EuclideanSpace.proj j : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).restrictScalars ℝ
  have hj (j : Fin d) : ContDiff ℝ 1 fun s => u s j := (π j).contDiff.comp hu
  have hdj (j : Fin d) (s : ℝ) : deriv (fun s => u s j) s = deriv u s j :=
    ((π j).hasFDerivAt.comp_hasDerivAt s (hu.differentiable one_ne_zero s).hasDerivAt).deriv
  have h1 (j : Fin d) (s : ℝ) (hs : s ∈ Icc α β) :
      deriv (fun s => u s j) s - m j s * conj (u s j) + 2 * c j s * (u s j).im = T s j := by
    rw [hdj, hd s hs, PiLp.sub_apply, PiLp.smul_apply, wallMap_apply, smul_eq_mul]
    linear_combination -(m j s * conj (u s j) - 2 * c j s * (u s j).im) * I_mul_I
  let m' (j : Fin d) (s : ℝ) : ℝ := m j (min s 0) - m j (max s 1)
  have h2 (j : Fin d) {s : ℝ} (hs : s ≤ 0) : m' j s = m j s := by
    simp only [m']
    rw [min_eq_left hs, max_eq_right (hs.trans zero_le_one),
      ((hw j).page (right_mem_Icc.2 zero_le_one)).1, sub_zero]
  have h3 (j : Fin d) {s : ℝ} (hs : 1 ≤ s) : m' j s = -m j s := by
    simp only [m']
    rw [min_eq_right (zero_le_one.trans hs), max_eq_left hs,
      ((hw j).page (left_mem_Icc.2 zero_le_one)).1, zero_sub]
  have h4 (j : Fin d) {s : ℝ} (hs : s ∈ Icc 0 1) : m' j s = 0 := by
    simp only [m']
    rw [min_eq_right hs.1, max_eq_right hs.2, ((hw j).page (left_mem_Icc.2 zero_le_one)).1,
      ((hw j).page (right_mem_Icc.2 zero_le_one)).1, sub_zero]
  have h5 (j : Fin d) {s : ℝ} (hs : s ∈ Icc α β) :
      -(B j).indicator (fun _ => K / r) s ≤ m' j s := by
    have h6 : 0 ≤ (B j).indicator (fun _ => K / r) s :=
      indicator_nonneg (fun _ _ => by positivity) s
    rcases le_total s 0 with h7 | h7
    · rw [h2 j h7]
      exact (hw j).left ⟨hs.1, h7⟩
    · rcases le_total s 1 with h8 | h8
      · rw [h4 j ⟨h7, h8⟩]
        linarith
      · rw [h3 j h8]
        linarith [(hw j).right ⟨h8, hs.2⟩]
  have hB1 (j : Fin d) (s : ℝ) (hs : s ∈ Icc α β) (hB : s ∈ B j) :
      -(K / r) ≤ m' j s ∧ |c j s| ≤ K / r := by
    have h7 := h5 j hs
    have h8 := (hw j).shear hs
    rw [indicator_of_mem hB] at h7 h8
    exact ⟨h7, h8⟩
  have hB2 (j : Fin d) (s : ℝ) (hs : s ∈ Icc α β) (hB : s ∉ B j) : 0 ≤ m' j s ∧ c j s = 0 := by
    have h7 := h5 j hs
    have h8 := (hw j).shear hs
    rw [indicator_of_notMem hB] at h7 h8
    exact ⟨by linarith, abs_nonpos_iff.1 h8⟩
  have hm' (j : Fin d) : Continuous (m' j) := by fun_prop
  have huj0 (j : Fin d) := conj_eq_iff_im.1 (congrArg (fun v => v.ofLp j) hua)
  have huj1 (j : Fin d) := conj_eq_iff_im.1 (congrArg (fun v => v.ofLp j) hub)
  have h6 (j : Fin d) := h hr hL hα hβ (hw j).measurableSet (hw j).volume_le (hm' j)
    (c j).continuous (hB1 j) (hB2 j) (hj j) (huj0 j) (huj1 j)
  have h6' (j : Fin d) := h' hr hα hβ (hw j).measurableSet (hw j).volume_le (hm' j)
    (c j).continuous (hB1 j) (hB2 j) (hj j) (huj0 j) (huj1 j)
  have hTj (j : Fin d) : Continuous fun s => ‖T s j‖ ^ 2 := (((π j).continuous.comp hT).norm.pow 2)
  have huj (j : Fin d) : Continuous fun s => ‖u s j‖ ^ 2 := ((hj j).continuous.norm.pow 2)
  have h7 (j : Fin d) : (∫ x in α..0, ‖deriv (fun s => u s j) x - m' j x * conj (u x j) +
      2 * c j x * (u x j).im‖ ^ 2) + (∫ x in 0..1, ‖deriv (fun s => u s j) x‖ ^ 2) +
      (∫ x in 1..β, ‖deriv (fun s => u s j) x + m' j x * conj (u x j) +
        2 * c j x * (u x j).im‖ ^ 2) = ∫ s in α..β, ‖T s j‖ ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals ((hTj j).intervalIntegrable α 1)
      ((hTj j).intervalIntegrable 1 β), ← intervalIntegral.integral_add_adjacent_intervals
      ((hTj j).intervalIntegrable α 0) ((hTj j).intervalIntegrable 0 1)]
    congr 1
    · congr 1
      · refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le hα.2] at hs
        simp only
        rw [h2 j hs.2, h1 j s ⟨hs.1, hs.2.trans (zero_le_one.trans hβ.1)⟩]
      · refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le zero_le_one] at hs
        simp only
        rw [← h1 j s ⟨hα.2.trans hs.1, hs.2.trans hβ.1⟩, ((hw j).page hs).1, ((hw j).page hs).2]
        simp
    · refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hβ.1] at hs
      simp only
      rw [h3 j hs.1, ← h1 j s ⟨hα.2.trans (zero_le_one.trans hs.1), hs.2⟩]
      push_cast
      ring_nf
  have h8 (j : Fin d) : ∫ s in 0..1, ‖u s j‖ ^ 2 ≤ ∫ s in α..β, ‖u s j‖ ^ 2 :=
    intervalIntegral.integral_mono_interval hα.2 zero_le_one hβ.1
      (.of_forall fun s => by positivity) ((huj j).intervalIntegrable α β)
  have hsum {F : ℝ → EuclideanSpace ℂ (Fin d)} (hF : ∀ j, Continuous fun s => ‖F s j‖ ^ 2)
      (a b : ℝ) : ∫ s in a..b, ‖F s‖ ^ 2 = ∑ j, ∫ s in a..b, ‖F s j‖ ^ 2 := by
    rw [← intervalIntegral.integral_finsetSum fun j _ => (hF j).intervalIntegrable a b]
    exact intervalIntegral.integral_congr fun s _ => EuclideanSpace.norm_sq_eq _
  -- integrals with the coefficients of the wall
  have hW {f : Fin d → ℝ → ℝ} (hf : ∀ j, Continuous (f j)) {R : Fin d → ℝ}
      (hR : ∀ j, (∫ s in α..0, (|m' j s| + (B j).indicator (fun _ => K / r) s) * f j s ^ 2) +
        ∫ s in 1..β, (|m' j s| + (B j).indicator (fun _ => K / r) s) * f j s ^ 2 ≤ R j) :
      (∫ s in α..0, ∑ j, (|m j s| + (B j).indicator (fun _ => K / r) s) * f j s ^ 2) +
        ∫ s in 1..β, ∑ j, (|m j s| + (B j).indicator (fun _ => K / r) s) * f j s ^ 2 ≤
          ∑ j, R j := by
    have hwj (j : Fin d) (a b : ℝ) : IntervalIntegrable (fun s =>
        (|m j s| + (B j).indicator (fun _ => K / r) s) * f j s ^ 2) volume a b :=
      intervalIntegrable_weight (hw j).measurableSet (m j).continuous ((hf j).pow 2) a b
    rw [intervalIntegral.integral_finsetSum fun j _ => hwj j _ _,
      intervalIntegral.integral_finsetSum fun j _ => hwj j _ _, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => (hR j).trans' (add_le_add (le_of_eq ?_) (le_of_eq ?_))
    · refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hα.2] at hs
      rw [h2 j hs.2]
    · refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hβ.1] at hs
      rw [h3 j hs.1, abs_neg]
  have hE0 (j : Fin d) : 0 ≤ ∫ s in α..β, ‖T s j‖ ^ 2 :=
    intervalIntegral.integral_nonneg hαβ fun s _ => sq_nonneg _
  have hN0 (j : Fin d) : 0 ≤ ∫ s in 0..1, ‖u s j‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ => sq_nonneg _
  have hC1 := le_max_left C₁ C₂
  have hC2 := le_max_right C₁ C₂
  rw [hsum hTj, hsum huj]
  refine ⟨?_, fun ε hε => ?_, ?_, fun s hs => ⟨?_, ?_⟩⟩
  · rw [hsum huj, hsum huj, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ((h6 j).1).trans ?_
    rw [h7 j]
    have := hE0 j
    have := hN0 j
    gcongr
    exact h8 j
  · have := hε.1
    refine (hW (fun j => (hj j).continuous.norm) fun j => (h6 j).2 ε hε).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [h7 j]
    have := hE0 j
    have := hN0 j
    gcongr
    exact h8 j
  · refine (hW (fun j => continuous_im.comp (hj j).continuous) fun j => (h6' j).1).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [h7 j]
    have := hE0 j
    gcongr
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ((h6' j).2 s hs).1.trans ?_
    rw [h7 j]
    have := hE0 j
    have : 0 ≤ min s (1 - s) := le_min hs.1 (by linarith [hs.2])
    gcongr
  · rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ((h6' j).2 s hs).2.trans ?_
    rw [h7 j]
    have := hE0 j
    have := hN0 j
    gcongr
    exact h8 j

/-- **Walls in thin layers**, for a solution `u` of the equation with a wall and the right-hand side
`f`. -/
private theorem exists_wall_le_of_continuous {d : ℕ} {K : ℝ} (hK : 0 < K) : ∃ C > 0,
    ∀ {r L α β : ℝ} {B : Fin d → Set ℝ} {m c : Fin d → ℝ →ᵇ ℝ}
      {W : ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}, 0 < r → L ≤ 1 →
      α ∈ Icc (-L) 0 → β ∈ Icc 1 (1 + L) → (∀ j, IsThinWall K r α β (B j) (m j) (c j)) →
      (∀ s ∈ Icc α β, W s = wallMap (fun j => m j s) fun j => c j s) →
      ∀ (g : ℝ →ᵇ EuclideanSpace ℂ (Fin d)) (y : IntervalFunctions d α β),
        y =ᵐ[volume.restrict (Icc α β)] g →
        let u := intervalInverse α β y
        let f := y + fibreMul (volume.restrict (Icc α β)) 2 W u
        let E := ‖f - intervalMass α β • u‖ ^ 2
        ‖u - intervalInverse 0 1 (f + (intervalMass 0 1 - intervalMass α β) • u)‖ ^ 2 ≤
          C * (L * (E + ‖u‖ ^ 2)) ∧
        ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ M : ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d),
          (∀ s ∈ Icc 0 1, M s = 0) → (∀ s ∈ Icc α β, ∀ a, |⟪a, M s a⟫| ≤
            ∑ j, (|m j s| + (B j).indicator (fun _ => K / r) s) * ‖a j‖ ^ 2) →
          |⟪u, fibreMul (volume.restrict (Icc α β)) 2 M u⟫| ≤
            C * ((L + ε) * E + ε⁻¹ * ‖u‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_layers_le (d := d) hK
  refine ⟨C, hC, fun {r L α β B m c W} hr hL hα hβ hw hW g y hg => ?_⟩
  have hαβ : α < β := by linarith [hα.2, hβ.1]
  have hI : Icc 0 1 ⊆ Icc α β := Icc_subset_Icc hα.2 hβ.1
  obtain ⟨v, hv, hva, hvb, hu⟩ := exists_intervalInverse_eq hαβ subset_rfl g.continuous hg
  have hu : intervalInverse α β y =ᵐ[volume.restrict (Icc α β)] v := by
    filter_upwards [hu, ae_restrict_mem measurableSet_Icc] with s h1 h2
    rw [h1, indicator_of_mem h2]
  set u := intervalInverse α β y with hu'
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun s => (hv s).continuousAt
  have hdv : deriv v = fun s => I • (g s - (intervalMass α β : ℂ) • v s) :=
    funext fun s => (hv s).deriv
  have hv1 : ContDiff ℝ 1 v := contDiff_one_iff_deriv.2
    ⟨fun s => (hv s).differentiableAt, by rw [hdv]; fun_prop⟩
  let F (s : ℝ) : EuclideanSpace ℂ (Fin d) := g s + W s (v s)
  have hF : Continuous F := g.continuous.add (W.continuous.clm_apply hvc)
  let T (s : ℝ) : EuclideanSpace ℂ (Fin d) := I • (F s - (intervalMass α β : ℂ) • v s)
  have hT : Continuous T := by fun_prop
  have h1 := h hr hL hα hβ hw hv1 hT (fun s hs => by
    simp only [hdv, T, F, ← hW s hs]
    module) hva hvb
  set f := y + fibreMul (volume.restrict (Icc α β)) 2 W u with hf'
  have hf : f =ᵐ[volume.restrict (Icc α β)] F := by
    filter_upwards [Lp.coeFn_add y (fibreMul (volume.restrict (Icc α β)) 2 W u), hg,
      coeFn_fibreMul W u, hu] with s h2 h3 h4 h5
    rw [h2, Pi.add_apply, h3, h4, h5]
  have hE : ‖f - intervalMass α β • u‖ ^ 2 = ∫ s in α..β, ‖T s‖ ^ 2 := by
    refine (norm_sq_eq_integral hαβ.le
      (F := fun s => F s - (intervalMass α β : ℂ) • v s) ?_).trans ?_
    · filter_upwards [Lp.coeFn_sub f (intervalMass α β • u), Lp.coeFn_smul (intervalMass α β) u, hf,
        hu] with s h2 h3 h4 h5
      rw [h2, Pi.sub_apply, h3, Pi.smul_apply, h4, h5, coe_smul]
    · simp only [T, norm_smul, norm_I, one_mul]
  have hN := norm_sq_eq_integral hαβ.le hu
  dsimp only
  rw [hE, hN]
  refine ⟨?_, fun ε hε M hM hM' => ?_⟩
  · obtain ⟨z, hz, hz0, hz1, hzn⟩ := exists_rotation (v 0) (v 1)
    have hzc : Continuous z := continuous_iff_continuousAt.2 fun s => (hz s).continuousAt
    have h2 := intervalInverse_eq (α := α) (β := β) (u := fun s => v s - z s)
      (u' := fun s => I • (g s - (intervalMass α β : ℂ) • v s) - -(I * intervalMass 0 1 : ℂ) • z s)
      (f := f + (intervalMass 0 1 - intervalMass α β) • u) one_pos hI (by fun_prop) (by fun_prop)
      (fun s _ => (hv s).fun_sub (hz s)) hz0 hz1 (by
        have h3 : ∀ᵐ s ∂volume.restrict (Icc α β), (f + (intervalMass 0 1 - intervalMass α β) • u :
            IntervalFunctions d α β) s = F s + (intervalMass 0 1 - intervalMass α β) • v s := by
          filter_upwards [Lp.coeFn_add f ((intervalMass 0 1 - intervalMass α β) • u),
            Lp.coeFn_smul (intervalMass 0 1 - intervalMass α β) u, hf, hu] with s h2 h3 h4 h5
          rw [h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5]
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 h3] with s h4 hs
        have h5 : W s (v s) = 0 := by
          ext j
          rw [hW s (hI hs), wallMap_apply, ((hw j).page hs).1, ((hw j).page hs).2]
          simp
        rw [h4 (hI hs), ← coe_smul]
        simp only [F, h5]
        match_scalars
        · linear_combination I_mul_I
        · linear_combination -intervalMass α β * I_mul_I
        · linear_combination intervalMass 0 1 * I_mul_I)
    have h3 : (u - intervalInverse 0 1 (f + (intervalMass 0 1 - intervalMass α β) • u) :
        IntervalFunctions d α β) =ᵐ[volume.restrict (Icc α β)]
          fun s => if s ∈ Icc (0 : ℝ) 1 then z s else v s := by
      filter_upwards [Lp.coeFn_sub u (intervalInverse 0 1
        (f + (intervalMass 0 1 - intervalMass α β) • u)), h2, hu] with s h3 h4 h5
      rw [h3, Pi.sub_apply, h4, h5]
      by_cases hs : s ∈ Icc (0 : ℝ) 1
      · rw [indicator_of_mem hs, if_pos hs, sub_sub_cancel]
      · rw [indicator_of_notMem hs, if_neg hs, sub_zero]
    have h4 := integral_layers hα.2 hβ.1 (f := fun s => ‖v s‖ ^ 2) (g := fun s => ‖z s‖ ^ 2)
      (by fun_prop) (by fun_prop)
    rw [norm_sq_eq_integral hαβ.le h3]
    simp only [apply_ite (fun x : EuclideanSpace ℂ (Fin d) => ‖x‖ ^ 2)]
    refine (h4.trans ?_).trans_le h1.1
    simp only [hzn, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  · have h2 : Continuous fun s => |⟪v s, M s (v s)⟫| :=
      (hvc.inner (M.continuous.clm_apply hvc)).abs
    have h3 : ⟪u, fibreMul (volume.restrict (Icc α β)) 2 M u⟫ = ∫ s in α..β, ⟪v s, M s (v s)⟫ := by
      rw [intervalIntegral.integral_of_le hαβ.le, ← integral_Icc_eq_integral_Ioc, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_fibreMul M u, hu] with s h4 h5
      rw [h4, h5]
    have h4 : ∫ s in 0..1, |⟪v s, M s (v s)⟫| = 0 := by
      refine intervalIntegral.integral_zero_ae (.of_forall fun s hs => ?_)
      rw [uIoc_of_le zero_le_one] at hs
      rw [hM s (Ioc_subset_Icc_self hs), zero_apply, inner_zero_right, abs_zero]
    have h5 (a b : ℝ) : IntervalIntegrable (fun s =>
        ∑ j, (|m j s| + (B j).indicator (fun _ => K / r) s) * ‖v s j‖ ^ 2) volume a b := by
      rw [← Finset.sum_fn]
      exact .sum _ fun j _ => intervalIntegrable_weight (hw j).measurableSet (m j).continuous
        (f := fun s => ‖v s j‖ ^ 2) (by fun_prop) a b
    rw [h3]
    refine (intervalIntegral.abs_integral_le_integral_abs hαβ.le).trans ?_
    rw [← intervalIntegral.integral_add_adjacent_intervals (h2.intervalIntegrable α 0)
      (h2.intervalIntegrable 0 β), ← intervalIntegral.integral_add_adjacent_intervals
      (h2.intervalIntegrable 0 1) (h2.intervalIntegrable 1 β), h4, zero_add]
    refine le_trans (add_le_add ?_ ?_) (h1.2.1 ε hε)
    · exact intervalIntegral.integral_mono_on hα.2 (h2.intervalIntegrable _ _) (h5 _ _) fun s hs =>
        hM' s ⟨hs.1, hs.2.trans (zero_le_one.trans hβ.1)⟩ _
    · exact intervalIntegral.integral_mono_on hβ.1 (h2.intervalIntegrable _ _) (h5 _ _) fun s hs =>
        hM' s ⟨hα.2.trans (zero_le_one.trans hs.1), hs.2⟩ _

/-- **Walls in thin layers** hardly change the inverse of the derivative, and are small in mean. -/
theorem exists_wall_le (d : ℕ) {K : ℝ} (hK : 0 < K) : ∃ C > 0,
    ∀ {r L α β : ℝ} {B : Fin d → Set ℝ} {m c : Fin d → ℝ →ᵇ ℝ}
      {W : ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}, 0 < r → L ≤ 1 →
      α ∈ Icc (-L) 0 → β ∈ Icc 1 (1 + L) → (∀ j, IsThinWall K r α β (B j) (m j) (c j)) →
      (∀ s ∈ Icc α β, W s = wallMap (fun j => m j s) fun j => c j s) →
      ∀ y : IntervalFunctions d α β,
        let u := intervalInverse α β y
        let f := y + fibreMul (volume.restrict (Icc α β)) 2 W u
        ‖u - intervalInverse 0 1 f‖ ^ 2 ≤ C * (L * (‖f‖ ^ 2 + ‖u‖ ^ 2)) ∧
        ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ M : ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d),
          (∀ s ∈ Icc 0 1, M s = 0) → (∀ s ∈ Icc α β, ∀ a, |⟪a, M s a⟫| ≤
            ∑ j, (|m j s| + (B j).indicator (fun _ => K / r) s) * ‖a j‖ ^ 2) →
          |⟪u, fibreMul (volume.restrict (Icc α β)) 2 M u⟫| ≤
            C * ((L + ε) * ‖f‖ ^ 2 + ε⁻¹ * ‖u‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_wall_le_of_continuous (d := d) hK
  refine ⟨18 * C + 128, by positivity, fun {r L α β B m c W} hr hL hα hβ hw hW y => ?_⟩
  have hL0 : 0 ≤ L := by linarith [hα.1, hα.2]
  have hα1 : 1 ≤ β - α := by linarith [hα.2, hβ.1]
  have hα2 : β - α ≤ 1 + 2 * L := by linarith [hα.1, hβ.2]
  have h1 : 0 < intervalMass α β := div_pos Real.pi_pos (by linarith)
  have h2 : intervalMass α β ≤ 2 := by
    rw [intervalMass, div_le_iff₀ (by linarith)]
    linarith [Real.pi_le_four]
  have h3 : |intervalMass 0 1 - intervalMass α β| ≤ 4 * L := by
    have h4 : intervalMass 0 1 - intervalMass α β = intervalMass α β * (β - α - 1) := by
      rw [intervalMass, intervalMass]
      have h5 : β - α ≠ 0 := by linarith
      field_simp
      ring
    rw [h4, abs_of_nonneg (mul_nonneg h1.le (by linarith))]
    refine (mul_le_mul h2 (show β - α - 1 ≤ 2 * L by linarith) (by linarith) (by norm_num)).trans ?_
    linarith
  have h4 (u f : IntervalFunctions d α β) :
      ‖f - intervalMass α β • u‖ ^ 2 ≤ 2 * ‖f‖ ^ 2 + 8 * ‖u‖ ^ 2 := by
    have h5 := norm_sub_le f (intervalMass α β • u)
    rw [norm_smul, Real.norm_of_nonneg h1.le] at h5
    have h6 := mul_le_mul_of_nonneg_right h2 (norm_nonneg u)
    have h7 := pow_le_pow_left₀ (norm_nonneg _) (h5.trans (add_le_add_right h6 _)) 2
    nlinarith [sq_nonneg (‖f‖ - 2 * ‖u‖)]
  have h0 := BoundedContinuousFunction.toLp_denseRange (EuclideanSpace ℂ (Fin d))
    (volume.restrict (Icc α β)) ℝ (p := 2) (by simp)
  refine ⟨?_, fun ε hε M hM hM' => ?_⟩
  · refine h0.induction_on (p := fun y => ‖intervalInverse α β y - intervalInverse 0 1
      (y + fibreMul (volume.restrict (Icc α β)) 2 W (intervalInverse α β y))‖ ^ 2 ≤
        (18 * C + 128) * (L * (‖y + fibreMul (volume.restrict (Icc α β)) 2 W
          (intervalInverse α β y)‖ ^ 2 + ‖intervalInverse α β y‖ ^ 2))) y
      (isClosed_le (by fun_prop) (by fun_prop)) fun g => ?_
    have h5 := (h hr hL hα hβ hw hW g _ (BoundedContinuousFunction.coeFn_toLp (p := 2) (𝕜 := ℝ)
      (μ := volume.restrict (Icc α β)) g)).1
    set y := BoundedContinuousFunction.toLp 2 (volume.restrict (Icc α β)) ℝ g
    set u := intervalInverse α β y
    set f := y + fibreMul (volume.restrict (Icc α β)) 2 W u
    have h6 : ‖u - intervalInverse 0 1 f‖ ≤
        ‖u - intervalInverse 0 1 (f + (intervalMass 0 1 - intervalMass α β) • u)‖ +
          4 * L * (2 * ‖u‖) := by
      have h7 : u - intervalInverse 0 1 f =
          (u - intervalInverse 0 1 (f + (intervalMass 0 1 - intervalMass α β) • u)) +
            (intervalMass 0 1 - intervalMass α β) • intervalInverse 0 1 u := by
        rw [map_add _ f, map_smul]
        abel
      rw [h7]
      refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul h3 (by simpa using norm_intervalInverse_le zero_le_one u) (norm_nonneg _)
        (by positivity)
    have h7 := pow_le_pow_left₀ (norm_nonneg _) h6 2
    have h8 : L * (L * ‖u‖ ^ 2) ≤ 1 * (L * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_right hL (by positivity)
    have h9 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add_left (h4 u f) (‖u‖ ^ 2)) hL0) hC.le
    have h10 := sq_nonneg (‖u - intervalInverse 0 1
      (f + (intervalMass 0 1 - intervalMass α β) • u)‖ - 4 * L * (2 * ‖u‖))
    have h11 : 0 ≤ C * (L * ‖f‖ ^ 2) := by positivity
    have h12 : 0 ≤ L * ‖f‖ ^ 2 := by positivity
    nlinarith
  · refine h0.induction_on (p := fun y => |⟪intervalInverse α β y,
      fibreMul (volume.restrict (Icc α β)) 2 M (intervalInverse α β y)⟫| ≤
        (18 * C + 128) * ((L + ε) * ‖y + fibreMul (volume.restrict (Icc α β)) 2 W
          (intervalInverse α β y)‖ ^ 2 + ε⁻¹ * ‖intervalInverse α β y‖ ^ 2)) y
      (isClosed_le (by fun_prop) (by fun_prop)) fun g => ?_
    have h5 := (h hr hL hα hβ hw hW g _ (BoundedContinuousFunction.coeFn_toLp (p := 2) (𝕜 := ℝ)
      (μ := volume.restrict (Icc α β)) g)).2 ε hε M hM hM'
    set y := BoundedContinuousFunction.toLp 2 (volume.restrict (Icc α β)) ℝ g
    set u := intervalInverse α β y
    set f := y + fibreMul (volume.restrict (Icc α β)) 2 W u
    refine h5.trans ?_
    have h6 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε.1).2 hε.2
    have h7 := mul_le_mul_of_nonneg_left (h4 u f) (show 0 ≤ L + ε by linarith [hε.1])
    have h8 : (L + ε) * ‖u‖ ^ 2 ≤ 2 * ε⁻¹ * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [hε.2]) (sq_nonneg _)
    have h9 := mul_le_mul_of_nonneg_left h7 hC.le
    have h10 := mul_le_mul_of_nonneg_left h8 hC.le
    have h11 : 0 ≤ C * ((L + ε) * ‖f‖ ^ 2) :=
      mul_nonneg hC.le (mul_nonneg (by linarith [hε.1]) (sq_nonneg _))
    have h12 : 0 ≤ (L + ε) * ‖f‖ ^ 2 := mul_nonneg (by linarith [hε.1]) (sq_nonneg _)
    have h13 : 0 ≤ ε⁻¹ * ‖u‖ ^ 2 := by positivity
    nlinarith

end FloerAnalysis
