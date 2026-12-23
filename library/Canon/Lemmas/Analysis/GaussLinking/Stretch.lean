/-
The limit of the Gauss integral of two graphs over intervals of heights when the heights are
stretched.
-/
import Canon.Lemmas.Analysis.GaussLinking.PlaneIntegral

/-!
# The Gauss integral of stretched graphs

Two curves of `ℂ × ℝ` are given as graphs of complex functions `z` and `w` over intervals of
heights. When all heights are multiplied by `S`, the Gauss integral of the two curves tends to twice
the integral of the imaginary part of `d(z - w) / (z - w)` over their common heights.

## Main results

* `GaussLinking.tendsto_integral_stretch`: the limit in one variable.
* `GaussLinking.tendsto_integral_gaussIntegrand_stretch`: the limit of the Gauss integral.
-/

open MeasureTheory Set Filter Topology

namespace GaussLinking

/-! ### One variable -/

section Line

variable {γ δ u c B S : ℝ} {F N : ℝ → ℝ}

/-- The integral over the stretched interval, seen from the point `u`. -/
theorem integral_stretch_eq (hS : 0 < S) :
    ∫ v in Icc γ δ, S * F v / √(N v + (S * (u - v)) ^ 2) ^ 3 =
      ∫ x, (Icc γ δ).indicator F (u + S⁻¹ * x) / √(N (u + S⁻¹ * x) + x ^ 2) ^ 3 := by
  rw [← integral_indicator measurableSet_Icc]
  set φ : ℝ → ℝ := (Icc γ δ).indicator fun v => S * F v / √(N v + (S * (u - v)) ^ 2) ^ 3 with hφ
  have h1 : ∀ x, (Icc γ δ).indicator F (u + S⁻¹ * x) / √(N (u + S⁻¹ * x) + x ^ 2) ^ 3 =
      S⁻¹ * φ (u + S⁻¹ * x) := fun x => by
    have h2 : S * (u - (u + S⁻¹ * x)) = -x := by field_simp; ring
    by_cases hx : u + S⁻¹ * x ∈ Icc γ δ
    · rw [hφ, indicator_of_mem hx, indicator_of_mem hx, h2, neg_sq]
      field_simp
    · rw [hφ, indicator_of_notMem hx, indicator_of_notMem hx, zero_div, mul_zero]
  simp only [h1]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => φ (u + x)) S⁻¹, inv_inv,
    abs_of_pos hS, smul_eq_mul, inv_mul_cancel_left₀ hS.ne', integral_add_left_eq_self φ u]

/-- The kernel of the stretched interval is bounded by a function without `S`. -/
theorem inv_sqrt_cube_le (hc : 0 < c) (hS : 1 ≤ S) {n x : ℝ} (hn : 0 ≤ n)
    (hnc : c ^ 2 ≤ n + (S⁻¹ * x) ^ 2) : (√(n + x ^ 2) ^ 3)⁻¹ ≤ 2 / c * (c ^ 2 + x ^ 2)⁻¹ := by
  have h0 : 0 < S := one_pos.trans_le hS
  have h1 : (S⁻¹ * x) ^ 2 ≤ x ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg x)
      (pow_le_one₀ (inv_nonneg.2 h0.le) (inv_le_one_of_one_le₀ hS))
  have h4 : (c ^ 2 + x ^ 2) / 2 ≤ n + x ^ 2 := by linarith
  have h5 : c ^ 2 ≤ n + x ^ 2 := by linarith
  have h6 : 0 < c ^ 2 + x ^ 2 := by positivity
  have h7 : 0 < n + x ^ 2 := (half_pos h6).trans_le h4
  have h9 : c * ((c ^ 2 + x ^ 2) / 2) ≤ √(n + x ^ 2) ^ 3 := by
    rw [pow_succ' √(n + x ^ 2), Real.sq_sqrt h7.le]
    exact mul_le_mul (Real.le_sqrt_of_sq_le h5) h4 (half_pos h6).le (Real.sqrt_nonneg _)
  refine (inv_anti₀ (by positivity) h9).trans (le_of_eq ?_)
  field_simp

/-- The bound of the stretched integrand. -/
theorem norm_stretch_le (hc : 0 < c) (hS : 1 ≤ S) (hB : 0 ≤ B) (hF : ∀ v ∈ Icc γ δ, |F v| ≤ B)
    (hN : ∀ v ∈ Icc γ δ, 0 ≤ N v) (hNc : ∀ v ∈ Icc γ δ, c ^ 2 ≤ N v + (u - v) ^ 2) (x : ℝ) :
    ‖(Icc γ δ).indicator F (u + S⁻¹ * x) / √(N (u + S⁻¹ * x) + x ^ 2) ^ 3‖ ≤
      B * (2 / c * (c ^ 2 + x ^ 2)⁻¹) := by
  by_cases hx : u + S⁻¹ * x ∈ Icc γ δ
  · have h2 := hNc _ hx
    rw [sub_add_cancel_left, neg_sq] at h2
    rw [norm_div, indicator_of_mem hx, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3), div_eq_mul_inv]
    exact mul_le_mul (hF _ hx) (inv_sqrt_cube_le hc hS (hN _ hx) h2) (by positivity) hB
  · rw [indicator_of_notMem hx, zero_div, norm_zero]
    positivity

theorem integrable_stretchBound (hc : 0 < c) (B : ℝ) :
    Integrable fun x : ℝ => B * (2 / c * (c ^ 2 + x ^ 2)⁻¹) := by
  have h : Integrable fun x : ℝ => (1 + (c⁻¹ * x) ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.comp_mul_left' (inv_pos.2 hc).ne'
  refine ((h.const_mul (c ^ 2)⁻¹).const_mul (2 / c)).const_mul B |>.congr (ae_of_all _ fun x => ?_)
  have h1 : 0 < c ^ 2 + x ^ 2 := by positivity
  have h2 : 1 + (c⁻¹ * x) ^ 2 = (c ^ 2)⁻¹ * (c ^ 2 + x ^ 2) := by field_simp
  simp only
  rw [h2, mul_inv, inv_inv, inv_mul_cancel_left₀ (by positivity)]

theorem measurable_indicator_Icc (hF : ContinuousOn F (Icc γ δ)) :
    Measurable ((Icc γ δ).indicator F) := by
  classical
  rw [← piecewise_eq_indicator]
  exact hF.measurable_piecewise continuousOn_const measurableSet_Icc

theorem measurable_stretch (hFc : ContinuousOn F (Icc γ δ)) (hNc : ContinuousOn N (Icc γ δ))
    (u S : ℝ) : Measurable fun x : ℝ =>
      (Icc γ δ).indicator F (u + S⁻¹ * x) / √(N (u + S⁻¹ * x) + x ^ 2) ^ 3 := by
  have ha : Measurable fun x : ℝ => u + S⁻¹ * x := by fun_prop
  have h1 := (measurable_indicator_Icc hFc).comp ha
  have h2 := (measurable_indicator_Icc hNc).comp ha
  have h3 : (fun x : ℝ => (Icc γ δ).indicator F (u + S⁻¹ * x) /
      √(N (u + S⁻¹ * x) + x ^ 2) ^ 3) = fun x => (Icc γ δ).indicator F (u + S⁻¹ * x) /
        √((Icc γ δ).indicator N (u + S⁻¹ * x) + x ^ 2) ^ 3 := by
    funext x
    by_cases hx : u + S⁻¹ * x ∈ Icc γ δ
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, zero_div, zero_div]
  rw [h3]
  exact h1.div (((h2.add (measurable_id.pow_const 2)).sqrt).pow_const 3)

/-- The integral over the stretched interval is bounded by a number that depends on the distance
from the singularity only. -/
theorem abs_integral_stretch_le (hc : 0 < c) (hS : 1 ≤ S) (hB : 0 ≤ B)
    (hF : ∀ v ∈ Icc γ δ, |F v| ≤ B) (hN : ∀ v ∈ Icc γ δ, 0 ≤ N v)
    (hNc : ∀ v ∈ Icc γ δ, c ^ 2 ≤ N v + (u - v) ^ 2) :
    |∫ v in Icc γ δ, S * F v / √(N v + (S * (u - v)) ^ 2) ^ 3| ≤
      B * ∫ x : ℝ, 2 / c * (c ^ 2 + x ^ 2)⁻¹ := by
  rw [integral_stretch_eq (one_pos.trans_le hS), ← integral_const_mul]
  exact norm_integral_le_of_norm_le (integrable_stretchBound hc B)
    (ae_of_all _ (norm_stretch_le hc hS hB hF hN hNc))

/-- The limit over the stretched interval at a point inside it. -/
theorem tendsto_integral_stretch (hc : 0 < c) (hFc : ContinuousOn F (Icc γ δ))
    (hNcont : ContinuousOn N (Icc γ δ)) (hN : ∀ v ∈ Icc γ δ, 0 ≤ N v)
    (hNc : ∀ v ∈ Icc γ δ, c ^ 2 ≤ N v + (u - v) ^ 2) (hu : u ∈ Ioo γ δ) :
    Tendsto (fun S : ℝ => ∫ v in Icc γ δ, S * F v / √(N v + (S * (u - v)) ^ 2) ^ 3) atTop
      (𝓝 (2 * (F u / N u))) := by
  have hu' := Ioo_subset_Icc_self hu
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hFc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB u hu')
  have hNu : 0 < N u := by
    have := hNc u hu'
    rw [sub_self, zero_pow two_ne_zero, add_zero] at this
    exact (pow_pos hc 2).trans_le this
  have h1 : 2 * (F u / N u) = ∫ x : ℝ, F u / √(N u + x ^ 2) ^ 3 := by
    have h2 := integral_inv_sqrt_quadratic_cube (A := 1) (B := 0) (E := N u) one_pos (by simpa)
    simp only [one_mul, mul_zero, zero_mul, add_zero, Real.sqrt_one, mul_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h2
    simp only [div_eq_mul_one_div (F u)]
    rw [integral_const_mul]
    simp only [add_comm (N u)]
    rw [h2]
    ring
  rw [h1]
  refine Tendsto.congr' (f₁ := fun S : ℝ => ∫ x, (Icc γ δ).indicator F (u + S⁻¹ * x) /
    √(N (u + S⁻¹ * x) + x ^ 2) ^ 3) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with S hS
    exact (integral_stretch_eq hS).symm
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun S => (measurable_stretch hFc hNcont u S).aestronglyMeasurable)
    (by filter_upwards [eventually_ge_atTop 1] with S hS
        exact ae_of_all _ (norm_stretch_le hc hS hB0 hB hN hNc))
    (integrable_stretchBound hc B) (ae_of_all _ fun x => ?_)
  have h3 : Tendsto (fun S : ℝ => u + S⁻¹ * x) atTop (𝓝 u) := by
    simpa using (tendsto_inv_atTop_zero.mul_const x).const_add u
  have h4 : Tendsto (fun S : ℝ => (Icc γ δ).indicator F (u + S⁻¹ * x)) atTop (𝓝 (F u)) := by
    refine Tendsto.comp (g := (Icc γ δ).indicator F) ?_ h3
    refine Tendsto.congr' ?_ (hFc.continuousAt (Icc_mem_nhds hu.1 hu.2)).tendsto
    filter_upwards [Icc_mem_nhds hu.1 hu.2] with v hv
    exact (indicator_of_mem hv F).symm
  have h5 : Tendsto (fun S : ℝ => N (u + S⁻¹ * x)) atTop (𝓝 (N u)) :=
    (hNcont.continuousAt (Icc_mem_nhds hu.1 hu.2)).tendsto.comp h3
  refine h4.div ((((h5.add_const (x ^ 2)).sqrt).pow 3)) ?_
  have : 0 < N u + x ^ 2 := by positivity
  positivity

/-- The limit over the stretched interval at a point off the interval, or at a point where the
integrand vanishes. -/
theorem tendsto_integral_stretch_zero (hc : 0 < c) (hFc : ContinuousOn F (Icc γ δ))
    (hNcont : ContinuousOn N (Icc γ δ)) (hN : ∀ v ∈ Icc γ δ, 0 ≤ N v)
    (hNc : ∀ v ∈ Icc γ δ, c ^ 2 ≤ N v + (u - v) ^ 2) (hu : u ∈ Icc γ δ → F u = 0) :
    Tendsto (fun S : ℝ => ∫ v in Icc γ δ, S * F v / √(N v + (S * (u - v)) ^ 2) ^ 3) atTop
      (𝓝 0) := by
  obtain ⟨B', hB'⟩ := isCompact_Icc.exists_bound_of_continuousOn hFc
  set B := max B' 0 with hBdef
  have hB : ∀ v ∈ Icc γ δ, |F v| ≤ B := fun v hv => (hB' v hv).trans (le_max_left _ _)
  have h0 : Tendsto ((Icc γ δ).indicator F) (𝓝 u) (𝓝 0) := by
    by_cases h : u ∈ Icc γ δ
    · classical
      have h1 := (hFc u h).tendsto
      rw [hu h] at h1
      rw [← piecewise_eq_indicator]
      exact h1.piecewise tendsto_const_nhds
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h] with v hv
      exact (indicator_of_notMem hv F).symm
  have h1 : (0 : ℝ) = ∫ x : ℝ, (0 : ℝ) := (integral_zero ℝ ℝ).symm
  rw [h1]
  refine Tendsto.congr' (f₁ := fun S : ℝ => ∫ x, (Icc γ δ).indicator F (u + S⁻¹ * x) /
    √(N (u + S⁻¹ * x) + x ^ 2) ^ 3) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with S hS
    exact (integral_stretch_eq hS).symm
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun S => (measurable_stretch hFc hNcont u S).aestronglyMeasurable)
    (by filter_upwards [eventually_ge_atTop 1] with S hS
        exact ae_of_all _ (norm_stretch_le hc hS (le_max_right _ _) hB hN hNc))
    (integrable_stretchBound hc B) (ae_of_all _ fun x => ?_)
  have h3 : Tendsto (fun S : ℝ => u + S⁻¹ * x) atTop (𝓝 u) := by
    simpa using (tendsto_inv_atTop_zero.mul_const x).const_add u
  have h4 := (h0.comp h3).norm.mul_const (2 / c * (c ^ 2 + x ^ 2)⁻¹)
  rw [norm_zero, zero_mul] at h4
  refine squeeze_zero_norm' ?_ h4
  filter_upwards [eventually_ge_atTop 1] with S hS
  by_cases hx : u + S⁻¹ * x ∈ Icc γ δ
  · have h2 := hNc _ hx
    rw [sub_add_cancel_left, neg_sq] at h2
    rw [norm_div, Real.norm_eq_abs (√_ ^ 3), abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3),
      div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_sqrt_cube_le hc hS (hN _ hx) h2) (norm_nonneg _)
  · rw [indicator_of_notMem hx, zero_div, norm_zero]
    positivity

end Line

/-! ### Two variables -/

section Plane

variable {α β γ δ : ℝ} {z w z' w' : ℝ → ℂ}

/-- The points of two disjoint graphs over compact intervals keep a distance. -/
theorem exists_separation (hz : ContinuousOn z (Icc α β)) (hw : ContinuousOn w (Icc γ δ))
    (hne : ∀ u ∈ Icc α β ∩ Icc γ δ, z u ≠ w u) : ∃ c > 0, ∀ u ∈ Icc α β, ∀ v ∈ Icc γ δ,
      c ^ 2 ≤ Complex.normSq (z u - w v) + (u - v) ^ 2 := by
  have hc : ContinuousOn (fun q : ℝ × ℝ => Complex.normSq (z q.1 - w q.2) + (q.1 - q.2) ^ 2)
      (Icc α β ×ˢ Icc γ δ) := by
    have h1 := hz.comp continuousOn_fst fun q (hq : q ∈ Icc α β ×ˢ Icc γ δ) => hq.1
    have h2 := hw.comp continuousOn_snd fun q (hq : q ∈ Icc α β ×ˢ Icc γ δ) => hq.2
    exact (Complex.continuous_normSq.comp_continuousOn (h1.sub h2)).add
      ((continuousOn_fst.sub continuousOn_snd).pow 2)
  obtain ⟨a, ha, h⟩ := (isCompact_Icc.prod isCompact_Icc).exists_forall_le' hc (a := 0) fun q hq =>
      by
    rcases eq_or_ne q.1 q.2 with h | h
    · have h1 : z q.1 - w q.2 ≠ 0 := by
        rw [← h]
        exact sub_ne_zero.2 (hne _ ⟨hq.1, h ▸ hq.2⟩)
      have := Complex.normSq_pos.2 h1
      positivity
    · have h1 := Complex.normSq_nonneg (z q.1 - w q.2)
      have h2 : 0 < (q.1 - q.2) ^ 2 := by
        have := sub_ne_zero.2 h
        positivity
      linarith
  refine ⟨√a, Real.sqrt_pos.2 ha, fun u hu v hv => ?_⟩
  rw [Real.sq_sqrt ha.le]
  exact h (u, v) ⟨hu, hv⟩

/-- The part of the stretched Gauss integrand of two graphs that contains the slope of the first one
only. -/
noncomputable def stretchHalf (z w z' : ℝ → ℂ) (S : ℝ) (q : ℝ × ℝ) : ℝ :=
  S * (z' q.1 * (starRingEnd ℂ) (z q.1 - w q.2)).im /
    √(Complex.normSq (z q.1 - w q.2) + (S * (q.1 - q.2)) ^ 2) ^ 3

/-- The stretched distance is at least the distance. -/
theorem le_sqrt_stretch {c S n h : ℝ} (hS : 1 ≤ S) (h0 : c ^ 2 ≤ n + h ^ 2) :
    c ≤ √(n + (S * h) ^ 2) := by
  refine Real.le_sqrt_of_sq_le (h0.trans (add_le_add_right ?_ n))
  rw [mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg h) (one_le_pow₀ hS)

theorem integrable_stretchHalf (hz : ContinuousOn z (Icc α β)) (hw : ContinuousOn w (Icc γ δ))
    (hz' : IntegrableOn z' (Icc α β)) (hne : ∀ u ∈ Icc α β ∩ Icc γ δ, z u ≠ w u) {S : ℝ}
    (hS : 1 ≤ S) : Integrable (stretchHalf z w z' S)
      ((volume.restrict (Icc α β)).prod (volume.restrict (Icc γ δ))) := by
  obtain ⟨c, hc, hsep⟩ := exists_separation hz hw hne
  obtain ⟨Z, hZ⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  obtain ⟨W, hW⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  have h1 : AEStronglyMeasurable (fun q : ℝ × ℝ => z' q.1)
      ((volume.restrict (Icc α β)).prod (volume.restrict (Icc γ δ))) :=
    hz'.aestronglyMeasurable.comp_fst
  have h2 : AEStronglyMeasurable (fun q : ℝ × ℝ => z q.1 - w q.2)
      ((volume.restrict (Icc α β)).prod (volume.restrict (Icc γ δ))) :=
    (hz.aestronglyMeasurable measurableSet_Icc).comp_fst.sub
      (hw.aestronglyMeasurable measurableSet_Icc).comp_snd
  have h4 := Complex.measurable_im.comp_aemeasurable (h1.aemeasurable.mul
    (Complex.continuous_conj.measurable.comp_aemeasurable h2.aemeasurable))
  have h5 := Complex.continuous_normSq.measurable.comp_aemeasurable h2.aemeasurable
  have h6 : Measurable fun q : ℝ × ℝ => (S * (q.1 - q.2)) ^ 2 := by fun_prop
  have h3 : AEMeasurable (stretchHalf z w z' S)
      ((volume.restrict (Icc α β)).prod (volume.restrict (Icc γ δ))) :=
    (h4.const_mul S).div ((h5.add h6.aemeasurable).sqrt.pow_const 3)
  have h7 : Integrable (fun q : ℝ × ℝ => S * (‖z' q.1‖ * (Z + W)) * (c ^ 3)⁻¹)
      ((volume.restrict (Icc α β)).prod (volume.restrict (Icc γ δ))) :=
    (((Integrable.comp_fst hz' _).norm.mul_const _).const_mul S).mul_const _
  refine h7.mono' h3.aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with q hq
  have h8 := le_sqrt_stretch hS (hsep q.1 hq.1 q.2 hq.2)
  have h0 : 0 < S := one_pos.trans_le hS
  rw [stretchHalf, norm_div, norm_mul, Real.norm_of_nonneg h0.le, Real.norm_of_nonneg
    (pow_nonneg (Real.sqrt_nonneg _) 3), div_eq_mul_inv]
  refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ h0.le) (inv_anti₀ (pow_pos hc 3)
    (pow_le_pow_left₀ hc.le h8 3)) (by positivity) ?_
  · refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hZ _ hq.1) (hW _ hq.2)))
      (norm_nonneg _)
  · have h9 := (norm_nonneg _).trans (hZ _ hq.1)
    have h10 := (norm_nonneg _).trans (hW _ hq.2)
    positivity

/-- The limit of one half of the stretched Gauss integral. -/
theorem tendsto_integral_stretchHalf (hz : ContinuousOn z (Icc α β)) (hw : ContinuousOn w (Icc γ δ))
    (hz' : IntegrableOn z' (Icc α β)) (hne : ∀ u ∈ Icc α β ∩ Icc γ δ, z u ≠ w u) :
    Tendsto (fun S : ℝ => ∫ u in Icc α β, ∫ v in Icc γ δ, stretchHalf z w z' S (u, v)) atTop
      (𝓝 (2 * ∫ u in Icc α β ∩ Icc γ δ, (z' u / (z u - w u)).im)) := by
  obtain ⟨c, hc, hsep⟩ := exists_separation hz hw hne
  obtain ⟨Z, hZ⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  obtain ⟨W, hW⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  set K := ∫ x : ℝ, 2 / c * (c ^ 2 + x ^ 2)⁻¹ with hK
  have hFc : ∀ u, ContinuousOn (fun v => (z' u * (starRingEnd ℂ) (z u - w v)).im) (Icc γ δ) :=
    fun u => Complex.continuous_im.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_conj.comp_continuousOn (continuousOn_const.sub hw)))
  have hNc : ∀ u, ContinuousOn (fun v => Complex.normSq (z u - w v)) (Icc γ δ) :=
    fun u => Complex.continuous_normSq.comp_continuousOn (continuousOn_const.sub hw)
  rw [← integral_const_mul, ← setIntegral_indicator measurableSet_Icc]
  refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖z' u‖ * (|Z| + |W|) * K)
    ?_ ?_ ((hz'.norm.mul_const _).mul_const K) ?_
  · filter_upwards [eventually_ge_atTop 1] with S hS
    exact (integrable_stretchHalf hz hw hz' hne hS).integral_prod_left.aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 1] with S hS
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    refine abs_integral_stretch_le hc hS (by positivity) (fun v hv => ?_)
      (fun v _ => Complex.normSq_nonneg _) (hsep u hu)
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add ((hZ u hu).trans (le_abs_self Z)) ((hW v hv).trans (le_abs_self W))))
      (norm_nonneg _)
  · have h1 : ∀ᵐ u : ℝ ∂(volume.restrict (Icc α β)), u ≠ γ ∧ u ≠ δ :=
      ae_restrict_of_ae ((Measure.ae_ne volume γ).and (Measure.ae_ne volume δ))
    filter_upwards [ae_restrict_mem measurableSet_Icc, h1] with u hu hu'
    by_cases h : u ∈ Icc γ δ
    · have h2 := tendsto_integral_stretch hc (hFc u) (hNc u) (fun v _ => Complex.normSq_nonneg _)
        (hsep u hu) ⟨lt_of_le_of_ne h.1 hu'.1.symm, lt_of_le_of_ne h.2 hu'.2⟩
      rw [indicator_of_mem h, div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.im_mul_ofReal,
        ← div_eq_mul_inv]
      exact h2
    · rw [indicator_of_notMem h]
      exact tendsto_integral_stretch_zero hc (hFc u) (hNc u) (fun v _ => Complex.normSq_nonneg _)
        (hsep u hu) fun h' => absurd h' h

/-- The part of the stretched Gauss integrand of two graphs that contains both slopes. -/
noncomputable def stretchMixed (z w z' w' : ℝ → ℂ) (S : ℝ) (q : ℝ × ℝ) : ℝ :=
  S * (q.1 - q.2) * ((starRingEnd ℂ) (z' q.1) * w' q.2).im /
    √(Complex.normSq (z q.1 - w q.2) + (S * (q.1 - q.2)) ^ 2) ^ 3

theorem gaussIntegrand_stretch (z w z' w' : ℝ → ℂ) (S : ℝ) (q : ℝ × ℝ) :
    gaussIntegrand ((z' q.1).re, (z' q.1).im, S) ((w' q.2).re, (w' q.2).im, S)
        ((z q.1 - w q.2).re, (z q.1 - w q.2).im, S * (q.1 - q.2)) =
      stretchHalf z w z' S q + stretchHalf w z w' S q.swap + stretchMixed z w z' w' S q := by
  have h1 : dot3 ((z q.1 - w q.2).re, (z q.1 - w q.2).im, S * (q.1 - q.2))
      ((z q.1 - w q.2).re, (z q.1 - w q.2).im, S * (q.1 - q.2)) =
      Complex.normSq (z q.1 - w q.2) + (S * (q.1 - q.2)) ^ 2 := by
    simp only [dot3, Complex.normSq_apply]
    ring
  have h2 : Complex.normSq (w q.2 - z q.1) + (S * (q.2 - q.1)) ^ 2 =
      Complex.normSq (z q.1 - w q.2) + (S * (q.1 - q.2)) ^ 2 := by
    rw [← Complex.normSq_neg, neg_sub]
    ring
  rw [gaussIntegrand, h1, stretchHalf, stretchHalf, stretchMixed, Prod.fst_swap, Prod.snd_swap, h2,
    ← add_div, ← add_div]
  congr 1
  simp only [det3, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

theorem norm_stretchMixed_le {r S : ℝ} {q : ℝ × ℝ} (hr : 0 < r)
    (h : r ≤ √(Complex.normSq (z q.1 - w q.2) + (S * (q.1 - q.2)) ^ 2)) :
    ‖stretchMixed z w z' w' S q‖ ≤ ‖z' q.1‖ * ‖w' q.2‖ * (r ^ 2)⁻¹ := by
  have h2 : |S * (q.1 - q.2)| ≤ √(Complex.normSq (z q.1 - w q.2) + (S * (q.1 - q.2)) ^ 2) :=
    Real.abs_le_sqrt (le_add_of_nonneg_left (Complex.normSq_nonneg _))
  rw [stretchMixed]
  set R := √(Complex.normSq (z q.1 - w q.2) + (S * (q.1 - q.2)) ^ 2)
  have hR : 0 < R := hr.trans_le h
  have h3 : |((starRingEnd ℂ) (z' q.1) * w' q.2).im| ≤ ‖z' q.1‖ * ‖w' q.2‖ := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
  rw [norm_div, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg
    (pow_nonneg hR.le 3), div_le_iff₀ (pow_pos hR 3)]
  calc |S * (q.1 - q.2)| * |((starRingEnd ℂ) (z' q.1) * w' q.2).im|
      ≤ R * (‖z' q.1‖ * ‖w' q.2‖) := mul_le_mul h2 h3 (abs_nonneg _) hR.le
    _ = ‖z' q.1‖ * ‖w' q.2‖ * (R ^ 2)⁻¹ * R ^ 3 := by field_simp
    _ ≤ ‖z' q.1‖ * ‖w' q.2‖ * (r ^ 2)⁻¹ * R ^ 3 := by gcongr

/-- The mixed part tends to zero at every point. -/
theorem tendsto_stretchMixed (z w z' w' : ℝ → ℂ) (q : ℝ × ℝ) :
    Tendsto (fun S : ℝ => stretchMixed z w z' w' S q) atTop (𝓝 0) := by
  rcases eq_or_ne q.1 q.2 with h | h
  · simp [stretchMixed, h]
  · have h1 : 0 < |q.1 - q.2| := abs_pos.2 (sub_ne_zero.2 h)
    have h2 : Tendsto (fun S : ℝ => ‖z' q.1‖ * ‖w' q.2‖ * ((|S| * |q.1 - q.2|) ^ 2)⁻¹) atTop
        (𝓝 (‖z' q.1‖ * ‖w' q.2‖ * 0)) :=
      (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp
        (tendsto_abs_atTop_atTop.atTop_mul_const h1))).const_mul _
    rw [mul_zero] at h2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_gt_atTop 0] with S hS
    refine norm_stretchMixed_le (mul_pos (abs_pos.2 hS.ne') h1) ?_
    rw [← abs_mul]
    exact Real.abs_le_sqrt (le_add_of_nonneg_left (Complex.normSq_nonneg _))

theorem aestronglyMeasurable_stretchMixed (hz : ContinuousOn z (Icc α β))
    (hw : ContinuousOn w (Icc γ δ)) (hz' : IntegrableOn z' (Icc α β))
    (hw' : IntegrableOn w' (Icc γ δ)) (S : ℝ) : AEStronglyMeasurable (stretchMixed z w z' w' S)
      ((volume.restrict (Icc α β)).prod (volume.restrict (Icc γ δ))) := by
  have h1 : AEStronglyMeasurable (fun q : ℝ × ℝ => z q.1 - w q.2)
      ((volume.restrict (Icc α β)).prod (volume.restrict (Icc γ δ))) :=
    (hz.aestronglyMeasurable measurableSet_Icc).comp_fst.sub
      (hw.aestronglyMeasurable measurableSet_Icc).comp_snd
  have h2 : AEMeasurable (fun q : ℝ × ℝ => ((starRingEnd ℂ) (z' q.1) * w' q.2).im)
      ((volume.restrict (Icc α β)).prod (volume.restrict (Icc γ δ))) :=
    Complex.measurable_im.comp_aemeasurable ((Complex.continuous_conj.measurable.comp_aemeasurable
      hz'.aestronglyMeasurable.comp_fst.aemeasurable).mul
      hw'.aestronglyMeasurable.comp_snd.aemeasurable)
  have h3 := Complex.continuous_normSq.measurable.comp_aemeasurable h1.aemeasurable
  have h4 : Measurable fun q : ℝ × ℝ => S * (q.1 - q.2) := by fun_prop
  exact ((h4.aemeasurable.mul h2).div
    ((h3.add (h4.pow_const 2).aemeasurable).sqrt.pow_const 3)).aestronglyMeasurable

theorem ae_norm_stretchMixed_le {c S : ℝ} (hc : 0 < c) (hS : 1 ≤ S)
    (hsep : ∀ u ∈ Icc α β, ∀ v ∈ Icc γ δ, c ^ 2 ≤ Complex.normSq (z u - w v) + (u - v) ^ 2) :
    ∀ᵐ q ∂((volume.restrict (Icc α β)).prod (volume.restrict (Icc γ δ))),
      ‖stretchMixed z w z' w' S q‖ ≤ ‖z' q.1‖ * ‖w' q.2‖ * (c ^ 2)⁻¹ := by
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with q hq
  exact norm_stretchMixed_le hc (le_sqrt_stretch hS (hsep q.1 hq.1 q.2 hq.2))

theorem integrable_stretchMixed (hz : ContinuousOn z (Icc α β)) (hw : ContinuousOn w (Icc γ δ))
    (hz' : IntegrableOn z' (Icc α β)) (hw' : IntegrableOn w' (Icc γ δ))
    (hne : ∀ u ∈ Icc α β ∩ Icc γ δ, z u ≠ w u) {S : ℝ} (hS : 1 ≤ S) :
    Integrable (stretchMixed z w z' w' S)
      ((volume.restrict (Icc α β)).prod (volume.restrict (Icc γ δ))) := by
  obtain ⟨c, hc, hsep⟩ := exists_separation hz hw hne
  exact ((hz'.norm.mul_prod hw'.norm).mul_const _).mono'
    (aestronglyMeasurable_stretchMixed hz hw hz' hw' S) (ae_norm_stretchMixed_le hc hS hsep)

/-- The limit of the mixed part of the stretched Gauss integral. -/
theorem tendsto_integral_stretchMixed (hz : ContinuousOn z (Icc α β))
    (hw : ContinuousOn w (Icc γ δ)) (hz' : IntegrableOn z' (Icc α β))
    (hw' : IntegrableOn w' (Icc γ δ)) (hne : ∀ u ∈ Icc α β ∩ Icc γ δ, z u ≠ w u) :
    Tendsto (fun S : ℝ => ∫ q, stretchMixed z w z' w' S q
      ∂((volume.restrict (Icc α β)).prod (volume.restrict (Icc γ δ)))) atTop (𝓝 0) := by
  obtain ⟨c, hc, hsep⟩ := exists_separation hz hw hne
  rw [← integral_zero (ℝ × ℝ) ℝ (μ := (volume.restrict (Icc α β)).prod (volume.restrict (Icc γ δ)))]
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun S => aestronglyMeasurable_stretchMixed hz hw hz' hw' S)
    (by filter_upwards [eventually_ge_atTop 1] with S hS using ae_norm_stretchMixed_le hc hS hsep)
    ((hz'.norm.mul_prod hw'.norm).mul_const _) (ae_of_all _ fun q => tendsto_stretchMixed _ _ _ _ q)

/-! ### The Gauss integral -/

/-- The Gauss integrand of two stretched graphs is integrable. -/
theorem integrable_gaussIntegrand_stretch (hz : ContinuousOn z (Icc α β))
    (hw : ContinuousOn w (Icc γ δ)) (hz' : IntegrableOn z' (Icc α β))
    (hw' : IntegrableOn w' (Icc γ δ)) (hne : ∀ u ∈ Icc α β ∩ Icc γ δ, z u ≠ w u) {S : ℝ}
    (hS : 1 ≤ S) :
    Integrable (fun q : ℝ × ℝ => gaussIntegrand ((z' q.1).re, (z' q.1).im, S)
        ((w' q.2).re, (w' q.2).im, S) ((z q.1 - w q.2).re, (z q.1 - w q.2).im, S * (q.1 - q.2)))
      ((volume.restrict (Icc α β)).prod (volume.restrict (Icc γ δ))) := by
  simp only [gaussIntegrand_stretch z w z' w']
  exact ((integrable_stretchHalf hz hw hz' hne hS).add
    (integrable_stretchHalf hw hz hw' (fun v hv => (hne v hv.symm).symm) hS).swap).add
    (integrable_stretchMixed hz hw hz' hw' hne hS)

/-- **The limit of the Gauss integral of stretched graphs.** -/
theorem tendsto_integral_gaussIntegrand_stretch (hz : ContinuousOn z (Icc α β))
    (hw : ContinuousOn w (Icc γ δ)) (hz' : IntegrableOn z' (Icc α β))
    (hw' : IntegrableOn w' (Icc γ δ)) (hne : ∀ u ∈ Icc α β ∩ Icc γ δ, z u ≠ w u) :
    Tendsto (fun S : ℝ => ∫ u in Icc α β, ∫ v in Icc γ δ, gaussIntegrand
        ((z' u).re, (z' u).im, S) ((w' v).re, (w' v).im, S)
        ((z u - w v).re, (z u - w v).im, S * (u - v))) atTop
      (𝓝 (2 * ∫ u in Icc α β ∩ Icc γ δ, ((z' u - w' u) / (z u - w u)).im)) := by
  have hne' : ∀ v ∈ Icc γ δ ∩ Icc α β, w v ≠ z v := fun v hv => (hne v hv.symm).symm
  have hlim := ((tendsto_integral_stretchHalf hz hw hz' hne).add
    (tendsto_integral_stretchHalf hw hz hw' hne')).add
    (tendsto_integral_stretchMixed hz hw hz' hw' hne)
  have hsum : 2 * (∫ u in Icc α β ∩ Icc γ δ, ((z' u - w' u) / (z u - w u)).im) =
      2 * (∫ u in Icc α β ∩ Icc γ δ, (z' u / (z u - w u)).im) +
        2 * (∫ v in Icc γ δ ∩ Icc α β, (w' v / (w v - z v)).im) + 0 := by
    have hK : IsCompact (Icc α β ∩ Icc γ δ) := isCompact_Icc.inter isCompact_Icc
    have hinv : ContinuousOn (fun u => (z u - w u)⁻¹) (Icc α β ∩ Icc γ δ) :=
      ((hz.mono inter_subset_left).sub (hw.mono inter_subset_right)).inv₀ fun u hu =>
        sub_ne_zero.2 (hne u hu)
    have h1 := ((hz'.mono_set inter_subset_left).mul_continuousOn hinv hK).im
    have h2 := ((hw'.mono_set inter_subset_right).mul_continuousOn hinv hK).im
    rw [add_zero, inter_comm (Icc γ δ), ← mul_add]
    congr 1
    have h3 : ∀ u, (w' u / (w u - z u)).im = -(w' u * (z u - w u)⁻¹).im := fun u => by
      rw [← neg_sub (z u), div_neg, Complex.neg_im, div_eq_mul_inv]
    have h4 : ∀ u, ((z' u - w' u) / (z u - w u)).im =
        (z' u * (z u - w u)⁻¹).im - (w' u * (z u - w u)⁻¹).im := fun u => by
      rw [div_eq_mul_inv, sub_mul, Complex.sub_im]
    simp only [h3, h4, integral_neg]
    rw [← sub_eq_add_neg]
    simp only [div_eq_mul_inv]
    exact integral_sub h1 h2
  rw [hsum]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with S hS
  have hA := integrable_stretchHalf hz hw hz' hne hS
  have hB := integrable_stretchHalf hw hz hw' hne' hS
  have hC := integrable_stretchMixed hz hw hz' hw' hne hS
  refine Eq.trans ?_ (integral_prod _ (integrable_gaussIntegrand_stretch hz hw hz' hw' hne hS))
  simp only [gaussIntegrand_stretch z w z' w']
  refine Eq.trans ?_ ((integral_add (hA.add hB.swap) hC).trans
    (congrArg (· + _) (integral_add hA hB.swap))).symm
  rw [integral_prod _ hA]
  exact congrArg (_ + · + _) ((integral_prod_swap _).trans (integral_prod _ hB)).symm

end Plane

end GaussLinking
