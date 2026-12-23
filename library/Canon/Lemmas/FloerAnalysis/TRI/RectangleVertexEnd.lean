/-
The ends of a rectangle in the exact coordinates at its middle vertices.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSubsequence
import Canon.Lemmas.FloerAnalysis.TRI.PunctureCoordinate
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexChart
import Canon.Lemmas.FloerAnalysis.TRI.HalfStripEnd

/-!
# The ends in the exact coordinates at a middle vertex

The chart at the vertex `heightPoint c`, moved by `δ`, parametrises an end there that depends
continuously on `(c, δ)`, tends to the vertex and avoids the others.  A uniform end in this chart
is a limit at the vertex.  Deep in the end it differs from the end at the puncture `c` by a
translation in the time up to an error that tends to zero uniformly for bounded `δ`.

## Main definitions

* `FloerAnalysis.vertexEnd`: the end in the chart.

## Main results

* `FloerAnalysis.tendsto_heightPoint_of_vertexEnd`: the limit at the vertex.
* `FloerAnalysis.exists_punctureEnd_eq_vertexEnd`: the change of coordinate.
-/

open Complex Set Filter Topology Metric
open HeegaardFloer (diskExtension stripMap)
open scoped Real

noncomputable section

namespace FloerAnalysis

/-- The lines of the charts are continuous in the vertex, the translation and the point. -/
theorem continuous_vertexChart_line {Y : Type*} [TopologicalSpace Y] {c δ s t : Y → ℝ}
    (hc : Continuous c) (hδ : Continuous δ) (hs : Continuous s) (ht : Continuous t)
    (hst : ∀ y, s y ∈ Icc (0 : ℝ) 1) :
    Continuous fun y => vertexChart (c y) (δ y) ((s y : ℂ) + (t y : ℂ) * I) :=
  contDiffOn_vertexChart.continuousOn.comp_continuous
    (f := fun y => ((c y, δ y), (s y, t y))) ((hc.prodMk hδ).prodMk (hs.prodMk ht))
    fun y => mk_mem_prod (mem_univ _) (mk_mem_prod (hst y) (mem_univ _))

/-- The end in the chart at the vertex `heightPoint c` moved by `δ`, started at the time `τ`. -/
def vertexEnd (c δ τ : ℝ) : C(Icc (0 : ℝ) 1 × ℝ, closedBall (0 : ℂ) 1) where
  toFun p := ⟨vertexChart c δ ((p.1 : ℝ) + ((-(p.2 + τ) : ℝ) : ℂ) * I),
    mem_closedBall_zero_iff.2 (norm_vertexChart_le c δ (by simp))⟩
  continuous_toFun := (continuous_vertexChart_line continuous_const continuous_const
    (continuous_subtype_val.comp continuous_fst) (continuous_snd.add continuous_const).neg
    fun p => p.1.2).subtype_mk _

/-- The ends converge with the vertex and the translation. -/
theorem tendsto_vertexEnd {c δ : ℕ → ℝ} {c₀ δ₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀))
    (hδ : Tendsto δ atTop (𝓝 δ₀)) (τ : ℝ) :
    Tendsto (fun n => vertexEnd (c n) (δ n) τ) atTop (𝓝 (vertexEnd c₀ δ₀ τ)) := by
  have h : Continuous fun a : ℝ × ℝ => vertexEnd a.1 a.2 τ :=
    ContinuousMap.continuous_of_continuous_uncurry _ ((continuous_vertexChart_line
      (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
      ((continuous_snd.comp continuous_snd).add continuous_const).neg
      fun a => a.2.1.2).subtype_mk _)
  have h' := (h.tendsto (c₀, δ₀)).comp (hc.prodMk_nhds hδ)
  simpa only [Function.comp_def] using h'

/-- The end tends to its vertex. -/
theorem exists_dist_vertexEnd_lt (c δ τ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ s t, T ≤ t → dist (vertexEnd c δ τ (s, t)) (heightPoint c) < ε := by
  obtain ⟨R, hR⟩ := exists_dist_vertexChart_lt (max |c| |δ|) hε
  refine ⟨R - τ + 1, fun s t ht => hR c δ (le_max_left _ _) (le_max_right _ _) _ (by simp) ?_⟩
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add]
  linarith

/-- Started late enough, the end avoids the vertices at positive times. -/
theorem vertexEnd_notMem {c δ h τ : ℝ} (hh : 0 < h) (hc : c = 0 ∨ c = h)
    (hτ : |δ| + 2 / (1 - Real.exp (-(π * h))) ≤ Real.exp (π * τ)) (s : Icc (0 : ℝ) 1) {t : ℝ}
    (ht : 0 < t) : vertexEnd c δ τ (s, t) ∉ range (rectangleVertex h) := fun hmem => by
  rw [← coe_mem_rectangleCorners] at hmem
  refine vertexChart_notMem_rectangleCorners hh hc hτ (w := (s : ℝ) + ((-(t + τ) : ℝ) : ℂ) * I)
    (by simp) ?_ hmem
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add]
  linarith

/-- A slice of the end is a line of the map in the chart. -/
theorem arcSlice_vertexEnd {X : Type*} [MetricSpace X] (c δ τ : ℝ)
    (u : C(closedBall (0 : ℂ) 1, X)) (t : ℝ) (s : Icc (0 : ℝ) 1) :
    arcSlice (vertexEnd c δ τ) u t s =
      vertexForm c δ (diskExtension u) ((s : ℝ), -(t + τ)) := by
  rw [vertexForm, diskExtension, dif_pos (mem_closedBall_zero_iff.2 (norm_vertexChart_le c δ
    (by simp)))]
  rfl

section Limit

variable {X W : Type*} [MetricSpace X] [NormedAddCommGroup W] {e : X → W} {c δ : ℝ} {q : X}

/-- A map with a uniform end in the chart at a vertex has a limit at the vertex. -/
theorem tendsto_heightPoint_of_vertexEnd {g : closedBall (0 : ℂ) 1 → X} {f : ℂ → X}
    (hf : ∀ z : closedBall (0 : ℂ) 1, f (z : ℂ) = g z)
    (hdown : ∀ ε > 0, ∃ r > 0, ∀ x y, dist (e x) (e y) < r → dist x y < ε)
    (hend : ∀ ε > 0, ∃ R, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine (-1) R,
      dist (e (vertexForm c δ f z)) (e q) < ε) :
    Tendsto g (𝓝[≠] heightPoint c) (𝓝 q) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨r, hr, hr'⟩ := hdown ε hε
  obtain ⟨R, hR⟩ := hend r hr
  obtain ⟨η, hη, hnear⟩ := exists_eq_vertexChart_of_near (max |c| |δ|) R
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hη), self_mem_nhdsWithin]
    with y hy hyne
  obtain ⟨w, hw, him, hwy⟩ := (hnear c δ (le_max_left _ _) (le_max_right _ _) y
    (mem_closedBall_zero_iff.1 y.2) hy).resolve_left fun h => hyne (Subtype.ext h)
  refine hr' _ _ ?_
  have h := hR (w.re, w.im) ⟨hw, by simp [halfLine]; linarith⟩
  rwa [vertexForm, re_add_im, hwy, hf] at h

/-- A uniform end in the chart at a vertex determines the value there. -/
theorem eq_of_vertexEnd (he : Continuous e) (hinj : Function.Injective e)
    (U : C(closedBall (0 : ℂ) 1, X))
    (hend : ∀ ε > 0, ∃ R, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine (-1) R,
      dist (e (vertexForm c δ (diskExtension U) z)) (e q) < ε) :
    U (heightPoint c) = q := by
  set s₀ : Icc (0 : ℝ) 1 := ⟨0, by simp⟩
  have h1 : Tendsto (fun t => e (arcSlice (vertexEnd c δ 0) U t s₀)) atTop
      (𝓝 (e (U (heightPoint c)))) :=
    (he.tendsto _).comp (((continuous_eval_const s₀).tendsto _).comp
      (tendsto_arcSlice (fun _ hε => exists_dist_vertexEnd_lt c δ 0 hε) U))
  have h2 : Tendsto (fun t => e (arcSlice (vertexEnd c δ 0) U t s₀)) atTop (𝓝 (e q)) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨R, hR⟩ := hend ε hε
    filter_upwards [eventually_ge_atTop R] with t ht
    rw [arcSlice_vertexEnd, add_zero]
    exact hR _ ⟨s₀.2, by simpa [halfLine] using ht⟩
  exact hinj (tendsto_nhds_unique h1 h2)

end Limit

/-- The end at a puncture in the chart at its vertex: deep in the end a translation in the time up
to an error that tends to zero, uniformly for bounded translations of the half plane. -/
theorem exists_punctureEnd_eq_vertexEnd (τ τ' C : ℝ) :
    ∃ (η : ℝ → Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ) (k T₀ : ℝ),
      (∀ ε > 0, ∃ T, ∀ δ, |δ| ≤ C → ∀ s t, T ≤ t →
        dist (η δ (s, t)).1 s ≤ ε ∧ |(η δ (s, t)).2 - (t + k)| ≤ ε) ∧
      ∀ c δ, |δ| ≤ C → ∀ s t, T₀ ≤ t → punctureEnd c τ (s, t) = vertexEnd c δ τ' (η δ (s, t)) := by
  set F : ℂ → ℂ := fun x => Complex.log (2 + x) / (π * I) with hF
  have hF0 : F 0 = -((Real.log 2 / π : ℝ) : ℂ) * I := by
    simp only [hF, add_zero, ofReal_div]
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← ofReal_log zero_le_two]
    field_simp
    linear_combination (Real.log 2 : ℂ) * I_mul_I
  have hFc : ContinuousAt F 0 :=
    (ContinuousAt.clog (by fun_prop) (by simp [slitPlane])).div_const _
  set w : Icc (0 : ℝ) 1 × ℝ → ℂ := fun p => (p.1 : ℝ) - ((p.2 + τ : ℝ) : ℂ) * I with hwdef
  set w' : ℝ → Icc (0 : ℝ) 1 × ℝ → ℂ := fun δ p =>
    w p + F (((δ : ℂ) - 1) / cexp (π * I * w p)) with hw'def
  have hsmall : ∀ ε > 0, ∃ T, ∀ δ, |δ| ≤ C → ∀ p : Icc (0 : ℝ) 1 × ℝ, T ≤ p.2 →
      ‖w' δ p - w p - F 0‖ ≤ ε ∧ ‖((δ : ℂ) - 1) / cexp (π * I * w p)‖ < 1 := by
    intro ε hε
    obtain ⟨r, hr, hrε⟩ := Metric.continuousAt_iff.1 hFc ε hε
    have hlim : Tendsto (fun t : ℝ => (|C| + 1) * Real.exp (-(π * (t + τ)))) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_atTop_add_const_right _ τ tendsto_id).const_mul_atTop Real.pi_pos)).const_mul
          (|C| + 1))
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (eventually_lt_nhds (lt_min hr one_pos)))
    refine ⟨T, fun δ hδ p hp => ?_⟩
    have hx : ‖((δ : ℂ) - 1) / cexp (π * I * w p)‖ < min r 1 := by
      refine lt_of_le_of_lt ?_ (hT p.2 hp)
      rw [div_eq_mul_inv, norm_mul, ← Complex.exp_neg, norm_exp,
        show (-(π * I * w p)).re = -(π * (p.2 + τ)) by simp [hwdef]; ring]
      refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (Real.exp_pos _).le
      simp only [norm_real, Real.norm_eq_abs, norm_one]
      linarith [hδ.trans (le_abs_self C)]
    refine ⟨?_, hx.trans_le (min_le_right _ _)⟩
    rw [hw'def, add_sub_cancel_left, ← dist_eq_norm]
    exact (hrε (by rw [dist_zero_right]; exact hx.trans_le (min_le_left _ _))).le
  obtain ⟨T₁, hT₁⟩ := hsmall (1 / 2) (by norm_num)
  have hexp : ∀ δ, |δ| ≤ C → ∀ p : Icc (0 : ℝ) 1 × ℝ, T₁ ≤ p.2 →
      cexp (π * I * w' δ p) = 2 * cexp (π * I * w p) - 1 + δ ∧
        (w' δ p).re ∈ Icc (0 : ℝ) 1 := by
    intro δ hδ p hp
    obtain ⟨h1, h2⟩ := hT₁ δ hδ p hp
    have e : cexp (π * I * w' δ p) = 2 * cexp (π * I * w p) - 1 + δ := by
      have hne : 2 + ((δ : ℂ) - 1) / cexp (π * I * w p) ≠ 0 := fun h => by
        rw [eq_neg_of_add_eq_zero_right h, norm_neg, Complex.norm_ofNat] at h2
        norm_num at h2
      simp only [hw'def, hF]
      rw [mul_add, mul_div_cancel₀ _ (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero),
        Complex.exp_add, exp_log hne]
      have := exp_ne_zero (π * I * w p)
      field_simp
      ring
    refine ⟨e, re_mem_of_im_exp_nonneg ?_ ?_ ?_⟩
    · rw [e]
      simpa using im_exp_pi_I_mul_nonneg (w := w p) (by simp [hwdef])
    all_goals
      have hre := (abs_re_le_norm _).trans h1
      simp only [hF0, sub_re, neg_mul, neg_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im,
        I_im, mul_one, sub_zero, neg_zero] at hre
      have hw0 : (w p).re = p.1 := by simp [hwdef]
      linarith [(abs_le.1 hre).1, (abs_le.1 hre).2, p.1.2.1, p.1.2.2]
  refine ⟨fun δ p => (projIcc 0 1 zero_le_one (w' δ p).re, -(w' δ p).im - τ'),
    τ + Real.log 2 / π - τ', T₁, fun ε hε => ?_, fun c δ hδ s t ht => ?_⟩
  · obtain ⟨T, hT⟩ := hsmall ε hε
    refine ⟨max T T₁, fun δ hδ s t ht => ?_⟩
    obtain ⟨h1, -⟩ := hT δ hδ (s, t) ((le_max_left _ _).trans ht)
    obtain ⟨-, hre⟩ := hexp δ hδ (s, t) ((le_max_right _ _).trans ht)
    dsimp only
    constructor
    · rw [Subtype.dist_eq, projIcc_of_mem zero_le_one hre, Real.dist_eq]
      refine le_trans (le_of_eq ?_) ((abs_re_le_norm _).trans h1)
      rw [hF0, hwdef]
      generalize Real.log 2 / π = r
      simp
    · refine le_trans (le_of_eq ?_) ((abs_im_le_norm _).trans h1)
      rw [abs_sub_comm, hF0, hwdef]
      generalize Real.log 2 / π = r
      simp
      ring_nf
  · obtain ⟨he, hre⟩ := hexp δ hδ (s, t) ht
    have hws : (w (s, t)).re ∈ Icc (0 : ℝ) 1 := by simp [hwdef]
    refine Subtype.ext ?_
    show puncturePoint c (w (s, t)) = vertexChart c δ _
    have hW : (((projIcc 0 1 zero_le_one (w' δ (s, t)).re : Icc (0 : ℝ) 1) : ℝ) : ℂ) +
        ((-(-(w' δ (s, t)).im - τ' + τ') : ℝ) : ℂ) * I = w' δ (s, t) := by
      rw [projIcc_of_mem zero_le_one hre]
      apply Complex.ext <;> simp
    rw [hW, vertexChart, he, ← diskTranslationFun_puncturePoint c hws]
    refine congrArg (HeegaardFloer.diskTranslationFun (shiftParam c)) ?_
    have hd := puncturePoint_den_ne_zero 0 hws
    have him := im_exp_pi_I_mul_nonneg hws
    simp only [puncturePoint, mul_zero, neg_zero, Real.exp_zero, ofReal_one, one_mul] at hd ⊢
    generalize cexp (π * I * w (s, t)) = Q at hd him ⊢
    have hd' : 2 * Q - 1 + δ - δ + I ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp at this
      linarith
    rw [← neg_div, div_eq_div_iff hd hd']
    linear_combination (2 * Q ^ 2 - 3 * Q + 1 + I * Q) * I_mul_I

end FloerAnalysis
