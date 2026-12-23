/-
The movement of a tamed map of a long rectangle is bounded by the square root of its energy.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Movement of tamed maps of long rectangles

Let `u` map `[0, 1] × [a, b]` into a normed space with a constant alternating form `ω` that tames
it, `c (‖u_s‖² + ‖u_t‖²) ≤ ω (u_s, u_t)`, and with no flux of `ω` through the two edges: they lie
in one isotropic subspace, or they agree and `u` is a map of a cylinder.  Then the action of each
segment is at most a constant times the energy density there, so the energy of the middle part of
the rectangle decays exponentially from both ends.  Consequently `u` moves by at most a constant
times the square root of its energy, besides the lengths of the segments, with a constant that
does not depend on the length of the rectangle.  This is the analytic core of the removal of
singularities of holomorphic curves of finite energy.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace FloerAnalysis

/-- A continuous function on a rectangle agrees there with a continuous function of the plane. -/
theorem exists_continuous_eqOn_rect {G : Type*} [TopologicalSpace G] {h : ℝ × ℝ → G} {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn h (Icc 0 1 ×ˢ Icc a b)) :
    ∃ k : ℝ × ℝ → G, Continuous k ∧ EqOn k h (Icc 0 1 ×ˢ Icc a b) := by
  refine ⟨fun z => h ((projIcc 0 1 zero_le_one z.1 : ℝ), (projIcc a b hab z.2 : ℝ)),
    hc.comp_continuous (by fun_prop) fun z => ⟨Subtype.prop _, Subtype.prop _⟩, fun z hz => ?_⟩
  simp only [projIcc_of_mem zero_le_one hz.1, projIcc_of_mem hab hz.2]

/-- A continuous function on a rectangle is continuous along each segment. -/
theorem continuousOn_rect_segment {G : Type*} [TopologicalSpace G] {h : ℝ × ℝ → G} {a b t : ℝ}
    (hc : ContinuousOn h (Icc 0 1 ×ˢ Icc a b)) (ht : t ∈ Icc a b) :
    ContinuousOn (fun s => h (s, t)) (Icc 0 1) :=
  hc.comp (Continuous.continuousOn (by fun_prop)) fun _ hs => ⟨hs, ht⟩

/-- A continuous function on a rectangle is continuous along each line. -/
theorem continuousOn_rect_line {G : Type*} [TopologicalSpace G] {h : ℝ × ℝ → G} {a b s : ℝ}
    (hc : ContinuousOn h (Icc 0 1 ×ˢ Icc a b)) (hs : s ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun t => h (s, t)) (Icc a b) :=
  hc.comp (Continuous.continuousOn (by fun_prop)) fun _ ht => ⟨hs, ht⟩

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The integrals of a continuous function over the segments depend continuously on time. -/
theorem continuousOn_integral_segment {h : ℝ × ℝ → G} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn h (Icc 0 1 ×ˢ Icc a b)) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..1, h (s, t)) (Icc a b) := by
  obtain ⟨k, hk, hkh⟩ := exists_continuous_eqOn_rect hab hc
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun t s => k (s, t)) (by fun_prop) 0 1).continuousOn.congr fun t ht => ?_
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  exact (hkh ⟨hs, ht⟩).symm

/-- The two orders of integration over a rectangle agree. -/
theorem integral_segment_swap [CompleteSpace G] {h : ℝ × ℝ → G} {a b p q : ℝ}
    (hc : ContinuousOn h (Icc 0 1 ×ˢ Icc a b)) (hp : a ≤ p) (hpq : p ≤ q) (hq : q ≤ b) :
    ∫ s in (0 : ℝ)..1, ∫ t in p..q, h (s, t) = ∫ t in p..q, ∫ s in (0 : ℝ)..1, h (s, t) := by
  simp only [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hpq]
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict, ← IntegrableOn, ← Measure.volume_eq_prod]
  exact ((hc.mono (prod_mono Subset.rfl (Icc_subset_Icc hp hq))).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- The square of an integral over the unit interval is at most the integral of any bound of the
squares. -/
theorem sq_intervalIntegral_le_of_le {f h : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hh : ContinuousOn h (Icc 0 1)) (hle : ∀ s ∈ Icc (0 : ℝ) 1, f s ^ 2 ≤ h s) :
    (∫ s in (0 : ℝ)..1, f s) ^ 2 ≤ ∫ s in (0 : ℝ)..1, h s := by
  set m := ∫ s in (0 : ℝ)..1, f s
  have hmono : ∫ s in (0 : ℝ)..1, (2 * m * f s - m ^ 2) ≤ ∫ s in (0 : ℝ)..1, h s :=
    intervalIntegral.integral_mono_on zero_le_one
      (((continuousOn_const.mul hf).sub continuousOn_const).intervalIntegrable_of_Icc zero_le_one)
      (hh.intervalIntegrable_of_Icc zero_le_one)
      fun s hs => le_trans (by nlinarith [sq_nonneg (f s - m)]) (hle s hs)
  rw [intervalIntegral.integral_sub
    ((hf.intervalIntegrable_of_Icc zero_le_one).const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hmono
  simp only [sub_zero, one_smul] at hmono
  linarith

/-- A nonnegative function on an interval whose integral over each symmetric middle part is at most
`K` times the sum of its values at the two ends of that part has an integral of the square root of
at most `4 √K` times the root of its integral, whatever the length of the interval. -/
theorem integral_sqrt_le_of_middle_le {g : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b) (hK : 0 < K)
    (hg : ContinuousOn g (Icc a b)) (hg0 : ∀ t ∈ Icc a b, 0 ≤ g t)
    (hmid : ∀ σ ∈ Icc 0 ((b - a) / 2),
      ∫ t in (a + σ)..(b - σ), g t ≤ K * (g (a + σ) + g (b - σ))) :
    ∫ t in a..b, Real.sqrt (g t) ≤ 4 * Real.sqrt K * Real.sqrt (∫ t in a..b, g t) := by
  set k : ℝ → ℝ := fun t => g (projIcc a b hab t : ℝ) with hk
  have hkc : Continuous k := hg.comp_continuous (by fun_prop) fun t => Subtype.prop _
  have hkg : EqOn k g (Icc a b) := fun t ht => by simp [hk, projIcc_of_mem hab ht]
  have hk0 : ∀ t, 0 ≤ k t := fun t => hg0 _ (Subtype.prop _)
  set h := (b - a) / 2 with hh
  set G : ℝ → ℝ := fun σ => k (a + σ) + k (b - σ) with hG
  have hGc : Continuous G := by fun_prop
  have hG0 : ∀ σ, 0 ≤ G σ := fun σ => add_nonneg (hk0 _) (hk0 _)
  set F : ℝ → ℝ := fun σ => (∫ t in a..(b - σ), k t) - ∫ t in a..(a + σ), k t with hF
  have hFd : ∀ σ, HasDerivAt F (-G σ) σ := by
    intro σ
    have h1 := ((hkc.integral_hasStrictDerivAt a (b - σ)).hasDerivAt.comp σ
      ((hasDerivAt_id σ).const_sub b))
    have h2 := ((hkc.integral_hasStrictDerivAt a (a + σ)).hasDerivAt.comp σ
      ((hasDerivAt_id σ).const_add a))
    exact (h1.fun_sub h2).congr_deriv (by simp [hG]; ring)
  have hFint : ∀ σ, F σ = ∫ t in (a + σ)..(b - σ), k t := fun σ =>
    intervalIntegral.integral_interval_sub_left (hkc.intervalIntegrable _ _)
      (hkc.intervalIntegrable _ _)
  have hint : ∀ σ ∈ Icc 0 h, a + σ ∈ Icc a b ∧ b - σ ∈ Icc a b ∧ a + σ ≤ b - σ := fun σ hσ =>
    ⟨⟨by linarith [hσ.1], by linarith [hσ.2]⟩, ⟨by linarith [hσ.2], by linarith [hσ.1]⟩,
      by linarith [hσ.2]⟩
  have hFnn : ∀ σ ∈ Icc 0 h, 0 ≤ F σ := fun σ hσ => by
    rw [hFint]
    exact intervalIntegral.integral_nonneg (hint σ hσ).2.2 fun t _ => hk0 t
  have hFK : ∀ σ ∈ Icc 0 h, F σ ≤ K * G σ := fun σ hσ => by
    obtain ⟨h1, h2, h3⟩ := hint σ hσ
    rw [hFint, intervalIntegral.integral_congr (g := g) fun t ht => hkg (by
      rw [uIcc_of_le h3] at ht
      exact ⟨h1.1.trans ht.1, ht.2.trans h2.2⟩)]
    simpa only [hG, hkg h1, hkg h2] using hmid σ hσ
  have hh0 : 0 ≤ h := by linarith
  have hIcongr : ∫ t in a..b, Real.sqrt (g t) = ∫ t in a..b, Real.sqrt (k t) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le hab] at ht
      simp only [hkg ht]
  have hEcongr : ∫ t in a..b, g t = F 0 := by
    rw [hFint, add_zero, sub_zero]
    exact intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le hab] at ht
      exact (hkg ht).symm
  rw [hIcongr, hEcongr]
  have hsplit : ∫ t in a..b, Real.sqrt (k t) =
      ∫ σ in (0 : ℝ)..h, (Real.sqrt (k (a + σ)) + Real.sqrt (k (b - σ))) := by
    have hc : Continuous fun t => Real.sqrt (k t) := Real.continuous_sqrt.comp hkc
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_comp_add_left (fun t => Real.sqrt (k t)),
      intervalIntegral.integral_comp_sub_left (fun t => Real.sqrt (k t)), add_zero, sub_zero,
      show b - h = a + h by rw [hh]; ring]
    exact (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)).symm
  rw [hsplit]
  have hroot : ∫ σ in (0 : ℝ)..h, (Real.sqrt (k (a + σ)) + Real.sqrt (k (b - σ))) ≤
      Real.sqrt 2 * ∫ σ in (0 : ℝ)..h, Real.sqrt (G σ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hh0 (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun σ _ => ?_
    rw [← Real.sqrt_mul zero_le_two]
    refine Real.le_sqrt_of_sq_le ?_
    simp only [hG]
    nlinarith [Real.sq_sqrt (hk0 (a + σ)), Real.sq_sqrt (hk0 (b - σ)),
      sq_nonneg (Real.sqrt (k (a + σ)) - Real.sqrt (k (b - σ)))]
  have heps : ∀ ε > 0, ∫ σ in (0 : ℝ)..h, Real.sqrt (G σ) ≤
      2 * Real.sqrt (2 * K) * Real.sqrt (F 0 + ε) + h * Real.sqrt (ε / K) := by
    intro ε hε
    have hFpos : ∀ σ ∈ Icc 0 h, 0 < F σ + ε := fun σ hσ => by linarith [hFnn σ hσ]
    have hFc : Continuous F := continuous_iff_continuousAt.2 fun σ => (hFd σ).continuousAt
    have hquot : ContinuousOn (fun σ => G σ / Real.sqrt (F σ + ε)) (Icc 0 h) :=
      hGc.continuousOn.div (Continuous.continuousOn (by fun_prop))
        fun σ hσ => (Real.sqrt_pos.2 (hFpos σ hσ)).ne'
    have hftc : ∫ σ in (0 : ℝ)..h, G σ / Real.sqrt (F σ + ε) =
        -2 * Real.sqrt (F h + ε) - -2 * Real.sqrt (F 0 + ε) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f := fun σ => -2 * Real.sqrt (F σ + ε)) hh0
        (Continuous.continuousOn (by fun_prop)) (fun σ hσ => ?_)
        (hquot.intervalIntegrable_of_Icc hh0)
      have h1 := (((hFd σ).add_const ε).sqrt (hFpos σ (Ioo_subset_Icc_self hσ)).ne').const_mul (-2)
      exact h1.congr_deriv (by field_simp)
    have hpt : ∀ σ ∈ Icc 0 h, Real.sqrt (G σ) ≤
        Real.sqrt (2 * K) * (G σ / Real.sqrt (F σ + ε)) + Real.sqrt (ε / K) := by
      intro σ hσ
      have hq : 0 ≤ Real.sqrt (2 * K) * (G σ / Real.sqrt (F σ + ε)) :=
        mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (hG0 σ) (Real.sqrt_nonneg _))
      rcases le_or_gt ε (K * G σ) with hle | hlt
      · refine le_add_of_le_of_nonneg ?_ (Real.sqrt_nonneg _)
        have hle2 : Real.sqrt (F σ + ε) ≤ Real.sqrt (2 * K) * Real.sqrt (G σ) := by
          rw [← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_le_sqrt (by nlinarith [hFK σ hσ])
        rw [← mul_div_assoc, le_div_iff₀ (Real.sqrt_pos.2 (hFpos σ hσ))]
        refine (mul_le_mul_of_nonneg_left hle2 (Real.sqrt_nonneg (G σ))).trans_eq ?_
        linear_combination Real.sqrt (2 * K) * Real.mul_self_sqrt (hG0 σ)
      · refine le_add_of_nonneg_of_le hq (Real.sqrt_le_sqrt ?_)
        rw [le_div_iff₀ hK]
        linarith
    calc ∫ σ in (0 : ℝ)..h, Real.sqrt (G σ)
        ≤ ∫ σ in (0 : ℝ)..h,
            (Real.sqrt (2 * K) * (G σ / Real.sqrt (F σ + ε)) + Real.sqrt (ε / K)) :=
          intervalIntegral.integral_mono_on hh0 (Continuous.intervalIntegrable (by fun_prop) _ _)
            ((hquot.const_smul (Real.sqrt (2 * K))).intervalIntegrable_of_Icc hh0 |>.add
              intervalIntegrable_const) hpt
      _ = Real.sqrt (2 * K) * (-2 * Real.sqrt (F h + ε) - -2 * Real.sqrt (F 0 + ε)) +
            h * Real.sqrt (ε / K) := by
          rw [intervalIntegral.integral_add ((hquot.intervalIntegrable_of_Icc hh0).const_mul _)
            intervalIntegrable_const, intervalIntegral.integral_const_mul, hftc,
            intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ _ := by
          nlinarith [mul_nonneg (Real.sqrt_nonneg (2 * K)) (Real.sqrt_nonneg (F h + ε))]
  have hlim : Tendsto (fun ε => 2 * Real.sqrt (2 * K) * Real.sqrt (F 0 + ε) +
      h * Real.sqrt (ε / K)) (𝓝[>] 0) (𝓝 (2 * Real.sqrt (2 * K) * Real.sqrt (F 0))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have hc : Continuous fun ε => 2 * Real.sqrt (2 * K) * Real.sqrt (F 0 + ε) +
        h * Real.sqrt (ε / K) := by fun_prop
    simpa using hc.tendsto 0
  have hbound := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall heps)
  refine hroot.trans ((mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg 2)).trans_eq ?_)
  rw [Real.sqrt_mul zero_le_two]
  linear_combination 2 * Real.sqrt K * Real.sqrt (F 0) * Real.mul_self_sqrt (zero_le_two (α := ℝ))

/-- The increment of a curve between two times of an interval is at most the integral of the norm
of its velocity over the interval. -/
theorem norm_sub_le_integral_norm_deriv [CompleteSpace G] {f f' : ℝ → G} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Icc a b)) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖f y - f x‖ ≤ ∫ t in a..b, ‖f' t‖ := by
  wlog hxy : x ≤ y generalizing x y
  · rw [norm_sub_rev]
    exact this hy hx (le_of_not_ge hxy)
  have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy (hf.mono hsub)
    (fun t ht => hd t ⟨hx.1.trans_lt ht.1, ht.2.trans_le hy.2⟩)
    ((hf'.mono hsub).intervalIntegrable_of_Icc hxy)]
  refine (intervalIntegral.norm_integral_le_integral_norm hxy).trans ?_
  exact intervalIntegral.integral_mono_interval hx.1 hxy hy.2
    (Filter.Eventually.of_forall fun t => norm_nonneg _)
    (hf'.norm.intervalIntegrable_of_Icc hab)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The rectangle `[0, 1] × [a, b]`. -/
def timeRect (a b : ℝ) : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc a b

/-- The derivative of `u` within the rectangle in the direction `e`. -/
noncomputable def rectDeriv (u : ℝ × ℝ → V) (a b : ℝ) (e : ℝ × ℝ) (z : ℝ × ℝ) : V :=
  fderivWithin ℝ u (timeRect a b) z e

/-- The energy density `∫₀¹ ω (u_s, u_t) ds` at time `t`. -/
noncomputable def rectDensity (ω : V →L[ℝ] V →L[ℝ] ℝ) (u : ℝ × ℝ → V) (a b t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, ω (rectDeriv u a b (1, 0) (s, t)) (rectDeriv u a b (0, 1) (s, t))

/-- The doubled action `∫₀¹ ω (u, u_s) ds` of the segment at time `t`. -/
noncomputable def rectAction (ω : V →L[ℝ] V →L[ℝ] ℝ) (u : ℝ × ℝ → V) (a b t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, ω (u (s, t)) (rectDeriv u a b (1, 0) (s, t))

/-- The length `∫₀¹ ‖u_s‖ ds` of the segment at time `t`. -/
noncomputable def segmentLength (u : ℝ × ℝ → V) (a b t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, ‖rectDeriv u a b (1, 0) (s, t)‖

/-- A map of a rectangle that is tamed by the alternating form `ω` and has no flux of it through
the edges. -/
structure IsTamedRect (ω : V →L[ℝ] V →L[ℝ] ℝ) (c a b : ℝ) (u : ℝ × ℝ → V) : Prop where
  lt : a < b
  pos : 0 < c
  contDiffOn : ContDiffOn ℝ 2 u (timeRect a b)
  alternating : ∀ v, ω v v = 0
  flux : ∀ t ∈ Icc a b, ω (u (1, t)) (rectDeriv u a b (0, 1) (1, t)) =
    ω (u (0, t)) (rectDeriv u a b (0, 1) (0, t))
  chord : ∀ t ∈ Icc a b, ω (u (0, t)) (u (1, t)) = 0
  tamed : ∀ z ∈ timeRect a b,
    c * (‖rectDeriv u a b (1, 0) z‖ ^ 2 + ‖rectDeriv u a b (0, 1) z‖ ^ 2) ≤
      ω (rectDeriv u a b (1, 0) z) (rectDeriv u a b (0, 1) z)

variable {ω : V →L[ℝ] V →L[ℝ] ℝ} {c a b : ℝ} {u : ℝ × ℝ → V}

namespace IsTamedRect

/-- The map is continuous up to the boundary. -/
theorem continuousOn (h : IsTamedRect ω c a b u) : ContinuousOn u (timeRect a b) :=
  h.contDiffOn.continuousOn

/-- The first derivatives are continuous up to the boundary. -/
theorem continuousOn_rectDeriv (h : IsTamedRect ω c a b u) (e : ℝ × ℝ) :
    ContinuousOn (rectDeriv u a b e) (timeRect a b) :=
  (h.contDiffOn.continuousOn_fderivWithin
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc h.lt)) (by norm_num)).clm_apply
    continuousOn_const

/-- The integrand of the energy is continuous. -/
theorem continuousOn_integrand (h : IsTamedRect ω c a b u) :
    ContinuousOn (fun z => ω (rectDeriv u a b (1, 0) z) (rectDeriv u a b (0, 1) z))
      (timeRect a b) :=
  (ω.continuous.comp_continuousOn (h.continuousOn_rectDeriv _)).clm_apply
    (h.continuousOn_rectDeriv _)

/-- The energy density is continuous. -/
theorem continuousOn_rectDensity (h : IsTamedRect ω c a b u) :
    ContinuousOn (rectDensity ω u a b) (Icc a b) :=
  continuousOn_integral_segment h.lt.le h.continuousOn_integrand

/-- The energy density is nonnegative. -/
theorem rectDensity_nonneg (h : IsTamedRect ω c a b u) {t : ℝ} (ht : t ∈ Icc a b) :
    0 ≤ rectDensity ω u a b t :=
  intervalIntegral.integral_nonneg zero_le_one fun s hs =>
    le_trans (mul_nonneg h.pos.le (by positivity)) (h.tamed (s, t) ⟨hs, ht⟩)

/-- The action identity. -/
theorem rectAction_sub_eq (h : IsTamedRect ω c a b u) {p q : ℝ} (hp : a ≤ p) (hpq : p ≤ q)
    (hq : q ≤ b) :
    rectAction ω u a b p - rectAction ω u a b q =
      2 * ∫ t in p..q, rectDensity ω u a b t := by
  set Du := fderivWithin ℝ u (timeRect a b) with hDu
  set f : ℝ × ℝ → ℝ := fun z => ω (u z) (Du z (0, 1)) with hf
  set g : ℝ × ℝ → ℝ := fun z => -ω (u z) (Du z (1, 0)) with hg
  set k : ℝ × ℝ → ℝ := fun z => 2 * ω (Du z (1, 0)) (Du z (0, 1)) with hk
  have hsub : uIcc (0 : ℝ) 1 ×ˢ uIcc p q ⊆ timeRect a b := by
    rw [uIcc_of_le zero_le_one, uIcc_of_le hpq]
    exact prod_mono Subset.rfl (Icc_subset_Icc hp hq)
  have hωu : ContinuousOn (fun z => ω (u z)) (timeRect a b) :=
    ω.continuous.comp_continuousOn h.continuousOn
  have hfc : ContinuousOn f (timeRect a b) := hωu.clm_apply (h.continuousOn_rectDeriv _)
  have hgc : ContinuousOn g (timeRect a b) := (hωu.clm_apply (h.continuousOn_rectDeriv _)).neg
  have hkc : ContinuousOn k (timeRect a b) := continuousOn_const.mul h.continuousOn_integrand
  have key : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo a b, DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ g z ∧
      fderiv ℝ f z (1, 0) + fderiv ℝ g z (0, 1) = k z := by
    intro z hz
    have hnhds : ∀ w ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo a b, timeRect a b ∈ 𝓝 w := fun w hw =>
      mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hw)
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have hev : Du =ᶠ[𝓝 z] fderiv ℝ u := by
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz] with w hw
      exact fderivWithin_of_mem_nhds (hnhds w hw)
    have hu2 : ContDiffAt ℝ 2 u z := h.contDiffOn.contDiffAt (hnhds z hz)
    have hu1 : HasFDerivAt u (fderiv ℝ u z) z :=
      (hu2.differentiableAt (by norm_num)).hasFDerivAt
    have hDu1 : HasFDerivAt Du (fderiv ℝ (fderiv ℝ u) z) z :=
      (((hu2.fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)).hasFDerivAt).congr_of_eventuallyEq hev
    have hDv : ∀ v, HasFDerivAt (fun w => Du w v)
        ((ContinuousLinearMap.apply ℝ V v).comp (fderiv ℝ (fderiv ℝ u) z)) z := fun v =>
      (ContinuousLinearMap.apply ℝ V v).hasFDerivAt.comp z hDu1
    have hωu' : HasFDerivAt (fun w => ω (u w)) (ω.comp (fderiv ℝ u z)) z :=
      ω.hasFDerivAt.comp z hu1
    have hf' : HasFDerivAt f _ z := hωu'.clm_apply (hDv (0, 1))
    have hg' : HasFDerivAt g _ z := (hωu'.clm_apply (hDv (1, 0))).neg
    refine ⟨hf'.differentiableAt, hg'.differentiableAt, ?_⟩
    rw [hf'.fderiv, hg'.fderiv]
    have hsym := hu2.isSymmSndFDerivAt (by simp) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
    have hskew : ω (fderiv ℝ u z (0, 1)) (fderiv ℝ u z (1, 0)) =
        -ω (fderiv ℝ u z (1, 0)) (fderiv ℝ u z (0, 1)) := by
      have := h.alternating (fderiv ℝ u z (1, 0) + fderiv ℝ u z (0, 1))
      simp only [map_add, _root_.add_apply, h.alternating] at this
      linarith
    simp only [hk, hev.eq_of_nhds, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply, _root_.add_apply,
      _root_.neg_apply, hskew, hsym]
    ring
  have hIoo : Ioo (min (0 : ℝ) 1) (max 0 1) ×ˢ Ioo (min p q) (max p q) ⊆
      Ioo (0 : ℝ) 1 ×ˢ Ioo a b := by
    rw [min_eq_left hpq, max_eq_right hpq, min_eq_left zero_le_one, max_eq_right zero_le_one]
    exact prod_mono Subset.rfl (Ioo_subset_Ioo hp hq)
  have hae : (uIcc (0 : ℝ) 1 ×ˢ uIcc p q : Set (ℝ × ℝ)) =ᵐ[volume] Ioo (0 : ℝ) 1 ×ˢ Ioo p q := by
    rw [uIcc_of_le zero_le_one, uIcc_of_le hpq, Measure.volume_eq_prod]
    exact (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc).symm
  have hint : IntegrableOn (fun z => fderiv ℝ f z (1, 0) + fderiv ℝ g z (0, 1))
      (uIcc (0 : ℝ) 1 ×ˢ uIcc p q) :=
    ((((hkc.mono hsub).integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).congr_set_ae
      hae.symm).congr_fun (fun z hz => ((key z ⟨hz.1, Ioo_subset_Ioo hp hq hz.2⟩).2.2).symm)
      (measurableSet_Ioo.prod measurableSet_Ioo)).congr_set_ae hae
  have hdiv := integral2_divergence_prod_of_hasFDerivAt f g (fderiv ℝ f) (fderiv ℝ g) 0 p 1 q
    (hfc.mono hsub) (hgc.mono hsub)
    (fun z hz => (key z (hIoo hz)).1.hasFDerivAt)
    (fun z hz => (key z (hIoo hz)).2.1.hasFDerivAt) hint
  have hl : ∫ x in (0 : ℝ)..1, ∫ y in p..q, fderiv ℝ f (x, y) (1, 0) + fderiv ℝ g (x, y) (0, 1) =
      ∫ x in (0 : ℝ)..1, ∫ y in p..q, k (x, y) := by
    simp only [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hpq,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx =>
      setIntegral_congr_fun measurableSet_Ioo fun y hy =>
        (key (x, y) ⟨hx, Ioo_subset_Ioo hp hq hy⟩).2.2
  have hedge : ∫ t in p..q, f (1, t) = ∫ t in p..q, f (0, t) :=
    intervalIntegral.integral_congr fun t ht => h.flux t (by
      rw [uIcc_of_le hpq] at ht
      exact Icc_subset_Icc hp hq ht)
  rw [hl, integral_segment_swap hkc hp hpq hq, hedge, add_sub_cancel_right] at hdiv
  simp only [hk, hg, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hdiv
  unfold rectAction rectDensity rectDeriv
  rw [← hDu, hdiv]
  ring

/-- The squared length of a segment is bounded by the energy density. -/
theorem sq_segmentLength_le (h : IsTamedRect ω c a b u) {t : ℝ} (ht : t ∈ Icc a b) :
    segmentLength u a b t ^ 2 ≤ rectDensity ω u a b t / c := by
  refine (sq_intervalIntegral_le_of_le (h := fun s =>
    ω (rectDeriv u a b (1, 0) (s, t)) (rectDeriv u a b (0, 1) (s, t)) / c)
    (continuousOn_rect_segment (h.continuousOn_rectDeriv _).norm ht)
    ((continuousOn_rect_segment h.continuousOn_integrand ht).div_const c) fun s hs => ?_).trans_eq
    (intervalIntegral.integral_div c _)
  rw [le_div_iff₀ h.pos]
  nlinarith [h.tamed (s, t) ⟨hs, ht⟩, h.pos,
    sq_nonneg ‖rectDeriv u a b (0, 1) (s, t)‖]

variable [CompleteSpace V]

/-- Two points of one segment are at most its length apart. -/
theorem norm_sub_le_segmentLength (h : IsTamedRect ω c a b u) {t s s' : ℝ} (ht : t ∈ Icc a b)
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) :
    ‖u (s', t) - u (s, t)‖ ≤ segmentLength u a b t := by
  refine norm_sub_le_integral_norm_deriv (f := fun σ => u (σ, t)) zero_le_one
    (continuousOn_rect_segment h.continuousOn ht) (fun σ hσ => ?_)
    (continuousOn_rect_segment (h.continuousOn_rectDeriv _) ht) hs hs'
  have hd := ((h.contDiffOn.differentiableOn (by norm_num)) (σ, t)
    ⟨Ioo_subset_Icc_self hσ, ht⟩).hasFDerivWithinAt
  exact hd.comp_hasDerivAt σ ((hasDerivAt_id' σ).prodMk (hasDerivAt_const σ t))
    (eventually_of_mem (Icc_mem_nhds hσ.1 hσ.2) fun r (hr : r ∈ Icc (0 : ℝ) 1) =>
      (show (r, t) ∈ timeRect a b from ⟨hr, ht⟩))

/-- The action is bounded by the square of the length of the segment. -/
theorem abs_rectAction_le (h : IsTamedRect ω c a b u) {t : ℝ} (ht : t ∈ Icc a b) :
    |rectAction ω u a b t| ≤ ‖ω‖ * segmentLength u a b t ^ 2 := by
  have hDs := continuousOn_rect_segment (h.continuousOn_rectDeriv (1, 0)) ht
  have hu := continuousOn_rect_segment h.continuousOn ht
  have hchord : ∫ s in (0 : ℝ)..1, ω (u (0, t)) (rectDeriv u a b (1, 0) (s, t)) = 0 := by
    rw [(ω (u (0, t))).intervalIntegral_comp_comm (hDs.intervalIntegrable_of_Icc zero_le_one),
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun σ => u (σ, t)) zero_le_one hu
        (fun σ hσ => ?_) (hDs.intervalIntegrable_of_Icc zero_le_one), map_sub, h.chord t ht,
      h.alternating, sub_zero]
    exact ((h.contDiffOn.differentiableOn (by norm_num)) (σ, t)
      ⟨Ioo_subset_Icc_self hσ, ht⟩).hasFDerivWithinAt.comp_hasDerivAt σ
      ((hasDerivAt_id' σ).prodMk (hasDerivAt_const σ t))
      (eventually_of_mem (Icc_mem_nhds hσ.1 hσ.2) fun r (hr : r ∈ Icc (0 : ℝ) 1) =>
        (show (r, t) ∈ timeRect a b from ⟨hr, ht⟩))
  have heq : rectAction ω u a b t =
      ∫ s in (0 : ℝ)..1, ω (u (s, t) - u (0, t)) (rectDeriv u a b (1, 0) (s, t)) := by
    simp only [map_sub, sub_apply]
    have hA : IntervalIntegrable (fun s => ω (u (s, t)) (rectDeriv u a b (1, 0) (s, t)))
        volume 0 1 :=
      ((ω.continuous.comp_continuousOn hu).clm_apply hDs).intervalIntegrable_of_Icc zero_le_one
    have hB : IntervalIntegrable (fun s => ω (u (0, t)) (rectDeriv u a b (1, 0) (s, t)))
        volume 0 1 :=
      ((ω (u (0, t))).continuous.comp_continuousOn hDs).intervalIntegrable_of_Icc zero_le_one
    rw [intervalIntegral.integral_sub hA hB, hchord, sub_zero]
    rfl
  rw [heq, ← Real.norm_eq_abs, sq, ← mul_assoc]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  have hr : ‖ω‖ * segmentLength u a b t * segmentLength u a b t =
      ∫ s in (0 : ℝ)..1, ‖ω‖ * segmentLength u a b t * ‖rectDeriv u a b (1, 0) (s, t)‖ :=
    (intervalIntegral.integral_const_mul _ _).symm
  rw [hr]
  refine intervalIntegral.integral_mono_on zero_le_one
    (((ω.continuous.comp_continuousOn (hu.sub continuousOn_const)).clm_apply
      hDs).norm.intervalIntegrable_of_Icc zero_le_one)
    ((hDs.norm.intervalIntegrable_of_Icc zero_le_one).const_mul _) fun s hs => ?_
  exact (ω.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (h.norm_sub_le_segmentLength ht (left_mem_Icc.2 zero_le_one) hs) ω.opNorm_nonneg)
    (norm_nonneg _))

/-- The energy density controls the action, so the energy of a middle part is controlled by the
densities at its two ends. -/
theorem integral_rectDensity_le (h : IsTamedRect ω c a b u) {p q : ℝ} (hp : a ≤ p) (hpq : p ≤ q)
    (hq : q ≤ b) :
    ∫ t in p..q, rectDensity ω u a b t ≤
      (‖ω‖ / (2 * c) + 1) * (rectDensity ω u a b p + rectDensity ω u a b q) := by
  have key : ∀ t ∈ Icc a b, |rectAction ω u a b t| ≤ ‖ω‖ / c * rectDensity ω u a b t :=
    fun t ht => by
      refine (h.abs_rectAction_le ht).trans ?_
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (h.sq_segmentLength_le ht) ω.opNorm_nonneg
  have hp' : p ∈ Icc a b := ⟨hp, hpq.trans hq⟩
  have hq' : q ∈ Icc a b := ⟨hp.trans hpq, hq⟩
  have hid := h.rectAction_sub_eq hp hpq hq
  have h1 := (le_abs_self _).trans (key p hp')
  have h2 := (neg_le_abs _).trans (key q hq')
  have h3 : ‖ω‖ / (2 * c) = ‖ω‖ / c / 2 := by ring
  rw [h3]
  nlinarith [h.rectDensity_nonneg hp', h.rectDensity_nonneg hq']

/-- **Movement.**  Two points of a tamed rectangle are at most the lengths of their segments and a
constant times the square root of the energy apart, independently of the length of the
rectangle. -/
theorem norm_sub_le (h : IsTamedRect ω c a b u) {z z' : ℝ × ℝ} (hz : z ∈ timeRect a b)
    (hz' : z' ∈ timeRect a b) :
    ‖u z' - u z‖ ≤ segmentLength u a b z.2 + segmentLength u a b z'.2 +
      4 * Real.sqrt ((‖ω‖ / (2 * c) + 1) / c) *
        Real.sqrt (∫ t in a..b, rectDensity ω u a b t) := by
  have hc := h.pos
  have hab := h.lt.le
  set K := ‖ω‖ / (2 * c) + 1 with hK
  set B := segmentLength u a b z.2 + segmentLength u a b z'.2
  have hnorm := (h.continuousOn_rectDeriv (0, 1)).norm
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖u z' - u z‖ - B ≤ ∫ t in a..b, ‖rectDeriv u a b (0, 1) (s, t)‖ := by
    intro s hs
    have h1 := h.norm_sub_le_segmentLength hz.2 hz.1 hs
    have h2 := h.norm_sub_le_segmentLength hz'.2 hs hz'.1
    have h3 : ‖u (s, z'.2) - u (s, z.2)‖ ≤ ∫ t in a..b, ‖rectDeriv u a b (0, 1) (s, t)‖ := by
      refine norm_sub_le_integral_norm_deriv (f := fun τ => u (s, τ)) hab
        (continuousOn_rect_line h.continuousOn hs) (fun τ hτ => ?_)
        (continuousOn_rect_line (h.continuousOn_rectDeriv _) hs) hz.2 hz'.2
      have hd := ((h.contDiffOn.differentiableOn (by norm_num)) (s, τ)
        ⟨hs, Ioo_subset_Icc_self hτ⟩).hasFDerivWithinAt
      exact hd.comp_hasDerivAt τ ((hasDerivAt_const τ s).prodMk (hasDerivAt_id' τ))
        (eventually_of_mem (Icc_mem_nhds hτ.1 hτ.2) fun r (hr : r ∈ Icc a b) =>
          (show (s, r) ∈ timeRect a b from ⟨hs, hr⟩))
    have h4 := norm_sub_le_norm_sub_add_norm_sub (u z') (u (s, z'.2)) (u z)
    have h5 := norm_sub_le_norm_sub_add_norm_sub (u (s, z'.2)) (u (s, z.2)) (u z)
    simp only [B]
    linarith
  have hint : ‖u z' - u z‖ - B ≤
      ∫ t in a..b, Real.sqrt (rectDensity ω u a b t) / Real.sqrt c := by
    calc ‖u z' - u z‖ - B = ∫ _s in (0 : ℝ)..1, (‖u z' - u z‖ - B) := by simp
      _ ≤ ∫ s in (0 : ℝ)..1, ∫ t in a..b, ‖rectDeriv u a b (0, 1) (s, t)‖ := by
          refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const ?_ hpt
          obtain ⟨k, hk, hkh⟩ := exists_continuous_eqOn_rect hab hnorm
          refine (ContinuousOn.congr
            ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (μ := volume) (f := fun s t => k (s, t)) (by fun_prop) a b).continuousOn)
            fun s hs => ?_).intervalIntegrable_of_Icc zero_le_one
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [uIcc_of_le hab] at ht
          exact (hkh ⟨hs, ht⟩).symm
      _ = ∫ t in a..b, ∫ s in (0 : ℝ)..1, ‖rectDeriv u a b (0, 1) (s, t)‖ :=
          integral_segment_swap hnorm le_rfl hab le_rfl
      _ ≤ _ := by
          refine intervalIntegral.integral_mono_on hab
            ((continuousOn_integral_segment hab hnorm).intervalIntegrable_of_Icc hab)
            (((Real.continuous_sqrt.comp_continuousOn h.continuousOn_rectDensity).div_const
              _).intervalIntegrable_of_Icc hab) fun t ht => ?_
          rw [← Real.sqrt_div (h.rectDensity_nonneg ht)]
          refine Real.le_sqrt_of_sq_le ?_
          refine (sq_intervalIntegral_le_of_le (h := fun s =>
            ω (rectDeriv u a b (1, 0) (s, t)) (rectDeriv u a b (0, 1) (s, t)) / c)
            (continuousOn_rect_segment hnorm ht)
            ((continuousOn_rect_segment h.continuousOn_integrand ht).div_const c)
            fun s hs => ?_).trans_eq (intervalIntegral.integral_div c _)
          rw [le_div_iff₀ hc]
          nlinarith [h.tamed (s, t) ⟨hs, ht⟩, sq_nonneg ‖rectDeriv u a b (1, 0) (s, t)‖]
  rw [intervalIntegral.integral_div] at hint
  have hmid := integral_sqrt_le_of_middle_le hab (show 0 < K by positivity)
    h.continuousOn_rectDensity (fun t ht => h.rectDensity_nonneg ht)
    fun σ hσ => h.integral_rectDensity_le (by linarith [hσ.1]) (by linarith [hσ.2])
      (by linarith [hσ.1])
  have hsc := Real.sqrt_pos.2 hc
  have := hint.trans (div_le_div_of_nonneg_right hmid hsc.le)
  rw [Real.sqrt_div (show 0 ≤ K by positivity)]
  have heq : 4 * (Real.sqrt K / Real.sqrt c) *
      Real.sqrt (∫ t in a..b, rectDensity ω u a b t) =
      4 * Real.sqrt K * Real.sqrt (∫ t in a..b, rectDensity ω u a b t) / Real.sqrt c := by ring
  rw [heq]
  linarith

/-- **Oscillation.**  If both derivatives of a tamed rectangle are at most `ε` in norm, then its
oscillation is at most a constant times `ε`, independently of the length. -/
theorem oscillation_le (h : IsTamedRect ω c a b u) {ε : ℝ}
    (hs : ∀ z ∈ timeRect a b, ‖rectDeriv u a b (1, 0) z‖ ≤ ε)
    (ht : ∀ z ∈ timeRect a b, ‖rectDeriv u a b (0, 1) z‖ ≤ ε) {z z' : ℝ × ℝ}
    (hz : z ∈ timeRect a b) (hz' : z' ∈ timeRect a b) :
    ‖u z' - u z‖ ≤ (2 + 4 * Real.sqrt ((‖ω‖ / (2 * c) + 1) / c) *
      Real.sqrt (2 * (‖ω‖ / (2 * c) + 1) * ‖ω‖)) * ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hs z hz)
  set K := ‖ω‖ / (2 * c) + 1 with hK
  have hK0 : 0 ≤ K := by
    have := div_nonneg ω.opNorm_nonneg (mul_nonneg zero_le_two h.pos.le)
    linarith
  have hlen : ∀ t ∈ Icc a b, segmentLength u a b t ≤ ε := fun t hti => by
    have := intervalIntegral.integral_mono_on zero_le_one
      ((continuousOn_rect_segment (h.continuousOn_rectDeriv (1, 0)).norm
        hti).intervalIntegrable_of_Icc zero_le_one)
      (intervalIntegrable_const (μ := volume) (c := ε)) fun s hsi => hs (s, t) ⟨hsi, hti⟩
    simpa [segmentLength] using this
  have hden : ∀ t ∈ Icc a b, rectDensity ω u a b t ≤ ‖ω‖ * ε ^ 2 := fun t hti => by
    have := intervalIntegral.integral_mono_on zero_le_one
      ((continuousOn_rect_segment h.continuousOn_integrand hti).intervalIntegrable_of_Icc
        zero_le_one) (intervalIntegrable_const (μ := volume) (c := ‖ω‖ * ε ^ 2)) fun s hsi =>
      (le_abs_self _).trans ((ω.le_opNorm₂ _ _).trans (by
        rw [mul_assoc, sq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hs _ ⟨hsi, hti⟩) (ht _ ⟨hsi, hti⟩)
          (norm_nonneg _) hε) ω.opNorm_nonneg))
    simpa [rectDensity] using this
  have hE : Real.sqrt (∫ t in a..b, rectDensity ω u a b t) ≤ Real.sqrt (2 * K * ‖ω‖) * ε := by
    rw [← Real.sqrt_sq hε, ← Real.sqrt_mul (mul_nonneg (by positivity) ω.opNorm_nonneg)]
    refine Real.sqrt_le_sqrt ((h.integral_rectDensity_le le_rfl h.lt.le le_rfl).trans ?_)
    have h1 := hden a (left_mem_Icc.2 h.lt.le)
    have h2 := hden b (right_mem_Icc.2 h.lt.le)
    nlinarith
  refine (h.norm_sub_le hz hz').trans ?_
  have hC : 0 ≤ 4 * Real.sqrt (K / c) := by positivity
  have := mul_le_mul_of_nonneg_left hE hC
  nlinarith [hlen z.2 hz.2, hlen z'.2 hz'.2]

end IsTamedRect

end FloerAnalysis
