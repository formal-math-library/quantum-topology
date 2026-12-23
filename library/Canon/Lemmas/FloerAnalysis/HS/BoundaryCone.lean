/-
Zeros of functions on the disc whose boundary values lie in a narrow sector.
-/
import Canon.Lemmas.HeegaardFloer.MultiplicityUnique
import Canon.Lemmas.HeegaardFloer.SphereTurns
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Three zeros on the circle against a double pole

Let `N` be continuous on the closed disc and holomorphic inside, let `N z / z ^ 2` have values in a
narrow sector around the positive reals on the circle, and let `N` vanish at three points of the
circle like a positive power of the distance that is large against the width of the sector.  Then
`N` is zero: `N + δ z ^ 2` winds twice, and for small `δ > 0` it has a zero near each of the three
points.  This is the linear algebra behind the regularity of small triangles.

## Main results

* `FloerAnalysis.eqOn_zero_of_eqOn_arc`: zero on an arc of the circle is zero on the disc.
* `FloerAnalysis.eqOn_zero_of_cone`: three zeros against a double pole.
-/

noncomputable section

open Set Filter Topology Metric Complex HeegaardFloer
open scoped Real ComplexConjugate

namespace FloerAnalysis

variable {N : ℂ → ℂ} (hN : DiffContOnCl ℂ N (ball 0 1))

include hN in
/-- Such a function is continuous on the closed disc. -/
theorem continuousOn_closedBall_of_diffContOnCl : ContinuousOn N (closedBall 0 1) := by
  simpa [closure_ball (0 : ℂ) one_ne_zero] using hN.continuousOn

include hN in
/-- A function that vanishes on an arc of the circle vanishes on the disc. -/
theorem eqOn_zero_of_eqOn_arc {b : ℂ} (hb : ‖b‖ = 1) {r : ℝ} (hr : 0 < r)
    (h : ∀ z : ℂ, ‖z‖ = 1 → dist z b < r → N z = 0) : EqOn N 0 (closedBall 0 1) := by
  classical
  have hc := continuousOn_closedBall_of_diffContOnCl hN
  -- finitely many rotations carry the arc over the circle
  obtain ⟨T, hT⟩ := (isCompact_sphere (0 : ℂ) 1).elim_finite_subcover
    (fun e : sphere (0 : ℂ) 1 => {z : ℂ | dist ((e : ℂ) * z) b < r})
    (fun e => isOpen_lt (by fun_prop) continuous_const) (fun z hz => mem_iUnion.2 ⟨⟨b / z, by
      rw [mem_sphere_zero_iff_norm] at hz ⊢; rw [norm_div, hb, hz, div_one]⟩, by
        show dist (b / z * z) b < r
        rw [div_mul_cancel₀ _ (ne_of_mem_sphere hz one_ne_zero), dist_self]
        exact hr⟩)
  set G : ℂ → ℂ := fun z => ∏ e ∈ T, N ((e : ℂ) * z) with hG
  have hmap : ∀ e : sphere (0 : ℂ) 1, ∀ z : ℂ, ‖(e : ℂ) * z‖ = ‖z‖ := fun e z => by
    rw [norm_mul, mem_sphere_zero_iff_norm.1 e.2, one_mul]
  have hGd : DiffContOnCl ℂ G (ball 0 1) := by
    refine ⟨?_, ?_⟩
    · exact DifferentiableOn.fun_finsetProd fun e _ => hN.differentiableOn.comp
        (differentiableOn_id.const_mul _) fun z hz => by
          rw [mem_ball_zero_iff] at hz ⊢
          exact (hmap e z).trans_lt hz
    · rw [closure_ball (0 : ℂ) one_ne_zero]
      exact continuousOn_finsetProd _ fun e _ => hc.comp (continuousOn_id.const_smul (e : ℂ))
        fun z hz => by
          rw [mem_closedBall_zero_iff] at hz ⊢
          simpa [mem_sphere_zero_iff_norm.1 e.2] using hz
  have hG0 : ∀ z ∈ closedBall (0 : ℂ) 1, G z = 0 := fun z hz => by
    have h := norm_le_of_forall_mem_frontier_norm_le (f := G) (C := 0) isBounded_ball hGd ?_
      (z := z) (by rwa [closure_ball (0 : ℂ) one_ne_zero])
    · exact norm_le_zero_iff.1 h
    · intro w hw
      rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
      obtain ⟨e, he, hew⟩ := mem_iUnion₂.1 (hT hw)
      rw [norm_le_zero_iff]
      exact Finset.prod_eq_zero he (h _ ((hmap e w).trans (mem_sphere_zero_iff_norm.1 hw)) hew)
  have hana : AnalyticAt ℂ N 0 :=
    (hN.differentiableOn.analyticOnNhd isOpen_ball) 0 (mem_ball_self one_pos)
  rcases hana.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · exact EqOn.of_subset_closure ((hN.differentiableOn.analyticOnNhd isOpen_ball
      ).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
        (mem_ball_self one_pos) hzero) hc continuousOn_const ball_subset_closedBall
      (closure_ball (0 : ℂ) one_ne_zero).symm.subset
  · exfalso
    have hev : ∀ e ∈ T, ∀ᶠ z in 𝓝[≠] (0 : ℂ), N ((e : ℂ) * z) ≠ 0 := fun e _ => by
      have he0 : (e : ℂ) ≠ 0 := ne_of_mem_sphere e.2 one_ne_zero
      refine Tendsto.eventually (f := fun z : ℂ => (e : ℂ) * z) ?_ hne
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (Continuous.tendsto' (by fun_prop) 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz using mul_ne_zero he0 hz
    obtain ⟨z, hz, hzc⟩ := ((Finset.eventually_all T).2 hev).and
      ((eventually_of_mem (closedBall_mem_nhds (0 : ℂ) one_pos)
        fun z hz => hz).filter_mono nhdsWithin_le_nhds) |>.exists
    exact Finset.prod_ne_zero_iff.2 hz (hG0 z hzc)

include hN in
/-- There are small radii at a point of the circle whose inner arc carries no zero. -/
theorem exists_radius_forall_ne_zero (hne : ¬ EqOn N 0 (closedBall 0 1)) {v : ℂ} (hv : ‖v‖ = 1)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ r ∈ Ioo 0 r₀, ∀ z ∈ closedBall (0 : ℂ) 1, dist z v = r → N z ≠ 0 := by
  have hc := continuousOn_closedBall_of_diffContOnCl hN
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero)
  -- the zeros in the open disc are countable
  set Z : Set ℂ := {z ∈ ball (0 : ℂ) 1 | N z = 0}
  have hZc : Z.Countable := by
    have : DiscreteTopology Z := by
      rw [discreteTopology_subtype_iff]
      rintro z ⟨hz, hz0⟩
      rw [inf_principal_eq_bot]
      have han := hN.differentiableOn.analyticOnNhd isOpen_ball
      rcases (han z hz).eventually_eq_zero_or_eventually_ne_zero with h1 | h1
      · exact absurd (EqOn.of_subset_closure (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball _ _).isPreconnected hz h1) hc continuousOn_const ball_subset_closedBall
          (closure_ball (0 : ℂ) one_ne_zero).symm.subset) hne
      · filter_upwards [h1] with w hw hmem using hw hmem.2
    exact Set.countable_coe_iff.1 countable_of_Lindelof_of_discrete
  -- the parameters of the circle without zero at `v * c` are open and dense
  have hcN : Continuous fun c : Circle => N (v * c) := hc.comp_continuous (by fun_prop) fun c =>
    mem_closedBall_zero_iff.2 (by rw [norm_mul, hv, Circle.norm_coe, one_mul])
  set O : Set Circle := {c | N (v * c) ≠ 0}
  have hOo : IsOpen O := isOpen_ne_fun hcN continuous_const
  have hOd : Dense O := dense_iff_inter_open.2 fun W hW ⟨c₀, hc₀⟩ => by
    by_contra hemp
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hW c₀ hc₀
    refine hne (eqOn_zero_of_eqOn_arc hN (b := v * c₀) (r := r)
      (by rw [norm_mul, hv, Circle.norm_coe, one_mul]) hr fun z hz hzd => ?_)
    by_contra h0
    refine hemp ⟨(⟨z / v, mem_sphere_zero_iff_norm.2 (by rw [norm_div, hv, hz, div_one])⟩ : Circle),
      hsub (Metric.mem_ball.2 ?_), ?_⟩
    · show dist (z / v) (c₀ : ℂ) < r
      rw [dist_eq_norm]
      rwa [div_sub' hv0, norm_div, hv, div_one, ← dist_eq_norm]
    · show N (v * (z / v)) ≠ 0
      rwa [mul_div_cancel₀ _ hv0]
  -- so there is an interval of angles with no zero at either end of the arc
  set A : Set ℝ := {θ | Circle.exp θ ∈ O ∧ (Circle.exp θ)⁻¹ ∈ O}
  set T : Set ℝ := {θ | θ ∈ Ioo 0 π ∧ dist (Circle.exp θ : ℂ) 1 < r₀}
  have hcd : Continuous fun θ : ℝ => dist (Circle.exp θ : ℂ) 1 :=
    (continuous_subtype_val.comp Circle.exp.continuous).dist continuous_const
  have hTo : IsOpen T := isOpen_Ioo.inter (isOpen_lt hcd continuous_const)
  have hTne : T.Nonempty := by
    have h : Tendsto (fun θ : ℝ => dist (Circle.exp θ : ℂ) 1) (𝓝[>] 0) (𝓝 0) :=
      (hcd.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨θ, h1, h2⟩ :=
      ((h.eventually (gt_mem_nhds hr₀)).and (Ioo_mem_nhdsGT Real.pi_pos)).exists
    exact ⟨θ, h2, h1⟩
  have hopen := Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap
  have hpre : ∀ {U : Set Circle}, Dense U → Dense (Circle.exp ⁻¹' U) := fun hU => hU.preimage hopen
  have hAd : Dense A := by
    refine (hpre hOd).inter_of_isOpen_left ?_ (hOo.preimage Circle.exp.continuous)
    exact hpre (hOd.preimage (Homeomorph.inv Circle).isOpenMap)
  have hAo : IsOpen A :=
    (hOo.preimage Circle.exp.continuous).inter (hOo.preimage (by fun_prop))
  obtain ⟨θ₁, hθ₁⟩ := hAd.inter_open_nonempty T hTo hTne
  obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
    ((hTo.inter hAo).mem_nhds hθ₁)
  -- the radii of that interval are uncountably many
  set g : ℝ → ℝ := fun θ => dist (Circle.exp θ : ℂ) 1
  have hre : ∀ θ : ℝ, g θ ^ 2 = 2 - 2 * Real.cos θ := fun θ => by
    simp only [g, dist_eq_norm, ← Complex.normSq_eq_norm_sq, normSq_apply, Circle.coe_exp, sub_re,
      sub_im, one_re, one_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    linear_combination Real.sin_sq_add_cos_sq θ
  have hginj : InjOn g (Ioo l u) := fun s hs t ht hst => by
    have h := hre s
    rw [hst, hre t] at h
    exact Real.injOn_cos ⟨(hsub hs).1.1.1.le, (hsub hs).1.1.2.le⟩
      ⟨(hsub ht).1.1.1.le, (hsub ht).1.1.2.le⟩ (by linarith)
  obtain ⟨θ, hθ, hθR⟩ : ∃ θ ∈ Ioo l u, g θ ∉ (fun z => dist z v) '' Z := by
    by_contra hcon
    push Not at hcon
    exact Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 (hlu.1.trans hlu.2))
      (MapsTo.countable_of_injOn (t := (fun z => dist z v) '' Z) hcon hginj (hZc.image _))
  obtain ⟨⟨⟨hθ0, hθr⟩, hθO⟩, hθO'⟩ : (θ ∈ T ∧ Circle.exp θ ∈ O) ∧ (Circle.exp θ)⁻¹ ∈ O :=
    ⟨⟨(hsub hθ).1, (hsub hθ).2.1⟩, (hsub hθ).2.2⟩
  have hgpos : 0 < g θ := dist_pos.2 fun h => by
    have := congrArg Complex.im h
    simp at this
    exact (Real.sin_pos_of_pos_of_lt_pi hθ0.1 hθ0.2).ne' this
  refine ⟨g θ, ⟨hgpos, hθr⟩, fun z hz hzd h0 => ?_⟩
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h1 | h1
  · exact hθR ⟨z, ⟨mem_ball_zero_iff.2 h1, h0⟩, hzd⟩
  -- the two ends of the arc
  set q := z / v with hq
  have hq1 : q.re ^ 2 + q.im ^ 2 = 1 := by
    have h : normSq q = 1 := by rw [normSq_eq_norm_sq, hq, norm_div, h1, hv, div_one, one_pow]
    rw [normSq_apply] at h
    linear_combination h
  have hqd : (q.re - 1) ^ 2 + q.im ^ 2 = g θ ^ 2 := by
    rw [← hzd, dist_eq_norm, show z - v = v * (q - 1) by rw [hq]; field_simp, norm_mul, hv, one_mul,
      ← Complex.normSq_eq_norm_sq, normSq_apply]
    simp
    ring
  have hqre : q.re = Real.cos θ := by rw [hre] at hqd; linarith
  have hqim : q.im ^ 2 = Real.sin θ ^ 2 := by
    rw [hqre] at hq1; linarith [Real.sin_sq_add_cos_sq θ]
  have hzq : v * q = z := mul_div_cancel₀ _ hv0
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hqim with hi | hi
  · refine hθO ?_
    rw [show ((Circle.exp θ : Circle) : ℂ) = q from Complex.ext
      (by simp [hqre, exp_ofReal_mul_I_re]) (by simp [hi, exp_ofReal_mul_I_im]), hzq, h0]
  · refine hθO' ?_
    rw [show (((Circle.exp θ)⁻¹ : Circle) : ℂ) = q from Complex.ext ?_ ?_, hzq, h0]
    · simp [hqre, exp_ofReal_mul_I_re, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]
    · simp [hi, exp_ofReal_mul_I_im, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]

section Cone

variable {ε : ℝ}

/-- A number in the sector of half angle `ε`, moved right, is in the open sector's closure. -/
theorem mem_slitPlane_and_abs_arg_le (hε : ε < π / 2) {R ω δ : ℝ} (hR : 0 ≤ R) (hω : |ω| ≤ ε)
    (hδ : 0 < δ) : (R * exp (ω * I) + δ) ∈ slitPlane ∧ |arg (R * exp (ω * I) + δ)| ≤ ε := by
  have hω' := abs_le.1 hω
  have hc : 0 < Real.cos ω := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set x : ℂ := R * exp (ω * I) + δ with hx
  have hre : x.re = R * Real.cos ω + δ := by simp [hx, exp_ofReal_mul_I_re]
  have him : x.im = R * Real.sin ω := by simp [hx, exp_ofReal_mul_I_im]
  have hpos : 0 < x.re := by rw [hre]; positivity
  refine ⟨Or.inl hpos, ?_⟩
  have harg := abs_arg_lt_pi_div_two_iff.2 (Or.inl hpos)
  have hcε : 0 < Real.cos ε :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg ω, Real.pi_pos], hε⟩
  by_contra hlt
  push Not at hlt
  have h1 : Real.tan ε < Real.tan |arg x| :=
    Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [abs_nonneg ω, Real.pi_pos]) harg hlt
  have h2 : Real.tan |ω| ≤ Real.tan ε := by
    rcases hω.lt_or_eq with h | h
    · exact (Real.tan_lt_tan_of_lt_of_lt_pi_div_two
        (by linarith [abs_nonneg ω, Real.pi_pos]) hε h).le
    · rw [h]
  have h3 : Real.tan |arg x| = |x.im| / x.re := by
    rcases le_total 0 (arg x) with h | h
    · rw [abs_of_nonneg h, tan_arg, abs_of_nonneg (arg_nonneg_iff.1 h)]
    · rw [abs_of_nonpos h, Real.tan_neg, tan_arg]
      rcases h.lt_or_eq with h' | h'
      · rw [abs_of_neg (arg_neg_iff.1 h'), neg_div]
      · rw [(arg_eq_zero_iff.1 h').2]; simp
  have h4 : Real.tan |ω| = |Real.sin ω| / Real.cos ω := by
    rw [Real.tan_eq_sin_div_cos, Real.cos_abs,
      show Real.sin |ω| = |Real.sin ω| from
        (Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos])).symm]
  have h5 : |x.im| / x.re ≤ |Real.sin ω| / Real.cos ω := by
    rw [div_le_div_iff₀ hpos hc, him, hre, abs_mul, abs_of_nonneg hR]
    nlinarith [abs_nonneg (Real.sin ω)]
  linarith

/-- **The maximum principle for the argument.**  If on the boundary the argument is bounded by
`ε` plus a multiple of `Re (1 - z / v)`, it is so inside. -/
theorem abs_arg_le_of_frontier {G : ℂ → ℂ} {W : Set ℂ} (hWb : Bornology.IsBounded W)
    (hGd : DifferentiableOn ℂ G W) (hGc : ContinuousOn G (closure W))
    (hslit : ∀ w ∈ closure W, G w ∈ slitPlane) {v : ℂ} {K : ℝ}
    (hbd : ∀ w ∈ frontier W, |arg (G w)| ≤ ε + K * (1 - w / v).re) {z : ℂ} (hz : z ∈ W) :
    |arg (G z)| ≤ ε + K * (1 - z / v).re := by
  suffices ∀ s : ℝ, s = 1 ∨ s = -1 → s * arg (G z) ≤ ε + K * (1 - z / v).re by
    rw [abs_le]
    constructor
    · linarith [this (-1) (Or.inr rfl)]
    · linarith [this 1 (Or.inl rfl)]
  intro s hs
  set g : ℂ → ℂ := fun w => exp (-((s : ℂ) * I) * log (G w) - K * (1 - w / v)) with hg
  have hnorm : ∀ w, ‖g w‖ = Real.exp (s * arg (G w) - K * (1 - w / v).re) := fun w => by
    rw [hg, norm_exp]
    simp [log_im]
  have h := norm_le_of_forall_mem_frontier_norm_le (f := g) (C := Real.exp ε)
    (U := W) hWb ⟨?_, ?_⟩ ?_ (z := z) (subset_closure hz)
  · rw [hnorm, Real.exp_le_exp] at h
    linarith
  · exact ((hGd.clog fun w hw => hslit w (subset_closure hw)).const_mul _ |>.sub (by fun_prop)).cexp
  · exact ((hGc.clog hslit).const_smul (-((s : ℂ) * I)) |>.sub (by fun_prop)).cexp
  · intro w hw
    rw [hnorm, Real.exp_le_exp]
    have h1 := hbd w hw
    rcases hs with rfl | rfl
    · linarith [le_abs_self (arg (G w))]
    · linarith [neg_abs_le (arg (G w))]

/-- **A positive real part tends to zero at most linearly.** -/
theorem re_mul_one_sub_le {Φ : ℂ → ℂ} (hΦd : DifferentiableOn ℂ Φ (ball 0 1))
    (hΦre : ∀ ζ : ℂ, ‖ζ‖ < 1 → 0 < (Φ ζ).re) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    (Φ 0).re * (1 - ‖ζ‖) ≤ 2 * ‖Φ ζ‖ := by
  set T : ℂ → ℂ := fun x => (Φ x - Φ 0) / (Φ x + conj (Φ 0))
  have hden : ∀ x : ℂ, ‖x‖ < 1 → Φ x + conj (Φ 0) ≠ 0 := fun x hx h => by
    have h1 := congrArg Complex.re h
    simp at h1
    linarith [hΦre x hx, hΦre 0 (by simp)]
  have hle : ‖T ζ‖ ≤ ‖ζ‖ := by
    refine norm_le_norm_of_mapsTo_ball ((hΦd.sub_const _).div (hΦd.add_const _)
      fun x hx => hden x (mem_ball_zero_iff.1 hx)) (fun x hx => ?_) (by simp [T]) hζ
    rw [mem_ball_zero_iff] at hx
    rw [mem_closedBall_zero_iff, norm_div, div_le_one (norm_pos_iff.2 (hden x hx))]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, add_re, add_im, conj_re, conj_im]
    nlinarith [hΦre x hx, hΦre 0 (by simp)]
  simp only [T, norm_div, div_le_iff₀ (norm_pos_iff.2 (hden ζ hζ))] at hle
  have h3 := norm_sub_norm_le (Φ 0) (Φ ζ)
  rw [norm_sub_rev] at h3
  have h4 := norm_add_le (Φ ζ) (conj (Φ 0))
  rw [norm_conj] at h4
  have h5 : (Φ 0).re ≤ ‖Φ 0‖ := re_le_norm _
  nlinarith [norm_nonneg ζ, norm_nonneg (Φ ζ), norm_nonneg (Φ 0)]

/-- **A sector against decay.**  A function on a disc touching the circle at `v` from inside, with
values in the sector of half angle `2 ε`, does not tend to zero at `v` faster than the power
`4 ε / π`. -/
theorem false_of_sector_decay (hε : 0 < ε) {F : ℂ → ℂ} {v : ℂ} (hv : ‖v‖ = 1) {t : ℝ} (ht0 : 0 < t)
    (hFd : DifferentiableOn ℂ F (ball (((1 - t : ℝ) : ℂ) * v) t))
    (hs : ∀ z ∈ ball (((1 - t : ℝ) : ℂ) * v) t, F z ∈ slitPlane ∧ |arg (F z)| < 2 * ε)
    {C α : ℝ} (hC : 0 ≤ C) (hα : 4 * ε < π * α)
    (hdecay : ∀ x ∈ Ioo 0 t, ‖F (((1 - x : ℝ) : ℂ) * v)‖ ≤ C * x ^ α) : False := by
  set c : ℂ := ((1 - t : ℝ) : ℂ) * v with hcdef
  set p := π / (4 * ε) with hp
  have hp0 : 0 < p := by positivity
  have hin : ∀ ζ : ℂ, ‖ζ‖ < 1 → c + t * ζ ∈ ball c t := fun ζ hζ => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real,
      Real.norm_of_nonneg ht0.le]
    exact mul_lt_of_lt_one_right ht0 hζ
  set Φ : ℂ → ℂ := fun ζ => exp (p * log (F (c + t * ζ))) with hΦ
  have hΦre : ∀ ζ : ℂ, ‖ζ‖ < 1 → 0 < (Φ ζ).re := by
    intro ζ hζ
    rw [hΦ, exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have h := abs_lt.1 (hs _ (hin ζ hζ)).2
    simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, log_im]
    have : p * (2 * ε) = π / 2 := by rw [hp]; field_simp; ring
    constructor <;> nlinarith
  have hmaps : MapsTo (fun ζ : ℂ => c + t * ζ) (ball 0 1) (ball c t) :=
    fun ζ hζ => hin ζ (mem_ball_zero_iff.1 hζ)
  have hΦd : DifferentiableOn ℂ Φ (ball 0 1) :=
    (((hFd.comp (by fun_prop) hmaps).clog fun ζ hζ => (hs _ (hmaps hζ)).1).const_mul (p : ℂ)).cexp
  set a := (Φ 0).re
  have ha : 0 < a := hΦre 0 (by simp)
  set E := p * α - 1
  have hE : 0 < E := by
    have : π * α / (4 * ε) > 1 := by rw [gt_iff_lt, lt_div_iff₀ (by positivity)]; linarith
    have h : p * α = π * α / (4 * ε) := by rw [hp]; ring
    linarith
  have hupper : ∀ x ∈ Ioo 0 t, a / (2 * t) ≤ C ^ p * x ^ E := by
    intro x hx
    set ζ : ℂ := ((t - x) / t : ℝ) * v with hζdef
    have hx' : 0 ≤ (t - x) / t := div_nonneg (by linarith [hx.2]) ht0.le
    have hζn : ‖ζ‖ = (t - x) / t := by
      rw [hζdef, norm_mul, hv, mul_one, norm_real, Real.norm_of_nonneg hx']
    have hζ1 : ‖ζ‖ < 1 := by rw [hζn, div_lt_one ht0]; linarith [hx.1]
    have heq : c + t * ζ = ((1 - x : ℝ) : ℂ) * v := by
      rw [hcdef, hζdef, ← mul_assoc, ← ofReal_mul, mul_div_cancel₀ _ ht0.ne', ← add_mul,
        ← ofReal_add]
      congr 2; ring
    have h1 : a * (1 - ‖ζ‖) ≤ 2 * ‖Φ ζ‖ := re_mul_one_sub_le hΦd hΦre hζ1
    rw [hζn, show 1 - (t - x) / t = x / t by field_simp; ring] at h1
    have hmem := (hs _ (hin ζ hζ1)).1
    rw [heq] at hmem
    have hΦn : ‖Φ ζ‖ = ‖F (((1 - x : ℝ) : ℂ) * v)‖ ^ p := by
      rw [hΦ, norm_exp]
      simp only [heq, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, log_re]
      rw [Real.rpow_def_of_pos (norm_pos_iff.2 (slitPlane_ne_zero hmem)), mul_comm]
    rw [hΦn] at h1
    have h2 : a * (x / t) ≤ 2 * (C ^ p * x ^ (α * p)) := by
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ two_pos.le)
      rw [Real.rpow_mul hx.1.le, ← Real.mul_rpow hC (Real.rpow_nonneg hx.1.le _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hdecay x hx) hp0.le
    rw [show α * p = 1 + E by simp [E]; ring, Real.rpow_add hx.1, Real.rpow_one] at h2
    rw [div_le_iff₀ (by positivity)]
    have h4 : a * (x / t) = a / t * x := by ring
    rw [h4, show 2 * (C ^ p * (x * x ^ E)) = 2 * (C ^ p * x ^ E) * x by ring] at h2
    linarith [(div_le_iff₀ ht0).1 (le_of_mul_le_mul_right h2 hx.1)]
  have hlim : Tendsto (fun x : ℝ => C ^ p * x ^ E) (𝓝[>] 0) (𝓝 0) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact ((Real.continuous_rpow_const hE.le).const_mul _).tendsto' 0 0
      (by simp [Real.zero_rpow hE.ne'])
  obtain ⟨x, hx, hxt⟩ := ((hlim.eventually (gt_mem_nhds (show 0 < a / (2 * t) by positivity))).and
    (Ioo_mem_nhdsGT ht0)).exists
  exact absurd (hupper x hxt) (not_le.2 hx)

include hN in
/-- **Absorption of a zero.**  At a zero `v` on the circle of order large against the sector of
the boundary values, `N z + δ * z ^ 2` has for every small `δ > 0` a zero near `v`. -/
theorem exists_zero_near (hε : 0 < ε) (hε' : ε < π / 4) (hne : ¬ EqOn N 0 (closedBall 0 1))
    (hcone : ∀ z : ℂ, ‖z‖ = 1 → ∃ R ω : ℝ, 0 ≤ R ∧ |ω| ≤ ε ∧ N z / z ^ 2 = R * exp (ω * I))
    {v : ℂ} (hv : ‖v‖ = 1) {C α : ℝ} (hα : 4 * ε < π * α)
    (hdecay : ∀ z ∈ closedBall (0 : ℂ) 1, ‖N z‖ ≤ C * ‖z - v‖ ^ α) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∃ z ∈ ball (0 : ℂ) 1,
      dist z v < r₀ ∧ N z + (δ : ℂ) * z ^ 2 = 0 := by
  have hc := continuousOn_closedBall_of_diffContOnCl hN
  have hpi := Real.pi_pos
  have hα0 : 0 < α := pos_of_mul_pos_right ((by positivity : 0 < 4 * ε).trans hα) hpi.le
  have hC : 0 ≤ C := by
    have h := hdecay 0 (mem_closedBall_self zero_le_one)
    rw [zero_sub, norm_neg, hv, Real.one_rpow, mul_one] at h
    exact (norm_nonneg _).trans h
  obtain ⟨r, ⟨hr, hrlt⟩, hrN⟩ :=
    exists_radius_forall_ne_zero hN hne hv (lt_min hr₀ (one_half_pos (α := ℝ)))
  have hr1 : r < 1 := hrlt.trans_le ((min_le_right _ _).trans one_half_lt_one.le)
  set Uc : Set ℂ := closedBall 0 1 ∩ closedBall v r with hUc
  set U : Set ℂ := ball 0 1 ∩ ball v r with hU
  have hUcc : IsCompact Uc := (isCompact_closedBall _ _).inter_right isClosed_closedBall
  have hz0 : ∀ z ∈ Uc, z ≠ 0 := fun z hz h => by
    have := hz.2
    rw [mem_closedBall, h, dist_eq_norm, zero_sub, norm_neg, hv] at this
    linarith
  set F : ℂ → ℂ := fun z => N z / z ^ 2 with hF
  have hFc : ContinuousOn F Uc := (hc.mono inter_subset_left).div (by fun_prop)
    fun z hz => pow_ne_zero 2 (hz0 z hz)
  -- the inner arc carries no zero, so none for small `δ`
  obtain ⟨m, hm, hmF⟩ : ∃ m > 0, ∀ z ∈ closedBall (0 : ℂ) 1, dist z v = r → m ≤ ‖F z‖ := by
    have hcp : IsCompact (closedBall (0 : ℂ) 1 ∩ sphere v r) :=
      (isCompact_closedBall _ _).inter_right isClosed_sphere
    rcases (closedBall (0 : ℂ) 1 ∩ sphere v r).eq_empty_or_nonempty with he | hne'
    · exact ⟨1, one_pos, fun z hz hzd => absurd (show z ∈ (∅ : Set ℂ) from he ▸ ⟨hz, hzd⟩) id⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := hcp.exists_isMinOn hne'
        ((hFc.mono fun z hz => ⟨hz.1, sphere_subset_closedBall hz.2⟩).norm)
      exact ⟨‖F z₀‖, norm_pos_iff.2 (div_ne_zero (hrN z₀ hz₀.1 hz₀.2)
        (pow_ne_zero 2 (hz0 z₀ ⟨hz₀.1, sphere_subset_closedBall hz₀.2⟩))),
        fun z hz hzd => hmin ⟨hz, hzd⟩⟩
  set D : Set ℝ := {δ | ∃ z ∈ U, N z + δ * z ^ 2 = 0}
  have hD : ∀ δ ∈ Ioo 0 m, δ ∈ D ↔ ∃ z ∈ Uc, F z = -(δ : ℂ) := by
    intro δ hδ
    constructor
    · rintro ⟨z, hz, h⟩
      refine ⟨z, ⟨ball_subset_closedBall hz.1, ball_subset_closedBall hz.2⟩, ?_⟩
      rw [hF]
      simp only
      rw [div_eq_iff (pow_ne_zero 2 (hz0 z ⟨ball_subset_closedBall hz.1,
        ball_subset_closedBall hz.2⟩))]
      linear_combination h
    · rintro ⟨z, hz, h⟩
      refine ⟨z, ⟨mem_ball_zero_iff.2 ?_, mem_ball.2 ?_⟩, ?_⟩
      · refine (mem_closedBall_zero_iff.1 hz.1).lt_of_ne fun h1 => ?_
        obtain ⟨R, ω, hR, hω, he⟩ := hcone z h1
        have h2 := (mem_slitPlane_and_abs_arg_le (by linarith) hR hω hδ.1).1
        rw [← he] at h2
        change F z + (δ : ℂ) ∈ slitPlane at h2
        rw [h, neg_add_cancel] at h2
        exact zero_notMem_slitPlane h2
      · refine (mem_closedBall.1 hz.2).lt_of_ne fun h1 => ?_
        have h2 := hmF z hz.1 h1
        rw [h, norm_neg, norm_real, Real.norm_of_nonneg hδ.1.le] at h2
        linarith [hδ.2]
      · rw [hF] at h
        simp only at h
        rw [div_eq_iff (pow_ne_zero 2 (hz0 z hz))] at h
        linear_combination h
  -- the small `δ` with a zero form an open and closed set
  have hDo : IsOpen (D ∩ Ioo 0 m) := by
    refine isOpen_iff_mem_nhds.2 fun δ ⟨⟨z, hz, h⟩, hδ⟩ => ?_
    have hzc : z ∈ Uc := ⟨ball_subset_closedBall hz.1, ball_subset_closedBall hz.2⟩
    have hFan : AnalyticAt ℂ F z :=
      ((hN.differentiableOn.analyticOnNhd isOpen_ball) z hz.1).div (analyticAt_id.pow 2)
        (pow_ne_zero 2 (hz0 z hzc))
    have hFz : F z = -(δ : ℂ) := by
      rw [hF]; simp only
      rw [div_eq_iff (pow_ne_zero 2 (hz0 z hzc))]; linear_combination h
    rcases hFan.eventually_constant_or_nhds_le_map_nhds with hconst | hopen
    · -- `N` would be a multiple of the square, against the sector
      exfalso
      have hzero : EqOn (fun w => N w + δ * w ^ 2) 0 (ball 0 1) := by
        refine ((hN.differentiableOn.add ((differentiableOn_id.pow 2).const_mul _)).analyticOnNhd
          isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball _ _).isPreconnected hz.1 ?_
        filter_upwards [hconst, (continuousAt_id.eventually_ne (hz0 z hzc))] with w hw hw0
        rw [hFz, hF] at hw
        simp only [id] at hw hw0
        rw [div_eq_iff (pow_ne_zero 2 hw0)] at hw
        simp only [Pi.add_apply, Pi.zero_apply, Pi.pow_apply]
        linear_combination hw
      have hext := EqOn.of_subset_closure hzero (hc.add (by fun_prop)) continuousOn_const
        ball_subset_closedBall (closure_ball (0 : ℂ) one_ne_zero).symm.subset
        (mem_closedBall_zero_iff.2 hv.le)
      have h0 := hdecay v (mem_closedBall_zero_iff.2 hv.le)
      rw [sub_self, norm_zero, Real.zero_rpow hα0.ne', mul_zero, norm_le_zero_iff] at h0
      simp only [Pi.zero_apply, h0, zero_add, mul_eq_zero, ofReal_eq_zero] at hext
      rcases hext with h' | h'
      · exact hδ.1.ne' h'
      · rw [pow_eq_zero_iff two_ne_zero] at h'
        simp [h'] at hv
    · have hnb : F '' U ∈ 𝓝 (F z) :=
        hopen (image_mem_map ((isOpen_ball.inter isOpen_ball).mem_nhds hz))
      have hcont : Continuous fun x : ℝ => -(x : ℂ) := by fun_prop
      rw [hFz] at hnb
      filter_upwards [hcont.continuousAt.preimage_mem_nhds hnb,
        Ioo_mem_nhds hδ.1 hδ.2] with x hx hxm
      obtain ⟨w, hw, hwx⟩ := hx
      exact ⟨(hD x hxm).2 ⟨w, ⟨ball_subset_closedBall hw.1, ball_subset_closedBall hw.2⟩, hwx⟩, hxm⟩
  have hDc : IsClosed {δ : ℝ | ∃ z ∈ Uc, F z = -(δ : ℂ)} := by
    have him : IsCompact (F '' Uc) := hUcc.image_of_continuousOn hFc
    have hcont : Continuous fun x : ℝ => -(x : ℂ) := by fun_prop
    exact him.isClosed.preimage hcont
  by_cases hex : ∃ δ ∈ Ioo 0 m, δ ∈ D
  · obtain ⟨δ₁, hδ₁, hδ₁D⟩ := hex
    refine ⟨m, hm, fun δ hδ => ?_⟩
    have hall : Ioo 0 m ⊆ D ∩ Ioo 0 m := isPreconnected_Ioo.subset_of_closure_inter_subset hDo
      ⟨δ₁, hδ₁, hδ₁D, hδ₁⟩ fun x ⟨hx, hxm⟩ => ⟨(hD x hxm).2 (closure_minimal
        (fun y hy => ((hD y hy.2).1 hy.1)) hDc hx), hxm⟩
    obtain ⟨z, hz, h⟩ := (hall hδ).1
    exact ⟨z, hz.1, (mem_ball.1 hz.2).trans (hrlt.trans_le (min_le_left _ _)), h⟩
  exfalso
  push Not at hex
  -- near `v` the quotient avoids the negative reals
  have hFv : F v = 0 := by
    have h0 := hdecay v (mem_closedBall_zero_iff.2 hv.le)
    rw [sub_self, norm_zero, Real.zero_rpow hα0.ne', mul_zero, norm_le_zero_iff] at h0
    simp [hF, h0]
  have hvU : v ∈ Uc := ⟨mem_closedBall_zero_iff.2 hv.le, mem_closedBall_self hr.le⟩
  obtain ⟨r₁, hr₁, hr₁F⟩ : ∃ r₁ > 0, ∀ z ∈ Uc, dist z v ≤ r₁ → ‖F z‖ < m := by
    have h := (hFc v hvU).norm.eventually_lt (g := fun _ => m) continuousWithinAt_const
      (show ‖F v‖ < m by rw [hFv, norm_zero]; exact hm)
    obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h
    exact ⟨η / 2, half_pos hη, fun z hz hzd => hsub ⟨by rw [mem_ball]; linarith, hz⟩⟩
  set ρ := min r r₁ with hρ
  have hρ0 : 0 < ρ := lt_min hr hr₁
  set W : Set ℂ := ball 0 1 ∩ ball v ρ with hW
  have hWo : IsOpen W := isOpen_ball.inter isOpen_ball
  have hWU : W ⊆ U := inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _))
  have hWcl : closure W ⊆ closedBall 0 1 ∩ closedBall v ρ :=
    closure_minimal (inter_subset_inter ball_subset_closedBall ball_subset_closedBall)
      (isClosed_closedBall.inter isClosed_closedBall)
  have hWF : ∀ z ∈ W, F z ∈ slitPlane := by
    intro z hz
    by_contra hs
    rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hs
    have hzU := hWU hz
    have hzc : z ∈ Uc := ⟨ball_subset_closedBall hzU.1, ball_subset_closedBall hzU.2⟩
    have hlt := hr₁F z hzc ((mem_ball.1 hz.2).le.trans (min_le_right _ _))
    rcases hs.1.lt_or_eq with h1 | h1
    · have hFz : F z = -((-(F z).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hs.2])
      have hδ : -(F z).re ∈ Ioo 0 m :=
        ⟨neg_pos.2 h1, lt_of_le_of_lt ((neg_le_abs _).trans (abs_re_le_norm _)) hlt⟩
      exact hex _ hδ ((hD _ hδ).2 ⟨z, hzc, hFz⟩)
    · -- a zero inside would give negative values nearby
      have hF0 : F z = 0 := Complex.ext (by simp [h1]) (by simp [hs.2])
      have hFan : AnalyticAt ℂ F z :=
        ((hN.differentiableOn.analyticOnNhd isOpen_ball) z hzU.1).div (analyticAt_id.pow 2)
          (pow_ne_zero 2 (hz0 z hzc))
      rcases hFan.eventually_constant_or_nhds_le_map_nhds with hconst | hopen
      · refine hne (EqOn.of_subset_closure ?_ hc continuousOn_const ball_subset_closedBall
          (closure_ball (0 : ℂ) one_ne_zero).symm.subset)
        refine (hN.differentiableOn.analyticOnNhd isOpen_ball
          ).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected hzU.1 ?_
        filter_upwards [hconst, (continuousAt_id.eventually_ne (hz0 z hzc))] with w hw hw0
        rw [hF0, hF] at hw
        simp only [id] at hw0
        simpa [hw0] using hw
      · have hnb : F '' U ∈ 𝓝 (F z) :=
          hopen (image_mem_map ((isOpen_ball.inter isOpen_ball).mem_nhds hzU))
        rw [hF0] at hnb
        obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.1 hnb
        have hδ : min η m / 2 ∈ Ioo 0 m :=
          ⟨half_pos (lt_min hη hm), by linarith [min_le_right η m]⟩
        obtain ⟨w, hw, hwx⟩ := hsub (show -((min η m / 2 : ℝ) : ℂ) ∈ ball 0 η by
          rw [mem_ball_zero_iff, norm_neg, norm_real, Real.norm_of_nonneg hδ.1.le]
          linarith [min_le_left η m])
        exact hex _ hδ ((hD _ hδ).2 ⟨w, ⟨ball_subset_closedBall hw.1,
          ball_subset_closedBall hw.2⟩, hwx⟩)
  -- the argument of the quotient is small near `v`
  set K := 2 * π / ρ ^ 2 with hK
  have hK0 : 0 < K := by positivity
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero)
  have hre : ∀ z : ℂ, ‖z‖ ≤ 1 → dist z v ^ 2 / 2 ≤ (1 - z / v).re := by
    intro z hz
    have h1 : dist z v = ‖z / v - 1‖ := by rw [div_sub_one hv0, norm_div, hv, div_one, dist_eq_norm]
    have h2 : normSq (z / v) ≤ 1 := by
      rw [normSq_eq_norm_sq, norm_div, hv, div_one]; nlinarith [norm_nonneg z]
    rw [h1, ← normSq_eq_norm_sq, normSq_sub, sub_re, one_re, map_one, map_one, mul_one]
    linarith
  have hbound : ∀ δ ∈ Ioo 0 m, ∀ z ∈ W, |arg (F z + δ)| ≤ ε + K * (1 - z / v).re := by
    intro δ hδ z hz
    have hslit : ∀ w ∈ closure W, F w + δ ∈ slitPlane ∧
        (w ∉ W → |arg (F w + δ)| ≤ ε + K * (1 - w / v).re) := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := hWcl hw
      have hrew := hre w (mem_closedBall_zero_iff.1 hw1)
      rcases (mem_closedBall_zero_iff.1 hw1).lt_or_eq with hlt | heq
      · have hwc : w ∈ Uc := ⟨hw1, closedBall_subset_closedBall (min_le_left _ _) hw2⟩
        refine ⟨?_, fun hwW => ?_⟩
        · by_contra hs
          rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hs
          simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero] at hs
          have hFw : F w = -((-(F w).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hs.2])
          have h3 := hr₁F w hwc ((mem_closedBall.1 hw2).trans (min_le_right _ _))
          have hδ' : -(F w).re ∈ Ioo 0 m := ⟨by linarith [hδ.1],
            lt_of_le_of_lt ((neg_le_abs _).trans (abs_re_le_norm _)) h3⟩
          exact hex _ hδ' ((hD _ hδ').2 ⟨w, hwc, hFw⟩)
        · have hd : dist w v = ρ := le_antisymm (mem_closedBall.1 hw2) (le_of_not_gt fun h =>
            hwW ⟨mem_ball_zero_iff.2 hlt, mem_ball.2 h⟩)
          have : π ≤ K * (1 - w / v).re := by
            refine le_trans ?_ (mul_le_mul_of_nonneg_left hrew hK0.le)
            rw [hd, hK]; field_simp; exact le_rfl
          linarith [abs_arg_le_pi (F w + δ)]
      · obtain ⟨R, ω, hR, hω, he⟩ := hcone w heq
        have h2 := mem_slitPlane_and_abs_arg_le (by linarith) hR hω hδ.1
        rw [← he] at h2
        refine ⟨h2.1, fun _ => h2.2.trans (le_add_of_nonneg_right (mul_nonneg hK0.le ?_))⟩
        exact le_trans (by positivity) hrew
    have hWc : closure W ⊆ Uc := hWcl.trans
      (inter_subset_inter_right _ (closedBall_subset_closedBall (min_le_left _ _)))
    have hFd : DifferentiableOn ℂ F W :=
      (hN.differentiableOn.mono inter_subset_left).div (by fun_prop)
        fun w hw => pow_ne_zero 2 (hz0 w (hWc (subset_closure hw)))
    exact abs_arg_le_of_frontier (isBounded_ball.subset inter_subset_left)
      (hFd.add_const (δ : ℂ)) ((hFc.mono hWc).add continuousOn_const) (fun w hw => (hslit w hw).1)
      (fun w hw => (hslit w (frontier_subset_closure hw)).2 fun h => by
        rw [hWo.frontier_eq] at hw
        exact hw.2 h) hz
  have harg : ∀ z ∈ W, |arg (F z)| ≤ ε + K * (1 - z / v).re := by
    intro z hz
    have h : Tendsto (fun δ : ℝ => |arg (F z + δ)|) (𝓝[>] 0) (𝓝 |arg (F z)|) := by
      refine (Tendsto.mono_left ?_ nhdsWithin_le_nhds).abs
      exact (ContinuousAt.comp (g := arg) (f := fun δ : ℝ => F z + δ)
        (by simpa using continuousAt_arg (hWF z hz)) (by fun_prop)).tendsto.trans (by simp)
    exact le_of_tendsto h (by
      filter_upwards [Ioo_mem_nhdsGT hm] with δ hδ using hbound δ hδ z hz)
  -- the growth that follows contradicts the decay
  obtain ⟨ρ', hρ', hρ'ρ, hρ'K⟩ : ∃ ρ' > 0, ρ' ≤ ρ ∧ K * ρ' ≤ ε / 2 :=
    ⟨min ρ (ε / 2 / K), lt_min hρ0 (by positivity), min_le_left _ _, by
      calc K * min ρ (ε / 2 / K) ≤ K * (ε / 2 / K) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hK0.le
        _ = ε / 2 := by field_simp⟩
  set t := min (ρ' / 2) (1 / 2) with ht
  have ht0 : 0 < t := lt_min (half_pos hρ') one_half_pos
  have ht1 : t < 1 := (min_le_right _ _).trans_lt one_half_lt_one
  set c : ℂ := (1 - t : ℝ) * v with hcdef
  have hdc : dist c v = t := by
    rw [dist_eq_norm, hcdef, show ((1 - t : ℝ) : ℂ) * v - v = -(t : ℂ) * v by push_cast; ring,
      norm_mul, hv, mul_one, norm_neg, norm_real, Real.norm_of_nonneg ht0.le]
  have hball : ∀ ζ : ℂ, ‖ζ‖ < 1 → c + t * ζ ∈ W ∧ |arg (F (c + t * ζ))| < 2 * ε := by
    intro ζ hζ
    have h1 : ‖c + t * ζ‖ < 1 := by
      refine (norm_add_le _ _).trans_lt ?_
      rw [hcdef, norm_mul, norm_mul, hv, mul_one, norm_real, norm_real,
        Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0.le]
      nlinarith
    have h2 : dist (c + t * ζ) v < ρ' := by
      refine (dist_triangle _ c _).trans_lt ?_
      rw [hdc, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real,
        Real.norm_of_nonneg ht0.le]
      nlinarith [min_le_left (ρ' / 2) (1 / 2)]
    have hmem : c + t * ζ ∈ W := ⟨mem_ball_zero_iff.2 h1, mem_ball.2 (h2.trans_le hρ'ρ)⟩
    refine ⟨hmem, (harg _ hmem).trans_lt ?_⟩
    have h3 : (1 - (c + t * ζ) / v).re ≤ ρ' := by
      refine (re_le_norm _).trans ?_
      rw [one_sub_div hv0, norm_div, hv, div_one, ← norm_neg, neg_sub, ← dist_eq_norm]
      exact h2.le
    nlinarith
  have hballW : ∀ z ∈ ball c t, z ∈ W ∧ |arg (F z)| < 2 * ε := fun z hz => by
    have hζ : ‖(z - c) / t‖ < 1 := by
      rw [norm_div, norm_real, Real.norm_of_nonneg ht0.le, div_lt_one ht0, ← dist_eq_norm]
      exact mem_ball.1 hz
    have h := hball _ hζ
    rwa [mul_div_cancel₀ _ (ofReal_ne_zero.2 ht0.ne'), add_sub_cancel] at h
  have hWc : W ⊆ Uc := fun z hz =>
    ⟨ball_subset_closedBall hz.1, ball_subset_closedBall (hWU hz).2⟩
  refine false_of_sector_decay hε hv ht0 (F := F) (C := 4 * C) ?_
    (fun z hz => ⟨hWF z (hballW z hz).1, (hballW z hz).2⟩) (by positivity) hα fun x hx => ?_
  · exact (hN.differentiableOn.mono fun z hz => (hballW z hz).1.1).div (by fun_prop)
      fun z hz => pow_ne_zero 2 (hz0 z (hWc (hballW z hz).1))
  · have hnz : ‖((1 - x : ℝ) : ℂ) * v‖ = 1 - x := by
      rw [norm_mul, hv, mul_one, norm_real, Real.norm_of_nonneg (by linarith [hx.2])]
    have h2 := hdecay (((1 - x : ℝ) : ℂ) * v)
      (mem_closedBall_zero_iff.2 (by rw [hnz]; linarith [hx.1]))
    rw [show ((1 - x : ℝ) : ℂ) * v - v = -(x : ℂ) * v by push_cast; ring, norm_mul, hv, mul_one,
      norm_neg, norm_real, Real.norm_of_nonneg hx.1.le] at h2
    rw [hF, norm_div, norm_pow, hnz, div_le_iff₀ (by nlinarith [hx.2])]
    have h4 : 1 ≤ 4 * (1 - x) ^ 2 := by nlinarith [hx.2, min_le_right (ρ' / 2) (1 / 2)]
    nlinarith [mul_nonneg hC (Real.rpow_nonneg hx.1.le α)]

include hN in
/-- **Three zeros against a double pole.** -/
theorem eqOn_zero_of_cone (hε : 0 < ε) (hε' : ε < π / 4)
    (hcone : ∀ z : ℂ, ‖z‖ = 1 → ∃ R ω : ℝ, 0 ≤ R ∧ |ω| ≤ ε ∧ N z / z ^ 2 = R * exp (ω * I))
    {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc' : ‖c‖ = 1) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {C α : ℝ} (hα : 4 * ε < π * α)
    (hda : ∀ z ∈ closedBall (0 : ℂ) 1, ‖N z‖ ≤ C * ‖z - a‖ ^ α)
    (hdb : ∀ z ∈ closedBall (0 : ℂ) 1, ‖N z‖ ≤ C * ‖z - b‖ ^ α)
    (hdc : ∀ z ∈ closedBall (0 : ℂ) 1, ‖N z‖ ≤ C * ‖z - c‖ ^ α) :
    EqOn N 0 (closedBall 0 1) := by
  classical
  by_contra hne
  have hc := continuousOn_closedBall_of_diffContOnCl hN
  set r := min (dist a b) (min (dist a c) (dist b c)) / 3 with hr
  have hr0 : 0 < r := by
    have := dist_pos.2 hab; have := dist_pos.2 hac; have := dist_pos.2 hbc
    positivity
  obtain ⟨δa, hδa, hza⟩ := exists_zero_near hN hε hε' hne hcone ha hα hda hr0
  obtain ⟨δb, hδb, hzb⟩ := exists_zero_near hN hε hε' hne hcone hb hα hdb hr0
  obtain ⟨δc, hδc, hzc⟩ := exists_zero_near hN hε hε' hne hcone hc' hα hdc hr0
  set δ := min δa (min δb δc) / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδl : δ < δa ∧ δ < δb ∧ δ < δc := by
    have := min_le_left δa (min δb δc)
    have := min_le_right δa (min δb δc)
    have := min_le_left δb δc
    have := min_le_right δb δc
    refine ⟨?_, ?_, ?_⟩ <;> rw [hδ] <;> linarith
  obtain ⟨p, hp, hpd, hp0⟩ := hza δ ⟨hδ0, hδl.1⟩
  obtain ⟨q, hq, hqd, hq0⟩ := hzb δ ⟨hδ0, hδl.2.1⟩
  obtain ⟨s, hs, hsd, hs0⟩ := hzc δ ⟨hδ0, hδl.2.2⟩
  have hsep : ∀ {u v x y : ℂ}, dist x u < r → dist y v < r → 3 * r ≤ dist u v → x ≠ y := by
    intro u v x y h1 h2 h3 hxy
    subst hxy
    linarith [dist_triangle u x v, dist_comm u x]
  have hrab : 3 * r ≤ dist a b := by linarith [min_le_left (dist a b) (min (dist a c) (dist b c))]
  have hrac : 3 * r ≤ dist a c := by
    linarith [(min_le_right (dist a b) _).trans (min_le_left (dist a c) (dist b c))]
  have hrbc : 3 * r ≤ dist b c := by
    linarith [(min_le_right (dist a b) _).trans (min_le_right (dist a c) (dist b c))]
  have hpq : p ≠ q := hsep hpd hqd hrab
  have hps : p ≠ s := hsep hpd hsd hrac
  have hqs : q ≠ s := hsep hqd hsd hrbc
  set G : ℂ → ℂ := fun z => N z + δ * z ^ 2 with hG
  have hGc : ContinuousOn G (closedBall 0 1) := hc.add (by fun_prop)
  have hGd : DifferentiableOn ℂ G (ball 0 1) := hN.differentiableOn.add (by fun_prop)
  have hGs : ∀ z : ℂ, ‖z‖ = 1 → 0 < (G z / z ^ 2).re := fun z hz => by
    obtain ⟨R, ω, hR, hω, he⟩ := hcone z hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
    rw [hG, show (N z + δ * z ^ 2) / z ^ 2 = N z / z ^ 2 + δ by field_simp, he]
    have h2 := (mem_slitPlane_and_abs_arg_le (by linarith [Real.pi_pos]) hR hω hδ0)
    rcases (Complex.abs_arg_lt_pi_div_two_iff.1
      (h2.2.trans_lt (by linarith [Real.pi_pos]))) with h | h
    · exact h
    · rw [h] at h2; exact absurd h2.1 zero_notMem_slitPlane
  have hw2 : ModelDisk.HasWinding (fun z : ℂ => z ^ 2) 2 := by
    have h := ((ModelDisk.hasWinding_blaschke (a := 0) (by simp)).mul
      (ModelDisk.hasWinding_blaschke (a := 0) (by simp))).congr
      (h := fun z : ℂ => z ^ 2) fun z _ => by simp [ModelDisk.blaschke, sq]
    simpa using h
  have hwG : ModelDisk.HasWinding G 2 :=
    MultiplicityUnique.hasWinding_of_re_div_pos hw2 (by fun_prop)
      (hGc.mono sphere_subset_closedBall) hGs
  have hne0 : ∀ z : ℂ, ‖z‖ = 1 → G z ≠ 0 := fun z hz h => by
    have := hGs z hz; simp [h] at this
  have hlt : ∀ z ∈ closedBall (0 : ℂ) 1, G z = 0 → z ∈ ball (0 : ℂ) 1 := fun z hz h =>
    mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun e => hne0 z e h)
  have han := hGd.analyticOnNhd isOpen_ball
  have hisol : ∀ z ∈ ball (0 : ℂ) 1, ∀ᶠ y in 𝓝[≠] z, G y ≠ 0 := fun z hz => by
    rcases (han z hz).eventually_eq_zero_or_eventually_ne_zero with h | h
    · have h1 := EqOn.of_subset_closure (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected hz h) hGc continuousOn_const ball_subset_closedBall
        (closure_ball (0 : ℂ) one_ne_zero).symm.subset
      exact absurd (h1 (mem_closedBall_zero_iff.2 (by simp : ‖(1 : ℂ)‖ ≤ 1))) (hne0 1 (by simp))
    · exact h
  have hfin : {z ∈ closedBall (0 : ℂ) 1 | G z = 0}.Finite := by
    refine ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      (hGc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton)
      inter_subset_left).finite ?_
    rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
    rintro z ⟨hz, hz0⟩
    rw [inf_principal_eq_bot]
    filter_upwards [hisol z (hlt z hz hz0)] with w hw hmem using hw hmem.2
  have hcard := ModelDisk.card_le_of_hasWinding (G := G) (Z := hfin.toFinset) hGc
    (fun z hz => by simp [mem_closedBall_zero_iff.1 hz]) (fun z hz => ?_) hwG
  · have hsub : ({p, q, s} : Finset ℂ) ⊆ hfin.toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;>
        simp only [Set.Finite.mem_toFinset, mem_ofPred_eq]
      exacts [⟨ball_subset_closedBall hp, hp0⟩, ⟨ball_subset_closedBall hq, hq0⟩,
        ⟨ball_subset_closedBall hs, hs0⟩]
    have h3 : ({p, q, s} : Finset ℂ).card = 3 :=
      Finset.card_eq_three.2 ⟨p, q, s, hpq, hps, hqs, rfl⟩
    have := Finset.card_le_card hsub
    omega
  · obtain ⟨hzc, hz0⟩ := hfin.mem_toFinset.1 hz
    have hzb := hlt z hzc hz0
    refine ⟨mem_ball_zero_iff.1 hzb, ?_⟩
    obtain ⟨k, e, he, he0, hpow⟩ :=
      (han z hzb).exists_eventuallyEq_pow_smul_nonzero_iff.2 fun h => by
        obtain ⟨y, hy, hy'⟩ :=
          ((h.filter_mono (nhdsWithin_le_nhds (s := {z}ᶜ))).and (hisol z hzb)).exists
        exact hy' hy
    refine ⟨k, e, Nat.pos_of_ne_zero fun hk => he0 ?_, he.continuousAt, he0, ?_⟩
    · simpa [hk, hz0] using hpow.self_of_nhds.symm
    · filter_upwards [hpow] with y hy
      rw [hy, smul_eq_mul]

end Cone

end FloerAnalysis
