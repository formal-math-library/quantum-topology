/-
The torus of two angles read in logarithmic strip coordinates at the puncture.
-/
import Canon.Lemmas.FloerAnalysis.Stab.CrossChart
import Canon.Lemmas.FloerAnalysis.Stab.Model
import Canon.Lemmas.FloerAnalysis.Stab.SupportedDiffeo
import Canon.Lemmas.PlanarDomain.Diffeo.Scale
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Strip coordinates on the torus of two angles

The map `V ↦ (e^{i (π - log ‖V‖)}, e^{i (π - arg V)})` of the punctured plane onto the torus
sends `1` to the point opposite to the origin, the circles of radius `e^{±π}` to the circle of
first angle zero and the negative reals to the circle of second angle zero.  A diffeomorphism of
the torus, supported near that point, turns the coordinate `δ` there into a linear fractional one:
the composite takes `V` to the point of coordinate `δ` exactly when `V = (1 - ε δ) / (1 + ε δ)`.

## Main results

* `FloerAnalysis.Stab.stripMap`: the map.
* `FloerAnalysis.Stab.exists_torusBend`: the diffeomorphism.
-/

open Set Metric Topology Real Function
open HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab

/-- The map of the punctured plane to the torus with the angles `π - log ‖V‖` and `π - arg V`. -/
def stripMap (V : ℂ) : AngleTorus :=
  AngleTorus.mk (Circle.exp (π - Real.log ‖V‖)) (Circle.exp (π - V.arg))

/-- On the exponential the strip map is the projection of a reflected translate. -/
theorem stripMap_exp (w : ℂ) :
    stripMap (Complex.exp w) = AngleTorus.proj ((π + π * Complex.I) - w) := by
  have harg : Circle.exp (Complex.exp w).arg = Circle.exp w.im := by
    refine Circle.ext ?_
    rw [Circle.coe_exp, Circle.coe_exp]
    have h := Complex.norm_mul_exp_arg_mul_I (Complex.exp w)
    rw [Complex.norm_exp, Complex.ofReal_exp] at h
    refine mul_left_cancel₀ (Complex.exp_ne_zero (w.re : ℂ)) ?_
    rw [h, ← Complex.exp_add, Complex.re_add_im]
  unfold stripMap AngleTorus.proj
  congr 1
  · rw [Complex.norm_exp, Real.log_exp]
    congr 1
    simp
  · rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, harg, ← Circle.exp_neg, ← Circle.exp_add]
    congr 1
    simp [sub_eq_add_neg]

/-- The strip map is smooth with injective differential off the origin. -/
theorem contMDiffAt_stripMap {V : ℂ} (hV : V ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ stripMap V ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) stripMap V) := by
  set g : ℂ → ℂ := fun W => (π + π * Complex.I) - (Complex.log V + Complex.log (W / V))
    with hg
  have h1 : V / V ∈ Complex.slitPlane := by
    rw [div_self hV]; exact Complex.one_mem_slitPlane
  have hev : stripMap =ᶠ[𝓝 V] AngleTorus.proj ∘ g := by
    filter_upwards [(isOpen_compl_singleton (x := (0 : ℂ))).mem_nhds hV] with W hW
    rw [Function.comp_apply, hg, ← stripMap_exp, Complex.exp_add, Complex.exp_log hV,
      Complex.exp_log (div_ne_zero hW hV), mul_div_cancel₀ _ hV]
  have hd : HasDerivAt g (-(1 / V)) V := by
    have h := ((((hasDerivAt_id V).div_const V).clog h1).const_add (Complex.log V)).const_sub
      (π + π * Complex.I : ℂ)
    simpa [hg, div_self hV] using h
  have hs : ContDiffAt ℝ ∞ g V := by
    have hl : ContDiffAt ℂ ∞ (fun W => Complex.log (W / V)) V :=
      (Complex.contDiffAt_log h1).comp (f := fun W : ℂ => W / V) V (contDiffAt_id.div_const V)
    exact (contDiffAt_const.sub (contDiffAt_const.add hl)).restrict_scalars ℝ
  have hinj : Injective (fderiv ℝ g V) := by
    rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
    intro a b hab
    simp only [ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hab
    exact mul_right_cancel₀ (neg_ne_zero.2 (one_div_ne_zero hV)) hab
  obtain ⟨hp, hpd⟩ := hasMFDerivAt_proj (g V)
  refine ⟨(hp.comp V hs.contMDiffAt).congr_of_eventuallyEq hev, ?_⟩
  rw [hev.mfderiv_eq, mfderiv_comp V (hp.mdifferentiableAt (by simp))
    (hs.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  rw [hpd.mfderiv]
  exact Function.injective_id.comp hinj

/-- Two points with the same image under the strip map differ by a factor `e^{2 π k}`. -/
theorem exists_int_of_stripMap_eq {V V' : ℂ}
    (h : stripMap V = stripMap V') :
    V.arg = V'.arg ∧ ∃ k : ℤ, Real.log ‖V'‖ = Real.log ‖V‖ + k * (2 * π) := by
  have h1 : Circle.exp (π - V.arg) = Circle.exp (π - V'.arg) := congrArg Prod.snd h
  have h2 : Circle.exp (π - Real.log ‖V‖) = Circle.exp (π - Real.log ‖V'‖) := congrArg Prod.fst h
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h2
  have ha : Circle.exp V.arg = Circle.exp V'.arg := by
    have h1' : Circle.exp π / Circle.exp V.arg = Circle.exp π / Circle.exp V'.arg := by
      rwa [← Circle.exp_sub, ← Circle.exp_sub]
    exact div_right_injective h1'
  refine ⟨?_, k, by linarith⟩
  have := congrArg (fun u : Circle => (u : ℂ).arg) ha
  simpa only [Circle.arg_exp (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)] using this

/-- The strip map is injective where the logarithm of the norm varies by less than `2 π`. -/
theorem eq_of_stripMap_eq {V V' : ℂ} (hV : V ≠ 0) (hV' : V' ≠ 0)
    (h : stripMap V = stripMap V') (hlt : |Real.log ‖V'‖ - Real.log ‖V‖| < 2 * π) : V = V' := by
  obtain ⟨ha, k, hk⟩ := exists_int_of_stripMap_eq h
  have hk0 : k = 0 := by
    rw [hk, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
    have h1 : |(k : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
  exact Complex.ext_norm_arg
    (Real.log_injOn_pos (norm_pos_iff.2 hV) (norm_pos_iff.2 hV') hk.symm) ha

/-- The two coordinate circles of the torus are far from the point opposite to the origin. -/
theorem mk_notMem_disc (t : Circle) :
    AngleTorus.mk t 1 ∉ (chartAt ℂ torusCenter).symm '' closedBall 0 3 ∧
      AngleTorus.mk 1 t ∉ (chartAt ℂ torusCenter).symm '' closedBall 0 3 := by
  have key : ∀ x : ℝ, |x| ≤ 3 → Circle.exp π * Circle.exp x ≠ 1 := fun x hx h => by
    rw [← Circle.exp_add, Circle.exp_eq_one] at h
    obtain ⟨k, hk⟩ := h
    have hx' := abs_le.1 hx
    have hp := Real.pi_gt_three
    have h0 : (0 : ℝ) < k := by nlinarith
    have h1 : (k : ℝ) < 1 := by nlinarith
    have h0' : (0 : ℤ) < k := by exact_mod_cast h0
    have h1' : k < 1 := by exact_mod_cast h1
    omega
  refine ⟨?_, ?_⟩ <;> rintro ⟨w, hw, h⟩ <;> rw [mem_closedBall_zero_iff] at hw
  · exact key _ ((Complex.abs_im_le_norm w).trans hw) (congrArg Prod.snd h)
  · exact key _ ((Complex.abs_re_le_norm w).trans hw) (congrArg Prod.fst h)

/-- The coordinate of radius three about the point opposite to the origin lies in its chart. -/
theorem closedBall_three_subset_target :
    closedBall (0 : ℂ) 3 ⊆ (chartAt ℂ torusCenter).target := fun w hw => by
  rw [mem_closedBall_zero_iff] at hw
  have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have him := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  have hp := Real.pi_gt_three
  exact ⟨⟨show -π < w.re by linarith, show w.re < π by linarith⟩,
    show -π < w.im by linarith, show w.im < π by linarith⟩

/-- **Linear fractional coordinates at the puncture.**  A diffeomorphism of the torus, the identity
away from the disc of radius three about the point opposite to the origin, after which the strip
map reaches the point of coordinate `δ` exactly from `(1 - ε δ) / (1 + ε δ)`. -/
theorem exists_torusBend :
    ∃ (ε : ℝ) (Θ : AngleTorus ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus), 0 < ε ∧ ε ≤ 1 / 4 ∧
      (∀ x, x ∉ (chartAt ℂ torusCenter).symm '' closedBall 0 3 → Θ x = x) ∧
      ∀ V : ℂ, V ≠ 0 → |Real.log ‖V‖| < π + 1 → ∀ δ : ℂ, ‖δ‖ ≤ 1 →
        (Θ (stripMap V) = (chartAt ℂ torusCenter).symm δ ↔
          V * (1 + ε * δ) = 1 - ε * δ) := by
  set H : ℂ → ℂ := fun y =>
    -Complex.log ((1 - y / 2) / (1 + y / 2)) with hH
  have hq1 : (1 - (0 : ℂ) / 2) / (1 + 0 / 2) ∈ Complex.slitPlane := by
    simp [Complex.one_mem_slitPlane]
  have hq : ∀ᶠ y in 𝓝 (0 : ℂ),
      (1 + y / 2) ≠ 0 ∧
      (1 - y / 2) / (1 + y / 2) ∈ Complex.slitPlane := by
    have hc : ContinuousAt (fun y : ℂ => (1 - y / 2) / (1 + y / 2)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    exact ((ContinuousAt.eventually_ne (g := fun y : ℂ => 1 + y / 2) (by fun_prop)
      (by simp)).and (hc.eventually (Complex.isOpen_slitPlane.mem_nhds hq1)))
  have hHs : ∀ᶠ y in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ H y := hq.mono fun y hy =>
    (((Complex.contDiffAt_log hy.2).comp y
      ((contDiffAt_const.sub (contDiffAt_id.div_const _)).div
        (contDiffAt_const.add (contDiffAt_id.div_const _)) hy.1)).neg).restrict_scalars ℝ
  have hd : fderiv ℝ H 0 = ContinuousLinearMap.id ℝ ℂ := by
    have h : HasDerivAt H 1 0 := by
      have ha : HasDerivAt (fun y : ℂ => y / 2) (1 / 2) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).div_const 2
      have h := (((ha.const_sub 1).div (ha.const_add 1) (by simp)).clog hq1).neg
      refine h.congr_deriv ?_
      simp only [Pi.div_apply, zero_div, sub_zero, add_zero, mul_one, one_pow, div_one]
      norm_num
    rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
    ext; simp
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hq
  obtain ⟨δ₀, hδ₀, hδ₀', F, hF, hF1, hF0⟩ :=
    PlaneDiffeo.exists_isOrientedDiffeo_eq_near hHs (by simp [hH]) hd
      (ε := min (r₀ / 2) (1 / 4)) (lt_min (by positivity) (by norm_num))
  have hδr : δ₀ ≤ r₀ / 2 := hδ₀'.trans (min_le_left _ _)
  have hδ4 : δ₀ ≤ 1 / 4 := hδ₀'.trans (min_le_right _ _)
  have hFball : ∀ y, ‖y‖ ≤ δ₀ → ‖F y‖ < 1 := fun y hy => by
    by_contra! h
    have h2 : F (F y) = F y := hF0 _ (by rw [dist_zero_right]; linarith)
    rw [F.injective h2] at h
    linarith
  obtain ⟨G, hG, hG1, hG0⟩ := PlaneDiffeo.exists_isOrientedDiffeo_dilation (0 : ℂ)
    (c := δ₀) (ρ := 1) (R := 3) hδ₀ one_pos (by norm_num) (by linarith)
  have hfix : ∀ z ∉ closedBall (0 : ℂ) 3, (G.trans F).symm z = z := fun z hz => by
    rw [mem_closedBall_zero_iff, not_le] at hz
    rw [Homeomorph.symm_apply_eq, Homeomorph.trans_apply,
      hG0 z (by rw [dist_zero_right]; exact hz.le),
      hF0 z (by rw [dist_zero_right]; linarith)]
  have hconn : IsPreconnected (chartAt ℂ torusCenter).target := by
    have ht : (chartAt ℂ torusCenter).target = Ioo (-π) π ×ℂ Ioo (-π) π := rfl
    rw [ht]
    exact (((convex_Ioo _ _).linear_preimage Complex.reLm).inter
      ((convex_Ioo _ _).linear_preimage Complex.imLm)).isPreconnected
  obtain ⟨Θ, -, hΘ, hΘ0⟩ := exists_supportedDiffeo (e := chartAt ℂ torusCenter)
    contMDiffOn_chart contMDiffOn_chart_symm hconn (hG.trans hF).symm
    (isCompact_closedBall 0 3) closedBall_three_subset_target hfix
  refine ⟨δ₀ / 2, Θ, by positivity, by linarith, hΘ0, fun V hV hlog δ hδ => ?_⟩
  have hy : ‖δ₀ • δ‖ ≤ δ₀ := by
    rw [norm_smul, Real.norm_of_nonneg hδ₀.le]
    exact mul_le_of_le_one_right hδ₀.le hδ
  set Ψ : ℂ := (G.trans F) δ with hΨ
  have hΨF : Ψ = F (δ₀ • δ) := by
    rw [hΨ, Homeomorph.trans_apply, hG1 δ (by rwa [dist_zero_right]), zero_add, sub_zero]
  have hΨ1 : ‖Ψ‖ < 1 := hΨF ▸ hFball _ hy
  have hback : Θ ((chartAt ℂ torusCenter).symm Ψ) = (chartAt ℂ torusCenter).symm δ := by
    rw [hΘ Ψ (closedBall_three_subset_target (mem_closedBall_zero_iff.2 (by linarith))), hΨ,
      Homeomorph.symm_apply_apply]
  have hsymm : (chartAt ℂ torusCenter).symm Ψ = stripMap (Complex.exp (-Ψ)) := by
    rw [stripMap_exp, sub_neg_eq_add]
    show AngleTorus.mk (Circle.exp π * Circle.exp Ψ.re) (Circle.exp π * Circle.exp Ψ.im) = _
    simp [AngleTorus.proj, ← Circle.exp_add]
  have hex : Complex.exp (-Ψ) =
      (1 - (δ₀ / 2 : ℝ) * δ) / (1 + (δ₀ / 2 : ℝ) * δ) ∧
      (1 : ℂ) + (δ₀ / 2 : ℝ) * δ ≠ 0 := by
    have hb := hball (δ₀ • δ) (by rw [mem_ball_zero_iff]; linarith)
    have hsub : (1 - (δ₀ • δ) / 2) = 1 - (δ₀ / 2 : ℝ) * δ ∧
        (1 + (δ₀ • δ) / 2) = 1 + (δ₀ / 2 : ℝ) * δ := by
      constructor <;> (rw [Complex.real_smul]; push_cast; ring)
    rw [hsub.1, hsub.2] at hb
    refine ⟨?_, hb.1⟩
    rw [hΨF, hF1 _ (by rwa [dist_zero_right]), hH]
    simp only
    rw [hsub.1, hsub.2, neg_neg,
      Complex.exp_log (Complex.slitPlane_ne_zero hb.2)]
  rw [← hback, EmbeddingLike.apply_eq_iff_eq, hsymm, eq_comm (a := stripMap V)]
  constructor
  · intro h
    have := eq_of_stripMap_eq (Complex.exp_ne_zero _) hV h ?_
    · rw [← this, hex.1, div_mul_cancel₀ _ hex.2]
    · rw [Complex.norm_exp, Real.log_exp]
      have h1 : |(-Ψ).re| ≤ ‖Ψ‖ := by simpa using Complex.abs_re_le_norm Ψ
      have h2 := abs_le.1 (h1.trans hΨ1.le)
      have h3 := abs_lt.1 hlog
      have hp := Real.pi_gt_three
      rw [abs_lt]
      constructor <;> linarith
  · intro h
    rw [hex.1, ← h, mul_div_cancel_right₀ _ hex.2]

end FloerAnalysis.Stab

end
