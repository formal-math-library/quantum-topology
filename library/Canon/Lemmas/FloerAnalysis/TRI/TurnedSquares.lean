/-
Small squares in the strip turned by a quarter, at points inside the strip.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.PartLimit
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.TurnCoord

/-!
# Squares inside the turned strip

The change of coordinates from the strip turned by `-i` to the strip has a derivative bounded by
`1 / sin πs` at the points `(s, t)`.  So shrinking squares of the turned strip at a distance from
its edges go to shrinking sets, and where the maps read in the strip converge with their
derivatives these squares carry little of the Dirichlet integral.

## Main results

* `FloerAnalysis.exists_forall_norm_fderiv_turnCoord_le`: the bound on the derivative.
* `FloerAnalysis.tendsto_turnCoord_negI_one`: late points go to the middle of the right edge.
* `FloerAnalysis.IsPartLimit.eventually_squareIntegral_turned_le`: the squares carry little.
-/

open Complex Filter Set Metric MeasureTheory HeegaardFloer
open scoped Topology Real ENNReal

noncomputable section

namespace FloerAnalysis

/-- A point of the open strip turned is again one, with the turned point of the disc over it. -/
theorem turnCoord_mem_open {r : ℂ} (hr : ‖r‖ = 1) {p : ℝ × ℝ}
    (hp : p.1 ∈ Ioo (0 : ℝ) 1) :
    (turnCoord r p).1 ∈ Ioo (0 : ℝ) 1 ∧
      stripMap ((turnCoord r p).1 + (turnCoord r p).2 * I) = r * stripMap (p.1 + p.2 * I) := by
  have hn : ‖r * stripMap (p.1 + p.2 * I)‖ < 1 := by
    rw [norm_mul, hr, one_mul]
    exact norm_stripMap_lt (by simpa using hp.1) (by simpa using hp.2)
  refine ⟨?_, ?_⟩
  · simpa [turnCoord] using ⟨re_stripInv_pos hn, re_stripInv_lt_one hn⟩
  · rw [coe_turnCoord, stripMap_stripInv hn]

/-- The turn by `r⁻¹` undoes that by `r` inside the strip. -/
theorem turnCoord_inv_turnCoord {r : ℂ} (hr : ‖r‖ = 1) {p : ℝ × ℝ}
    (hp : p.1 ∈ Ioo (0 : ℝ) 1) : turnCoord r⁻¹ (turnCoord r p) = p := by
  show Complex.equivRealProdCLM _ = p
  rw [(turnCoord_mem_open hr hp).2, ← mul_assoc,
    inv_mul_cancel₀ (fun h => by simp [h] at hr), one_mul,
    stripInv_stripMap (by simpa using Ioo_subset_Icc_self hp)]
  simp

/-- The change of coordinates is differentiable inside the strip. -/
theorem differentiableAt_turnCoord {r : ℂ} (hr : ‖r‖ = 1) {p : ℝ × ℝ}
    (hp : p.1 ∈ Ioo (0 : ℝ) 1) : DifferentiableAt ℝ (turnCoord r) p := by
  have hn : r * stripMap (p.1 + p.2 * I) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, hr, one_mul]
    exact norm_stripMap_lt (by simpa using hp.1) (by simpa using hp.2)
  have hd : DifferentiableAt ℂ (fun w => stripInv (r * stripMap w)) ((p.1 : ℂ) + p.2 * I) :=
    DifferentiableAt.comp ((p.1 : ℂ) + p.2 * I) (f := fun w => r * stripMap w)
      ((differentiableOn_stripInv _ hn).differentiableAt (isOpen_ball.mem_nhds hn))
      ((hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero (by simpa using hp.1.le)
        (by simpa using hp.2.le))).differentiableAt.const_mul r)
  exact Complex.equivRealProdCLM.differentiable.differentiableAt.comp p
    ((hd.restrictScalars ℝ).comp p (f := fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I)
      ((Complex.ofRealCLM.differentiable.comp differentiable_fst).add
        ((Complex.ofRealCLM.differentiable.comp differentiable_snd).mul_const I)).differentiableAt)

/-- With `E = e^{iπw}` the strip turned by `-i` has `(E - 1) / (E + 1)` for `E`, so the derivative
of the change of coordinates is at most `1 / sin (π Re w)`. -/
theorem hasDerivAt_stripInv_negI {w : ℂ} (hw : w.re ∈ Ioo (0 : ℝ) 1) :
    ∃ d : ℂ, HasDerivAt (fun w => stripInv (-I * stripMap w)) d w ∧
      ‖d‖ ≤ 1 / Real.sin (π * w.re) := by
  have hH : ∀ v : ℂ, v.re ∈ Ioo (0 : ℝ) 1 → halfPlanePoint (-I * stripMap v) =
      (cexp (π * I * v) - 1) / (cexp (π * I * v) + 1) ∧ cexp (π * I * v) + 1 ≠ 0 := by
    intro v hv
    have hE := exp_pi_I_mul_add_I_ne_zero hv.1.le hv.2.le
    have hn : ‖-I * stripMap v‖ < 1 := by simpa using norm_stripMap_lt hv.1 hv.2
    have hne := one_sub_I_mul_ne_zero (z := -I * stripMap v)
      fun h => by simp [h] at hn
    have him : 0 < (cexp (π * I * v)).im := by
      rw [im_exp_pi_I_mul]
      exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hv.1)
        (by nlinarith [Real.pi_pos, hv.2]))
    have h1 : cexp (π * I * v) + 1 ≠ 0 := fun h => by
      have := congrArg Complex.im h
      rw [add_im, one_im, zero_im] at this
      linarith
    refine ⟨?_, h1⟩
    rw [halfPlanePoint, eq_div_iff h1, div_mul_eq_mul_div, div_eq_iff hne]
    have hz : -I * stripMap v * (cexp (π * I * v) + I) = I - cexp (π * I * v) := by
      rw [stripMap, mul_assoc, div_mul_cancel₀ _ hE]
      linear_combination (cexp (π * I * v) - I) * I_mul_I
    refine mul_right_cancel₀ hE ?_
    linear_combination (I * I * (cexp (π * I * v) + 1) + I * (cexp (π * I * v) - 1)) * hz +
      (-(cexp (π * I * v)) ^ 2 + cexp (π * I * v) + I + I * cexp (π * I * v)) * I_mul_I
  set E := cexp (π * I * w) with hEdef
  obtain ⟨hHw, h1⟩ := hH w hw
  have hsin : 0 < Real.sin (π * w.re) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hw.1) (by nlinarith [Real.pi_pos, hw.2])
  have him : 0 < ((E - 1) / (E + 1)).im := by
    rw [← hHw]
    exact im_halfPlanePoint_pos (by simpa using norm_stripMap_lt hw.1 hw.2)
  have hm1 : E - 1 ≠ 0 := fun h => by simp [h] at him
  have hexp : HasDerivAt (fun v : ℂ => cexp (π * I * v)) (E * (π * I)) w := by
    simpa using ((hasDerivAt_id' w).const_mul ((π : ℂ) * I)).cexp
  have hlog := (((hexp.sub_const 1).div (hexp.add_const 1) h1).clog
    (mem_slitPlane_iff.2 (Or.inr him.ne'))).div_const ((π : ℂ) * I)
  have hcong : (fun v => stripInv (-I * stripMap v)) =ᶠ[𝓝 w]
      fun v => log ((cexp (π * I * v) - 1) / (cexp (π * I * v) + 1)) / (π * I) := by
    filter_upwards [(isOpen_Ioo.preimage continuous_re).mem_nhds hw] with v hv
    rw [stripInv, (hH v hv).1]
  refine ⟨_, hlog.congr_of_eventuallyEq hcong, ?_⟩
  have hpi : (π : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have hd : (((E * (π * I)) * (E + 1) - (E - 1) * (E * (π * I))) / (E + 1) ^ 2 /
      ((E - 1) / (E + 1))) / (π * I) = 2 / (E - E⁻¹) := by
    have hE0 : E ≠ 0 := exp_ne_zero _
    have he : E - E⁻¹ = (E - 1) * (E + 1) / E := by field_simp; ring
    rw [he]
    field_simp
    ring
  simp only [Pi.div_apply, ← hEdef]
  rw [hd, norm_div, Complex.norm_ofNat]
  have him2 : 2 * Real.sin (π * w.re) ≤ ‖E - E⁻¹‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    have hinv : E⁻¹ = cexp (π * I * -w) := by rw [mul_neg, exp_neg]
    rw [hinv, sub_im, im_exp_pi_I_mul, im_exp_pi_I_mul, neg_re, neg_im, mul_neg, neg_neg,
      mul_neg, Real.sin_neg, mul_neg, sub_neg_eq_add, ← add_mul]
    refine le_trans ?_ (le_abs_self _)
    gcongr
    have hpos := Real.exp_pos (π * w.im)
    have hmul : Real.exp (-(π * w.im)) * Real.exp (π * w.im) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [sq_nonneg (Real.exp (π * w.im) - 1), sq_nonneg (Real.exp (-(π * w.im)) - 1)]
  rw [div_le_div_iff₀ (lt_of_lt_of_le (by linarith) him2) hsin]
  linarith

/-- Away from the edges the derivative of the change of coordinates is bounded. -/
theorem exists_forall_norm_fderiv_turnCoord_le {a : ℝ} (ha : 0 < a) :
    ∃ M, 0 ≤ M ∧ ∀ p : ℝ × ℝ, p.1 ∈ Icc a (1 - a) → ‖fderiv ℝ (turnCoord (-I)) p‖ ≤ M := by
  rcases lt_or_ge (1 - a) a with h | h
  · exact ⟨0, le_rfl, fun p hp => absurd (hp.1.trans hp.2) (not_le.2 h)⟩
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h)
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
      (f := fun x : ℝ => Real.sin (π * x))
  have hpos : 0 < Real.sin (π * x) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos (ha.trans_le hx.1)) (by nlinarith [Real.pi_pos, hx.2])
  set P : ℂ →L[ℝ] ℝ × ℝ := (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)
  set Q : ℝ × ℝ →L[ℝ] ℂ := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)
  refine ⟨‖P‖ * (1 / Real.sin (π * x) * ‖Q‖), by positivity, fun p hp => ?_⟩
  have hp' : ((p.1 : ℂ) + p.2 * I).re ∈ Ioo (0 : ℝ) 1 := by
    simpa using And.intro (ha.trans_le hp.1) (hp.2.trans_lt (by linarith))
  obtain ⟨d, hd, hdle⟩ := hasDerivAt_stripInv_negI hp'
  have hQ : Q p = (p.1 : ℂ) + p.2 * I := by
    apply Complex.ext <;> simp [Q]
  have hF : HasFDerivAt (turnCoord (-I))
      (P.comp ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ |>.comp Q)) p := by
    have h2 := (hd.hasFDerivAt.restrictScalars ℝ)
    rw [← hQ] at h2
    refine (P.hasFDerivAt.comp p (h2.comp p Q.hasFDerivAt)).congr_of_eventuallyEq ?_
    exact .of_eq (funext fun q => by
      have hq : Q q = (q.1 : ℂ) + q.2 * I := by apply Complex.ext <;> simp [Q]
      simp [turnCoord, hq, P])
  rw [hF.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ?_
      (norm_nonneg _))) (norm_nonneg _))
  rw [ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_toSpanSingleton]
  refine hdle.trans (one_div_le_one_div_of_le hpos ?_)
  simpa using hmin hp

/-- Late points of the strip turned by `-i` go to the middle of the right edge of the strip. -/
theorem tendsto_turnCoord_negI_one {ι : Type*} {l : Filter ι} {w : ι → ℝ × ℝ}
    (hw : ∀ n, (w n).1 ∈ Icc (0 : ℝ) 1) (h : Tendsto (fun n => (w n).2) l atTop) :
    Tendsto (fun n => turnCoord (-I) (w n)) l (𝓝 (1, 0)) := by
  have hone : stripInv 1 = 1 := by
    have h1 : halfPlanePoint 1 = -1 := by
      rw [halfPlanePoint, div_eq_iff (one_sub_I_mul_ne_zero fun e => by
        simpa using congrArg Complex.re e)]
      linear_combination I_mul_I
    rw [stripInv, h1, log_neg_one, div_self]
    exact mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have hE : Tendsto (fun n => cexp (π * I * ((w n).1 + (w n).2 * I))) l (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simp only [norm_exp]
    have h2 : Tendsto (fun n => -(π * (w n).2)) l atBot :=
      tendsto_neg_atTop_atBot.comp (h.const_mul_atTop Real.pi_pos)
    exact (Real.tendsto_exp_atBot.comp h2).congr fun n => by simp
  have hs : Tendsto (fun n => -I * stripMap ((w n).1 + (w n).2 * I)) l (𝓝 1) := by
    have hc : ContinuousAt (fun E : ℂ => -I * (-I * (E - I) / (E + I))) 0 :=
      continuousAt_const.mul ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
        (continuousAt_id.add continuousAt_const) (by simp))
    have h0 := hc.tendsto.comp hE
    rw [show -I * (-I * ((0 : ℂ) - I) / (0 + I)) = 1 by
      rw [zero_sub, zero_add, mul_div_assoc, neg_div, div_self I_ne_zero]
      linear_combination -I_mul_I] at h0
    exact h0.congr fun n => rfl
  have hmem : ∀ᶠ n in l, -I * stripMap ((w n).1 + (w n).2 * I) ∈
      closedBall (0 : ℂ) 1 \ {-I, I} := by
    filter_upwards [hs.eventually (isOpen_compl_iff.2
      ((finite_singleton I).insert (-I)).isClosed |>.mem_nhds (x := (1 : ℂ)) (by
        simp [Complex.ext_iff]))] with n hn
    refine ⟨?_, hn⟩
    rw [mem_closedBall_zero_iff, norm_mul, norm_neg, norm_I, one_mul]
    exact norm_stripMap_le (by simpa using (hw n).1) (by simpa using (hw n).2)
  have hlim := ((continuousOn_stripInv 1 ⟨by simp, by simp [Complex.ext_iff]⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hs, hmem⟩))
  rw [hone] at hlim
  have h3 := (Complex.equivRealProdCLM.continuous.tendsto 1).comp hlim
  simpa [turnCoord, Function.comp_def] using h3

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {X : Type*} {e : X → W}
  {f : ℕ → ℂ → X} {O : Set (ℝ × ℝ)} {q : ℝ} {B : Set (ℝ × ℝ)} {g : ℝ × ℝ → W}

/-- Inside the strip the derivative in the turned chart is at most that in the strip times that of
the change of coordinates. -/
theorem norm_fderiv_cornerForm_negI_le (F : ℂ → X) {z : ℝ × ℝ} (hz : z.1 ∈ Ioo (0 : ℝ) 1) :
    ‖fderiv ℝ (e ∘ cornerForm (-I) F) z‖ ≤
      ‖fderiv ℝ (e ∘ cornerForm 1 F) (turnCoord (-I) z)‖ *
        ‖fderiv ℝ (turnCoord (-I)) z‖ := by
  have hr : ‖-I‖ = 1 := by simp
  have hev : e ∘ cornerForm (-I) F =ᶠ[𝓝 z] (e ∘ cornerForm 1 F) ∘ turnCoord (-I) := by
    filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds hz] with p hp
    simp only [Function.comp, cornerForm, discChart, one_mul, (turnCoord_mem_open hr hp).2]
  rw [hev.fderiv_eq]
  by_cases hd : DifferentiableAt ℝ ((e ∘ cornerForm 1 F) ∘ turnCoord (-I)) z
  · have hin := (turnCoord_mem_open hr hz).1
    have hr' : ‖(-I)⁻¹‖ = 1 := by simp
    have hback : turnCoord (-I)⁻¹ (turnCoord (-I) z) = z := turnCoord_inv_turnCoord hr hz
    have hev' : e ∘ cornerForm 1 F =ᶠ[𝓝 (turnCoord (-I) z)]
        ((e ∘ cornerForm 1 F) ∘ turnCoord (-I)) ∘ turnCoord (-I)⁻¹ := by
      filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds hin] with p hp
      simp only [Function.comp]
      conv_lhs => rw [← turnCoord_inv_turnCoord hr' hp, inv_inv]
    have hdiff : DifferentiableAt ℝ (e ∘ cornerForm 1 F) (turnCoord (-I) z) :=
      (DifferentiableAt.comp (turnCoord (-I) z) (by rwa [hback])
        (differentiableAt_turnCoord hr' hin)).congr_of_eventuallyEq hev'
    rw [fderiv_comp z hdiff (differentiableAt_turnCoord hr hz)]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  · rw [fderiv_zero_of_not_differentiableAt hd, norm_zero]
    positivity

/-- **Shrinking squares of the turned strip carry little** about points at a distance from its
edges whose points of the strip tend to a point off the points of concentration. -/
theorem IsPartLimit.eventually_squareIntegral_turned_le
    (h : IsPartLimit (fun n => e ∘ cornerForm 1 (f n)) O q B g) (hO : IsOpen O)
    (hg : ContDiffOn ℝ 1 g (O ∩ Icc (0 : ℝ) 1 ×ˢ univ)) {a : ℝ} (ha : 0 < a) {w : ℕ → ℝ × ℝ}
    (hw : ∀ n, (w n).1 ∈ Icc a (1 - a)) {P : ℝ × ℝ}
    (hP : P ∈ (O ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ B)
    (hlim : Tendsto (fun n => turnCoord (-I) (w n)) atTop (𝓝 P)) {ρ : ℕ → ℝ}
    (hρ : Tendsto ρ atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, squareIntegral (e ∘ cornerForm (-I) (f n)) (w n) (ρ n) ≤ ENNReal.ofReal η := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ
  have hU : UniqueDiffOn ℝ (O ∩ S) := by
    rw [inter_comm]
    exact ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ).inter hO
  have hcont : ContinuousWithinAt (fderivWithin ℝ g S) (O ∩ S) P :=
    (((hg.continuousOn_fderivWithin hU le_rfl).congr fun x hx => by
      rw [inter_comm O S, fderivWithin_inter (hO.mem_nhds hx.1)]) P hP.1)
  obtain ⟨t, ht, hev⟩ := tendstoLocallyUniformlyOn_iff.1 h.tendsto_fderiv 1 one_pos P hP
  have hnhds : 𝓝[(O ∩ S) \ B] P = 𝓝[S] P := by
    rw [sdiff_eq, inter_comm O S, inter_assoc]
    exact nhdsWithin_restrict'' S (mem_nhdsWithin_of_mem_nhds
      (inter_mem (hO.mem_nhds hP.1.1) (h.finite.isClosed.isOpen_compl.mem_nhds hP.2))) |>.symm
  set C := ‖fderivWithin ℝ g S P‖ + 1 + 1
  have hsmallg : ∀ᶠ y in 𝓝[S] P, ‖fderivWithin ℝ g S y‖ < ‖fderivWithin ℝ g S P‖ + 1 := by
    rw [← hnhds]
    exact (hcont.mono sdiff_subset).norm.eventually (eventually_lt_nhds (lt_add_one _))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1
    (inter_mem (hnhds ▸ ht : t ∈ 𝓝[S] P) hsmallg)
  have hder : ∀ᶠ n in atTop, ∀ y ∈ ball P δ, y.1 ∈ Ioo (0 : ℝ) 1 →
      ‖fderiv ℝ (e ∘ cornerForm 1 (f n)) y‖ ≤ C := by
    filter_upwards [hev] with n hn y hy hy1
    have hyS : y ∈ S := ⟨Ioo_subset_Icc_self hy1, mem_univ _⟩
    obtain ⟨hyt, hyg⟩ := hsub ⟨hy, hyS⟩
    rw [← fderivWithin_of_mem_nhds (mem_of_superset
      ((isOpen_Ioo.preimage continuous_fst).mem_nhds hy1)
      fun p hp => ⟨Ioo_subset_Icc_self hp, mem_univ _⟩) (s := S)]
    have h1 := hn y hyt
    rw [dist_eq_norm'] at h1
    refine (norm_le_norm_add_norm_sub' _ (fderivWithin ℝ g S y)).trans ?_
    exact add_le_add (le_of_lt hyg) h1.le
  obtain ⟨M, hM, hbound⟩ := exists_forall_norm_fderiv_turnCoord_le (half_pos ha)
  set A : Set (ℝ × ℝ) := Icc (a / 2) (1 - a / 2) ×ˢ univ
  have hA : ∀ p ∈ A, p.1 ∈ Ioo (0 : ℝ) 1 := fun p hp =>
    ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have hz : Tendsto (fun n => (C * M) ^ 2 * (2 * ρ n) ^ 2) atTop (𝓝 0) := by
    simpa using ((hρ.const_mul 2).pow 2).const_mul ((C * M) ^ 2)
  have hMρ : Tendsto (fun n => M * ρ n) atTop (𝓝 0) := by simpa using hρ.const_mul M
  filter_upwards [hder, hρ.eventually_lt_const (half_pos ha),
    hMρ.eventually_lt_const (half_pos hδ), hz.eventually_lt_const hη,
    hlim.eventually (ball_mem_nhds P (half_pos hδ))] with n hn hna hnδ hnη hnP
  rcases lt_or_ge (ρ n) 0 with hneg | hpos
  · simp [squareIntegral, closedBall_eq_empty.2 hneg]
  have key : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall (w n) (ρ n),
      ‖fderiv ℝ (e ∘ cornerForm (-I) (f n)) z‖ ≤ C * M := by
    rintro z ⟨hz1, hz2⟩
    have hwA : w n ∈ A := ⟨⟨by linarith [(hw n).1], by linarith [(hw n).2]⟩, mem_univ _⟩
    have hzA : z ∈ A := by
      have hd : |z.1 - (w n).1| ≤ ρ n :=
        ((le_max_left _ _).trans (mem_closedBall.1 hz2) : dist z.1 (w n).1 ≤ ρ n)
      exact ⟨⟨by linarith [(abs_le.1 hd).1, (hw n).1], by linarith [(abs_le.1 hd).2, (hw n).2]⟩,
        mem_univ _⟩
    have hlip := ((convex_Icc _ _).prod convex_univ).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := turnCoord (-I)) (fun p hp => differentiableAt_turnCoord (by simp) (hA p hp))
      (fun p hp => hbound p hp.1) hwA hzA
    have hball : turnCoord (-I) z ∈ ball P δ := by
      rw [mem_ball]
      have h2 : dist z (w n) ≤ ρ n := hz2
      rw [← dist_eq_norm, ← dist_eq_norm] at hlip
      linarith [dist_triangle (turnCoord (-I) z) (turnCoord (-I) (w n)) P, mem_ball.1 hnP,
        mul_le_mul_of_nonneg_left h2 hM]
    exact (norm_fderiv_cornerForm_negI_le (f n) hz1.1).trans
      (mul_le_mul (hn _ hball (turnCoord_mem_open (by simp) hz1.1).1) (hbound z hzA.1)
        (norm_nonneg _) (by positivity))
  refine le_trans (setLIntegral_mono measurable_const fun z hz =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (key z hz) 2)) ?_
  rw [setLIntegral_const]
  refine le_trans (mul_le_mul_right (measure_mono inter_subset_right) _) ?_
  rw [← closedBall_prod_same, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_closedBall,
    Real.volume_closedBall, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq_of_le (by ring) hnη.le)

end FloerAnalysis
