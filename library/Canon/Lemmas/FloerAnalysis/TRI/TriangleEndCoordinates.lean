/-
The coordinates of the three ends of a family over the triangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedDecay
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartFrame
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEnds
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegular
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularity

/-!
# The ends of a family over the triangle

Each of the three ends of the strip without the origin has a holomorphic coordinate `W` in which
deep points with the same abscissa are in one class of the end and the family is the path of that
vertex at an abscissa `θ`.  This is the abscissa itself in the two ends of the strip, and at the
puncture it differs from it by `arg (2 - e^{-iπw}) / π`, which tends to zero with its derivative.

## Main definitions and results

* `FloerAnalysis.IsTriangleEnd`: the properties of the coordinate of an end.
* `FloerAnalysis.IsTriangleEnd.top`, `FloerAnalysis.IsTriangleEnd.bot`: the ends of the strip.
* `FloerAnalysis.IsTriangleEnd.corner`: the end at the puncture.
-/

open Complex Set Filter HeegaardFloer
open scoped Real ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-- `W` is a coordinate of an end of a family `J` over the triangle in which time runs along `l`
through the open set `U`: holomorphic of derivative `κ` without zeros, keeping edges, deep points
of one abscissa in one class beyond `T`, and the family the path `Je` at the abscissa `θ`, which
is asymptotic to the abscissa. -/
structure IsTriangleEnd {α : Type*} (J : ℂ → α) (Je : ℝ → α) (T : ℝ) (l : Filter ℝ) (U : Set ℝ)
    (W : ℝ × ℝ → ℝ × ℝ) (κ : ℝ × ℝ → ℂ) (θ : ℝ × ℝ → ℝ) : Prop where
  isOpen : IsOpen U
  mem : U ∈ l
  point : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U,
    W w ∈ triangleStrip ∧ (w.1 = 0 ∨ w.1 = 1 → (W w).1 = 0 ∨ (W w).1 = 1)
  hasFDerivAt : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, HasFDerivAt W (planeMul (κ w)) w ∧ κ w ≠ 0
  contDiffOn : ContDiffOn ℝ ∞ W (Icc (0 : ℝ) 1 ×ˢ U) ∧ ContDiffOn ℝ ∞ κ (Icc (0 : ℝ) 1 ×ˢ U)
  endEquiv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ U, ∀ t' ∈ U, EndEquiv T (W (s, t)) (W (s, t'))
  family : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, J (trianglePoint (W w)) = Je (θ w) ∧ θ w ∈ Icc (0 : ℝ) 1
  differentiable : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U,
    DifferentiableWithinAt ℝ (fun w => θ w - w.1) strip w
  tendsto : ∀ s ∈ Icc (0 : ℝ) 1,
    Tendsto (fun w => θ w - w.1) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0) ∧
      Tendsto (fderivWithin ℝ (fun w => θ w - w.1) strip) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0)

namespace IsTriangleEnd

variable {α : Type*} {J : ℂ → α}

/-- Multiplication by one. -/
theorem hasFDerivAt_planeMul_one (w : ℝ × ℝ) : HasFDerivAt id (planeMul 1) w :=
  (hasFDerivAt_id w).congr_fderiv (ContinuousLinearMap.ext fun v => by
    simp [planeMul, equivRealProdCLM_apply, equivRealProdCLM_symm_apply])

/-- The strip coordinate of a point of the strip is its abscissa. -/
theorem stripCoordinate_trianglePoint {w : ℝ × ℝ} (hw : w ∈ strip) :
    stripCoordinate (trianglePoint w) = w.1 := by
  simpa [discChart, trianglePoint] using stripCoordinate_inv_mul_discChart (r := 1) norm_one
    (w := (w.1 : ℂ) + w.2 * I) (by simpa using hw.1)

/-- A main end from the family there. -/
theorem main {Je : ℝ → α} {T : ℝ} {l : Filter ℝ} {U : Set ℝ} (hU : IsOpen U) (hl : U ∈ l)
    (h0 : (0 : ℝ) ∉ U) (hE : ∀ t ∈ U, ∀ t' ∈ U, ∀ s : ℝ, EndEquiv T (s, t) (s, t'))
    (hJ : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U,
      J (trianglePoint w) = Je (stripCoordinate (trianglePoint w))) :
    IsTriangleEnd J Je T l U id (fun _ => 1) Prod.fst where
  isOpen := hU
  mem := hl
  point w hw := ⟨⟨⟨hw.1, trivial⟩, fun h => h0 (by
    have h2 : w.2 = 0 := congrArg Prod.snd (mem_singleton_iff.1 h)
    exact h2 ▸ hw.2)⟩, id⟩
  hasFDerivAt w _ := ⟨hasFDerivAt_planeMul_one w, one_ne_zero⟩
  contDiffOn := ⟨contDiffOn_id, contDiffOn_const⟩
  endEquiv s _ t ht t' ht' := hE t ht t' ht' s
  family w hw := ⟨by
    simpa [stripCoordinate_trianglePoint ⟨hw.1, trivial⟩] using hJ w hw, hw.1⟩
  differentiable w _ := by
    simp only [sub_self]
    exact differentiableWithinAt_const _
  tendsto s _ := by
    have h : fderivWithin ℝ (fun w : ℝ × ℝ => w.1 - w.1) strip = fun _ => 0 := by
      funext w; simp
    rw [h]
    exact ⟨by simpa using tendsto_const_nhds, tendsto_const_nhds⟩

/-- **The outgoing end of the strip.** -/
theorem top {Jac : ℝ → α} {T T' M : ℝ} (hM : 0 ≤ M) (hT : T ≤ M) (hT' : T' ≤ M)
    (hac : ∀ z ∈ puncturedTriangle, z ∈ outgoingEnd T' → J z = Jac (stripCoordinate z)) :
    IsTriangleEnd J Jac T atTop (Ioi M) id (fun _ => 1) Prod.fst :=
  main isOpen_Ioi (Ioi_mem_atTop M) (fun h => by linarith [mem_Ioi.1 h])
    (fun t ht t' ht' s => Or.inl ⟨by linarith [mem_Ioi.1 ht], by linarith [mem_Ioi.1 ht'], rfl⟩)
    fun w hw => hac _ (trianglePoint_mem ⟨⟨hw.1, trivial⟩, fun h => by
        have h2 : w.2 = 0 := congrArg Prod.snd (mem_singleton_iff.1 h)
        linarith [mem_Ioi.1 hw.2]⟩)
      ((stripMap_mem_outgoingEnd_iff (by simpa using hw.1)).2 (by
        simp; linarith [mem_Ioi.1 hw.2]))

/-- **The incoming end of the strip.** -/
theorem bot {Jab : ℝ → α} {T T' M : ℝ} (hM : 0 ≤ M) (hT : T ≤ M) (hT' : T' ≤ M)
    (hab : ∀ z ∈ puncturedTriangle, z ∈ incomingEnd T' → J z = Jab (stripCoordinate z)) :
    IsTriangleEnd J Jab T atBot (Iio (-M)) id (fun _ => 1) Prod.fst :=
  main isOpen_Iio (Iio_mem_atBot _) (fun h => by linarith [mem_Iio.1 h])
    (fun t ht t' ht' s => Or.inr (Or.inl
      ⟨by linarith [mem_Iio.1 ht], by linarith [mem_Iio.1 ht'], rfl⟩))
    fun w hw => hab _ (trianglePoint_mem ⟨⟨hw.1, trivial⟩, fun h => by
        have h2 : w.2 = 0 := congrArg Prod.snd (mem_singleton_iff.1 h)
        linarith [mem_Iio.1 hw.2]⟩)
      ((stripMap_mem_incomingEnd_iff (by simpa using hw.1)).2 (by
        simp; linarith [mem_Iio.1 hw.2]))

/-- The point `e^{-iπw}` of the coordinate at the puncture. -/
def deepExp (w : ℝ × ℝ) : ℂ :=
  cexp (-(π * I * equivRealProdCLM.symm w))

/-- Its modulus is `e^{π t}`. -/
theorem norm_deepExp (w : ℝ × ℝ) : ‖deepExp w‖ = Real.exp (π * w.2) := by
  simp [deepExp, Complex.norm_exp, equivRealProdCLM_symm_apply]

/-- **The abscissa at the puncture.**  Below height zero the turned strip coordinate of the point
is the abscissa plus `arg (2 - e^{-iπw}) / π`. -/
theorem stripCoordinate_cornerInv {w : ℝ × ℝ} (hs : w.1 ∈ Icc (0 : ℝ) 1) (ht : w.2 < 0) :
    stripCoordinate (I * trianglePoint (holoMap (cornerInv 0) w)) ∈ Icc (0 : ℝ) 1 ∧
      stripCoordinate (I * trianglePoint (holoMap (cornerInv 0) w)) - w.1 =
        (Complex.log (2 - deepExp w)).im / π := by
  set z := equivRealProdCLM.symm w with hz
  set q := deepExp w with hq
  have hn : ‖q‖ < 1 := by
    rw [hq, norm_deepExp, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  have hne1 : q ≠ 1 := fun h => by simp [h] at hn
  have hq0 : q ≠ 0 := exp_ne_zero _
  set ζ := cornerInv 0 z with hζ
  have hp : trianglePoint (holoMap (cornerInv 0) w) = stripMap ζ := by
    simp [trianglePoint, holoMap, ← hz, equivRealProdCLM_apply, ← hζ, Complex.re_add_im]
  obtain ⟨hmem, -, -⟩ := cornerInv_point hs ht
  have hpm := trianglePoint_mem hmem
  have hre : ζ.re ∈ Icc (0 : ℝ) 1 := by
    simpa [holoMap, ← hz, equivRealProdCLM_apply, ← hζ] using hmem.1.1
  have hE : cexp (π * I * ζ) = 1 - q := by
    have h : cornerExp 0 ζ = 1 - q := cornerExp_cornerInv (c := 0) hne1
    simpa [cornerExp] using h
  have hEi := exp_pi_I_mul_add_I_ne_zero hre.1 hre.2
  have hval : Complex.I * (1 + I * (I * stripMap ζ)) / (1 - I * (I * stripMap ζ)) =
      (2 - q) / q := by
    rw [hE] at hEi
    have h1 : 1 - stripMap ζ = (1 + I) * (2 - q) / (1 - q + I) := by
      rw [stripMap, hE, eq_div_iff hEi, sub_mul, div_mul_cancel₀ _ hEi]
      linear_combination -I_mul_I
    have h2 : 1 + stripMap ζ = (1 - I) * -q / (1 - q + I) := by
      rw [stripMap, hE, eq_div_iff hEi, add_mul, div_mul_cancel₀ _ hEi]
      linear_combination I_mul_I
    have h3 : (1 : ℂ) - I ≠ 0 := fun h => by simpa using congrArg Complex.re h
    rw [← mul_assoc, I_mul_I, show 1 + -1 * stripMap ζ = 1 - stripMap ζ by ring,
      show 1 - -1 * stripMap ζ = 1 + stripMap ζ by ring, h1, h2, mul_div_assoc',
      div_div_div_cancel_right₀ hEi, div_eq_div_iff (mul_ne_zero h3 (neg_ne_zero.2 hq0)) hq0]
    linear_combination ((2 - q) * q) * I_mul_I
  have hI : ‖I * trianglePoint (holoMap (cornerInv 0) w)‖ ≤ 1 := by
    simpa using Metric.mem_closedBall.1 hpm.1
  have hnot : I * trianglePoint (holoMap (cornerInv 0) w) ≠ -I ∧
      I * trianglePoint (holoMap (cornerInv 0) w) ≠ I := by
    refine ⟨fun h => hq0 ?_, fun h => ?_⟩
    · have h2 : trianglePoint (holoMap (cornerInv 0) w) = -1 :=
        mul_left_cancel₀ I_ne_zero (h.trans (by ring))
      exact absurd h2 fun h3 => hpm.2 (by simp [h3])
    · have h2 : trianglePoint (holoMap (cornerInv 0) w) = 1 :=
        mul_left_cancel₀ I_ne_zero (h.trans (by ring))
      rw [hp] at h2
      rw [h2] at hval
      have h4 : (2 : ℂ) - q = 0 := by
        have : (1 : ℂ) + I * (I * 1) = 0 := by rw [mul_one, I_mul_I]; ring
        rw [this, mul_zero, zero_div, eq_comm, div_eq_zero_iff] at hval
        exact hval.resolve_right hq0
      rw [← sub_eq_zero.1 h4] at hn
      norm_num at hn
  have hθ := stripCoordinate_mem_Icc_of_norm_le hI hnot.1 hnot.2
  refine ⟨hθ, ?_⟩
  rw [hp] at hθ ⊢
  set θ := stripCoordinate (I * stripMap ζ) with hθdef
  have hθarg : π * θ = arg ((2 - q) / q) := by
    rw [hθdef, stripCoordinate, hval, mul_div_cancel₀ _ Real.pi_ne_zero]
  have h2q : (2 : ℂ) - q ≠ 0 := fun h => by
    rw [← sub_eq_zero.1 h] at hn
    norm_num at hn
  have hinv : q⁻¹ = cexp ((π * w.1 : ℝ) * I) * Real.exp (-(π * w.2)) := by
    rw [hq, deepExp, ← Complex.exp_neg, ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp [equivRealProdCLM_symm_apply]
  have hang : ((π * θ : ℝ) : Real.Angle) = ((π * w.1 + arg (2 - q) : ℝ) : Real.Angle) := by
    rw [hθarg, div_eq_mul_inv, arg_mul_coe_angle h2q (inv_ne_zero hq0), Real.Angle.coe_add,
      add_comm, hinv, arg_mul_real (Real.exp_pos _), exp_mul_I, ← ofReal_cos, ← ofReal_sin,
      ← Real.Angle.cos_coe, ← Real.Angle.sin_coe, arg_cos_add_sin_mul_I_coe_angle]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  have hre2 : 0 ≤ (2 - q).re := by
    have := re_le_norm q
    simp only [sub_re, re_ofNat]
    linarith
  have hb := abs_le.1 (abs_arg_le_pi_div_two_iff.2 hre2)
  have hk0 : k = 0 := by
    have h1 : -1 < (k : ℝ) := by nlinarith [Real.pi_pos, hθ.1, hs.2, hb.2]
    have h2 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos, hθ.2, hs.1, hb.1]
    exact_mod_cast (show k = 0 by
      have h1' : -1 < k := by exact_mod_cast h1
      have h2' : k < 1 := by exact_mod_cast h2
      omega)
  rw [hk0, Int.cast_zero, mul_zero, sub_eq_zero] at hk
  rw [log_im, eq_div_iff Real.pi_ne_zero]
  linarith

/-- **The end at the puncture.** -/
theorem corner {Jbc : ℝ → α} (T T' : ℝ)
    (hbc : ∀ z ∈ puncturedTriangle, I * z ∈ incomingEnd T' →
      J z = Jbc (stripCoordinate (I * z))) :
    ∃ M, 0 < M ∧ T ≤ M ∧ IsTriangleEnd J Jbc T atBot (Iio (-M)) (holoMap (cornerInv 0))
      (fun w => (cornerDeriv 0 (equivRealProdCLM.symm (holoMap (cornerInv 0) w)))⁻¹)
      fun w => stripCoordinate (I * trianglePoint (holoMap (cornerInv 0) w)) := by
  obtain ⟨δ₀, hδ₀, hend⟩ : ∃ δ > 0, ∀ p : ℝ × ℝ, ‖p‖ < δ →
      I * trianglePoint p ∈ incomingEnd T' := by
    have hmem : I * trianglePoint 0 ∈ incomingEnd T' := by
      show _ * ‖_‖ < ‖_‖
      norm_num [trianglePoint, stripMap_zero_eq, I_mul_I]
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
      (((continuousAt_trianglePoint (q := 0) (by simp)).const_mul I).preimage_mem_nhds
        ((isOpen_incomingEnd T').mem_nhds hmem))
    exact ⟨δ, hδ, fun p hp => hball (mem_ball_zero_iff.2 hp)⟩
  obtain ⟨R₀, hR₀, hsmall⟩ := exists_corner_small hδ₀
  set M := max (max R₀ T) 1
  have hM : 0 < M := lt_max_of_lt_right one_pos
  have hneg : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Iio (-M), w.2 < 0 := fun w hw => by
    linarith [mem_Iio.1 hw.2]
  have hpt : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Iio (-M), holoMap (cornerInv 0) w ∈ triangleStrip ∧
      cornerCoord (holoMap (cornerInv 0) w) = w := fun w hw =>
    ⟨(cornerInv_point hw.1 (hneg w hw)).1, (cornerInv_point hw.1 (hneg w hw)).2.1⟩
  set g : ℝ × ℝ → ℝ := fun w => (Complex.log (2 - deepExp w)).im / π with hg
  set D : ℂ → (ℝ × ℝ →L[ℝ] ℝ) := fun c => (π⁻¹ • imCLM).comp
    ((c • (1 : ℂ →L[ℝ] ℂ)).comp (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)) with hD
  have hgd : ∀ w : ℝ × ℝ, w.2 < 0 →
      HasFDerivAt g (D (π * I * deepExp w / (2 - deepExp w))) w := fun w ht => by
    have hn : ‖deepExp w‖ < 1 := by
      rw [norm_deepExp, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
    have hslit : 2 - deepExp w ∈ slitPlane := Or.inl (by
      have := re_le_norm (deepExp w)
      simp only [sub_re, re_ofNat]
      linarith)
    have h : HasDerivAt (fun z : ℂ => Complex.log (2 - cexp (-(π * I * z))))
        (π * I * deepExp w / (2 - deepExp w)) (equivRealProdCLM.symm w) :=
      ((((hasDerivAt_id _).const_mul (π * I : ℂ)).neg.cexp.const_sub 2).clog hslit).congr_deriv
        (by simp [deepExp]; ring)
    have h1 := ((π⁻¹ • imCLM).hasFDerivAt).comp w
      (h.complexToReal_fderiv.comp w equivRealProdCLM.symm.hasFDerivAt)
    refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · simp [hD]
    · simp [hg, deepExp, Function.comp_def, div_eq_inv_mul]
  have heq : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Iio (-M),
      stripCoordinate (I * trianglePoint (holoMap (cornerInv 0) w)) - w.1 = g w := fun w hw =>
    (stripCoordinate_cornerInv hw.1 (hneg w hw)).2
  have hev : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Iio (-M), (fun w =>
      stripCoordinate (I * trianglePoint (holoMap (cornerInv 0) w)) - w.1) =ᶠ[𝓝[strip] w] g :=
    fun w hw => by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((isOpen_Iio.preimage continuous_snd).mem_nhds hw.2)] with y hy hy'
      exact heq y ⟨hy.1, hy'⟩
  refine ⟨M, hM, (le_max_right _ _).trans (le_max_left _ _), ⟨isOpen_Iio, Iio_mem_atBot _,
    fun w hw => ⟨(hpt w hw).1, ?_⟩, fun w hw => ⟨hasFDerivAt_cornerInv_point (hneg w hw), ?_⟩,
    ⟨?_, ?_⟩, fun s hs t ht t' ht' => ?_, fun w hw => ?_, fun w hw => ?_, fun s hs => ?_⟩⟩
  · intro he
    have h := (re_cornerInv (c := 0) (w := equivRealProdCLM.symm w)
      (by simpa [equivRealProdCLM_symm_apply] using hw.1)).2
      (by simpa [equivRealProdCLM_symm_apply] using he)
    simpa [holoMap, equivRealProdCLM_apply] using h
  · refine inv_ne_zero (div_ne_zero (exp_ne_zero _) (sub_ne_zero.2 fun e => ?_))
    exact (equivRealProd_symm_mem (hpt w hw).1).2 (by simp [cornerSize, ← e])
  · exact fun w hw => (Punctured.contDiffAt_cornerInv (hneg w hw)).contDiffWithinAt
  · exact fun w hw => (((contDiff_cornerDeriv_inv 0).contDiffAt).comp w
      (Punctured.contDiffAt_cornerInv (hneg w hw))).contDiffWithinAt
  · have h1 := hpt (s, t) ⟨hs, ht⟩
    have h2 := hpt (s, t') ⟨hs, ht'⟩
    have hTM : T ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    exact Or.inr (Or.inr ⟨by rw [h1.2]; linarith [mem_Iio.1 ht],
      by rw [h2.2]; linarith [mem_Iio.1 ht'], by rw [h1.2, h2.2]⟩)
  · have hlt : (cornerCoord (holoMap (cornerInv 0) w)).2 < -R₀ := by
      rw [(hpt w hw).2]
      linarith [mem_Iio.1 hw.2, (le_max_left R₀ T).trans (le_max_left _ 1)]
    exact ⟨hbc _ (trianglePoint_mem (hpt w hw).1) (hend _ (hsmall _ (hpt w hw).1 hlt)),
      (stripCoordinate_cornerInv hw.1 (hneg w hw)).1⟩
  · exact ((hgd w (hneg w hw)).differentiableAt.differentiableWithinAt).congr_of_eventuallyEq
      (hev w hw) (heq w hw)
  · have hIo : ∀ᶠ w : ℝ × ℝ in (𝓝[Icc (0 : ℝ) 1] s) ×ˢ atBot,
        w ∈ Icc (0 : ℝ) 1 ×ˢ Iio (-M) := by
      filter_upwards [(eventually_mem_nhdsWithin (a := s) (s := Icc (0 : ℝ) 1)).prod_inl atBot,
        (Filter.Eventually.prod_inr (p := (· ∈ Iio (-M))) (Iio_mem_atBot _) (𝓝[Icc (0 : ℝ) 1] s))]
        with w h1 h2
      exact ⟨h1, h2⟩
    have hq : Tendsto deepExp ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ atBot) (𝓝 0) := by
      refine squeeze_zero_norm (fun w => (norm_deepExp w).le) ?_
      exact (Real.tendsto_exp_atBot.comp
        ((tendsto_id.const_mul_atBot Real.pi_pos).comp tendsto_snd))
    refine ⟨?_, ?_⟩
    · refine Tendsto.congr' (hIo.mono fun w hw => (heq w hw).symm) ?_
      have h1 : ContinuousAt (fun q : ℂ => (Complex.log (2 - q)).im / π) 0 :=
        (Complex.continuous_im.continuousAt.comp
          ((continuousAt_clog (Or.inl (by simp))).comp
            (continuousAt_const.sub continuousAt_id))).div_const _
      have h2 : (Complex.log (2 - 0)).im / π = 0 := by
        simp [Complex.log_im]
      simpa only [Function.comp_def, h2] using h1.tendsto.comp hq
    · refine Tendsto.congr' (hIo.mono fun w hw => ?_) ?_
        (f₁ := fun w => D (π * I * deepExp w / (2 - deepExp w)))
      · rw [(hev w hw).fderivWithin_eq (heq w hw),
          (hgd w (hneg w hw)).hasFDerivWithinAt.fderivWithin
            (show UniqueDiffWithinAt ℝ strip w from
              ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) w ⟨hw.1, trivial⟩)]
      · have hc : Continuous D := continuous_const.clm_comp
          ((continuous_id.smul continuous_const).clm_comp continuous_const)
        have h1 : Tendsto (fun q : ℂ => π * I * q / (2 - q)) (𝓝 0) (𝓝 0) := by
          have h : ContinuousAt (fun q : ℂ => π * I * q / (2 - q)) 0 :=
            (continuousAt_const.mul continuousAt_id).div (continuousAt_const.sub continuousAt_id)
              (by simp)
          simpa using h.tendsto
        have h0 : D 0 = 0 := ContinuousLinearMap.ext fun v => by simp [hD]
        simpa only [Function.comp_def, h0] using (hc.tendsto 0).comp (h1.comp hq)

end IsTriangleEnd

end FloerAnalysis
