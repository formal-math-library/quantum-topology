/-
Coordinates of the plane in which a family of one-forms is standard up to exact forms.
-/
import Canon.Lemmas.Analysis.FibrewiseInverse
import Canon.Lemmas.Analysis.Hadamard
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Area coordinates

A family of one-forms on the plane that is periodic in time and has positive curl at the origin
becomes near the origin, in coordinates that are periodic in time, the one-form
`(x dy - y dx) / 2` plus the differential of a function.  One first finds coordinates in which the
curl is one, by measuring the area along horizontal lines, and then integrates the difference of
the two one-forms along rays.

## Main results

* `EmbeddedContact.Flat.exists_forall_pos_of_periodic`: a periodic function that is positive on the
  axis is positive on a tube.
* `EmbeddedContact.Flat.exists_density_coordinates`: coordinates in which a density is one.
* `EmbeddedContact.Flat.fderiv_rayIntegral_apply`: Poincaré's lemma with a parameter.
* `EmbeddedContact.Flat.exists_area_coordinates`: the coordinates.
-/

open Complex Filter Topology Set
open scoped ContDiff RealInnerProductSpace

namespace EmbeddedContact.Flat

/-- A continuous function that is periodic in time and positive on the axis is positive near the
axis. -/
theorem exists_forall_pos_of_periodic {T : ℝ} (hT : 0 < T) {f : ℝ × ℂ → ℝ} (hf : Continuous f)
    (hp : ∀ t z, f (t + T, z) = f (t, z)) (h0 : ∀ t, 0 < f (t, 0)) :
    ∃ r > 0, ∀ t z, ‖z‖ < r → 0 < f (t, z) := by
  have h : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t ∈ Icc 0 (0 + T), 0 < f (t, z) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      (hf.comp continuous_swap).continuousAt.eventually (lt_mem_nhds (h0 t))
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨r, hr, fun t z hz => ?_⟩
  have hper : Function.Periodic (fun t => f (t, z)) T := fun t => hp t z
  obtain ⟨s, hs, he⟩ := hper.exists_mem_Ico₀ hT t
  rw [show f (t, z) = f (s, z) from he]
  exact h (by simpa using hz) s ⟨hs.1, by simpa using hs.2.le⟩

/-- The skew part of a real-linear map of the plane is a multiple of the area. -/
theorem inner_sub_inner_eq (L : ℂ →L[ℝ] ℂ) (a b : ℂ) :
    ⟪L a, b⟫ - ⟪L b, a⟫ = (⟪L 1, I⟫ - ⟪L I, 1⟫) * ⟪I * a, b⟫ := by
  have h : ∀ c : ℂ, L c = c.re • L 1 + c.im • L I := fun c => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  rw [h a, h b]
  simp only [Complex.inner, real_smul, map_add, map_mul, conj_ofReal, conj_I, neg_mul, neg_re,
    neg_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, conj_re, conj_im, I_re, I_im,
    one_mul]
  ring

/-- A positive density on the plane that depends smoothly and periodically on time is the area in
coordinates that fix the origin and depend on time in the same way. -/
theorem exists_density_coordinates {T : ℝ} {h : ℝ × ℂ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hp : ∀ t z, h (t + T, z) = h (t, z)) (hc : ∀ t, ∃ c > 0, ∀ z, c ≤ h (t, z)) :
    ∃ χ : ℝ × ℂ → ℂ, ContDiff ℝ ∞ χ ∧ (∀ t z, χ (t + T, z) = χ (t, z)) ∧ (∀ t, χ (t, 0) = 0) ∧
      (∀ t, Function.Injective fun z => χ (t, z)) ∧ ∀ t z u v,
        h (t, χ (t, z)) * ⟪I * fderiv ℝ χ (t, z) (0, u), fderiv ℝ χ (t, z) (0, v)⟫ =
          ⟪I * u, v⟫ := by
  -- the integral of the density along horizontal lines, from the imaginary axis
  let a : (ℝ × ℝ) × ℝ → ℝ := fun p => ∫ s in (0 : ℝ)..p.2, h (p.1.1, s + p.1.2 * I)
  have hre : ContDiff ℝ ∞ fun x : ℝ => (x : ℂ) := ofRealCLM.contDiff
  have ha : ContDiff ℝ ∞ a := by
    have h1 : a = fun p => p.2 • ∫ s in (0 : ℝ)..1, h (p.1.1, (p.2 * s : ℝ) + p.1.2 * I) :=
      funext fun p => by
        have := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
          (fun s : ℝ => h (p.1.1, s + p.1.2 * I)) p.2
        simpa [a] using this.symm
    rw [h1]
    exact contDiff_snd.smul (contDiff_intervalIntegral_of_contDiff
      (ψ := fun p : (ℝ × ℝ) × ℝ => fun s => h (p.1.1, (p.2 * s : ℝ) + p.1.2 * I))
      (hh.comp (ContDiff.prodMk (by fun_prop) ((hre.comp (by fun_prop)).add
        ((hre.comp (by fun_prop)).mul contDiff_const)))))
  have had : ∀ (q : ℝ × ℝ) (x : ℝ), HasDerivAt (fun x => a (q, x)) (h (q.1, x + q.2 * I)) x :=
    fun q x => (Continuous.integral_hasStrictDerivAt (f := fun s : ℝ => h (q.1, s + q.2 * I))
      (hh.continuous.comp (by fun_prop)) 0 x).hasDerivAt
  have hpos : ∀ p, 0 < h p := fun p => by
    obtain ⟨c, hc, h⟩ := hc p.1
    exact hc.trans_le (h p.2)
  obtain ⟨G, hG, hGa, haG⟩ := Real.exists_contDiff_fibrewise_inverse ha
    (fun q x => (had q x).deriv ▸ hpos _) fun q => by
      obtain ⟨c, hc0, hc⟩ := hc q.1
      have hd : Differentiable ℝ fun x => a (q, x) := fun x => (had q x).differentiableAt
      have hle := mul_sub_le_image_sub_of_le_deriv hd fun x => (had q x).deriv ▸ hc _
      have h0 : a (q, 0) = 0 := intervalIntegral.integral_same
      refine hd.continuous.surjective ?_ ?_
      · refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop hc0)
        filter_upwards [eventually_ge_atTop 0] with x hx
        simpa [h0] using hle hx
      · refine tendsto_atBot_mono' _ ?_ (tendsto_id.const_mul_atBot hc0)
        filter_upwards [eventually_le_atBot 0] with x hx
        simpa [h0] using hle hx
  have haT : ∀ t y x, a ((t + T, y), x) = a ((t, y), x) := fun t y x => by simp only [a, hp]
  let χ : ℝ × ℂ → ℂ := fun p => G ((p.1, p.2.im), p.2.re) + p.2.im * I
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := imCLM.contDiff.comp contDiff_snd
  have hre' : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := reCLM.contDiff.comp contDiff_snd
  have hχ : ContDiff ℝ ∞ χ :=
    (hre.comp (hG.comp ((contDiff_fst.prodMk him).prodMk hre'))).add
      ((hre.comp him).mul contDiff_const)
  refine ⟨χ, hχ, fun t z => ?_, fun t => ?_, fun t z w hzw => ?_, fun t z u v => ?_⟩
  · have h1 : G ((t + T, z.im), z.re) = G ((t, z.im), z.re) := by
      conv_lhs => rw [← haG (t, z.im) z.re, ← haT, hGa]
    simp only [χ, h1]
  · have h1 := hGa (t, 0) 0
    rw [show a ((t, 0), 0) = 0 from intervalIntegral.integral_same] at h1
    simp [χ, h1]
  · have h1 : z.im = w.im := by simpa [χ] using congrArg im hzw
    have h2 : G ((t, z.im), z.re) = G ((t, w.im), w.re) := by simpa [χ] using congrArg re hzw
    refine Complex.ext ?_ h1
    rw [← haG (t, z.im) z.re, h2, h1, haG]
  · let A : ℝ × ℂ → ℝ := fun p => a ((p.1, p.2.im), p.2.re)
    have hA : ContDiff ℝ ∞ A := ha.comp ((contDiff_fst.prodMk him).prodMk hre')
    have hD := (hχ.differentiable (by simp) (t, z)).hasFDerivAt
    have hA' := (hA.differentiable (by simp) (t, χ (t, z))).hasFDerivAt
    set D := fderiv ℝ χ (t, z)
    set B := fderiv ℝ A (t, χ (t, z))
    have h1 : ∀ u, (D (0, u)).im = u.im := fun u => by
      have e : (fun p => (χ p).im) = fun p : ℝ × ℂ => p.2.im := funext fun p => by simp [χ]
      have h2 : HasFDerivAt (fun p => (χ p).im) (imCLM.comp D) (t, z) :=
        imCLM.hasFDerivAt.comp _ hD
      rw [e] at h2
      exact DFunLike.congr_fun (h2.unique (imCLM.hasFDerivAt.comp _ hasFDerivAt_snd)) (0, u)
    have h2 : ∀ u, B (0, D (0, u)) = u.re := fun u => by
      have e : (A ∘ fun p => (p.1, χ p)) = fun p : ℝ × ℂ => p.2.re := funext fun p => by
        simp [A, χ, haG]
      have h3 : HasFDerivAt (fun p : ℝ × ℂ => (p.1, χ p))
          ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod D) (t, z) := hasFDerivAt_fst.prodMk hD
      have h2 := HasFDerivAt.comp (g := A) (t, z) hA' h3
      rw [e] at h2
      exact DFunLike.congr_fun (h2.unique (reCLM.hasFDerivAt.comp _ hasFDerivAt_snd)) (0, u)
    have h3 : B (0, 1) = h (t, χ (t, z)) := by
      have h5 : HasDerivAt (fun x : ℝ => (t, (x : ℂ) + (χ (t, z)).im * I)) (0, 1) (χ (t, z)).re :=
        (hasDerivAt_const _ t).prodMk (ofRealCLM.hasDerivAt.add_const _)
      have h6 := had (t, (χ (t, z)).im) (χ (t, z)).re
      rw [re_add_im] at h6
      refine (HasFDerivAt.comp_hasDerivAt_of_eq _ hA' h5 (by rw [re_add_im])).unique
        (h6.congr_of_eventuallyEq (.of_forall fun x => ?_))
      simp [A]
    have h4 : ∀ c : ℂ, B (0, c) = c.re * h (t, χ (t, z)) + c.im * B (0, I) := fun c => by
      rw [← h3, ← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
      congr 1
      simp
    have hu := h2 u
    have hv := h2 v
    rw [h4, h1] at hu hv
    simp only [Complex.inner, map_mul, conj_I, mul_re, mul_im, neg_re, neg_im, I_re, I_im, conj_re,
      conj_im, h1, ← hu, ← hv]
    ring

/-- **Poincaré's lemma in the plane**, with a parameter: a family of one-forms that are closed near
the origin is there the differential of the integral along the rays. -/
theorem fderiv_rayIntegral_apply {ρ : ℝ} {W : ℝ × ℂ → ℂ →L[ℝ] ℝ} (hW : ContDiff ℝ ∞ W)
    {t : ℝ} (hs : ∀ z, ‖z‖ < ρ → ∀ u v, fderiv ℝ W (t, z) (0, u) v = fderiv ℝ W (t, z) (0, v) u)
    {g : ℝ × ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hgW : ∀ z, g (t, z) = ∫ s in (0 : ℝ)..1, W (t, s • z) z)
    {z : ℂ} (hz : ‖z‖ < ρ) (v : ℂ) : fderiv ℝ g (t, z) (0, v) = W (t, z) v := by
  have hd : ∀ w, HasFDerivAt (fun w => W (t, w))
      ((fderiv ℝ W (t, w)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) w := fun w =>
    (hW.differentiable (by simp) (t, w)).hasFDerivAt.comp w (hasFDerivAt_prodMk_right t w)
  have hz' : z ∈ Metric.ball (0 : ℂ) ρ := by simpa using hz
  have h := HasFDerivWithinAt.hasFDerivAt
    (Convex.hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
      (convex_ball (0 : ℂ) ρ) (fun w _ => (hd w).hasFDerivWithinAt)
      (fun w hw u _ v _ => hs w (by simpa using hw) u v)
      (Metric.mem_ball_self (Metric.pos_of_mem_ball hz')) hz') (Metric.isOpen_ball.mem_nhds hz')
  have h1 : (fun w => g (t, w)) = fun w => ∫ᶜ x in .segment 0 w, W (t, x) := funext fun w => by
    rw [hgW, curveIntegral_segment]
    simp [AffineMap.lineMap_apply]
  rw [← h1] at h
  exact DFunLike.congr_fun (((hg.differentiable (by simp) (t, z)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_right t z)).unique h) v

/-- **Area coordinates.**  A smooth family of one-forms on the plane, periodic in time and with
positive curl on the axis, is near the axis the standard one-form `(x dy - y dx) / 2` up to an exact
form, in coordinates that depend smoothly and periodically on time. -/
theorem exists_area_coordinates {T : ℝ} (hT : 0 < T) {l : ℝ × ℂ → ℂ} (hl : ContDiff ℝ ∞ l)
    (hp : ∀ t z, l (t + T, z) = l (t, z))
    (hc : ∀ t, 0 < ⟪fderiv ℝ l (t, 0) (0, 1), I⟫ - ⟪fderiv ℝ l (t, 0) (0, I), 1⟫) :
    ∃ (ρ : ℝ) (χ : ℝ × ℂ → ℂ) (g : ℝ × ℂ → ℝ), 0 < ρ ∧ ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ g ∧
      (∀ t z, χ (t + T, z) = χ (t, z) ∧ g (t + T, z) = g (t, z)) ∧
      (∀ t, χ (t, 0) = 0 ∧ g (t, 0) = 0) ∧
      (∀ t, InjOn (fun z => χ (t, z)) (Metric.ball 0 ρ)) ∧
      ∀ t z v, ‖z‖ < ρ → ⟪l (t, χ (t, z)), fderiv ℝ χ (t, z) (0, v)⟫ =
        ⟪I * z, v⟫ / 2 + fderiv ℝ g (t, z) (0, v) := by
  -- the curl
  let f : ℝ × ℂ → ℝ := fun p => ⟪fderiv ℝ l p (0, 1), I⟫ - ⟪fderiv ℝ l p (0, I), 1⟫
  have hl' : ContDiff ℝ ∞ (fderiv ℝ l) := hl.fderiv_right (by simp)
  have hf : ContDiff ℝ ∞ f := ((hl'.clm_apply contDiff_const).inner ℝ contDiff_const).sub
    ((hl'.clm_apply contDiff_const).inner ℝ contDiff_const)
  have hper : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℝ × ℂ → F},
      (∀ t z, k (t + T, z) = k (t, z)) → ∀ t z, fderiv ℝ k (t + T, z) = fderiv ℝ k (t, z) :=
    fun {F _ _ k} hk t z => by
      have h := fderiv_comp_add_right (𝕜 := ℝ) (f := k) (x := (t, z)) (T, 0)
      simp only [Prod.mk_add_mk, add_zero] at h
      rw [← h]
      congr 1
      funext p
      rw [show p + (T, 0) = (p.1 + T, p.2) from Prod.ext rfl (add_zero _), hk]
  have hfT : ∀ t z, f (t + T, z) = f (t, z) := fun t z => by simp only [f, hper hp]
  obtain ⟨r, hr, hfr⟩ := exists_forall_pos_of_periodic hT hf.continuous hfT hc
  -- a density that is positive everywhere
  let φ : ContDiffBump (0 : ℂ) := ⟨r / 3, r / 2, by positivity, by linarith⟩
  have hφ : ∀ z, ‖φ z • z‖ ≤ r / 2 := fun z => by
    rw [norm_smul, Real.norm_of_nonneg φ.nonneg]
    by_cases hz : r / 2 ≤ ‖z‖
    · rw [φ.zero_of_le_dist (by simpa using hz), zero_mul]
      positivity
    · exact (mul_le_of_le_one_left (norm_nonneg z) φ.le_one).trans (not_le.1 hz).le
  let h : ℝ × ℂ → ℝ := fun p => f (p.1, φ p.2 • p.2)
  have hh : ContDiff ℝ ∞ h := hf.comp
    (contDiff_fst.prodMk ((φ.contDiff.comp contDiff_snd).smul contDiff_snd))
  have hmin : ∀ t, ∃ c > 0, ∀ z, c ≤ h (t, z) := fun t => by
    obtain ⟨w, hw, hmin⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self (by positivity)⟩
      (f := fun z => f (t, z)) (hf.continuous.comp (by fun_prop)).continuousOn
    refine ⟨f (t, w), hfr t w (lt_of_le_of_lt (by simpa using hw) (half_lt_self hr)), fun z => ?_⟩
    exact hmin (by simpa using hφ z)
  obtain ⟨χ, hχ, hχT, hχ0, hinj, harea⟩ := exists_density_coordinates hh
    (fun t z => hfT t _) hmin
  obtain ⟨ρ, hρ, hχρ⟩ := exists_forall_pos_of_periodic hT (f := fun p => r / 3 - ‖χ p‖)
    (by fun_prop) (fun t z => by simp only [hχT]) fun t => by
      simp only [hχ0, norm_zero, sub_zero]
      positivity
  -- the difference of the two one-forms
  let W : ℝ × ℂ → ℂ →L[ℝ] ℝ := fun p => (innerSL ℝ (l (p.1, χ p))).comp
    ((fderiv ℝ χ p).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) - (1 / 2 : ℝ) • innerSL ℝ (I * p.2)
  have hl1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => l (p.1, χ p) := hl.comp (contDiff_fst.prodMk hχ)
  have hχ' : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  have hW : ContDiff ℝ ∞ W := contDiff_clm_apply_iff.2 fun v =>
    (hl1.inner ℝ (hχ'.clm_apply contDiff_const)).sub
      (contDiff_const.smul ((contDiff_const.mul contDiff_snd).inner ℝ contDiff_const))
  let g : ℝ × ℂ → ℝ := fun p => ∫ s in (0 : ℝ)..1, W (p.1, s • p.2) p.2
  have hg : ContDiff ℝ ∞ g := contDiff_intervalIntegral_of_contDiff
    (ψ := fun (p : ℝ × ℂ) (s : ℝ) => W (p.1, s • p.2) p.2)
    ((hW.comp (by fun_prop)).clm_apply (by fun_prop))
  refine ⟨ρ, χ, g, hρ, hχ, hg, fun t z => ⟨hχT t z, ?_⟩, fun t => ⟨hχ0 t, ?_⟩,
    fun t => (hinj t).injOn, fun t z v hz => ?_⟩
  · simp only [g, W, hχT, hp, hper hχT]
  · simp [g]
  · rw [fderiv_rayIntegral_apply hW (t := t) (fun w hw u v => ?_) hg (fun _ => rfl) hz v]
    · simp only [W, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        coe_innerSL_apply, smul_apply, smul_eq_mul]
      ring
    · have hD := (hχ.differentiable (by simp) (t, w)).hasFDerivAt
      have hD2 := (hχ'.differentiable (by simp) (t, w)).hasFDerivAt
      have hL := (hl.differentiable (by simp) (t, χ (t, w))).hasFDerivAt
      have harea := harea t w u v
      set D := fderiv ℝ χ (t, w)
      set L := fderiv ℝ l (t, χ (t, w))
      have h1 : ∀ u v, fderiv ℝ W (t, w) (0, u) v = ⟪l (t, χ (t, w)),
          fderiv ℝ (fderiv ℝ χ) (t, w) (0, u) (0, v)⟫ + ⟪L (0, D (0, u)), D (0, v)⟫ -
            ⟪I * u, v⟫ / 2 := fun u v => by
        have e1 := (hW.differentiable (by simp) (t, w)).hasFDerivAt.clm_apply
          (hasFDerivAt_const v _)
        have e2 : HasFDerivAt (fun p : ℝ × ℂ => (p.1, χ p))
            ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod D) (t, w) := hasFDerivAt_fst.prodMk hD
        have e3 := ((HasFDerivAt.comp (g := l) (t, w) hL e2).inner ℝ
          (hD2.clm_apply (hasFDerivAt_const ((0 : ℝ), v) _))).sub
          ((((hasFDerivAt_snd (𝕜 := ℝ) (p := (t, w))).const_mul I).inner ℝ
            (hasFDerivAt_const v _)).const_mul (1 / 2))
        have e4 := DFunLike.congr_fun (e1.unique e3) (0, u)
        simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
          Function.comp_apply, sub_apply, ContinuousLinearMap.comp_apply, zero_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', fderivInnerCLM_apply,
          smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, inner_zero_right] at e4
        rw [e4]
        ring
      have h2 : h (t, χ (t, w)) = f (t, χ (t, w)) := by
        have h3 : φ (χ (t, w)) = 1 :=
          φ.one_of_mem_closedBall (by simpa using (sub_pos.1 (hχρ t w hw)).le)
        simp only [h, h3, one_smul]
      have h3 := inner_sub_inner_eq (L.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) (D (0, u)) (D (0, v))
      have h4 : ⟪I * v, u⟫ = -⟪I * u, v⟫ := by
        simp only [Complex.inner, map_mul, conj_I, neg_mul, neg_re, neg_im, mul_re, mul_im, I_re,
          I_im, conj_re, conj_im]
        ring
      have h5 : fderiv ℝ (fderiv ℝ χ) (t, w) (0, u) (0, v) =
          fderiv ℝ (fderiv ℝ χ) (t, w) (0, v) (0, u) :=
        ((contDiff_infty.1 hχ 2).contDiffAt.isSymmSndFDerivAt (by simp)) _ _
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at h3
      rw [h1, h1, h4, h5]
      rw [h2] at harea
      linarith

end EmbeddedContact.Flat
