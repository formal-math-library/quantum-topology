/-
Extending a germ of a diffeomorphism of the plane along the unit circle over the disc.
-/
import Canon.Lemmas.Analysis.DiscFrameExtension
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Other.Proofs.Lemmas.Analysis.CircleCollar
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Germs along the unit circle extend over the disc

A map near the unit circle which carries the circle injectively onto itself, has positive Jacobian
on it and does not carry points of the open disc out of the closed disc agrees near the circle with
a diffeomorphism of the plane of positive Jacobian which keeps the origin and the open disc.

Route: the map of the circle has an increasing lift `t + p t` with `p` periodic; turning each
circle by a multiple of `p` cut off in the radius gives a diffeomorphism, and what is left fixes
the circle pointwise (`Canon.exists_diffeomorph_eqOn_of_fix_circle`).

## Main results

* `Canon.exists_turn_diffeomorph`: the turning of the circles.
* `Canon.exists_diffeomorph_eqOn_circle`: the extension.
-/

open Complex Set Filter Function Topology Metric
open scoped ContDiff Manifold Real InnerProductSpace

noncomputable section

namespace Canon

/-- The determinant of a linear map of the plane in the frame of a point and its quarter turn. -/
theorem det_mul_normSq (L : ℂ →L[ℝ] ℂ) (z : ℂ) :
    L.det * normSq z = (L z).re * (L (z * I)).im - (L (z * I)).re * (L z).im := by
  have e1 : L z = z.re • L 1 + z.im • L I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have e2 : L (z * I) = (-z.im) • L 1 + z.re • L I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [det_clm_complex, e1, e2, normSq_apply]
  simp
  ring

/-- A smooth periodic function of the angle is smooth away from the origin. -/
theorem contDiffAt_periodic_arg {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hper : Periodic p (2 * π))
    {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (fun w => p (arg w)) z := by
  have harg : ∀ {w : ℂ}, w ∈ slitPlane → ContDiffAt ℝ ∞ arg w := fun {w} hw => by
    have h : ContDiffAt ℝ ∞ (fun v : ℂ => (log v).im) w :=
      imCLM.contDiff.contDiffAt.comp w
        ((contDiffAt_log hw).restrict_scalars ℝ)
    simpa [log_im] using h
  by_cases hs : z ∈ slitPlane
  · exact hp.contDiffAt.comp z (harg hs)
  have hneg : -z ∈ slitPlane := by
    rw [mem_slitPlane_iff] at hs ⊢
    push Not at hs
    left
    rw [neg_re]
    rcases hs.1.lt_or_eq with h | h
    · linarith
    · exact absurd (Complex.ext h hs.2) hz
  have h2 : ContDiffAt ℝ ∞ (fun w => p (arg (-w) + π)) z :=
    hp.contDiffAt.comp z (((harg hneg).comp z contDiff_neg.contDiffAt).add contDiffAt_const)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  rcases (Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (show ((arg (-w) + π : ℝ) : Real.Angle) = ((arg w : ℝ) : Real.Angle) by
      rw [Real.Angle.coe_add, arg_neg_coe_angle hw, add_assoc, Real.Angle.coe_pi_add_coe_pi,
        add_zero])) with ⟨j, hj⟩
  rw [show arg (-w) + π = arg w + j * (2 * π) by linarith, hper.int_mul j]

/-- The derivative at the unit circle of the square of the norm of a map which does not carry
points of the disc out of it is not negative radially. -/
theorem inner_fderiv_self_nonneg {h : ℂ → ℂ} {z : ℂ} (hd : DifferentiableAt ℝ h z)
    (hz : ‖h z‖ = 1) (hin : ∀ᶠ t : ℝ in 𝓝[<] 1, ‖h (t • z)‖ ≤ 1) :
    0 ≤ ⟪h z, fderiv ℝ h z z⟫_ℝ := by
  have hc : HasDerivAt (fun t : ℝ => t • z) z 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const z
  have hd' : HasFDerivAt h (fderiv ℝ h z) ((fun t : ℝ => t • z) 1) := by
    simpa using hd.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => ‖h (t • z)‖ ^ 2) (2 * ⟪h z, fderiv ℝ h z z⟫_ℝ) 1 := by
    simpa using (hd'.comp_hasDerivAt (1 : ℝ) hc).norm_sq
  have h2 := hasDerivAt_iff_tendsto_slope.1 h1
  have h3 : Tendsto (slope (fun t : ℝ => ‖h (t • z)‖ ^ 2) 1) (𝓝[<] 1)
      (𝓝 (2 * ⟪h z, fderiv ℝ h z z⟫_ℝ)) :=
    h2.mono_left (nhdsWithin_mono _ fun t ht => ne_of_lt ht)
  have h4 : ∀ᶠ t in 𝓝[<] 1, (0 : ℝ) ≤ slope (fun t : ℝ => ‖h (t • z)‖ ^ 2) 1 t := by
    filter_upwards [hin, self_mem_nhdsWithin] with t ht ht1
    rw [slope_def_field, one_smul, hz]
    exact div_nonneg_of_nonpos (by nlinarith [norm_nonneg (h (t • z))])
      (by linarith [Set.mem_Iio.1 ht1])
  linarith [ge_of_tendsto h3 h4]

/-- The curve `t ↦ exp (i t)` and its velocity. -/
theorem hasDerivAt_exp_mul_I (t : ℝ) :
    HasDerivAt (fun s : ℝ => cexp (s * I)) (cexp (t * I) * I) t := by
  simpa using ((ofRealCLM.hasDerivAt (x := t)).mul_const I).cexp

/-- **Turning circles.** A smooth periodic `p` with `-1 < p'` gives a diffeomorphism of the plane
of positive Jacobian, the identity near the origin, which on the unit circle adds `p` to the
angle. -/
theorem exists_turn_diffeomorph {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hper : Periodic p (2 * π))
    (hder : ∀ t, 0 < 1 + deriv p t) :
    ∃ Ψ : ℂ ≃ₘ[ℝ] ℂ, (∀ z : ℂ, ‖z‖ < 1 / 2 → Ψ z = z) ∧ (∀ z : ℂ, ‖Ψ z‖ = ‖z‖) ∧
      (∀ z, 0 < (fderiv ℝ Ψ z).det) ∧
      ∀ t : ℝ, Ψ (cexp (t * I)) = cexp ((t + p t : ℝ) * I) := by
  let b : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hb0 : ∀ {x : ℝ}, x ≤ 1 / 2 ∨ 3 / 2 ≤ x → b x = 0 := fun {x} hx => by
    refine b.zero_of_le_dist ?_
    show (1 / 2 : ℝ) ≤ dist x 1
    rw [Real.dist_eq]
    rcases hx with h | h
    · exact le_abs.2 (Or.inr (by linarith))
    · exact le_abs.2 (Or.inl (by linarith))
  let P : ℂ → ℝ := fun z => b (‖z‖ ^ 2) * p (arg z)
  let F : ℂ → ℂ := fun z => z * cexp (P z * I)
  have hnear : ∀ z : ℂ, ‖z‖ < 1 / 2 → F z = z := fun z hz => by
    simp [F, P, hb0 (x := ‖z‖ ^ 2) (Or.inl (by nlinarith [norm_nonneg z]))]
  have hout : ∀ z : ℂ, 2 < ‖z‖ → F z = z := fun z hz => by
    simp [F, P, hb0 (Or.inr (by nlinarith : (3 : ℝ) / 2 ≤ ‖z‖ ^ 2))]
  have hnorm : ∀ z, ‖F z‖ = ‖z‖ := fun z => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hlocal : ∀ z, ‖z‖ < 1 / 2 → F =ᶠ[𝓝 z] id := fun z hz =>
    (isOpen_lt continuous_norm continuous_const).mem_nhds hz |> eventually_of_mem <| hnear
  have hsm : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun z => by
    rcases lt_or_ge ‖z‖ (1 / 2) with h | h
    · exact contDiffAt_id.congr_of_eventuallyEq (hlocal z h)
    · have hz : z ≠ 0 := by rintro rfl; rw [norm_zero] at h; linarith
      have hP : ContDiffAt ℝ ∞ P z :=
        (b.contDiff.contDiffAt.comp z (contDiff_norm_sq ℝ).contDiffAt).mul
          (contDiffAt_periodic_arg hp hper hz)
      exact contDiffAt_id.mul
        (((ofRealCLM.contDiff.contDiffAt.comp z hP).mul contDiffAt_const).cexp)
  have hdet : ∀ z, 0 < (fderiv ℝ F z).det := fun z => by
    rcases lt_or_ge ‖z‖ (1 / 2) with h | h
    · rw [(hlocal z h).fderiv_eq, fderiv_id]
      simp [ContinuousLinearMap.det]
    have hz : z ≠ 0 := by rintro rfl; rw [norm_zero] at h; linarith
    have hd : HasFDerivAt F (fderiv ℝ F z) z := (hsm.differentiable (by simp) z).hasFDerivAt
    -- along the ray
    have hray : ∃ a : ℝ, fderiv ℝ F z z = F z * (1 + a * I) := by
      have hc : HasDerivAt (fun s : ℝ => s • z) z 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const z
      have hd1 : HasFDerivAt F (fderiv ℝ F z) ((1 : ℝ) • z) := by simpa using hd
      have hF : HasDerivAt (fun s : ℝ => F (s • z)) (fderiv ℝ F z z) 1 :=
        HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => s • z) (1 : ℝ) hd1 hc
      have hQ : HasDerivAt (fun s : ℝ => b (s ^ 2 * ‖z‖ ^ 2) * p (arg z))
          (deriv b (‖z‖ ^ 2) * (2 * ‖z‖ ^ 2) * p (arg z)) 1 := by
        have h1 : HasDerivAt (fun s : ℝ => s ^ 2 * ‖z‖ ^ 2) (2 * ‖z‖ ^ 2) 1 := by
          simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (‖z‖ ^ 2)
        have h2 : HasDerivAt (fun x => b x) (deriv b (‖z‖ ^ 2))
            ((fun s : ℝ => s ^ 2 * ‖z‖ ^ 2) 1) := by
          simpa using (b.contDiff.differentiable (n := ∞) (by simp) _).hasDerivAt
        exact (h2.comp (1 : ℝ) h1).mul_const _
      refine ⟨deriv b (‖z‖ ^ 2) * (2 * ‖z‖ ^ 2) * p (arg z), hF.unique ?_⟩
      have h3 : HasDerivAt (fun s : ℝ => (s • z) * cexp ((b (s ^ 2 * ‖z‖ ^ 2) * p (arg z) : ℝ) * I))
          (F z * (1 + (deriv b (‖z‖ ^ 2) * (2 * ‖z‖ ^ 2) * p (arg z) : ℝ) * I)) 1 := by
        exact (hc.mul ((hQ.ofReal_comp.mul_const I).cexp)).congr_deriv (by simp [F, P]; ring)
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds (one_pos : (0 : ℝ) < 1)] with s hs
      simp only [F, P, norm_smul, Real.norm_of_nonneg hs.le, mul_pow, Complex.real_smul,
        arg_real_mul _ hs, norm_mul, Complex.norm_of_nonneg hs.le]
    -- along the circle
    have hcirc : fderiv ℝ F z (z * I) = F z * ((1 + b (‖z‖ ^ 2) * deriv p (arg z) : ℝ) * I) := by
      have hc : HasDerivAt (fun s : ℝ => z * cexp (s * I)) (z * I) 0 := by
        simpa using (hasDerivAt_exp_mul_I 0).const_mul z
      have hd0 : HasFDerivAt F (fderiv ℝ F z) (z * cexp (((0 : ℝ) : ℂ) * I)) := by simpa using hd
      have hF : HasDerivAt (fun s : ℝ => F (z * cexp (s * I))) (fderiv ℝ F z (z * I)) 0 :=
        HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => z * cexp (s * I)) (0 : ℝ) hd0 hc
      refine hF.unique ?_
      have hQ : HasDerivAt (fun s : ℝ => b (‖z‖ ^ 2) * p (arg z + s))
          (b (‖z‖ ^ 2) * deriv p (arg z)) 0 := by
        have h2 : HasDerivAt p (deriv p (arg z)) ((fun s : ℝ => arg z + s) 0) := by
          simpa using (hp.differentiable (by simp) _).hasDerivAt
        simpa [Function.comp_def] using
          (h2.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (arg z))).const_mul (b (‖z‖ ^ 2))
      have h3 : HasDerivAt
          (fun s : ℝ => z * cexp (s * I) * cexp ((b (‖z‖ ^ 2) * p (arg z + s) : ℝ) * I))
          (F z * ((1 + b (‖z‖ ^ 2) * deriv p (arg z) : ℝ) * I)) 0 := by
        exact (hc.mul ((hQ.ofReal_comp.mul_const I).cexp)).congr_deriv (by simp [F, P]; ring)
      refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      have hang : ((arg (z * cexp (s * I)) : ℝ) : Real.Angle) = ((arg z + s : ℝ) : Real.Angle) := by
        rw [arg_mul_coe_angle hz (exp_ne_zero _), arg_exp_mul_I, Real.Angle.coe_add]
        simp [Real.Angle.coe_toIocMod]
      obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
      simp only [F, P, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [show arg (z * cexp (s * I)) = arg z + s + j * (2 * π) by linarith, hper.int_mul j]
    obtain ⟨a, ha⟩ := hray
    have hb1 : 0 < 1 + b (‖z‖ ^ 2) * deriv p (arg z) := by
      have h1 := b.le_one (x := ‖z‖ ^ 2)
      have h2 := b.nonneg' (‖z‖ ^ 2)
      rcases le_or_gt 0 (deriv p (arg z)) with h | h
      · positivity
      · nlinarith [hder (arg z)]
    have hFz : F z ≠ 0 := mul_ne_zero hz (exp_ne_zero _)
    have h := det_mul_normSq (fderiv ℝ F z) z
    rw [ha, hcirc] at h
    have h' : (fderiv ℝ F z).det * normSq z =
        normSq (F z) * (1 + b (‖z‖ ^ 2) * deriv p (arg z)) := by
      rw [h, normSq_apply (F z)]
      simp
      ring
    have hpos : 0 < (fderiv ℝ F z).det * normSq z := h' ▸ mul_pos (normSq_pos.2 hFz) hb1
    exact pos_of_mul_pos_left hpos (normSq_nonneg z)
  have hinj : ∀ z, Injective (fderiv ℝ F z) := fun z =>
    ((ContinuousLinearMap.toLinearMap (fderiv ℝ F z)).equivOfDetNeZero (hdet z).ne').injective
  have hbij := bijective_of_eq_id_outside hsm hinj hout
  obtain ⟨-, hinv⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_univ hsm.contDiffOn
    hbij.injective.injOn fun z _ => ⟨hinj z, LinearMap.surjective_of_injective
      (f := (fderiv ℝ F z).toLinearMap) (hinj z)⟩
  rw [image_univ, hbij.surjective.range_eq, contDiffOn_univ] at hinv
  let Ψ : ℂ ≃ₘ[ℝ] ℂ :=
    { toFun := F
      invFun := invFunOn F univ
      left_inv := fun z => hbij.injective (invFunOn_eq ⟨z, mem_univ _, rfl⟩)
      right_inv := fun z => invFunOn_eq ⟨_, mem_univ _, (hbij.surjective z).choose_spec⟩
      contMDiff_toFun := hsm.contMDiff
      contMDiff_invFun := hinv.contMDiff }
  refine ⟨Ψ, hnear, hnorm, hdet, fun t => ?_⟩
  obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (show ((arg (cexp (t * I)) : ℝ) : Real.Angle) = (t : Real.Angle) by
      rw [arg_exp_mul_I, Real.Angle.coe_toIocMod])
  show F (cexp (t * I)) = _
  simp only [F, P, Complex.norm_exp_ofReal_mul_I, one_pow, ← exp_add]
  rw [b.one_of_mem_closedBall (mem_closedBall_self (by norm_num)),
    show arg (cexp (t * I)) = t + j * (2 * π) by linarith, hper.int_mul j]
  push_cast
  ring_nf

/-- **Germs along the circle extend.** A map near the unit circle which carries it injectively
onto itself, has positive Jacobian there and keeps the disc agrees near the circle with a
diffeomorphism of the plane of positive Jacobian which keeps the origin and the open disc. -/
theorem exists_diffeomorph_eqOn_circle {h : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hsub : sphere (0 : ℂ) 1 ⊆ U) (hh : ContDiffOn ℝ ∞ h U)
    (hmaps : MapsTo h (sphere (0 : ℂ) 1) (sphere 0 1)) (hinj : InjOn h (sphere (0 : ℂ) 1))
    (hpos : ∀ z : ℂ, ‖z‖ = 1 → 0 < (fderiv ℝ h z).det)
    (hin : ∀ z : ℂ, ‖z‖ = 1 → ∀ᶠ t : ℝ in 𝓝[<] 1, ‖h (t • z)‖ ≤ 1) :
    ∃ (G : ℂ ≃ₘ[ℝ] ℂ) (η : ℝ), 0 < η ∧ (∀ z, |‖z‖ - 1| < η → G z = h z) ∧ G 0 = 0 ∧
      (∀ z, 0 < (fderiv ℝ G z).det) ∧ G '' ball 0 1 = ball 0 1 := by
  have hdiff : ∀ {w}, w ∈ U → DifferentiableAt ℝ h w := fun hw =>
    (hh.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
  let e : ℝ → ℂ := fun t => cexp (t * I)
  have he : ∀ t, e t ∈ sphere (0 : ℂ) 1 := fun t => by simp [e]
  have hec : ContDiff ℝ ∞ e := ((ofRealCLM.contDiff).mul contDiff_const).cexp
  have hep : Periodic e (2 * π) := fun t => by
    simp [e, add_mul, Complex.exp_add]
  have hH : ContDiff ℝ ∞ (fun t => h (e t)) := contDiff_iff_contDiffAt.2 fun t =>
    (hh.contDiffAt (hU.mem_nhds (hsub (he t)))).comp t hec.contDiffAt
  obtain ⟨m, ℓ, hℓ, hℓp, hℓe⟩ := Complex.exists_periodic_log hH (hep.comp h) fun t =>
    ne_zero_of_mem_unit_sphere ⟨h (e t), hmaps (he t)⟩
  have hre : ∀ t, (ℓ t).re = 0 := fun t => by
    have h1 : ‖h (e t)‖ = 1 := mem_sphere_zero_iff_norm.1 (hmaps (he t))
    rw [hℓe, Complex.norm_exp, Real.exp_eq_one_iff] at h1
    simpa using h1
  let q : ℝ → ℝ := fun t => (ℓ t).im
  have hq : ContDiff ℝ ∞ q := imCLM.contDiff.comp hℓ
  have hqp : Periodic q (2 * π) := hℓp.comp Complex.im
  let L : ℝ → ℝ := fun t => q t + m * t
  have hLe : ∀ t, h (e t) = cexp (L t * I) := fun t => by
    rw [hℓe]
    congr 1
    apply Complex.ext <;> simp [L, q, hre]
  have hL : ∀ t, 0 < deriv L t := fun t => by
    have hz : ‖e t‖ = 1 := mem_sphere_zero_iff_norm.1 (he t)
    have h1 : HasDerivAt (fun s => h (e s)) (fderiv ℝ h (e t) (e t * I)) t :=
      (hdiff (hsub (he t))).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_mul_I t)
    have hdL : HasDerivAt L (deriv L t) t :=
      ((hq.add (contDiff_const.mul contDiff_id)).differentiable (by simp) t).hasDerivAt
    have h2 : HasDerivAt (fun s => h (e s)) (cexp (L t * I) * (deriv L t * I)) t := by
      rw [funext hLe]
      exact (hdL.ofReal_comp.mul_const I).cexp
    have hu := h1.unique h2
    have hv := inner_fderiv_self_nonneg (hdiff (hsub (he t)))
      (mem_sphere_zero_iff_norm.1 (hmaps (he t))) (hin _ hz)
    have hd := det_mul_normSq (fderiv ℝ h (e t)) (e t)
    rw [hu, normSq_eq_norm_sq, hz, one_pow, mul_one] at hd
    have hd' : (fderiv ℝ h (e t)).det =
        deriv L t * ⟪h (e t), fderiv ℝ h (e t) (e t)⟫_ℝ := by
      rw [hd, hLe, Complex.inner]
      simp
      ring
    have := hpos _ hz
    rw [hd'] at this
    exact pos_of_mul_pos_left this hv
  have hLc : Continuous L := hq.continuous.add (continuous_const.mul continuous_id)
  have hmono : StrictMono L := strictMono_of_deriv_pos hL
  have hm : m = 1 := by
    have h2π : L (2 * π) = L 0 + m * (2 * π) := by
      simp only [L]
      rw [hqp.eq]
      ring
    have hlt := hmono (Real.two_pi_pos)
    have hm1 : (1 : ℤ) ≤ m := by
      by_contra hcon
      have h0 : (m : ℝ) ≤ 0 := by exact_mod_cast (by omega : m ≤ 0)
      nlinarith [Real.two_pi_pos]
    by_contra hne
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : (2 : ℤ) ≤ m)
    obtain ⟨t, ht, htL⟩ := intermediate_value_Ioo Real.two_pi_pos.le hLc.continuousOn
      (show L 0 + 2 * π ∈ Ioo (L 0) (L (2 * π)) by
        constructor <;> nlinarith [Real.two_pi_pos])
    have hh' : h (e t) = h (e 0) := by
      rw [hLe, hLe, htL]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hinj (he t) (he 0) hh')
    have hj' : t = j * (2 * π) := by
      have := congrArg Complex.im hj
      simpa using this
    have h1 : (0 : ℝ) < j := by nlinarith [ht.1, Real.two_pi_pos]
    have h2 : (j : ℝ) < 1 := by nlinarith [ht.2, Real.two_pi_pos]
    have h1' : (0 : ℤ) < j := by exact_mod_cast h1
    have h2' : j < (1 : ℤ) := by exact_mod_cast h2
    omega
  obtain ⟨Ψ, hΨ0, hΨn, hΨd, hΨc⟩ := exists_turn_diffeomorph hq hqp fun t => by
    have hdd : deriv L t = deriv q t + 1 := by
      have h := ((hq.differentiable (by simp) t).hasDerivAt).add
        ((hasDerivAt_id t).const_mul (m : ℝ))
      have hL' : L = fun y => q y + (m : ℝ) * y := rfl
      rw [hL']
      simpa [hm] using (show HasDerivAt (fun y => q y + (m : ℝ) * y) _ t from h).deriv
    linarith [hL t]
  have hfix : ∀ z : ℂ, ‖z‖ = 1 → Ψ.symm (h z) = z := fun z hz => by
    have hzt : z = e (arg z) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z, hz, ofReal_one, one_mul]
    rw [hzt, hLe, show L (arg z) = arg z + q (arg z) by simp [L, hm]; ring, ← hΨc]
    exact Ψ.symm_apply_apply _
  have hΨi : ContDiff ℝ ∞ Ψ.symm := Ψ.symm.contDiff
  have hΨs : ∀ y, 0 < (fderiv ℝ Ψ.symm y).det := fun y => by
    have hid : fderiv ℝ (⇑Ψ ∘ ⇑Ψ.symm) y = ContinuousLinearMap.id ℝ ℂ := by
      rw [show (⇑Ψ ∘ ⇑Ψ.symm) = id from funext Ψ.apply_symm_apply, fderiv_id]
    rw [fderiv_comp y (Ψ.contDiff.differentiable (by simp) _)
      (hΨi.differentiable (by simp) _)] at hid
    have := congrArg ContinuousLinearMap.det hid
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      ContinuousLinearMap.coe_id, LinearMap.det_id] at this
    exact pos_of_mul_pos_right (lt_of_lt_of_eq one_pos this.symm) (hΨd _).le
  obtain ⟨G₀, η, hη, hG, hG0, hGd⟩ := exists_diffeomorph_eqOn_of_fix_circle hU hsub
    (hΨi.comp_contDiffOn hh) hfix fun z hz => by
      rw [fderiv_comp z (hΨi.differentiable (by simp) _) (hdiff (hsub (by simp [hz]))),
        ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      exact mul_pos (hΨs _) (hpos z hz)
  let G : ℂ ≃ₘ[ℝ] ℂ := G₀.trans Ψ
  have hGz : G 0 = 0 := by
    show Ψ (G₀ 0) = 0
    rw [hG0 0 (by norm_num), hΨ0 0 (by norm_num)]
  refine ⟨G, η, hη, fun z hz => ?_, hGz, fun z => ?_, ?_⟩
  · show Ψ (G₀ z) = h z
    rw [hG z hz]
    exact Ψ.apply_symm_apply _
  · show 0 < (fderiv ℝ (⇑Ψ ∘ ⇑G₀) z).det
    rw [fderiv_comp z (Ψ.contDiff.differentiable (by simp) _)
      (G₀.contDiff.differentiable (by simp) _), ContinuousLinearMap.det,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (hΨd _) (hGd z)
  -- the open disc is kept
  have hsph : ∀ z, ‖z‖ = 1 → ‖G z‖ = 1 := fun z hz => by
    show ‖Ψ (G₀ z)‖ = 1
    rw [hΨn, hG z (by simpa [hz] using hη)]
    show ‖Ψ.symm (h z)‖ = 1
    rw [hfix z hz, hz]
  have hsphS : ∀ z, ‖z‖ = 1 → ‖G.symm z‖ = 1 := fun z hz => by
    have h1 : ‖Ψ.symm z‖ = 1 := by rw [← hΨn, Ψ.apply_symm_apply, hz]
    have h2 : G₀ (Ψ.symm z) = Ψ.symm z := by
      rw [hG _ (by simpa [h1] using hη)]
      exact hfix _ h1
    show ‖G₀.symm (Ψ.symm z)‖ = 1
    rw [show G₀.symm (Ψ.symm z) = Ψ.symm z from G₀.injective (by simpa using h2.symm), h1]
  have key : ∀ F : ℂ → ℂ, Continuous F → F 0 = 0 → (∀ z, ‖F z‖ = 1 → ‖z‖ = 1) →
      MapsTo F (ball 0 1) (ball 0 1) := fun F hF h0 hF1 z hz => by
    by_contra hcon
    rw [mem_ball_zero_iff, not_lt] at hcon
    obtain ⟨w, hw, hw1⟩ := (convex_ball (0 : ℂ) 1).isPreconnected.intermediate_value
      (mem_ball_self one_pos) hz (continuous_norm.comp hF).continuousOn
      (show (1 : ℝ) ∈ Icc ((norm ∘ F) 0) ((norm ∘ F) z) by simp [h0, hcon])
    exact (mem_ball_zero_iff.1 hw).ne (hF1 w hw1)
  refine Subset.antisymm (key G G.continuous hGz fun z hz => ?_).image_subset fun w hw =>
    ⟨G.symm w, key G.symm G.symm.continuous ?_ (fun z hz => ?_) hw, G.apply_symm_apply w⟩
  · simpa using hsphS _ hz
  · exact G.injective ((G.apply_symm_apply 0).trans hGz.symm)
  · simpa using hsph _ hz

end Canon
