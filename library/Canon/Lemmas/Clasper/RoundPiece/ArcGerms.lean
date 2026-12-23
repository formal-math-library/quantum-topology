/-
Germs of diffeomorphisms of the round disc along arcs of its boundary.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.PlaneOrientation
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.RingTheory.Complex

/-!
# Extending germs along arcs of the unit circle

A germ of an orientation-preserving local diffeomorphism of the plane along a compact part of a
line, which keeps the two sides of the line and the order of the points of the compact set, agrees
with a diffeomorphism of the plane with compact support that keeps the sides.

## Main results

* `Clasper.exists_supportedFamily_axisGerm`: the extension, for the imaginary axis.
* `Clasper.exists_discMap_extending`: the extension, for arcs of the unit circle.
-/

open Set Function Filter Metric Manifold
open scoped ContDiff Topology

noncomputable section

namespace Clasper

/-- The determinant of a linear map of the plane which keeps the imaginary axis. -/
theorem det_eq_of_re_eq_zero {A : ℂ →L[ℝ] ℂ} (h : (A Complex.I).re = 0) :
    A.det = (A 1).re * (A Complex.I).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI, h]

/-- The differential, at a point of the imaginary axis, of a map which preserves orientation and
keeps the two sides of the axis. -/
theorem fderiv_pos_of_keeps_axis {g : ℂ → ℂ} {y : ℂ} (hy : y.re = 0)
    (hg : DifferentiableAt ℝ g y)
    (hside : ∀ᶠ z in 𝓝 y, SignType.sign (g z).re = SignType.sign z.re)
    (hdet : 0 < (fderiv ℝ g y).det) :
    (fderiv ℝ g y Complex.I).re = 0 ∧ 0 < (fderiv ℝ g y 1).re ∧
      0 < (fderiv ℝ g y Complex.I).im := by
  have hl : ∀ v : ℂ, HasDerivAt (fun t : ℝ => y + t • v) v 0 := fun v => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hgl : ∀ v : ℂ, HasDerivAt (fun t : ℝ => (g (y + t • v)).re) (fderiv ℝ g y v).re 0 :=
    fun v => Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
      (hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hl v) (by simp))
  have hs : ∀ v : ℂ, ∀ᶠ t : ℝ in 𝓝 0,
      SignType.sign (g (y + t • v)).re = SignType.sign (y + t • v).re := fun v =>
    (hl v).continuousAt.eventually (by simpa using hside)
  have hI : (fderiv ℝ g y Complex.I).re = 0 := by
    refine (hgl Complex.I).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hs Complex.I] with t h
    rwa [show (y + t • Complex.I).re = 0 by simp [hy], sign_zero, sign_eq_zero_iff] at h
  have h1 : 0 ≤ (fderiv ℝ g y 1).re := by
    refine ge_of_tendsto (hgl 1).tendsto_slope_zero_right ?_
    filter_upwards [nhdsWithin_le_nhds (hs 1), self_mem_nhdsWithin] with t h htpos
    have h0 := hside.self_of_nhds
    rw [show (y + t • (1 : ℂ)).re = t by simp [hy], sign_pos (mem_Ioi.1 htpos),
      sign_eq_one_iff] at h
    rw [hy, sign_zero, sign_eq_zero_iff] at h0
    simp only [zero_add, zero_smul, add_zero, h0, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 (mem_Ioi.1 htpos).le) h.le
  rw [det_eq_of_re_eq_zero hI] at hdet
  exact ⟨hI, (mul_pos_iff.1 hdet).resolve_right fun h => h.1.not_ge h1⟩

/-- **Extension of a germ along a part of the imaginary axis.** -/
theorem exists_supportedFamily_axisGerm {K W O : Set ℂ} (hK : IsCompact K)
    (hK0 : ∀ y ∈ K, y.re = 0) (hW : IsOpen W) (hKW : K ⊆ W) {g : ℂ → ℂ} (hg : ContDiffOn ℝ ∞ g W)
    (hside : ∀ y ∈ W, SignType.sign (g y).re = SignType.sign y.re)
    (hdet : ∀ y ∈ K, 0 < (fderiv ℝ g y).det)
    (hmono : ∀ y ∈ K, ∀ y' ∈ K, y.im < y'.im → (g y).im < (g y').im)
    (hO : IsOpen O) (hOc : Convex ℝ O) (hKO : K ⊆ O) (hgO : ∀ y ∈ K, g y ∈ O) :
    ∃ Θ : ℝ → ℂ → ℂ, IsSupportedFamily O Θ ∧
      (∀ t x, SignType.sign (Θ t x).re = SignType.sign x.re) ∧ ∀ᶠ y in 𝓝ˢ K, Θ 1 y = g y := by
  let F : ℝ → ℂ → ℂ := fun s y => y + s • (g y - y)
  have hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ W) :=
    contDiffOn_snd.add (contDiffOn_fst.smul
      ((hg.comp contDiffOn_snd fun p hp => hp.2).sub contDiffOn_snd))
  have hd : ∀ y ∈ K, HasFDerivAt g (fderiv ℝ g y) y := fun y hy =>
    ((hg.contDiffAt (hW.mem_nhds (hKW hy))).differentiableAt (by simp)).hasFDerivAt
  have hre : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ W, (F r y).re = 0 ↔ y.re = 0 := fun r hr y hy => by
    have h1 : (F r y).re = (1 - r) * y.re + r * (g y).re := by
      simp only [F, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, Complex.sub_re]
      ring
    have h2 := hside y hy
    rw [h1]
    rcases lt_trichotomy y.re 0 with h | h | h
    · rw [sign_neg h, sign_eq_neg_one_iff] at h2
      exact iff_of_false (ne_of_lt (convex_Iio (0 : ℝ) h h2 (sub_nonneg.2 hr.2) hr.1
        (sub_add_cancel 1 r))) h.ne
    · rw [h, sign_zero, sign_eq_zero_iff] at h2
      simp [h, h2]
    · rw [sign_pos h, sign_eq_one_iff] at h2
      exact iff_of_false (ne_of_gt (convex_Ioi (0 : ℝ) h h2 (sub_nonneg.2 hr.2) hr.1
        (sub_add_cancel 1 r))) h.ne'
  have him : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, ∀ y' ∈ K, y.im < y'.im → (F s y).im < (F s y').im := by
    intro s hs y hy y' hy' h
    have h1 : ∀ y, (F s y).im = (1 - s) * y.im + s * (g y).im := fun y => by
      simp only [F, Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul, Complex.sub_im]
      ring
    rw [h1, h1]
    have h2 := hmono y hy y' hy' h
    rcases hs.1.eq_or_lt with h0 | h0
    · simpa [← h0] using h
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 hs.2))
        (mul_lt_mul_of_pos_left h2 h0)
  obtain ⟨Θ, τ, hΘ, hΘs, -, -, hτ1, -, hag⟩ := exists_supportedFamily_extending hK hW hKW hF
    (fun y _ => by simp [F]) hO isOpen_empty (fun s y hy => hy.1.elim)
    (fun s hs y hy y' hy' e => by
      rcases lt_trichotomy y.im y'.im with h | h | h
      · exact absurd (congrArg Complex.im e) (him s hs y hy y' hy' h).ne
      · exact Complex.ext ((hK0 y hy).trans (hK0 y' hy').symm) h
      · exact absurd (congrArg Complex.im e) (him s hs y' hy' y hy h).ne')
    (fun s hs y hy => by
      obtain ⟨hI, h1, h2⟩ := fderiv_pos_of_keeps_axis (hK0 y hy) (hd y hy).differentiableAt
        (by filter_upwards [hW.mem_nhds (hKW hy)] with z hz using hside z hz) (hdet y hy)
      have hd' : HasFDerivAt (F s) (ContinuousLinearMap.id ℝ ℂ +
          s • (fderiv ℝ g y - ContinuousLinearMap.id ℝ ℂ)) y :=
        (hasFDerivAt_id y).add (((hd y hy).sub (hasFDerivAt_id y)).const_smul s)
      rw [hd'.fderiv]
      set L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.id ℝ ℂ +
        s • (fderiv ℝ g y - ContinuousLinearMap.id ℝ ℂ) with hL
      have hpos : ∀ c : ℝ, 0 < c → 0 < (1 - s) + s * c := fun c hc => by
        rcases hs.1.eq_or_lt with h | h
        · rw [← h]
          norm_num
        · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hs.2) (mul_pos h hc)
      have hi : Injective L.toLinearMap := by
        refine (injective_iff_map_eq_zero L.toLinearMap).2 fun v hv => ?_
        have hv' : v + s • (fderiv ℝ g y v - v) = 0 := by simpa [hL] using hv
        have h3 : fderiv ℝ g y v = v.re • fderiv ℝ g y 1 + v.im • fderiv ℝ g y Complex.I := by
          rw [← map_smul, ← map_smul, ← map_add]
          congr 1
          apply Complex.ext <;> simp
        rw [h3] at hv'
        have e1 := congrArg Complex.re hv'
        simp [hI] at e1
        have h4 : v.re = 0 := by
          have : v.re * ((1 - s) + s * (fderiv ℝ g y 1).re) = 0 := by linear_combination e1
          exact (mul_eq_zero.1 this).resolve_right (hpos _ h1).ne'
        have e2 := congrArg Complex.im hv'
        simp [h4] at e2
        have h5 : v.im = 0 := by
          have : v.im * ((1 - s) + s * (fderiv ℝ g y Complex.I).im) = 0 := by linear_combination e2
          exact (mul_eq_zero.1 this).resolve_right (hpos _ h2).ne'
        exact Complex.ext h4 h5
      exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩)
    fun s hs y hy => Or.inl (hOc.add_smul_sub_mem (hKO hy) (hgO y hy) hs)
  refine ⟨Θ, hΘ, fun t x => ?_, ?_⟩
  · have h := hΘs Complex.reCLM 0 1 (by simp) (by simp [Complex.reCLM_norm]) (by simpa using hre)
      t x
    simpa using h
  · filter_upwards [hag] with y hy
    rw [hy, hτ1]
    simp [F]

/-- The exponential carries the sides of the imaginary axis to those of the unit circle. -/
theorem sign_norm_exp (y : ℂ) :
    SignType.sign (‖Complex.exp y‖ - 1) = SignType.sign y.re := by
  rw [Complex.norm_exp]
  rcases lt_trichotomy y.re 0 with h | h | h
  · rw [sign_neg h, sign_neg (sub_neg.2 (Real.exp_lt_one_iff.2 h))]
  · rw [h, Real.exp_zero, sub_self]
  · rw [sign_pos h, sign_pos (sub_pos.2 (Real.one_lt_exp_iff.2 h))]

/-- The logarithm carries the sides of the unit circle to those of the imaginary axis. -/
theorem sign_log_re {z : ℂ} (hz : z ≠ 0) :
    SignType.sign (Complex.log z).re = SignType.sign (‖z‖ - 1) := by
  rw [← sign_norm_exp, Complex.exp_log hz]

/-- The logarithm of a point off the negative half line lies in the open strip. -/
theorem abs_log_im_lt_pi {z : ℂ} (hz : z ∈ Complex.slitPlane) : |(Complex.log z).im| < Real.pi := by
  rw [Complex.log_im, abs_lt]
  exact ⟨Complex.neg_pi_lt_arg z,
    lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.mem_slitPlane_iff_arg.1 hz).1⟩

/-- The Jacobian of the logarithm of a map is positive where that of the map is. -/
theorem det_fderiv_log_comp_pos {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hz : f z ∈ Complex.slitPlane) (h : 0 < (fderiv ℝ f z).det) :
    0 < (fderiv ℝ (fun w => Complex.log (f w)) z).det := by
  have hl := (Complex.hasStrictDerivAt_log hz).hasDerivAt
  exact det_fderiv_comp_pos (hl.complexToReal_fderiv.differentiableAt) hf
    (det_fderiv_pos_of_hasDerivAt hl (inv_ne_zero (Complex.slitPlane_ne_zero hz))) h

/-- **Extension of a germ along a part of the unit circle.**  A germ of an orientation-preserving
local diffeomorphism of the plane along a compact part of the circle without the point `-1`, which
keeps the two sides of the circle and the order of the points, agrees with a diffeomorphism of the
plane which keeps the sides and fixes the points near the origin. -/
theorem exists_discMap_extending {A : Set ℂ} (hA : IsCompact A) (hA1 : ∀ ξ ∈ A, ‖ξ‖ = 1)
    (hAs : A ⊆ Complex.slitPlane) {G : ℂ → ℂ}
    (hG : ∀ ξ ∈ A, ∀ᶠ z in 𝓝 ξ, ContDiffAt ℝ ∞ G z ∧
      SignType.sign (‖G z‖ - 1) = SignType.sign (‖z‖ - 1))
    (hdet : ∀ ξ ∈ A, 0 < (fderiv ℝ G ξ).det) (hGs : ∀ ξ ∈ A, G ξ ∈ Complex.slitPlane)
    (hmono : ∀ ξ ∈ A, ∀ ξ' ∈ A, ξ.arg < ξ'.arg → (G ξ).arg < (G ξ').arg) :
    ∃ H : ℂ → ℂ, ContDiff ℝ ∞ H ∧ Bijective H ∧ (∀ z, 0 < (fderiv ℝ H z).det) ∧
      (∀ z, SignType.sign (‖H z‖ - 1) = SignType.sign (‖z‖ - 1)) ∧
      (∀ z, ‖z‖ ≤ 3 / 5 → H z = z) ∧ ∀ᶠ z in 𝓝ˢ A, H z = G z := by
  have hlog : ∀ z : ℂ, z ∈ Complex.slitPlane → Complex.exp (Complex.log z) = z := fun z hz =>
    Complex.exp_log (Complex.slitPlane_ne_zero hz)
  let O : Set ℂ := {y | -(1 / 2) < y.re ∧ |y.im| < Real.pi}
  have hO : IsOpen O := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hOc : Convex ℝ O := by
    have h : O = {y | -(1 / 2) < y.re} ∩ ({y | -Real.pi < y.im} ∩ {y | y.im < Real.pi}) := by
      ext y
      simp [O, abs_lt]
    rw [h]
    exact (convex_halfSpace_re_gt _).inter
      ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))
  obtain ⟨N, hN, hAN, hNG⟩ : ∃ N, IsOpen N ∧ A ⊆ N ∧ ∀ z ∈ N, ContDiffAt ℝ ∞ G z ∧
      SignType.sign (‖G z‖ - 1) = SignType.sign (‖z‖ - 1) ∧ G z ∈ Complex.slitPlane := by
    refine eventually_nhdsSet_iff_exists.1 (eventually_nhdsSet_iff_forall.2 fun ξ hξ => ?_)
    filter_upwards [hG ξ hξ, (hG ξ hξ).self_of_nhds.1.continuousAt.preimage_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds (hGs ξ hξ))] with z h1 h2 using ⟨h1.1, h1.2, h2⟩
  have hG1 : ∀ ξ ∈ A, (Complex.log (G ξ)).re = 0 := fun ξ hξ => by
    have h := sign_log_re (Complex.slitPlane_ne_zero (hGs ξ hξ))
    rwa [(hNG ξ (hAN hξ)).2.1, hA1 ξ hξ, sub_self, sign_zero, sign_eq_zero_iff] at h
  have hA0 : ∀ ξ ∈ A, (Complex.log ξ).re = 0 := fun ξ hξ => by
    have h := sign_log_re (Complex.slitPlane_ne_zero (hAs hξ))
    rwa [hA1 ξ hξ, sub_self, sign_zero, sign_eq_zero_iff] at h
  have hexp : ContDiff ℝ ∞ Complex.exp := Complex.contDiff_exp
  have hlogd : ∀ z ∈ Complex.slitPlane, ContDiffAt ℝ ∞ Complex.log z := fun z hz =>
    (Complex.contDiffAt_log hz).restrict_scalars ℝ
  obtain ⟨Θ, hΘ, hΘs, hΘg⟩ := exists_supportedFamily_axisGerm (K := Complex.log '' A)
    (W := Complex.exp ⁻¹' N) (O := O) (g := fun y => Complex.log (G (Complex.exp y)))
    (hA.image_of_continuousOn fun ξ hξ => (continuousAt_clog (hAs hξ)).continuousWithinAt)
    (forall_mem_image.2 hA0) (hN.preimage Complex.continuous_exp)
    (image_subset_iff.2 fun ξ hξ => by
      rw [mem_preimage, mem_preimage, hlog ξ (hAs hξ)]
      exact hAN hξ)
    (fun y hy => (ContDiffAt.comp (g := Complex.log) (f := fun y => G (Complex.exp y)) y
      (hlogd _ (hNG _ hy).2.2) ((hNG _ hy).1.comp y hexp.contDiffAt)).contDiffWithinAt)
    (fun y hy => by
      rw [sign_log_re (Complex.slitPlane_ne_zero (hNG _ hy).2.2), (hNG _ hy).2.1, sign_norm_exp])
    (forall_mem_image.2 fun ξ hξ => by
      have e := hlog ξ (hAs hξ)
      have h1 : DifferentiableAt ℝ G (Complex.exp (Complex.log ξ)) := by
        rw [e]
        exact (hNG ξ (hAN hξ)).1.differentiableAt (by simp)
      have h2 : DifferentiableAt ℝ Complex.exp (Complex.log ξ) := hexp.differentiable (by simp) _
      have h3 := det_fderiv_comp_pos (g := G) h1 h2 (by rw [e]; exact hdet ξ hξ)
        (det_fderiv_pos_of_hasDerivAt (Complex.hasDerivAt_exp _) (Complex.exp_ne_zero _))
      exact det_fderiv_log_comp_pos (f := G ∘ Complex.exp) (h1.comp _ h2)
        (by rw [comp_apply, e]; exact hGs ξ hξ) h3)
    (forall_mem_image.2 fun ξ hξ => forall_mem_image.2 fun ξ' hξ' h => by
      rw [Complex.log_im, Complex.log_im] at h
      rw [hlog ξ (hAs hξ), hlog ξ' (hAs hξ'), Complex.log_im, Complex.log_im]
      exact hmono ξ hξ ξ' hξ' h)
    hO hOc (image_subset_iff.2 fun ξ hξ => ⟨by rw [hA0 ξ hξ]; norm_num, abs_log_im_lt_pi (hAs hξ)⟩)
    (forall_mem_image.2 fun ξ hξ => by
      rw [hlog ξ (hAs hξ)]
      exact ⟨by rw [hG1 ξ hξ]; norm_num, abs_log_im_lt_pi (hGs ξ hξ)⟩)
  obtain ⟨R, hR, hRΘ⟩ := hΘ.exists_conj hO (φ := Complex.exp) hexp.contDiffOn
    (fun y hy y' hy' e => Complex.exp_inj_of_neg_pi_lt_of_le_pi (abs_lt.1 hy.2).1
      (abs_lt.1 hy.2).2.le (abs_lt.1 hy'.2).1 (abs_lt.1 hy'.2).2.le e)
    (fun y _ => by
      have h := det_fderiv_pos_of_hasDerivAt (Complex.hasDerivAt_exp y) (Complex.exp_ne_zero y)
      exact (LinearMap.equivOfDetNeZero _ h.ne').bijective)
  refine ⟨R 1, hR.contDiff 1, hR.bijective 1, hR.det_fderiv_pos 1, fun z => ?_, fun z hz => ?_, ?_⟩
  · by_cases hz : z ∈ Complex.exp '' O
    · obtain ⟨y, hy, rfl⟩ := hz
      rw [hRΘ 1 y hy, sign_norm_exp, hΘs, sign_norm_exp]
    · rw [hR.eq_of_notMem 1 hz]
  · refine hR.eq_of_notMem 1 ?_
    rintro ⟨y, hy, rfl⟩
    rw [Complex.norm_exp] at hz
    have h1 := Real.exp_lt_exp.2 hy.1
    have h2 : Real.exp (-(1 / 2)) ^ 2 * Real.exp 1 = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1, Real.exp_pos (-(1 / 2))]
  · refine eventually_nhdsSet_iff_forall.2 fun ξ hξ => ?_
    have h1 := (continuousAt_clog (hAs hξ)).eventually
      (eventually_nhdsSet_iff_forall.1 hΘg _ (mem_image_of_mem _ hξ))
    have h2 := (continuousAt_clog (hAs hξ)).preimage_mem_nhds
      (hO.mem_nhds (show Complex.log ξ ∈ O from
        ⟨by rw [hA0 ξ hξ]; norm_num, abs_log_im_lt_pi (hAs hξ)⟩))
    filter_upwards [h1, h2, Complex.isOpen_slitPlane.mem_nhds (hAs hξ), hN.mem_nhds (hAN hξ)]
      with z h3 h4 h5 h6
    have h7 := hRΘ 1 _ h4
    rwa [h3, hlog z h5, hlog _ (hNG z h6).2.2] at h7

end Clasper
