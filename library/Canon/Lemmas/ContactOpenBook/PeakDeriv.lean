/-
Derivatives of peaks along the contact planes.
-/
import Canon.Lemmas.ContactOpenBook.Peak
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Peaks are almost holomorphic along the contact planes

On the contact plane at a point near `p` the differential of a Gaussian is `-k/2 conj ζ · dζ` up
to `O(k d²)`, so a term has its antiholomorphic part at most `√k` times a quantity that is small
for large `k` and `ℓ`.

## Main results

* `ContactOpenBook.Ambient.Bounds.exists_fderiv_peak`: the differential of a peak.
* `ContactOpenBook.Ambient.Bounds.exists_antiholo_term`: the antiholomorphic part of a term.
* `ContactOpenBook.Ambient.Bounds.exists_fderiv_term_inner`: the differential of a term near its
  centre.
-/

open scoped ContDiff ComplexConjugate Topology InnerProductSpace
open Set Metric

noncomputable section

namespace ContactOpenBook.Ambient

variable {N : ℕ} (A : Ambient N)

/-- The complex linear part of a covector on the contact plane. -/
def holo (y : Space N) (l : Space N →L[ℝ] ℂ) : ℂ := (l (A.frame₁ y) - Complex.I * l (A.frame₂ y))
    / 2

/-- The antilinear part of a covector on the contact plane. -/
def antiholo (y : Space N) (l : Space N →L[ℝ] ℂ) : ℂ := (l (A.frame₁ y)
    + Complex.I * l (A.frame₂ y)) / 2

/-- The two quadratic forms in terms of the linear and the antilinear part. -/
theorem holo_antiholo_sq {y : Space N} (hy : y ∈ A.carrier) (l : Space N →L[ℝ] ℂ) :
    4 * ‖A.holo y l‖ ^ 2 = A.energy y l + 2 * A.pairing y l ∧
      4 * ‖A.antiholo y l‖ ^ 2 = A.energy y l - 2 * A.pairing y l := by
  rw [(A.isFrame hy).energy_eq, (A.isFrame hy).pairing_eq]
  simp only [holo, antiholo, norm_div, div_pow, Complex.norm_two, Complex.sq_norm,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  constructor <;> ring

/-- The area form is the difference of the squares of the two parts. -/
theorem pairing_eq_holo {y : Space N} (hy : y ∈ A.carrier) (l : Space N →L[ℝ] ℂ) :
    A.pairing y l = ‖A.holo y l‖ ^ 2 - ‖A.antiholo y l‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := A.holo_antiholo_sq hy l
  linarith

/-- The coordinate of the plane takes the frame to `1` and `I`. -/
theorem zeta_frame {p : Space N} (hp : p ∈ A.carrier) :
    A.zeta p (A.frame₁ p) = 1 ∧ A.zeta p (A.frame₂ p) = Complex.I := by
  have h := A.isFrame hp
  simp [zeta, h.T_left, h.T_right, h.form_eq, A.form_self]

namespace Bounds

variable {A} {C δ : ℝ} (hB : A.Bounds C δ)
include hB

/-- Near its centre the coordinate of the plane is almost complex linear and not small. -/
theorem holo_antiholo_zeta {p y : Space N} (hp : p ∈ A.carrier) (hy : y ∈ A.carrier)
    (hd : ‖y - p‖ ≤ δ) :
    ‖A.antiholo y (A.zeta p)‖ ^ 2 ≤ 3 * C ^ 7 * ‖y - p‖ ∧
      1 - 3 * C ^ 7 * ‖y - p‖ ≤ ‖A.holo y (A.zeta p)‖ ^ 2 := by
  have hC : (0 : ℝ) ≤ C := le_trans zero_le_one hB.one_le
  obtain ⟨hz1, hz2⟩ := A.zeta_frame hp
  have he : A.energy p (A.zeta p) = 2 := by
    rw [(A.isFrame hp).energy_eq, hz1, hz2]; norm_num
  have hpair : A.pairing p (A.zeta p) = 1 := by
    rw [(A.isFrame hp).pairing_eq, hz1, hz2]; simp
  obtain ⟨h1, h2⟩ := A.holo_antiholo_sq hy (A.zeta p)
  have h3 := abs_le.1 (hB.energy_sub p hp y hd (A.zeta p))
  have h4 := abs_le.1 (hB.pairing_sub p hp y hd (A.zeta p))
  have h5 : C * ‖y - p‖ * ‖A.zeta p‖ ^ 2 ≤ C * ‖y - p‖ * (2 * C ^ 3) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB.norm_zeta_le hp) 2)
      (by positivity)
  constructor <;> linarith

/-- The area form of a vector from the centre and a vector of the nearby plane, in coordinates. -/
theorem abs_form_sub_le {p y e : Space N} (hp : p ∈ A.carrier) (hy : y ∈ A.carrier)
    (hd : ‖y - p‖ ≤ δ) (he : A.T y e = e) (hen : ‖e‖ ≤ C) :
    |A.form p (y - p) e - (conj (A.zeta p (y - p)) * A.zeta p e).im| ≤
      2 * C ^ 4 * ‖y - p‖ ^ 2 := by
  have hC : (0 : ℝ) ≤ C := le_trans zero_le_one hB.one_le
  obtain ⟨-, -, hr, -⟩ := A.reeb_spec hp
  have hF := A.isFrame hp
  have hr1 : A.form p (A.reeb p) (A.frame₁ p) = 0 := by rw [← hF.T_left]; exact hr _
  have hr2 : A.form p (A.reeb p) (A.frame₂ p) = 0 := by rw [← hF.T_right]; exact hr _
  have h1r : A.form p (A.frame₁ p) (A.reeb p) = 0 := by rw [A.form_swap, hr1, neg_zero]
  have h2r : A.form p (A.frame₂ p) (A.reeb p) = 0 := by rw [A.form_swap, hr2, neg_zero]
  have hT : A.form p (A.T p (y - p)) (A.T p e) =
      (conj (A.zeta p (y - p)) * A.zeta p e).im := by
    rw [A.T_eq hp, A.T_eq hp]
    simp [hr1, hr2, h1r, h2r, A.form_self, hF.form_eq, A.form_swap p (A.frame₁ p) (A.frame₂ p),
      Complex.mul_im]
    ring
  have hTe : ‖e - A.T p e‖ ≤ C * ‖y - p‖ * C :=
    calc ‖e - A.T p e‖ = ‖(A.T y - A.T p) e‖ := by rw [sub_apply, he]
      _ ≤ ‖A.T y - A.T p‖ * ‖e‖ := (A.T y - A.T p).le_opNorm e
      _ ≤ C * ‖y - p‖ * C := mul_le_mul (hB.T_sub p hp y hd) hen (norm_nonneg _) (by positivity)
  rw [← hT, show A.form p (y - p) e - A.form p (A.T p (y - p)) (A.T p e) =
    A.form p (y - p - A.T p (y - p)) e + A.form p (A.T p (y - p)) (e - A.T p e) by
      simp [map_sub]]
  refine (abs_add_le _ _).trans ?_
  have e1 : |A.form p (y - p - A.T p (y - p)) e| ≤ C * (C * ‖y - p‖ ^ 2) * C := by
    rw [← Real.norm_eq_abs]
    exact ((A.form p).le_opNorm₂ _ _).trans (by
      gcongr
      · exact hB.form_le p hp
      · exact hB.tangent p hp y hy hd)
  have e2 : |A.form p (A.T p (y - p)) (e - A.T p e)| ≤ C * (C * ‖y - p‖) * (C * ‖y - p‖ * C) := by
    rw [← Real.norm_eq_abs]
    exact ((A.form p).le_opNorm₂ _ _).trans (by
      gcongr
      · exact hB.form_le p hp
      · exact ((A.T p).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hB.T_le p hp) (norm_nonneg _)))
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB.one_le (show 3 ≤ 4 by norm_num))
    (sq_nonneg ‖y - p‖)]

omit hB in
/-- The differential of a Gaussian. -/
theorem fderiv_gaussian (k : ℝ) (p y e : Space N) :
    fderiv ℝ (A.gaussian k p) y e = A.gaussian k p y *
      (-((k * (((conj (A.zeta p (y - p)) * A.zeta p e).re + A.tau p (y - p) * A.tau p e) / 2) :
          ℝ) : ℂ) +
        ((k * (A.a p e + (fderiv ℝ A.a p (y - p) e + fderiv ℝ A.a p e (y - p)) / 2) : ℝ) : ℂ) *
          Complex.I) := by
  have hh : HasFDerivAt (fun z : Space N => z - p) (ContinuousLinearMap.id ℝ (Space N)) y :=
    (hasFDerivAt_id y).sub_const p
  have hw := (((((A.zeta p).hasFDerivAt.comp y hh).norm_sq).add
    (((A.tau p).hasFDerivAt.comp y hh).pow 2)).mul_const ((4 : ℝ)⁻¹)).const_mul k
  have hph := (((A.a p).hasFDerivAt.comp y hh).add
    (((((fderiv ℝ A.a p).hasFDerivAt.comp y hh).clm_apply hh)).mul_const ((2 : ℝ)⁻¹))).const_mul k
  have hG := ((Complex.ofRealCLM.hasFDerivAt.comp y hw).neg.add
    ((Complex.ofRealCLM.hasFDerivAt.comp y hph).mul_const Complex.I)).cexp
  have hG' : HasFDerivAt (A.gaussian k p) _ y := hG
  rw [hG'.fderiv]
  simp [Complex.inner, Complex.mul_re, gaussian, weight, phase, div_eq_mul_inv]
  ring

/-- Along a nearby plane the differential of a Gaussian is `-k/2 conj ζ dζ` up to `O(k d²)`. -/
theorem norm_fderiv_gaussian_sub_le {k : ℝ} (hk : 0 ≤ k) {p y e : Space N} (hp : p ∈ A.carrier)
    (hy : y ∈ A.carrier) (hd : ‖y - p‖ ≤ δ) (he : A.T y e = e) (ha : A.a y e = 0)
    (hen : ‖e‖ ≤ C) :
    ‖fderiv ℝ (A.gaussian k p) y e -
        A.gaussian k p y * (-((k / 2 : ℝ) : ℂ) * (conj (A.zeta p (y - p)) * A.zeta p e))‖ ≤
      5 * C ^ 5 * (k * ‖y - p‖ ^ 2) := by
  have hC : (0 : ℝ) ≤ C := le_trans zero_le_one hB.one_le
  rw [fderiv_gaussian]
  set z := A.zeta p (y - p) with hz
  set ze := A.zeta p e with hze
  set ph := A.a p e + (fderiv ℝ A.a p (y - p) e + fderiv ℝ A.a p e (y - p)) / 2 with hphdef
  rw [show ∀ G : ℂ, ∀ w : ℝ,
      G * (-((k * w : ℝ) : ℂ) + ((k * ph : ℝ) : ℂ) * Complex.I) -
        G * (-((k / 2 : ℝ) : ℂ) * (conj z * ze)) =
      G * ((k * ((conj z * ze).re / 2 - w) : ℝ) +
        (k * (ph + (conj z * ze).im / 2) : ℝ) * Complex.I) from fun G w => by
    conv_lhs => rw [← Complex.re_add_im (conj z * ze)]
    push_cast
    ring]
  rw [norm_mul, A.norm_gaussian]
  refine (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by
    have : 0 ≤ k * A.weight p y := mul_nonneg hk (by unfold weight; positivity)
    linarith))).trans ?_
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hk, ← mul_add,
    show 5 * C ^ 5 * (k * ‖y - p‖ ^ 2) = k * (5 * C ^ 5 * ‖y - p‖ ^ 2) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hk
  have hte : |A.tau p e| ≤ 2 * C ^ 3 * ‖y - p‖ := by
    have h0 : A.tau p e = (A.a p - A.a y) (A.T p e) + A.a y ((A.T p - A.T y) e) := by
      simp [tau, sub_apply, map_sub, he, ha]
    rw [h0, ← Real.norm_eq_abs]
    refine (norm_add_le _ _).trans ?_
    have e1 : ‖(A.a p - A.a y) (A.T p e)‖ ≤ C * ‖y - p‖ * (C * C) := by
      refine ((A.a p - A.a y).le_opNorm _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
      · rw [norm_sub_rev]; exact hB.a_sub p hp y hd
      · exact ((A.T p).le_opNorm _).trans (mul_le_mul (hB.T_le p hp) hen (norm_nonneg _) hC)
    have e2 : ‖A.a y ((A.T p - A.T y) e)‖ ≤ C * (C * ‖y - p‖ * C) := by
      refine ((A.a y).le_opNorm _).trans (mul_le_mul (hB.a_le y hy) ?_ (norm_nonneg _) hC)
      refine ((A.T p - A.T y).le_opNorm _).trans (mul_le_mul ?_ hen (norm_nonneg _) (by positivity))
      rw [norm_sub_rev]; exact hB.T_sub p hp y hd
    linarith
  have h1 : |(conj z * ze).re / 2 - ((conj z * ze).re + A.tau p (y - p) * A.tau p e) / 2| ≤
      C ^ 5 * ‖y - p‖ ^ 2 := by
    have ht : |A.tau p (y - p)| ≤ C ^ 2 * ‖y - p‖ := by
      rw [← Real.norm_eq_abs]
      exact (A.tau p).le_of_opNorm_le (hB.norm_tau_le hp) _
    rw [← sub_div, sub_add_cancel_left, abs_div, abs_neg, abs_mul, abs_two, div_le_iff₀ two_pos]
    exact (mul_le_mul ht hte (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have h2 : |ph + (conj z * ze).im / 2| ≤ 3 * C ^ 5 * ‖y - p‖ ^ 2 := by
    have hf := hB.abs_form_sub_le hp hy hd he hen
    have ht : |A.a p e + fderiv ℝ A.a p (y - p) e| ≤ C * ‖y - p‖ ^ 2 * C := by
      rw [← abs_neg, ← Real.norm_eq_abs,
        show -(A.a p e + fderiv ℝ A.a p (y - p) e) =
          (A.a y - A.a p - fderiv ℝ A.a p (y - p)) e by simp [sub_apply, ha]; ring]
      exact ((A.a y - A.a p - fderiv ℝ A.a p (y - p)).le_opNorm _).trans
        (mul_le_mul (hB.a_taylor p hp y hd) hen (norm_nonneg _) (by positivity))
    rw [show ph + (conj z * ze).im / 2 = (A.a p e + fderiv ℝ A.a p (y - p) e) -
        (A.form p (y - p) e - (conj z * ze).im) / 2 by
      simp [hphdef, form]; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_two]
    have h25 : C ^ 2 ≤ C ^ 5 := pow_le_pow_right₀ hB.one_le (by norm_num)
    have h45 : C ^ 4 ≤ C ^ 5 := pow_le_pow_right₀ hB.one_le (by norm_num)
    have := mul_le_mul_of_nonneg_right h25 (sq_nonneg ‖y - p‖)
    have := mul_le_mul_of_nonneg_right h45 (sq_nonneg ‖y - p‖)
    rw [← hz, ← hze] at hf
    linarith [mul_nonneg (pow_nonneg hC 5) (sq_nonneg ‖y - p‖)]
  nlinarith [mul_nonneg (pow_nonneg hC 5) (sq_nonneg ‖y - p‖)]

/-- **The differential of a peak along a nearby contact plane.** -/
theorem exists_fderiv_peak :
    ∃ K c₀, 1 ≤ K ∧ 0 < c₀ ∧ ∀ k ℓ : ℝ, 1 ≤ k → 1 ≤ ℓ → 4 * ℓ / √k ≤ δ →
      ∀ p ∈ A.carrier, ∀ y ∈ A.carrier, k * ‖y - p‖ ^ 2 ≤ 4 * ℓ ^ 2 → ∀ e, A.T y e = e →
        A.a y e = 0 → ‖e‖ ≤ C →
        let R := fderiv ℝ (A.peak k ℓ p) y e -
          A.peak k ℓ p y * (-((k / 2 : ℝ) : ℂ) * (conj (A.zeta p (y - p)) * A.zeta p e))
        ‖R‖ ≤ K * (k * ‖y - p‖ ^ 2) + K * √k * Real.exp (-(c₀ * ℓ ^ 2)) ∧
          (k * ‖y - p‖ ^ 2 < ℓ ^ 2 → ‖R‖ ≤ K * (k * ‖y - p‖ ^ 2)) := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    (contDiff_cutoff.continuous_deriv (by simp)).continuousOn
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    contDiff_cutoff.continuous.continuousOn
  have hC := hB.one_le
  set M := max 1 (max M₀ M₁) with hM
  refine ⟨5 * C ^ 5 * M + 4 * M * C, 1 / (144 * C ^ 2), ?_, by positivity, ?_⟩
  · have : 1 ≤ 5 * C ^ 5 * M := by
      have := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC (n := 5)) (le_max_left 1 (max M₀ M₁))
      linarith
    have : 0 ≤ 4 * M * C := by positivity
    linarith
  intro k ℓ hk hℓ hδ p hp y hy hd e he ha hen
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hs : 0 < √k := Real.sqrt_pos.2 hk0
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ
  set d := ‖y - p‖ with hddef
  have hdle : √k * d ≤ 2 * ℓ := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, Real.sq_sqrt hk0.le]; linarith
  have hdδ : d ≤ δ / 2 := by
    have : d ≤ 2 * ℓ / √k := (le_div_iff₀ hs).2 (by linarith)
    have : 4 * ℓ / √k = 2 * (2 * ℓ / √k) := by ring
    linarith
  set x := k * d ^ 2 / ℓ ^ 2 with hx
  have hxI : x ∈ Icc (0 : ℝ) 4 := ⟨by positivity, (div_le_iff₀ (by positivity)).2 hd⟩
  have hg : DifferentiableAt ℝ (A.gaussian k p) y :=
    (A.contDiff_gaussian k p).differentiable (by simp) y
  have harg : HasFDerivAt (fun z : Space N => k * ‖z - p‖ ^ 2 / ℓ ^ 2)
      ((ℓ ^ 2)⁻¹ • k • (2 • (innerSL ℝ (y - p)).comp (ContinuousLinearMap.id ℝ (Space N)))) y :=
    (((hasFDerivAt_id y).sub_const p).norm_sq.const_mul k).mul_const ((ℓ ^ 2)⁻¹)
  have hcut := ((contDiff_cutoff.differentiable (by simp) x).hasDerivAt.comp_hasFDerivAt y harg)
  have hpeak := hg.hasFDerivAt.mul (Complex.ofRealCLM.hasFDerivAt.comp y hcut)
  have hcv : |cutoff x| ≤ M := (hM₁ x hxI).trans (le_max_of_le_right (le_max_right _ _))
  have hcd : |deriv cutoff x| ≤ M := (hM₀ x hxI).trans (le_max_of_le_right (le_max_left _ _))
  intro R
  set ip := (ℓ ^ 2)⁻¹ * (k * (2 * ⟪y - p, e⟫_ℝ)) with hip
  have hR : R = (fderiv ℝ (A.gaussian k p) y e -
      A.gaussian k p y * (-((k / 2 : ℝ) : ℂ) * (conj (A.zeta p (y - p)) * A.zeta p e))) *
        (cutoff x : ℂ) + A.gaussian k p y * ((deriv cutoff x * ip : ℝ) : ℂ) := by
    have hv : fderiv ℝ (A.peak k ℓ p) y e =
        A.gaussian k p y * ((deriv cutoff x * ip : ℝ) : ℂ) +
          (cutoff x : ℂ) * fderiv ℝ (A.gaussian k p) y e := by
      have hpeak' : HasFDerivAt (A.peak k ℓ p) _ y := hpeak
      rw [hpeak'.fderiv]
      simp [hip, hx, hddef, inner_sub_left]
    simp only [R, hv, peak]
    rw [← hddef, ← hx]
    ring
  have hgn : ‖A.gaussian k p y‖ ≤ 1 := by
    rw [A.norm_gaussian, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg hk0.le (by unfold weight; positivity)
  have e1 : ‖(fderiv ℝ (A.gaussian k p) y e -
      A.gaussian k p y * (-((k / 2 : ℝ) : ℂ) * (conj (A.zeta p (y - p)) * A.zeta p e))) *
        (cutoff x : ℂ)‖ ≤ 5 * C ^ 5 * M * (k * d ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul (hB.norm_fderiv_gaussian_sub_le hk0.le hp hy
        (hdδ.trans (half_le_self hB.pos.le))
        he ha hen)
      hcv (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    exact mul_right_comm _ _ _
  have hKk : 5 * C ^ 5 * M * (k * d ^ 2) ≤ (5 * C ^ 5 * M + 4 * M * C) * (k * d ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ 4 * M * C by positivity]) (by positivity)
  refine ⟨?_, fun hlt => ?_⟩
  · rw [hR]
    refine (norm_add_le _ _).trans (add_le_add (e1.trans hKk) ?_)
    rcases lt_or_ge x 1 with h1 | h1
    · have : deriv cutoff x = 0 := by
        rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)), deriv_const]
        filter_upwards [eventually_lt_nhds h1] with z hz using cutoff_eq_one hz.le
      simp only [this, zero_mul, Complex.ofReal_zero, mul_zero, norm_zero]
      positivity
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, A.norm_gaussian, mul_comm]
    refine mul_le_mul ?_ (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le (by positivity)
    · rw [abs_mul]
      have h2 : |ip| ≤ (ℓ ^ 2)⁻¹ * (2 * √k * (2 * ℓ) * C) := by
        rw [hip, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.2 (pow_pos hℓ0 2)),
          abs_of_pos hk0, abs_two]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc k * (2 * |⟪y - p, e⟫_ℝ|) ≤ k * (2 * (d * C)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hen (norm_nonneg _)))
                zero_le_two) hk0.le
          _ = 2 * √k * (√k * d) * C := by
              linear_combination (-2 * d * C) * Real.mul_self_sqrt hk0.le
          _ ≤ 2 * √k * (2 * ℓ) * C := by gcongr
      refine (mul_le_mul hcd h2 (abs_nonneg _) (by positivity)).trans ?_
      have h3 : (ℓ ^ 2)⁻¹ * ℓ ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity)]; nlinarith
      calc M * ((ℓ ^ 2)⁻¹ * (2 * √k * (2 * ℓ) * C)) = 4 * M * C * √k * ((ℓ ^ 2)⁻¹ * ℓ) := by ring
        _ ≤ 4 * M * C * √k * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ (5 * C ^ 5 * M + 4 * M * C) * √k := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_right
              (le_add_of_nonneg_left (show 0 ≤ 5 * C ^ 5 * M by positivity)) hs.le
    · have hco := hB.norm_sub_le_coord hp hy hp hdδ (by simpa using (half_pos hB.pos).le)
      rw [← hddef] at hco
      have hm : max |A.tau p (y - p)| ‖A.zeta p (y - p)‖ ^ 2 ≤ 4 * A.weight p y := by
        rcases max_cases |A.tau p (y - p)| ‖A.zeta p (y - p)‖ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
          simp only [weight, sq_abs] <;>
          nlinarith [sq_nonneg (A.tau p (y - p)), sq_nonneg ‖A.zeta p (y - p)‖]
      have h4 : d ^ 2 ≤ 144 * C ^ 2 * A.weight p y := by
        refine (pow_le_pow_left₀ (norm_nonneg _) hco 2).trans ?_
        rw [mul_pow]
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ C from zero_le_one.trans hC) 2]
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      have h5 : ℓ ^ 2 ≤ k * d ^ 2 := by rwa [hx, le_div_iff₀ (pow_pos hℓ0 2), one_mul] at h1
      nlinarith [mul_le_mul_of_nonneg_left h4 hk0.le]
  · have h1 : x < 1 := by rwa [hx, div_lt_one (by positivity)]
    have : deriv cutoff x = 0 := by
      rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)), deriv_const]
      filter_upwards [eventually_lt_nhds h1] with z hz using cutoff_eq_one hz.le
    rw [hR, this]
    simpa using e1.trans hKk

omit hB in
/-- The differential of a term. -/
theorem fderiv_term (k ℓ : ℝ) (p y e : Space N) (c : ℂ × ℂ) :
    fderiv ℝ (A.term k ℓ p c) y e = c.2 * ((√k : ℂ) * A.zeta p e) * A.peak k ℓ p y +
      (c.1 + c.2 * ((√k : ℂ) * A.zeta p (y - p))) * fderiv ℝ (A.peak k ℓ p) y e := by
  have hh : HasFDerivAt (fun z : Space N => z - p) (ContinuousLinearMap.id ℝ (Space N)) y :=
    (hasFDerivAt_id y).sub_const p
  have hpoly := ((((A.zeta p).hasFDerivAt.comp y hh).const_mul
      (√k : ℂ)).const_mul c.2).const_add c.1
  have h := hpoly.mul ((A.contDiff_peak k ℓ p).differentiable (by simp) y).hasFDerivAt
  have h' : HasFDerivAt (A.term k ℓ p c) _ y := h
  rw [h'.fderiv]
  simp
  ring

omit hB in
/-- A peak has norm at most the bound of the cut-off. -/
theorem norm_peak_le (k ℓ : ℝ) (hk : 0 ≤ k) (p y : Space N) : ‖A.peak k ℓ p y‖ ≤ 1 := by
  rw [peak, norm_mul, Complex.norm_real, Real.norm_eq_abs, A.norm_gaussian]
  refine mul_le_one₀ (Real.exp_le_one_iff.2 (neg_nonpos.2
    (mul_nonneg hk (by unfold weight; positivity)))) (abs_nonneg _) ?_
  rw [cutoff, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

/-- **The antiholomorphic part of a term.** -/
theorem exists_antiholo_term :
    ∃ K c₀, 1 ≤ K ∧ 0 < c₀ ∧ ∀ k ℓ : ℝ, 1 ≤ k → 1 ≤ ℓ → 4 * ℓ / √k ≤ δ →
      ∀ p ∈ A.carrier, ∀ y ∈ A.carrier, ∀ c : ℂ × ℂ,
        ‖A.antiholo y (fderiv ℝ (A.term k ℓ p c) y)‖ ≤
          K * ‖c‖ * ℓ ^ 4 * √k * (1 / √(√k) + Real.exp (-(c₀ * ℓ ^ 2))) := by
  obtain ⟨K₁, c₀, hK₁, hc₀, hP⟩ := hB.exists_fderiv_peak
  have hC := hB.one_le
  refine ⟨1 + 9 * C ^ 6 * (6 * C ^ 7) + 25 * C ^ 3 * K₁, c₀, ?_, hc₀, ?_⟩
  · have : 0 ≤ 9 * C ^ 6 * (6 * C ^ 7) + 25 * C ^ 3 * K₁ := by positivity
    linarith
  intro k ℓ hk hℓ hδ p hp y hy c
  have hk0 : 0 < k := by linarith
  have hs : 0 < √k := Real.sqrt_pos.2 hk0
  have hss : 0 < √(√k) := Real.sqrt_pos.2 hs
  have hC0 : (0 : ℝ) ≤ C := zero_le_one.trans hC
  rcases lt_or_ge (4 * ℓ ^ 2) (k * ‖y - p‖ ^ 2) with hfar | hd
  · have h0 : A.term k ℓ p c =ᶠ[𝓝 y] fun _ => 0 := by
      have ho : IsOpen {z : Space N | 4 * ℓ ^ 2 < k * ‖z - p‖ ^ 2} :=
        isOpen_lt continuous_const (continuous_const.mul
          ((continuous_id.sub continuous_const).norm.pow 2))
      filter_upwards [ho.mem_nhds hfar] with z hz using A.term_eq_zero (zero_lt_one.trans_le hℓ)
          (le_of_lt hz) c
    rw [h0.fderiv_eq, fderiv_const_apply]
    simp [antiholo]
    positivity
  obtain ⟨hF₁, hF₂⟩ := hB.frame_le y hy _ _ (A.isFrame hy)
  have hFy := A.isFrame hy
  obtain ⟨r₁, -⟩ := hP k ℓ hk hℓ hδ p hp y hy hd _ hFy.T_left hFy.a_left hF₁
  obtain ⟨r₂, -⟩ := hP k ℓ hk hℓ hδ p hp y hy hd _ hFy.T_right hFy.a_right hF₂
  set R₁ := fderiv ℝ (A.peak k ℓ p) y (A.frame₁ y) -
    A.peak k ℓ p y * (-((k / 2 : ℝ) : ℂ) * (conj (A.zeta p (y - p)) * A.zeta p (A.frame₁ y)))
  set R₂ := fderiv ℝ (A.peak k ℓ p) y (A.frame₂ y) -
    A.peak k ℓ p y * (-((k / 2 : ℝ) : ℂ) * (conj (A.zeta p (y - p)) * A.zeta p (A.frame₂ y)))
  set d := ‖y - p‖ with hddef
  set Z := (√k : ℂ) * A.zeta p (y - p) with hZdef
  set az := A.antiholo y (A.zeta p) with haz
  have hid : A.antiholo y (fderiv ℝ (A.term k ℓ p c) y) =
      A.peak k ℓ p y * (√k : ℂ) * (c.2 - (c.1 + c.2 * Z) * (conj Z / 2)) * az +
        (c.1 + c.2 * Z) * ((R₁ + Complex.I * R₂) / 2) := by
    have hkk : ((k : ℝ) : ℂ) = (√k : ℂ) * (√k : ℂ) := by
      exact_mod_cast (Real.mul_self_sqrt hk0.le).symm
    simp only [antiholo, fderiv_term, haz, R₁, R₂, hZdef, map_mul, Complex.conj_ofReal]
    push_cast
    rw [hkk]
    ring
  have hdle : √k * d ≤ 2 * ℓ := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, Real.sq_sqrt hk0.le]; linarith
  have hdδ : d ≤ δ := by
    have h1 : d ≤ 2 * ℓ / √k := (le_div_iff₀ hs).2 (by linarith)
    have : 4 * ℓ / √k = 2 * (2 * ℓ / √k) := by ring
    linarith [show (0 : ℝ) ≤ 2 * ℓ / √k by positivity]
  have hc1 : ‖c.1‖ ≤ ‖c‖ := norm_fst_le c
  have hc2 : ‖c.2‖ ≤ ‖c‖ := norm_snd_le c
  have hZ : ‖Z‖ ≤ 4 * C ^ 3 * ℓ := by
    rw [hZdef, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    calc √k * ‖A.zeta p (y - p)‖ ≤ √k * (2 * C ^ 3 * d) :=
          mul_le_mul_of_nonneg_left ((A.zeta p).le_of_opNorm_le (hB.norm_zeta_le hp) _) hs.le
      _ = 2 * C ^ 3 * (√k * d) := by ring
      _ ≤ 2 * C ^ 3 * (2 * ℓ) := by gcongr
      _ = 4 * C ^ 3 * ℓ := by ring
  have hC3 : (1 : ℝ) ≤ C ^ 3 := one_le_pow₀ hC
  have hpoly : ‖c.1 + c.2 * Z‖ ≤ 5 * C ^ 3 * ℓ * ‖c‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have := mul_le_mul hc2 hZ (norm_nonneg _) (norm_nonneg c)
    have : ‖c.1‖ ≤ C ^ 3 * ℓ * ‖c‖ := hc1.trans (le_mul_of_one_le_left (norm_nonneg c)
      (one_le_mul_of_one_le_of_one_le hC3 hℓ))
    linarith
  have hbr : ‖c.2 - (c.1 + c.2 * Z) * (conj Z / 2)‖ ≤ 11 * C ^ 6 * ℓ ^ 2 * ‖c‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_div, Complex.norm_conj, Complex.norm_two]
    have h1 := mul_le_mul hpoly (div_le_div_of_nonneg_right hZ zero_le_two) (by positivity)
      (by positivity)
    have h2 : ‖c.2‖ ≤ C ^ 6 * ℓ ^ 2 * ‖c‖ := hc2.trans (le_mul_of_one_le_left (norm_nonneg c)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) (one_le_pow₀ hℓ)))
    nlinarith
  have hazle : ‖az‖ ≤ 4 * C ^ 7 * ℓ / √(√k) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [div_pow, Real.sq_sqrt hs.le, le_div_iff₀ hs]
    have h1 := mul_le_mul_of_nonneg_right (hB.holo_antiholo_zeta hp hy hdδ).1 hs.le
    have h2 : C ^ 7 * ℓ ≤ (C ^ 7 * ℓ) ^ 2 :=
      le_self_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) hℓ) two_ne_zero
    rw [← haz] at h1
    nlinarith [mul_le_mul_of_nonneg_left hdle (show 0 ≤ C ^ 7 by positivity)]
  have hR : ‖(R₁ + Complex.I * R₂) / 2‖ ≤
      5 * K₁ * ℓ ^ 2 * √k * (1 / √(√k) + Real.exp (-(c₀ * ℓ ^ 2))) := by
    rw [norm_div, Complex.norm_two, div_le_iff₀ two_pos]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    have hkd : k * d ^ 2 ≤ 4 * ℓ ^ 2 * (√k / √(√k)) := by
      refine hd.trans (le_mul_of_one_le_right (by positivity) ((one_le_div hss).2 ?_))
      exact (Real.sqrt_le_iff.2 ⟨hs.le, by nlinarith [Real.one_le_sqrt.2 hk]⟩)
    have := mul_le_mul_of_nonneg_left hkd (show 0 ≤ K₁ from zero_le_one.trans hK₁)
    have : 0 ≤ K₁ * √k * Real.exp (-(c₀ * ℓ ^ 2)) := by positivity
    have : K₁ * √k * Real.exp (-(c₀ * ℓ ^ 2)) ≤ ℓ ^ 2 * (K₁ * √k * Real.exp (-(c₀ * ℓ ^ 2))) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ hℓ)
    have e : 5 * K₁ * ℓ ^ 2 * √k * (1 / √(√k) + Real.exp (-(c₀ * ℓ ^ 2))) * 2 =
        10 * (K₁ * ℓ ^ 2 * (√k / √(√k))) + 10 * (ℓ ^ 2 * (K₁ * √k * Real.exp (-(c₀ * ℓ ^ 2)))) := by
      ring
    linarith [show 0 ≤ K₁ * ℓ ^ 2 * (√k / √(√k)) by positivity]
  have hex := (Real.exp_pos (-(c₀ * ℓ ^ 2))).le
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have e1 : ‖A.peak k ℓ p y‖ * √k * ‖c.2 - (c.1 + c.2 * Z) * (conj Z / 2)‖ * ‖az‖ ≤
      44 * C ^ 6 * C ^ 7 * (‖c‖ * ℓ ^ 3 * √k * (1 / √(√k))) := by
    calc _ ≤ 1 * √k * (11 * C ^ 6 * ℓ ^ 2 * ‖c‖) * (4 * C ^ 7 * ℓ / √(√k)) := by
          gcongr
          exact norm_peak_le k ℓ hk0.le p y
      _ = _ := by ring
  have e2 : ‖c.1 + c.2 * Z‖ * ‖(R₁ + Complex.I * R₂) / 2‖ ≤
      25 * C ^ 3 * K₁ * (‖c‖ * ℓ ^ 3 * √k * (1 / √(√k) + Real.exp (-(c₀ * ℓ ^ 2)))) :=
    (mul_le_mul hpoly hR (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have e3 : ‖c‖ * ℓ ^ 3 * √k * (1 / √(√k)) ≤
      ‖c‖ * ℓ ^ 3 * √k * (1 / √(√k) + Real.exp (-(c₀ * ℓ ^ 2))) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hex) (by positivity)
  have e4 : ‖c‖ * ℓ ^ 3 * √k * (1 / √(√k) + Real.exp (-(c₀ * ℓ ^ 2))) ≤
      ‖c‖ * ℓ ^ 4 * √k * (1 / √(√k) + Real.exp (-(c₀ * ℓ ^ 2))) := by
    gcongr
    norm_num
  have h67 : 0 ≤ C ^ 6 * C ^ 7 := by positivity
  have hK0 : 0 ≤ 25 * C ^ 3 * K₁ := by positivity
  have hT : 0 ≤ ‖c‖ * ℓ ^ 4 * √k * (1 / √(√k) + Real.exp (-(c₀ * ℓ ^ 2))) := by positivity
  calc _ ≤ (44 * C ^ 6 * C ^ 7) * (‖c‖ * ℓ ^ 4 * √k * (1 / √(√k) + Real.exp (-(c₀ * ℓ ^ 2)))) +
        (25 * C ^ 3 * K₁) * (‖c‖ * ℓ ^ 4 * √k * (1 / √(√k) + Real.exp (-(c₀ * ℓ ^ 2)))) :=
        add_le_add (e1.trans (mul_le_mul_of_nonneg_left (e3.trans e4) (by positivity)))
          (e2.trans (mul_le_mul_of_nonneg_left e4 hK0))
    _ ≤ _ := by nlinarith [mul_nonneg h67 hT]

/-- **The differential of a term near its centre**, where the cut-off is one. -/
theorem exists_fderiv_term_inner :
    ∃ K, 1 ≤ K ∧ ∀ k ℓ : ℝ, 1 ≤ k → 2 ≤ ℓ → 4 * ℓ / √k ≤ δ →
      ∀ p ∈ A.carrier, ∀ y ∈ A.carrier, k * ‖y - p‖ ^ 2 ≤ 1 → ∀ c : ℂ × ℂ,
        ‖A.zeta p (y - p) * (√k : ℂ)‖ ≤ K ∧ Real.exp (-K) ≤ ‖A.peak k ℓ p y‖ ∧
        ‖A.holo y (fderiv ℝ (A.term k ℓ p c) y) -
          c.2 * (√k : ℂ) * A.peak k ℓ p y * A.holo y (A.zeta p)‖ ≤
            K * √k * ‖c.1 + c.2 * ((√k : ℂ) * A.zeta p (y - p))‖ := by
  obtain ⟨K₁, c₀, hK₁, -, hP⟩ := hB.exists_fderiv_peak
  have hC := hB.one_le
  refine ⟨2 * C ^ 7 + 2 * C ^ 6 + K₁, by
    have : 0 ≤ 2 * C ^ 7 + 2 * C ^ 6 := by positivity
    linarith, ?_⟩
  intro k ℓ hk hℓ hδ p hp y hy hd c
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hs : 0 < √k := Real.sqrt_pos.2 hk0
  have hs1 : 1 ≤ √k := Real.one_le_sqrt.2 hk
  have hC0 : (0 : ℝ) ≤ C := zero_le_one.trans hC
  have hlt : k * ‖y - p‖ ^ 2 < ℓ ^ 2 := by nlinarith
  have hd4 : k * ‖y - p‖ ^ 2 ≤ 4 * ℓ ^ 2 := by nlinarith
  have hFy := A.isFrame hy
  obtain ⟨hF₁, hF₂⟩ := hB.frame_le y hy _ _ hFy
  have r₁ := (hP k ℓ hk (one_le_two.trans hℓ) hδ p hp y hy hd4 _ hFy.T_left hFy.a_left hF₁).2 hlt
  have r₂ := (hP k ℓ hk (one_le_two.trans hℓ) hδ p hp y hy hd4 _ hFy.T_right hFy.a_right hF₂).2 hlt
  set d := ‖y - p‖ with hddef
  have hsd : √k * d ≤ 1 := by
    refine (abs_le_of_sq_le_sq' ?_ zero_le_one).2
    rw [mul_pow, Real.sq_sqrt hk0.le]; linarith
  have hz := (A.zeta p).le_of_opNorm_le (hB.norm_zeta_le hp) (y - p)
  have hτ := (A.tau p).le_of_opNorm_le (hB.norm_tau_le hp) (y - p)
  rw [← hddef] at hz hτ
  have hsz : √k * ‖A.zeta p (y - p)‖ ≤ 2 * C ^ 3 := by
    calc √k * ‖A.zeta p (y - p)‖ ≤ √k * (2 * C ^ 3 * d) := mul_le_mul_of_nonneg_left hz hs.le
      _ = 2 * C ^ 3 * (√k * d) := mul_left_comm _ _ _
      _ ≤ 2 * C ^ 3 := mul_le_of_le_one_right (by positivity) hsd
  have h36 : 2 * C ^ 3 ≤ 2 * C ^ 6 := by gcongr; norm_num
  have h70 : 0 ≤ 2 * C ^ 7 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, mul_comm]
    linarith
  · have hcut : cutoff (k * d ^ 2 / ℓ ^ 2) = 1 :=
      cutoff_eq_one ((div_le_one (by positivity)).2 hlt.le)
    rw [peak, ← hddef, hcut, Complex.ofReal_one, mul_one, A.norm_gaussian, Real.exp_le_exp,
      neg_le_neg_iff]
    have hw : A.weight p y ≤ ((2 * C ^ 3 * d) ^ 2 + (C ^ 2 * d) ^ 2) / 4 := by
      simp only [weight]
      refine div_le_div_of_nonneg_right (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hz 2) ?_)
        (by norm_num)
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) hτ 2
    have h46 : C ^ 4 ≤ C ^ 6 := pow_le_pow_right₀ hC (by norm_num)
    calc k * A.weight p y ≤ (4 * C ^ 6 + C ^ 4) / 4 * (k * d ^ 2) := by
          refine (mul_le_mul_of_nonneg_left hw hk0.le).trans (le_of_eq ?_)
          ring
      _ ≤ (4 * C ^ 6 + C ^ 4) / 4 := mul_le_of_le_one_right (by positivity) hd
      _ ≤ _ := by linarith [pow_nonneg hC0 6]
  set Z := (√k : ℂ) * A.zeta p (y - p) with hZdef
  have hid : A.holo y (fderiv ℝ (A.term k ℓ p c) y) -
      c.2 * (√k : ℂ) * A.peak k ℓ p y * A.holo y (A.zeta p) =
      (c.1 + c.2 * Z) * ((fderiv ℝ (A.peak k ℓ p) y (A.frame₁ y) -
        Complex.I * fderiv ℝ (A.peak k ℓ p) y (A.frame₂ y)) / 2) := by
    simp only [holo, fderiv_term, hZdef]
    ring
  rw [hid, norm_mul, mul_comm ((2 * C ^ 7 + 2 * C ^ 6 + K₁) * √k)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hb : ∀ e, ‖e‖ ≤ C → ‖fderiv ℝ (A.peak k ℓ p) y e -
      A.peak k ℓ p y * (-((k / 2 : ℝ) : ℂ) * (conj (A.zeta p (y - p)) * A.zeta p e))‖ ≤
        K₁ * (k * d ^ 2) →
      ‖fderiv ℝ (A.peak k ℓ p) y e‖ ≤ (2 * C ^ 7 + K₁) * √k := by
    intro e he hr
    have hze : ‖A.zeta p e‖ ≤ 2 * C ^ 3 * C :=
      ((A.zeta p).le_of_opNorm_le (hB.norm_zeta_le hp) e).trans (by gcongr)
    have h1 : ‖A.peak k ℓ p y * (-((k / 2 : ℝ) : ℂ) * (conj (A.zeta p (y - p)) * A.zeta p e))‖ ≤
        2 * C ^ 7 * √k := by
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_conj,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ k / 2)]
      calc _ ≤ 1 * (k / 2 * (‖A.zeta p (y - p)‖ * (2 * C ^ 3 * C))) := by
            gcongr
            exact norm_peak_le k ℓ hk0.le p y
        _ = √k * ‖A.zeta p (y - p)‖ * (√k * (C ^ 3 * C)) := by
            linear_combination (-(‖A.zeta p (y - p)‖ * C ^ 3 * C)) * Real.mul_self_sqrt hk0.le
        _ ≤ 2 * C ^ 3 * (√k * (C ^ 3 * C)) := mul_le_mul_of_nonneg_right hsz (by positivity)
        _ = 2 * C ^ 7 * √k := by ring
    have h2 : K₁ * (k * d ^ 2) ≤ K₁ * √k :=
      mul_le_mul_of_nonneg_left (hd.trans hs1) (zero_le_one.trans hK₁)
    have := norm_le_norm_sub_add (fderiv ℝ (A.peak k ℓ p) y e)
      (A.peak k ℓ p y * (-((k / 2 : ℝ) : ℂ) * (conj (A.zeta p (y - p)) * A.zeta p e)))
    linarith
  rw [norm_div, Complex.norm_two, div_le_iff₀ two_pos]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  have := hb _ hF₁ r₁
  have := hb _ hF₂ r₂
  have : 0 ≤ C ^ 6 * √k := by positivity
  linarith

end Bounds

end ContactOpenBook.Ambient
