/-
The energy of functions on a wide strip behind its walls.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripIntegrals
import Canon.Lemmas.FloerAnalysis.SquareStrip.WideStrip

/-!
# The energy behind walls

The operator on a wide strip has walls in the layers off `[0, 1] × ℝ`. Along a wall the integral of
`m |a|²`, cut off by a function `φ`, is bounded by the product of `a` with the value of the operator
and by the integral of `|a|²` where `φ` is not constant. The same is true for the operator with the
other sign of the time.

## Main result

* `FloerAnalysis.IsStripTest.setIntegral_mass_le`: **the energy behind walls.**
-/

open Complex MeasureTheory Set
open scoped BoundedContinuousFunction ComplexConjugate ContDiff

noncomputable section

namespace FloerAnalysis

variable {α β : ℝ}

/-- The energy of one component. -/
private theorem setIntegral_wall_le (hαβ : α ≤ β) {a : ℂ → ℂ} (ha : ContDiff ℝ ∞ a)
    (hac : HasCompactSupport a) (ha0 : ∀ t, (a ⟨α, t⟩).im = 0) (ha1 : ∀ t, (a ⟨β, t⟩).im = 0)
    {m c : ℂ → ℝ} (hm : Continuous m) (hc : Continuous c) {τ : ℝ} (hτ : |τ| ≤ 1) {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hα : ∀ t, 0 ≤ φ ⟨α, t⟩) (hβ : ∀ t, φ ⟨β, t⟩ ≤ 0) :
    ∫ z in {z : ℂ | z.re ∈ Icc α β}, φ z * m z * ‖a z‖ ^ 2 ≤
      ∫ z in {z : ℂ | z.re ∈ Icc α β}, (|φ z| * (‖a z‖ * ‖τ * fderiv ℝ a z I - I * fderiv ℝ a z 1 +
        I * (m z * conj (a z) - 2 * c z * (a z).im)‖ + |c z| * ‖a z‖ ^ 2) +
          (|fderiv ℝ φ z 1| + |fderiv ℝ φ z I|) / 2 * ‖a z‖ ^ 2) := by
  set f : ℂ → ℂ := fun z => τ * fderiv ℝ a z I - I * fderiv ℝ a z 1 +
    I * (m z * conj (a z) - 2 * c z * (a z).im) with hf
  have hd (v : ℂ) : Continuous fun z => fderiv ℝ a z v :=
    (ha.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφd (v : ℂ) : Continuous fun z => fderiv ℝ φ z v :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hac' := ha.continuous
  have hφc := hφ.continuous
  have hfc : Continuous f := by fun_prop
  -- functions whose derivatives are integrated
  let G (w : ℂ) (z : ℂ) : ℝ := φ z * (w * a z ^ 2).re
  have hG (w : ℂ) : ContDiff ℝ 1 (G w) :=
    hφ.mul (reCLM.contDiff.comp (contDiff_const.mul ((ha.of_le (by simp)).pow 2)))
  have hGc (w : ℂ) : HasCompactSupport (G w) :=
    hac.mono fun z hz hz' => hz (by simp [G, hz'])
  have hGd (w v z : ℂ) : fderiv ℝ (G w) z v =
      fderiv ℝ φ z v * (w * a z ^ 2).re + φ z * (2 * (w * a z * fderiv ℝ a z v)).re := by
    have h1 := (ha.differentiable (by simp) z).hasFDerivAt
    have h2 := (hφ.differentiable one_ne_zero z).hasFDerivAt
    have h3 : HasFDerivAt (G w) _ z :=
      h2.mul (reCLM.hasFDerivAt.comp z ((h1.pow 2).const_mul w))
    rw [h3.fderiv]
    simp
    ring
  have hp (z : ℂ) : φ z * m z * ‖a z‖ ^ 2 ≤ |φ z| * (‖a z‖ * ‖f z‖ + |c z| * ‖a z‖ ^ 2) +
      (|fderiv ℝ φ z 1| + |fderiv ℝ φ z I|) / 2 * ‖a z‖ ^ 2 +
        (1 / 2 * fderiv ℝ (G 1) z 1 + 1 / 2 * fderiv ℝ (G (I * τ)) z I) := by
    have h1 : φ z * m z * ‖a z‖ ^ 2 = -(φ z * (I * a z * f z).re) +
        φ z * c z * (2 * ((a z).re * (a z).im)) - 1 / 2 * (fderiv ℝ φ z 1 * (1 * a z ^ 2).re) -
          1 / 2 * (fderiv ℝ φ z I * (I * τ * a z ^ 2).re) +
            (1 / 2 * fderiv ℝ (G 1) z 1 + 1 / 2 * fderiv ℝ (G (I * τ)) z I) := by
      rw [hGd, hGd, ← normSq_eq_norm_sq, normSq_apply, hf]
      simp [sq]
      ring
    have h2 : -(φ z * (I * a z * f z).re) ≤ |φ z| * (‖a z‖ * ‖f z‖) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans_eq ?_) (abs_nonneg _)
      simp
    have h3 : φ z * c z * (2 * ((a z).re * (a z).im)) ≤ |φ z| * (|c z| * ‖a z‖ ^ 2) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, mul_assoc]
      gcongr
      rw [← normSq_eq_norm_sq, normSq_apply, abs_le]
      constructor <;> nlinarith [sq_nonneg ((a z).re + (a z).im), sq_nonneg ((a z).re - (a z).im)]
    have h4 : -(fderiv ℝ φ z 1 * (1 * a z ^ 2).re) ≤ |fderiv ℝ φ z 1| * ‖a z‖ ^ 2 := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans_eq ?_) (abs_nonneg _)
      simp
    have h5 : -(fderiv ℝ φ z I * (I * τ * a z ^ 2).re) ≤ |fderiv ℝ φ z I| * ‖a z‖ ^ 2 := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans ?_) (abs_nonneg _)
      simp only [norm_mul, norm_I, one_mul, norm_pow, norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (sq_nonneg _) hτ
    linarith
  have hi {F : ℂ → ℝ} (hF : Continuous F) (hF0 : ∀ z, a z = 0 → F z = 0) :
      IntegrableOn F {z : ℂ | z.re ∈ Icc α β} :=
    (hF.integrable_of_hasCompactSupport (hac.mono fun z hz hz' => hz (hF0 z hz'))).integrableOn
  have hi' (w v : ℂ) : IntegrableOn (fun z => fderiv ℝ (G w) z v) {z : ℂ | z.re ∈ Icc α β} :=
    ((((hG w).continuous_fderiv one_ne_zero).clm_apply continuous_const
      ).integrable_of_hasCompactSupport ((hGc w).fderiv_apply ℝ v)).integrableOn
  have h1 := integral_mono (hi (by fun_prop) fun z hz => by simp [hz])
    ((hi (by fun_prop) fun z hz => by simp [hz]).add
      (((hi' 1 1).const_mul (1 / 2)).add ((hi' (I * τ) I).const_mul (1 / 2)))) hp
  rw [integral_add' (hi (by fun_prop) fun z hz => by simp [hz])
    (((hi' 1 1).const_mul (1 / 2)).add ((hi' (I * τ) I).const_mul (1 / 2))),
    integral_add' ((hi' 1 1).const_mul (1 / 2)) ((hi' (I * τ) I).const_mul (1 / 2)),
    integral_const_mul, integral_const_mul, setIntegral_fderiv_I (hG _) (hGc _)] at h1
  have h2 : ∫ t : ℝ, (G 1 ⟨β, t⟩ - G 1 ⟨α, t⟩) ≤ 0 := integral_nonpos fun t => by
    have h3 : (1 * a ⟨α, t⟩ ^ 2).re = (a ⟨α, t⟩).re ^ 2 := by simp [sq, ha0]
    have h4 : (1 * a ⟨β, t⟩ ^ 2).re = (a ⟨β, t⟩).re ^ 2 := by simp [sq, ha1]
    exact sub_nonpos.2 ((mul_nonpos_of_nonpos_of_nonneg (hβ t) (h4 ▸ sq_nonneg _)).trans
      (mul_nonneg (hα t) (h3 ▸ sq_nonneg _)))
  rw [← setIntegral_fderiv_one hαβ (hG 1) (hGc 1)] at h2
  linarith

variable {d : ℕ} {a : ℂ → EuclideanSpace ℂ (Fin d)}

/-- **The energy behind walls**, for both directions of the time `τ = 1` and `τ = -1`. The cut-off
`φ` is positive behind the left edge of `[0, 1] × ℝ` and negative behind the right edge, as is the
coefficient `m` of the walls. -/
theorem IsStripTest.setIntegral_mass_le (h : IsStripTest α β a) (hαβ : α ≤ β)
    (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d))
    (m c : Fin d → ℝ × ℝ →ᵇ ℝ) (j : Fin d) {τ : ℝ} (hτ : |τ| ≤ 1) {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (h0 : ∀ z : ℂ, z.re ∈ Icc 0 1 → φ z = 0) (hα : ∀ t, 0 ≤ φ ⟨α, t⟩)
    (hβ : ∀ t, φ ⟨β, t⟩ ≤ 0) :
    ∫ z in {z : ℂ | z.re ∈ Icc α β}, φ z * m j (z.re, z.im) * ‖a z j‖ ^ 2 ≤
      ∫ z in {z : ℂ | z.re ∈ Icc α β}, (|φ z| * (‖a z j‖ *
        ‖(τ • fderiv ℝ a z I - I • fderiv ℝ a z 1 + wideField S m c z (a z)) j‖ +
          |c j (z.re, z.im)| * ‖a z j‖ ^ 2) +
            (|fderiv ℝ φ z 1| + |fderiv ℝ φ z I|) / 2 * ‖a z j‖ ^ 2) := by
  have h1 (z v : ℂ) : fderiv ℝ (fun z => a z j) z v = fderiv ℝ a z v j :=
    congr($((((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).restrictScalars
      ℝ).hasFDerivAt.comp z (h.contDiff.differentiable (by simp) z).hasFDerivAt).fderiv) v)
  have h2 : Continuous fun z : ℂ => (z.re, z.im) := by fun_prop
  refine (setIntegral_wall_le hαβ (a := fun z => a z j)
    (((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).restrictScalars
      ℝ).contDiff.comp h.contDiff) (h.hasCompactSupport.mono fun z hz hz' => hz (by simp [hz']))
    (fun t => conj_eq_iff_im.1 congr($(h.left t) j))
    (fun t => conj_eq_iff_im.1 congr($(h.right t) j))
    ((m j).continuous.comp h2) ((c j).continuous.comp h2) hτ hφ hα hβ).trans_eq
      (integral_congr_ae (.of_forall fun z => ?_))
  by_cases hz : z.re ∈ Icc 0 1
  · simp only [h0 z hz, abs_zero, zero_mul]
  · have h3 : wideField S m c z (a z) j =
        I * (m j (z.re, z.im) * conj (a z j) - 2 * c j (z.re, z.im) * (a z j).im) := by
      rw [wideField, indicator_of_notMem (by exact hz), zero_add]
      rfl
    simp only [h1, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, real_smul, smul_eq_mul, h3,
      Function.comp_apply]

end FloerAnalysis
