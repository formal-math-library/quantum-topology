/-
Radial maps of the plane.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Radial maps of the plane

An increasing profile of the distance from the origin gives a map of the punctured plane along the
rays, whose Jacobian is the product of the slope of the profile and the stretch across the rays.
One profile opens the origin to the unit disc and fixes all points at some larger distance, another
squeezes the plane into a disc and fixes a smaller one.

## Main definitions

* `Canon.rayStretch`: the map along the rays.

## Main results

* `Canon.det_fderiv_rayStretch`: its Jacobian.
* `Canon.exists_openingProfile`, `Canon.exists_squeezingProfile`: the two profiles.
-/

noncomputable section

open Set Filter Complex
open scoped ContDiff Topology

namespace Canon

/-- The map along the rays that takes the distance `r` to `φ r`. -/
def rayStretch (φ : ℝ → ℝ) (z : ℂ) : ℂ := (φ ‖z‖ / ‖z‖) • z

variable {φ : ℝ → ℝ}

/-- A radial map takes the distance `r` to `φ r`. -/
theorem norm_rayStretch {z : ℂ} (hz : z ≠ 0) (h : 0 ≤ φ ‖z‖) : ‖rayStretch φ z‖ = φ ‖z‖ := by
  rw [rayStretch, norm_smul, Real.norm_of_nonneg (div_nonneg h (norm_nonneg z)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)]

/-- Where the profile is the identity so is the map. -/
theorem rayStretch_eq_self {z : ℂ} (h : φ ‖z‖ = ‖z‖) : rayStretch φ z = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [rayStretch]
  · rw [rayStretch, h, div_self (norm_ne_zero_iff.2 hz), one_smul]

/-- A radial map is smooth off the origin. -/
theorem contDiffAt_rayStretch (hφ : ContDiff ℝ ∞ φ) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (rayStretch φ) z :=
  ((hφ.contDiffAt.comp z (contDiffAt_norm ℝ hz)).div (contDiffAt_norm ℝ hz)
    (norm_ne_zero_iff.2 hz)).smul contDiffAt_id

/-- An injective nonnegative profile gives an injective map. -/
theorem injOn_rayStretch {s : Set ℂ} (h0 : 0 ∉ s) (hpos : ∀ z ∈ s, 0 < φ ‖z‖)
    (hinj : InjOn φ ((fun z => ‖z‖) '' s)) : InjOn (rayStretch φ) s := by
  intro z hz w hw h
  have hz0 : z ≠ 0 := fun e => h0 (e ▸ hz)
  have hw0 : w ≠ 0 := fun e => h0 (e ▸ hw)
  have hn : ‖z‖ = ‖w‖ := by
    refine hinj ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ ?_
    rw [← norm_rayStretch hz0 (hpos z hz).le, ← norm_rayStretch hw0 (hpos w hw).le, h]
  rw [rayStretch, rayStretch, ← hn] at h
  exact smul_right_injective ℂ (div_pos (hpos z hz) (norm_pos_iff.2 hz0)).ne' h

/-- Every positive value of the profile is taken on every ray. -/
theorem exists_rayStretch_eq {y : ℂ} (hy : y ≠ 0) {r : ℝ} (hr : 0 < r) (h : φ r = ‖y‖) :
    ∃ z : ℂ, ‖z‖ = r ∧ rayStretch φ z = y := by
  have hy' : (0 : ℝ) < ‖y‖ := norm_pos_iff.2 hy
  have hn : ‖(r / ‖y‖) • y‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy'.ne']
  refine ⟨(r / ‖y‖) • y, hn, ?_⟩
  rw [rayStretch, hn, h, smul_smul, div_mul_div_cancel₀ hr.ne', div_self hy'.ne', one_smul]

/-- The Jacobian of a radial map. -/
theorem det_fderiv_rayStretch {φ' : ℝ} {z : ℂ} (hz : z ≠ 0) (hφ : HasDerivAt φ φ' ‖z‖) :
    (fderiv ℝ (rayStretch φ) z).det = φ' * (φ ‖z‖ / ‖z‖) := by
  set r := ‖z‖ with hr
  have hr0 : r ≠ 0 := norm_ne_zero_iff.2 hz
  have hsq : r ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [hr, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hn : HasFDerivAt (fun w : ℂ => ‖w‖) (fderiv ℝ (fun w : ℂ => ‖w‖) z) z :=
    ((contDiffAt_norm ℝ hz).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasFDerivAt
  set N := fderiv ℝ (fun w : ℂ => ‖w‖) z
  have hval : ∀ h : ℂ, N h * r = h.re * z.re + h.im * z.im := fun h => by
    have h2 : HasFDerivAt (fun w : ℂ => ‖w‖ * ‖w‖) (2 • innerSL ℝ z) z := by
      simpa [← sq] using (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    have h3 := congrArg (fun T : ℂ →L[ℝ] ℝ => T h) ((hn.mul hn).unique h2)
    simp at h3
    nlinarith
  have hq : HasDerivAt (fun s => φ s / s) ((φ' * r - φ r) / r ^ 2) r :=
    (hφ.div (hasDerivAt_id' r) hr0).congr_deriv (by ring)
  have hR : HasFDerivAt (rayStretch φ)
      ((φ r / r) • ContinuousLinearMap.id ℝ ℂ + (((φ' * r - φ r) / r ^ 2) • N).smulRight z) z :=
    (HasDerivAt.comp_hasFDerivAt (h₂ := fun s => φ s / s) z hq hn).smul (hasFDerivAt_id z)
  rw [hR.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
    Matrix.det_fin_two]
  have h1 : N 1 = z.re / r := by
    rw [eq_div_iff hr0]
    simpa using hval 1
  have hI : N I = z.im / r := by
    rw [eq_div_iff hr0]
    simpa using hval I
  obtain ⟨c, hc⟩ : ∃ c, c = (φ' * r - φ r) / r ^ 2 := ⟨_, rfl⟩
  rw [← hc]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI, h1, hI]
  rw [hc]
  field_simp
  linear_combination (φ' * r - φ r) * φ r * r ^ 2 * (-hsq)

/-- **Opening a point.**  An increasing profile from `1` that is the identity from `b` on. -/
theorem exists_openingProfile {b : ℝ} (hb : 1 < b) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ r, 0 ≤ r → 0 < deriv φ r) ∧ φ 0 = 1 ∧
      ∀ r, b ≤ r → φ r = r := by
  set m := (1 + b) / 2 with hm
  set a := (m - 1) / m with ha
  have hm1 : 1 < m := by rw [hm]; linarith
  have ha0 : 0 < a := div_pos (by linarith) (by linarith)
  set s : ℝ → ℝ := fun r => Real.smoothTransition ((r - m) / (b - m))
  have hbm : 0 < b - m := by rw [hm]; linarith
  refine ⟨fun r => 1 + a * r + s r * (r - 1 - a * r), ?_, fun r hr => ?_, ?_, fun r hr => ?_⟩
  · have : ContDiff ℝ ∞ s :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
    exact (contDiff_const.add (contDiff_const.mul contDiff_id)).add
      (this.mul ((contDiff_id.sub contDiff_const).sub (contDiff_const.mul contDiff_id)))
  · set x := (r - m) / (b - m)
    have hs : HasDerivAt s (deriv Real.smoothTransition x * (1 / (b - m))) r :=
      HasDerivAt.comp r (h₂ := Real.smoothTransition)
        ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt
        (((hasDerivAt_id' r).sub_const m).div_const (b - m))
    have h : HasDerivAt (fun r => 1 + a * r + s r * (r - 1 - a * r))
        (a + (deriv Real.smoothTransition x * (1 / (b - m)) * (r - 1 - a * r) +
          s r * (1 - a))) r := by
      refine ((((hasDerivAt_id' r).const_mul a).const_add 1).add
        (hs.mul (((hasDerivAt_id' r).sub_const 1).sub
          ((hasDerivAt_id' r).const_mul a)))).congr_deriv ?_
      simp
    rw [h.deriv]
    have h0 := Real.smoothTransition.nonneg x
    have h1 := Real.smoothTransition.le_one x
    have hd : 0 ≤ deriv Real.smoothTransition x := Real.smoothTransition.monotone.deriv_nonneg
    have ha1 : a < 1 := by
      rw [ha, div_lt_one (by linarith)]
      linarith
    rcases le_or_gt m r with hmr | hmr
    · have : 0 ≤ r - 1 - a * r := by
        have : a * m = m - 1 := div_mul_cancel₀ _ (by linarith)
        nlinarith
      have : 0 ≤ deriv Real.smoothTransition x * (1 / (b - m)) * (r - 1 - a * r) := by positivity
      have : 0 ≤ s r * (1 - a) := mul_nonneg h0 (by linarith)
      linarith
    · have hx : x < 0 := div_neg_of_neg_of_pos (by linarith) hbm
      have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      rw [hev.deriv_eq, deriv_const]
      have : s r = 0 := Real.smoothTransition.zero_of_nonpos hx.le
      rw [this]
      linarith
  · have : s 0 = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hbm.le)
    simp [this]
  · have : s r = 1 := Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hbm]; linarith)
    simp [this]

/-- **Squeezing the plane.**  An increasing profile below `P`, coming as close to it as one
likes, that is the identity up to `a`. -/
theorem exists_squeezingProfile {a P : ℝ} (haP : a < P) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ r, 0 < deriv φ r) ∧ (∀ r, φ r < P) ∧
      (∀ r, r ≤ a → φ r = r) ∧ Tendsto φ atTop (𝓝 P) := by
  set m := (a + P) / 2 with hm
  have hma : 0 < m - a := by rw [hm]; linarith
  have hPm : 0 < P - m := by rw [hm]; linarith
  set k : ℝ → ℝ := fun r => P - (P - m) * Real.exp (-(r - a))
  set s : ℝ → ℝ := fun r => Real.smoothTransition ((r - a) / (m - a))
  have hk : ∀ r, HasDerivAt k ((P - m) * Real.exp (-(r - a))) r := fun r => by
    have h1 : HasDerivAt (fun r => Real.exp (-(r - a))) (-Real.exp (-(r - a))) r := by
      simpa using ((hasDerivAt_id r).sub_const a).neg.exp
    exact ((h1.const_mul (P - m)).const_sub P).congr_deriv (by ring)
  refine ⟨fun r => r + s r * (k r - r), ?_, fun r => ?_, fun r => ?_, fun r hr => ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ k :=
      contDiff_const.sub (contDiff_const.mul ((contDiff_id.sub contDiff_const).neg.exp))
    have h2 : ContDiff ℝ ∞ s :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
    exact contDiff_id.add (h2.mul (h1.sub contDiff_id))
  · set x := (r - a) / (m - a)
    have hs : HasDerivAt s (deriv Real.smoothTransition x * (1 / (m - a))) r :=
      HasDerivAt.comp r (h₂ := Real.smoothTransition)
        ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt
        (((hasDerivAt_id' r).sub_const a).div_const (m - a))
    have h : HasDerivAt (fun r => r + s r * (k r - r))
        (1 + (deriv Real.smoothTransition x * (1 / (m - a)) * (k r - r) +
          s r * ((P - m) * Real.exp (-(r - a)) - 1))) r := by
      refine ((hasDerivAt_id' r).add (hs.mul ((hk r).sub (hasDerivAt_id' r)))).congr_deriv ?_
      simp
    rw [h.deriv]
    have h0 := Real.smoothTransition.nonneg x
    have h1 := Real.smoothTransition.le_one x
    have hd : 0 ≤ deriv Real.smoothTransition x := Real.smoothTransition.monotone.deriv_nonneg
    have hke : 0 < (P - m) * Real.exp (-(r - a)) := mul_pos hPm (Real.exp_pos _)
    have hconv : 0 < 1 + s r * ((P - m) * Real.exp (-(r - a)) - 1) := by
      rcases h1.lt_or_eq with h1 | h1
      · nlinarith [mul_nonneg h0 hke.le]
      · simp only [s, x] at h1 ⊢
        rw [h1]
        linarith
    have hterm : 0 ≤ deriv Real.smoothTransition x * (1 / (m - a)) * (k r - r) := by
      rcases lt_or_ge r a with hr | hr
      · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds (show x < 0 from div_neg_of_neg_of_pos (by linarith) hma)]
            with y hy
          exact Real.smoothTransition.zero_of_nonpos hy.le
        simp [hev.deriv_eq]
      rcases lt_or_ge m r with hr' | hr'
      · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds (show 1 < x by rw [lt_div_iff₀ hma]; linarith)] with y hy
          exact Real.smoothTransition.one_of_one_le hy.le
        simp [hev.deriv_eq]
      · have he : Real.exp (-(r - a)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        have : r ≤ k r := by
          show r ≤ P - (P - m) * Real.exp (-(r - a))
          nlinarith
        positivity
    linarith
  · have h0 := Real.smoothTransition.nonneg ((r - a) / (m - a))
    have hk' : k r < P := sub_lt_self _ (mul_pos hPm (Real.exp_pos _))
    rcases le_or_gt m r with hr | hr
    · have : s r = 1 := Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hma]; linarith)
      simp only [this]
      linarith
    · have h1 := Real.smoothTransition.le_one ((r - a) / (m - a))
      show r + s r * (k r - r) < P
      have : r < P := by linarith
      rcases h1.lt_or_eq with h1 | h1
      · nlinarith
      · simp only [s, h1]
        linarith
  · have : s r = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hma.le)
    simp [this]
  · have h1 : Tendsto k atTop (𝓝 P) := by
      have h2 : Tendsto (fun r : ℝ => Real.exp (-(r - a))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_atTop_add_const_right _ (-a) tendsto_id)
      simpa [k] using (h2.const_mul (P - m)).const_sub P
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop m] with r hr
    have : s r = 1 := Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hma]; linarith)
    simp [this]

end Canon

end
