import Canon.Geometry.Manifold.StringLink.Borromean
import Canon.Geometry.Manifold.StringLink.Borromean.Sanity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Real.Pi.Bounds

open Metric Set ContDiff Real

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

noncomputable section

namespace HT.Witnesses.Geometry.Manifold.StringLink.Borromean

local notation "ρ" => Real.smoothTransition

theorem deriv_nonneg_of_monotone {f : ℝ → ℝ} (hf : Monotone f) (x : ℝ) : 0 ≤ deriv f x := by
  by_cases h : DifferentiableAt ℝ f x
  · refine ge_of_tendsto h.hasDerivAt.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact smul_nonneg (inv_nonneg.2 (le_of_lt ht))
      (sub_nonneg.2 (hf (by linarith [show (0 : ℝ) < t from ht])))
  · rw [deriv_zero_of_not_differentiableAt h]

/-- The elliptic angle as a function of the parameter: `arctan (s/5)` for `s ≤ -1/25`,
`arctan (s/5) + 2π` for `s ≥ 1/25`. -/
def psi (s : ℝ) : ℝ := arctan (s / 5) + 2 * π * ρ (25 / 2 * s + 1 / 2)

/-- The blending weight: `0` on the line (`φ ≤ -β`, `φ ≥ 2π + β`), `1` on the ring. -/
def Lam (φ : ℝ) : ℝ := ρ (50 * φ + 1 / 2) * ρ (50 * (2 * π - φ) + 1 / 2)

/-- A bump, positive exactly on `(-β, β)`, `β = 1/100`. -/
def bump (φ : ℝ) : ℝ := ρ (100 * φ + 1) * ρ (1 - 100 * φ)

/-- The `X`-coordinate: `+bump/4` on the first window, `-bump/4` on the second. -/
def Xf (φ : ℝ) : ℝ := (bump φ - bump (φ - 2 * π)) / 4

/-- The polar radius. -/
def Rf (φ : ℝ) : ℝ := 1 + (1 - Lam φ) * (5 / cos φ - 1)

theorem ρ_mem (x : ℝ) : 0 ≤ ρ x ∧ ρ x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩

theorem Lam_mem (φ : ℝ) : 0 ≤ Lam φ ∧ Lam φ ≤ 1 := by
  obtain ⟨a0, a1⟩ := ρ_mem (50 * φ + 1 / 2)
  obtain ⟨b0, b1⟩ := ρ_mem (50 * (2 * π - φ) + 1 / 2)
  exact ⟨mul_nonneg a0 b0, mul_le_one₀ a1 b0 b1⟩

theorem Lam_eq_zero_of_le {φ : ℝ} (h : φ ≤ -(1 / 100)) : Lam φ = 0 := by
  rw [Lam, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem Lam_eq_zero_of_ge {φ : ℝ} (h : 2 * π + 1 / 100 ≤ φ) : Lam φ = 0 := by
  rw [Lam, Real.smoothTransition.zero_of_nonpos (x := 50 * (2 * π - φ) + 1 / 2) (by linarith),
    mul_zero]

theorem Lam_eq_one {φ : ℝ} (h1 : 1 / 100 ≤ φ) (h2 : φ ≤ 2 * π - 1 / 100) : Lam φ = 1 := by
  rw [Lam, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (x := 50 * (2 * π - φ) + 1 / 2) (by linarith), mul_one]

theorem bump_eq_zero_of_le {φ : ℝ} (h : φ ≤ -(1 / 100)) : bump φ = 0 := by
  rw [bump, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem bump_eq_zero_of_ge {φ : ℝ} (h : 1 / 100 ≤ φ) : bump φ = 0 := by
  rw [bump, Real.smoothTransition.zero_of_nonpos (x := 1 - 100 * φ) (by linarith), mul_zero]

theorem bump_pos {φ : ℝ} (h1 : -(1 / 100) < φ) (h2 : φ < 1 / 100) : 0 < bump φ :=
  mul_pos (Real.smoothTransition.pos_of_pos (by linarith))
    (Real.smoothTransition.pos_of_pos (by linarith))

theorem bump_mem (φ : ℝ) : 0 ≤ bump φ ∧ bump φ ≤ 1 := by
  obtain ⟨a0, a1⟩ := ρ_mem (100 * φ + 1)
  obtain ⟨b0, b1⟩ := ρ_mem (1 - 100 * φ)
  exact ⟨mul_nonneg a0 b0, mul_le_one₀ a1 b0 b1⟩

theorem Xf_eq_zero {φ : ℝ} (h1 : 1 / 100 ≤ φ) (h2 : φ ≤ 2 * π - 1 / 100) : Xf φ = 0 := by
  rw [Xf, bump_eq_zero_of_ge h1, bump_eq_zero_of_le (by linarith)]; simp

theorem Xf_eq_zero_of_le {φ : ℝ} (h : φ ≤ -(1 / 100)) : Xf φ = 0 := by
  rw [Xf, bump_eq_zero_of_le h, bump_eq_zero_of_le (by linarith [pi_pos])]; simp

theorem Xf_eq_zero_of_ge {φ : ℝ} (h : 2 * π + 1 / 100 ≤ φ) : Xf φ = 0 := by
  rw [Xf, bump_eq_zero_of_ge (by linarith [pi_pos]), bump_eq_zero_of_ge (by linarith)]; simp

theorem abs_Xf_le (φ : ℝ) : |Xf φ| ≤ 1 / 4 := by
  obtain ⟨a0, a1⟩ := bump_mem φ
  obtain ⟨b0, b1⟩ := bump_mem (φ - 2 * π)
  rw [Xf, abs_le]; constructor <;> linarith

theorem Rf_eq_one {φ : ℝ} (h : Lam φ = 1) : Rf φ = 1 := by simp [Rf, h]

theorem Rf_eq_line {φ : ℝ} (h : Lam φ = 0) : Rf φ = 5 / cos φ := by simp [Rf, h]

theorem one_le_Rf {φ : ℝ} (hc : 0 < cos φ) : 1 ≤ Rf φ ∧ Rf φ ≤ 5 / cos φ := by
  obtain ⟨l0, l1⟩ := Lam_mem φ
  have h5 : 5 ≤ 5 / cos φ := by
    rw [le_div_iff₀ hc]; nlinarith [cos_le_one φ]
  unfold Rf; constructor <;> nlinarith

theorem psi_bounds (s : ℝ) : -(π / 2) < psi s ∧ psi s < 5 * π / 2 := by
  obtain ⟨a0, a1⟩ := ρ_mem (25 / 2 * s + 1 / 2)
  have := neg_pi_div_two_lt_arctan (s / 5)
  have := arctan_lt_pi_div_two (s / 5)
  unfold psi; constructor <;> nlinarith [pi_pos]

theorem psi_eq_left {s : ℝ} (h : s ≤ -(1 / 25)) : psi s = arctan (s / 5) := by
  rw [psi, Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

theorem psi_eq_right {s : ℝ} (h : 1 / 25 ≤ s) : psi s = arctan (s / 5) + 2 * π := by
  rw [psi, Real.smoothTransition.one_of_one_le (by linarith)]; ring

theorem psi_strictMono : StrictMono psi := by
  refine StrictMono.add_monotone (arctan_strictMono.comp fun a b h => by linarith) ?_
  intro a b h
  have := Real.smoothTransition.monotone (show 25 / 2 * a + 1 / 2 ≤ 25 / 2 * b + 1 / 2 by linarith)
  nlinarith [pi_pos]

theorem psi_contDiff : ContDiff ℝ ∞ psi := by
  unfold psi
  refine (Real.contDiff_arctan.comp (contDiff_id.div_const _)).add
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp ?_))
  exact (contDiff_const.mul contDiff_id).add contDiff_const

theorem hasDerivAt_psi (s : ℝ) : HasDerivAt psi
    (1 / (1 + (s / 5) ^ 2) * (1 / 5) +
      2 * π * (deriv ρ (25 / 2 * s + 1 / 2) * (25 / 2))) s := by
  have h1 := (Real.hasDerivAt_arctan (s / 5)).comp s ((hasDerivAt_id s).div_const 5)
  have hρ : HasDerivAt ρ (deriv ρ (25 / 2 * s + 1 / 2)) (25 / 2 * s + 1 / 2) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt
  have h2 := hρ.comp s (((hasDerivAt_id s).const_mul (25 / 2)).add_const (1 / 2))
  have h3 := h2.const_mul (2 * π)
  convert h1.add h3 using 1
  all_goals first | rfl | (funext x; simp [psi]) | ring | (simp; ring)

theorem deriv_psi_pos (s : ℝ) : 0 < deriv psi s := by
  rw [(hasDerivAt_psi s).deriv]
  have := deriv_nonneg_of_monotone Real.smoothTransition.monotone (25 / 2 * s + 1 / 2)
  have : 0 < 1 / (1 + (s / 5) ^ 2) := by positivity
  nlinarith [pi_pos]

theorem cos_pos_of_window {φ : ℝ} (h1 : -(π / 2) < φ) (h2 : φ < 5 * π / 2)
    (h : φ < 1 / 100 ∨ 2 * π - 1 / 100 < φ) : 0 < cos φ := by
  have := pi_gt_three
  rcases h with h | h
  · exact cos_pos_of_mem_Ioo ⟨h1, by linarith⟩
  · rw [← cos_sub_two_pi]; exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

theorem Lam_contDiff : ContDiff ℝ ∞ Lam := by
  unfold Lam
  exact (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add
    contDiff_const)).mul (Real.smoothTransition.contDiff.comp ((contDiff_const.mul
    (contDiff_const.sub contDiff_id)).add contDiff_const))

theorem bump_contDiff : ContDiff ℝ ∞ bump := by
  unfold bump
  exact (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add
    contDiff_const)).mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub
    (contDiff_const.mul contDiff_id)))

theorem Xf_contDiff : ContDiff ℝ ∞ Xf := by
  unfold Xf
  exact (bump_contDiff.sub (bump_contDiff.comp (contDiff_id.sub contDiff_const))).div_const _

theorem Rf_contDiffAt {φ : ℝ} (h1 : -(π / 2) < φ) (h2 : φ < 5 * π / 2) :
    ContDiffAt ℝ ∞ Rf φ := by
  have := pi_gt_three
  by_cases hc : cos φ ≠ 0
  · unfold Rf
    exact contDiffAt_const.add ((contDiffAt_const.sub Lam_contDiff.contDiffAt).mul
      ((contDiffAt_const.div Real.contDiff_cos.contDiffAt hc).sub contDiffAt_const))
  · have hlo : ¬ φ < π / 2 := fun h => hc (cos_pos_of_mem_Ioo ⟨h1, h⟩).ne'
    have hhi : ¬ 3 * π / 2 < φ := fun h => hc (by
      rw [← cos_sub_two_pi]; exact (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne')
    push_neg at hlo hhi
    have hU : Ioo 1 (2 * π - 1) ∈ nhds φ := Ioo_mem_nhds (by linarith) (by linarith)
    refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hU] with x hx
    rw [Rf, Lam_eq_one (by linarith [hx.1]) (by linarith [hx.2])]
    ring

/-- The radius along the curve. -/
def Rt (s : ℝ) : ℝ := Rf (psi s)

/-- The `X`-coordinate along the curve. -/
def Xt (s : ℝ) : ℝ := Xf (psi s)

/-- The `Y`-coordinate along the curve. -/
def Yt (s : ℝ) : ℝ := 2 * (Rt s * cos (psi s))

/-- The `Z`-coordinate along the curve. -/
def Zt (s : ℝ) : ℝ := Rt s * sin (psi s)

theorem Rt_contDiff : ContDiff ℝ ∞ Rt :=
  contDiff_iff_contDiffAt.2 fun s =>
    (Rf_contDiffAt (psi_bounds s).1 (psi_bounds s).2).comp s psi_contDiff.contDiffAt

theorem Xt_contDiff : ContDiff ℝ ∞ Xt := Xf_contDiff.comp psi_contDiff

theorem Yt_contDiff : ContDiff ℝ ∞ Yt :=
  contDiff_const.mul (Rt_contDiff.mul (Real.contDiff_cos.comp psi_contDiff))

theorem Zt_contDiff : ContDiff ℝ ∞ Zt :=
  Rt_contDiff.mul (Real.contDiff_sin.comp psi_contDiff)

theorem one_le_Rt (s : ℝ) : 1 ≤ Rt s := by
  obtain ⟨h1, h2⟩ := psi_bounds s
  unfold Rt
  by_cases h : 1 / 100 ≤ psi s ∧ psi s ≤ 2 * π - 1 / 100
  · rw [Rf_eq_one (Lam_eq_one h.1 h.2)]
  · rw [not_and_or, not_le, not_le] at h
    exact (one_le_Rf (cos_pos_of_window h1 h2 h)).1

theorem cross_eq (s : ℝ) :
    Yt s * deriv Zt s - Zt s * deriv Yt s = 2 * Rt s ^ 2 * deriv psi s := by
  have hR : HasDerivAt Rt (deriv Rt s) s :=
    (Rt_contDiff.differentiable (by simp) s).hasDerivAt
  have hψ : HasDerivAt psi (deriv psi s) s :=
    (psi_contDiff.differentiable (by simp) s).hasDerivAt
  have hY := (hR.mul hψ.cos).const_mul 2
  have hZ := hR.mul hψ.sin
  rw [show deriv Yt s = _ from hY.deriv, show deriv Zt s = _ from hZ.deriv, Yt, Zt]
  linear_combination (2 * Rt s ^ 2 * deriv psi s) * sin_sq_add_cos_sq (psi s)

theorem deriv_YZ_ne (s : ℝ) : deriv Yt s ^ 2 + deriv Zt s ^ 2 ≠ 0 := by
  intro h
  have hY : deriv Yt s = 0 := by nlinarith [sq_nonneg (deriv Yt s), sq_nonneg (deriv Zt s)]
  have hZ : deriv Zt s = 0 := by nlinarith [sq_nonneg (deriv Yt s), sq_nonneg (deriv Zt s)]
  have := cross_eq s
  rw [hY, hZ] at this
  have h1 := one_le_Rt s
  have h2 := deriv_psi_pos s
  have h3 : 0 < 2 * Rt s ^ 2 * deriv psi s := mul_pos (by nlinarith) h2
  linarith

theorem angle_sep {φ : ℝ} (h1 : -(π / 2) < φ) (h2 : φ < π / 2)
    (hR : Rf φ = Rf (φ + 2 * π)) (hX : Xf φ = Xf (φ + 2 * π)) : False := by
  have := pi_gt_three
  rcases le_or_gt φ (-(1 / 100)) with h | h
  · rw [Rf_eq_line (Lam_eq_zero_of_le h), Rf_eq_one (Lam_eq_one (by linarith)
      (by linarith))] at hR
    have hc := cos_pos_of_mem_Ioo ⟨h1, h2⟩
    have : 5 ≤ 5 / cos φ := by rw [le_div_iff₀ hc]; nlinarith [cos_le_one φ]
    linarith
  rcases lt_or_ge φ (1 / 100) with h' | h'
  · rw [Xf, Xf, bump_eq_zero_of_le (φ := φ - 2 * π) (by linarith),
      bump_eq_zero_of_ge (φ := φ + 2 * π) (by linarith),
      show φ + 2 * π - 2 * π = φ by ring] at hX
    have := bump_pos (by linarith) h'
    linarith
  · rw [Rf_eq_one (Lam_eq_one h' (by linarith)), Rf_eq_line (Lam_eq_zero_of_ge (by linarith)),
      cos_add_two_pi] at hR
    have hc := cos_pos_of_mem_Ioo ⟨h1, h2⟩
    have : 5 ≤ 5 / cos φ := by rw [le_div_iff₀ hc]; nlinarith [cos_le_one φ]
    linarith

theorem polar_inj {s t : ℝ} (hX : Xt s = Xt t) (hY : Yt s = Yt t) (hZ : Zt s = Zt t) :
    s = t := by
  have hr1 := one_le_Rt s
  have hr2 := one_le_Rt t
  unfold Yt at hY; unfold Zt at hZ
  have hc : Rt s * cos (psi s) = Rt t * cos (psi t) := by linarith
  have hRR : Rt s = Rt t := by
    have h : (Rt s * cos (psi s)) ^ 2 = (Rt t * cos (psi t)) ^ 2 := by rw [hc]
    have h' : (Rt s * sin (psi s)) ^ 2 = (Rt t * sin (psi t)) ^ 2 := by rw [hZ]
    have e1 := sin_sq_add_cos_sq (psi s)
    have e2 := sin_sq_add_cos_sq (psi t)
    have : Rt s ^ 2 = Rt t ^ 2 := by nlinarith
    nlinarith
  have hcos : cos (psi s) = cos (psi t) := by
    rw [hRR] at hc; exact mul_left_cancel₀ (by linarith) hc
  have hsin : sin (psi s) = sin (psi t) := by
    rw [hRR] at hZ; exact mul_left_cancel₀ (by linarith) hZ
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos hsin)
  obtain ⟨a1, a2⟩ := psi_bounds s
  obtain ⟨b1, b2⟩ := psi_bounds t
  have := pi_pos
  have hk1 : (k : ℝ) < 2 := by nlinarith
  have hk2 : (-2 : ℝ) < k := by nlinarith
  have hk1' : k < 2 := by exact_mod_cast hk1
  have hk2' : -2 < k := by exact_mod_cast hk2
  interval_cases k
  · exfalso
    simp only [Int.cast_neg, Int.cast_one] at hk
    refine angle_sep (φ := psi s) (by linarith) (by linarith) ?_ ?_
    · rw [show psi s + 2 * π = psi t by linarith]; exact hRR
    · rw [show psi s + 2 * π = psi t by linarith]; exact hX
  · simp only [Int.cast_zero, mul_zero] at hk
    exact psi_strictMono.injective (by linarith)
  · exfalso
    simp only [Int.cast_one] at hk
    refine angle_sep (φ := psi t) (by linarith) (by linarith) ?_ ?_
    · rw [show psi t + 2 * π = psi s by linarith]; exact hRR.symm
    · rw [show psi t + 2 * π = psi s by linarith]; exact hX.symm

/-- The framed embedding `x ↦ c (x₀)` of `ℝ¹` in `ℝ³`, framed by `(v, w)`, when `c` is an
injective smooth curve and `c', v, w` are linearly independent everywhere. -/
def curveFramed1 (S : Set (𝔼 1)) (hS : UniqueDiffOn ℝ S) (c v w : ℝ → 𝔼 3)
    (hc : ContDiff ℝ ∞ c) (hv : ContDiff ℝ ∞ v)
    (hw : ContDiff ℝ ∞ w) (hinj : Function.Injective c)
    (hind : ∀ t a b d : ℝ, a • deriv c t + b • v t + d • w t = 0 → a = 0 ∧ b = 0 ∧ d = 0) :
    FramedEmbedding S 3 where
  toFun x := c (x.1 0)
  frame x := (EuclideanSpace.proj (0 : Fin (3 - 1))).smulRight (v (x.1 0)) +
    (EuclideanSpace.proj (1 : Fin (3 - 1))).smulRight (w (x.1 0))
  contDiffOn_toFun := by
    refine (hc.comp (EuclideanSpace.proj (0 : Fin 1)).contDiff).contDiffOn.congr fun y hy => ?_
    exact Subtype.val_injective.extend_apply (fun x : S => c (x.1 0)) 0 ⟨y, hy⟩
  contDiffOn_frame := by
    refine (ContDiff.add ((contDiff_const (c := (EuclideanSpace.proj (0 : Fin (3 - 1)) :
      𝔼 (3 - 1) →L[ℝ] ℝ))).smulRight (hv.comp (EuclideanSpace.proj (0 : Fin 1)).contDiff))
      ((contDiff_const (c := (EuclideanSpace.proj (1 : Fin (3 - 1)) :
      𝔼 (3 - 1) →L[ℝ] ℝ))).smulRight (hw.comp
      (EuclideanSpace.proj (0 : Fin 1)).contDiff))).contDiffOn.congr fun y hy => ?_
    exact Subtype.val_injective.extend_apply (fun x : S =>
      (EuclideanSpace.proj (0 : Fin (3 - 1))).smulRight (v (x.1 0)) +
      (EuclideanSpace.proj (1 : Fin (3 - 1))).smulRight (w (x.1 0))) 0 ⟨y, hy⟩
  injective x y h := by
    have h0 : x.1 0 = y.1 0 := hinj h
    refine Subtype.ext ?_
    ext k; fin_cases k; exact h0
  bijective x := by
    have heq : EqOn (Function.extend Subtype.val (fun x : S => c (x.1 0)) 0)
        (c ∘ (EuclideanSpace.proj (0 : Fin 1) : 𝔼 1 →L[ℝ] ℝ)) S := fun y hy =>
      Subtype.val_injective.extend_apply (fun x : S => c (x.1 0)) 0 ⟨y, hy⟩
    have hd : HasFDerivAt (c ∘ (EuclideanSpace.proj (0 : Fin 1) : 𝔼 1 →L[ℝ] ℝ))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv c (x.1 0))).comp
          (EuclideanSpace.proj (0 : Fin 1) : 𝔼 1 →L[ℝ] ℝ)) x.1 := by
      have hl : HasFDerivAt (EuclideanSpace.proj (0 : Fin 1) : 𝔼 1 →L[ℝ] ℝ)
          (EuclideanSpace.proj (0 : Fin 1) : 𝔼 1 →L[ℝ] ℝ) x.1 :=
        ContinuousLinearMap.hasFDerivAt _
      exact ((hc.differentiable (by simp) _).hasDerivAt.hasFDerivAt).comp x.1 hl
    rw [fderivWithin_congr' heq x.2, hd.hasFDerivWithinAt.fderivWithin (hS x.1 x.2)]
    have hinj' : Function.Injective (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (deriv c (x.1 0))).comp (EuclideanSpace.proj (0 : Fin 1) : 𝔼 1 →L[ℝ] ℝ)).coprod
        ((EuclideanSpace.proj (0 : Fin (3 - 1))).smulRight (v (x.1 0)) +
        (EuclideanSpace.proj (1 : Fin (3 - 1))).smulRight (w (x.1 0)))) := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      have h' := hind (x.1 0) (a 0 - a' 0) (b 0 - b' 0) (b 1 - b' 1) (by
        simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.one_apply] at h
        try simp at h
        rw [← sub_eq_zero.2 h]
        first | module | (simp only [sub_smul]; abel))
      obtain ⟨h1, h2, h3⟩ := h'
      refine Prod.ext ?_ ?_
      · ext k; fin_cases k; simpa [sub_eq_zero] using h1
      · ext k; fin_cases k
        · simpa [sub_eq_zero] using h2
        · simpa [sub_eq_zero] using h3
    refine ⟨hinj', ?_⟩
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj'
    simp [Module.finrank_prod]

/-- The same, for `S ⊆ ℝᵖ` with `p = 1` (the components of `B(1,1,1)₃` have `p = dims 1 1 1 i`). -/
def curveFramed (p : ℕ) (hp : p = 1) (S : Set (𝔼 p)) (hS : UniqueDiffOn ℝ S) (c v w : ℝ → 𝔼 3)
    (hc : ContDiff ℝ ∞ c)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (hinj : Function.Injective c)
    (hind : ∀ t a b d : ℝ, a • deriv c t + b • v t + d • w t = 0 → a = 0 ∧ b = 0 ∧ d = 0) :
    FramedEmbedding S 3 := by
  subst hp; exact curveFramed1 S hS c v w hc hv hw hinj hind

theorem curveFramed_toFun (p : ℕ) (hp : p = 1) (S : Set (𝔼 p)) (hS : UniqueDiffOn ℝ S)
    (c v w : ℝ → 𝔼 3) (hc hv hw hinj hind) (x : S) :
    (curveFramed p hp S hS c v w hc hv hw hinj hind).toFun x = c (∑ k, x.1 k) := by
  subst hp; simp [curveFramed, curveFramed1]

theorem curveFramed_frame_eq (p : ℕ) (hp : p = 1) (S : Set (𝔼 p)) (hS : UniqueDiffOn ℝ S)
    (c v w : ℝ → 𝔼 3) (hc hv hw hinj hind) (x y : S) (h1 : v (∑ k, x.1 k) = v (∑ k, y.1 k))
    (h2 : w (∑ k, x.1 k) = w (∑ k, y.1 k)) :
    (curveFramed p hp S hS c v w hc hv hw hinj hind).frame x =
      (curveFramed p hp S hS c v w hc hv hw hinj hind).frame y := by
  subst hp; simp only [Fin.sum_univ_one] at h1 h2; simp [curveFramed, curveFramed1, h1, h2]

theorem curveFramed_frame_apply (p : ℕ) (hp : p = 1) (S : Set (𝔼 p)) (hS : UniqueDiffOn ℝ S)
    (c v w : ℝ → 𝔼 3) (hc hv hw hinj hind) (x : S) (b : 𝔼 (3 - p)) :
    (curveFramed p hp S hS c v w hc hv hw hinj hind).frame x b =
      b ⟨0, by omega⟩ • v (∑ k, x.1 k) + b ⟨1, by omega⟩ • w (∑ k, x.1 k) := by
  subst hp; simp [curveFramed, curveFramed1]

theorem abs_sum_eq_norm (p : ℕ) (hp : p = 1) (x : 𝔼 p) : |∑ k, x k| = ‖x‖ := by
  subst hp; simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

theorem arctan_tenth : 1 / 100 < arctan (1 / 10) := by
  have hs : sin (1 / 100) ≤ 1 / 100 := sin_le (by norm_num)
  have hc : 1 - (1 / 100 : ℝ) ^ 2 / 2 ≤ cos (1 / 100) := one_sub_sq_div_two_le_cos
  have := pi_gt_three
  have ht : tan (1 / 100) < 1 / 10 := by
    rw [tan_eq_sin_div_cos, div_lt_iff₀ (by nlinarith)]; nlinarith
  calc (1 / 100 : ℝ) = arctan (tan (1 / 100)) := (arctan_tan (by linarith) (by linarith)).symm
    _ < arctan (1 / 10) := arctan_strictMono ht

theorem line_of_arctan {s : ℝ} (hψ : Lam (psi s) = 0) (hX : Xf (psi s) = 0)
    (hc : cos (psi s) = cos (arctan (s / 5))) (hsn : sin (psi s) = sin (arctan (s / 5))) :
    Xt s = 0 ∧ Yt s = 10 ∧ Zt s = s := by
  have hpos := cos_arctan_pos (s / 5)
  have htan := tan_arctan (s / 5)
  rw [tan_eq_sin_div_cos] at htan
  refine ⟨hX, ?_, ?_⟩
  · rw [Yt, Rt, Rf_eq_line hψ, hc]; field_simp; ring
  · rw [Zt, Rt, Rf_eq_line hψ, hc, hsn]
    calc 5 / cos (arctan (s / 5)) * sin (arctan (s / 5))
        = 5 * (sin (arctan (s / 5)) / cos (arctan (s / 5))) := by ring
      _ = s := by rw [htan]; ring

theorem line_region {s : ℝ} (hs : 1 / 2 ≤ |s|) : Xt s = 0 ∧ Yt s = 10 ∧ Zt s = s := by
  have h10 := arctan_tenth
  have := pi_gt_three
  rcases le_abs'.1 hs with h | h
  · have hp := psi_eq_left (s := s) (by linarith)
    have ha : arctan (s / 5) ≤ arctan (-(1 / 10)) := arctan_strictMono.monotone (by linarith)
    rw [arctan_neg] at ha
    exact line_of_arctan (by rw [hp]; exact Lam_eq_zero_of_le (by linarith))
      (by rw [hp]; exact Xf_eq_zero_of_le (by linarith)) (by rw [hp]) (by rw [hp])
  · have hp := psi_eq_right (s := s) (by linarith)
    have ha : arctan (1 / 10) ≤ arctan (s / 5) := arctan_strictMono.monotone (by linarith)
    exact line_of_arctan (by rw [hp]; exact Lam_eq_zero_of_ge (by linarith))
      (by rw [hp]; exact Xf_eq_zero_of_ge (by linarith)) (by rw [hp, cos_add_two_pi])
      (by rw [hp, sin_add_two_pi])

theorem deriv_line {s : ℝ} (hs : 1 / 2 < |s|) : deriv Yt s = 0 ∧ deriv Zt s = 1 := by
  have hU : {x : ℝ | 1 / 2 < |x|} ∈ nhds s :=
    (isOpen_lt continuous_const continuous_abs).mem_nhds hs
  constructor
  · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (10 : ℝ)) ?_]
    · simp
    · filter_upwards [hU] with x hx; exact (line_region (le_of_lt hx)).2.1
  · rw [Filter.EventuallyEq.deriv_eq (f := fun x => x) ?_]
    · simp
    · filter_upwards [hU] with x hx; exact (line_region (le_of_lt hx)).2.2

/-- The standard basis vector `eₖ` of `ℝ³`. -/
abbrev e (k : Fin 3) : 𝔼 3 := EuclideanSpace.single k 1

theorem comb_apply (i : Fin 3) (A B C : ℝ) :
    (A • e i + B • e (i + 1) + C • e (i + 2)) i = A ∧
    (A • e i + B • e (i + 1) + C • e (i + 2)) (i + 1) = B ∧
    (A • e i + B • e (i + 1) + C • e (i + 2)) (i + 2) = C := by
  fin_cases i <;> simp [e] <;> decide

theorem comb_inj {i : Fin 3} {A B C A' B' C' : ℝ}
    (h : A • e i + B • e (i + 1) + C • e (i + 2) = A' • e i + B' • e (i + 1) + C' • e (i + 2)) :
    A = A' ∧ B = B' ∧ C = C' := by
  obtain ⟨a1, a2, a3⟩ := comb_apply i A B C
  obtain ⟨b1, b2, b3⟩ := comb_apply i A' B' C'
  rw [h] at a1 a2 a3
  exact ⟨a1.symm.trans b1, a2.symm.trans b2, a3.symm.trans b3⟩

/-- The `i`-th long Borromean ring, in the coordinates `(xᵢ, xᵢ₊₁, xᵢ₊₂)`. -/
def curve (i : Fin 3) (s : ℝ) : 𝔼 3 := Xt s • e i + Yt s • e (i + 1) + Zt s • e (i + 2)

theorem psi_ge (s : ℝ) : arctan (s / 5) ≤ psi s := by
  have := (ρ_mem (25 / 2 * s + 1 / 2)).1
  unfold psi; nlinarith [pi_pos]

theorem psi_le (s : ℝ) : psi s ≤ arctan (s / 5) + 2 * π := by
  have := (ρ_mem (25 / 2 * s + 1 / 2)).2
  unfold psi; nlinarith [pi_pos]

theorem arctan_small : arctan (1 / 125) < 1 / 100 := by
  have h0 : 0 ≤ arctan (1 / 125) := by
    rw [← arctan_zero]; exact arctan_strictMono.monotone (by norm_num)
  have := le_tan h0 (arctan_lt_pi_div_two _)
  rw [tan_arctan] at this; linarith

/-- The weight of the rotating normal: `0` on the far line (`φ ≤ -1/20`, `φ ≥ 2π + 1/20`), `1`
for `-1/40 ≤ φ ≤ 2π + 1/40`. -/
def Mu (φ : ℝ) : ℝ := ρ (40 * φ + 2) * ρ (40 * (2 * π - φ) + 2)

/-- The weight of the ring normal: `0` for `φ ≤ 1/50`, `φ ≥ 2π - 1/50`, `1` for
`3/25 ≤ φ ≤ 2π - 3/25`. -/
def Kf (φ : ℝ) : ℝ := ρ (10 * φ - 1 / 5) * ρ (10 * (2 * π - φ) - 1 / 5)

/-- The `Y`-coordinate of the normal: `1` on the far line, `cos φ` on the ring. -/
def nYf (φ : ℝ) : ℝ := (1 - Mu φ) + Mu φ * (2 - Kf φ) * cos φ

/-- The `Z`-coordinate of the normal: `0` on the far line, `sin φ` on the ring. -/
def nZf (φ : ℝ) : ℝ := Mu φ * sin φ

theorem Mu_mem (φ : ℝ) : 0 ≤ Mu φ ∧ Mu φ ≤ 1 := by
  obtain ⟨a0, a1⟩ := ρ_mem (40 * φ + 2)
  obtain ⟨b0, b1⟩ := ρ_mem (40 * (2 * π - φ) + 2)
  exact ⟨mul_nonneg a0 b0, mul_le_one₀ a1 b0 b1⟩

theorem Kf_mem (φ : ℝ) : 0 ≤ Kf φ ∧ Kf φ ≤ 1 := by
  obtain ⟨a0, a1⟩ := ρ_mem (10 * φ - 1 / 5)
  obtain ⟨b0, b1⟩ := ρ_mem (10 * (2 * π - φ) - 1 / 5)
  exact ⟨mul_nonneg a0 b0, mul_le_one₀ a1 b0 b1⟩

theorem Mu_eq_zero {φ : ℝ} (h : φ ≤ -(1 / 20) ∨ 2 * π + 1 / 20 ≤ φ) : Mu φ = 0 := by
  rcases h with h | h
  · rw [Mu, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [Mu, Real.smoothTransition.zero_of_nonpos (x := 40 * (2 * π - φ) + 2) (by linarith),
      mul_zero]

theorem Mu_eq_one {φ : ℝ} (h1 : -(1 / 40) ≤ φ) (h2 : φ ≤ 2 * π + 1 / 40) : Mu φ = 1 := by
  rw [Mu, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (x := 40 * (2 * π - φ) + 2) (by linarith), mul_one]

theorem Kf_eq_zero {φ : ℝ} (h : φ ≤ 1 / 50 ∨ 2 * π - 1 / 50 ≤ φ) : Kf φ = 0 := by
  rcases h with h | h
  · rw [Kf, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [Kf, Real.smoothTransition.zero_of_nonpos (x := 10 * (2 * π - φ) - 1 / 5) (by linarith),
      mul_zero]

theorem Kf_eq_one {φ : ℝ} (h1 : 3 / 25 ≤ φ) (h2 : φ ≤ 2 * π - 3 / 25) : Kf φ = 1 := by
  rw [Kf, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (x := 10 * (2 * π - φ) - 1 / 5) (by linarith), mul_one]

theorem Mu_contDiff : ContDiff ℝ ∞ Mu := by
  unfold Mu
  exact (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add
    contDiff_const)).mul (Real.smoothTransition.contDiff.comp ((contDiff_const.mul
    (contDiff_const.sub contDiff_id)).add contDiff_const))

theorem Kf_contDiff : ContDiff ℝ ∞ Kf := by
  unfold Kf
  exact (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
    contDiff_const)).mul (Real.smoothTransition.contDiff.comp ((contDiff_const.mul
    (contDiff_const.sub contDiff_id)).sub contDiff_const))

theorem nYf_contDiff : ContDiff ℝ ∞ nYf := by
  unfold nYf
  exact (contDiff_const.sub Mu_contDiff).add
    ((Mu_contDiff.mul (contDiff_const.sub Kf_contDiff)).mul Real.contDiff_cos)

theorem nZf_contDiff : ContDiff ℝ ∞ nZf := Mu_contDiff.mul Real.contDiff_sin

/-- Its second normal vector `(0, nY, nZ)`: the constant `eᵢ₊₁` on the far line, the standard
normal `(0, cos φ, sin φ)` on the ring (outside the tube), transverse throughout. -/
def nvec (i : Fin 3) (s : ℝ) : 𝔼 3 := (0 : ℝ) • e i + nYf (psi s) • e (i + 1) +
  nZf (psi s) • e (i + 2)

theorem curve_contDiff (i : Fin 3) : ContDiff ℝ ∞ (curve i) :=
  ((Xt_contDiff.smul contDiff_const).add (Yt_contDiff.smul contDiff_const)).add
    (Zt_contDiff.smul contDiff_const)

theorem nvec_contDiff (i : Fin 3) : ContDiff ℝ ∞ (nvec i) := by
  have h1 : ContDiff ℝ ∞ fun s => nYf (psi s) := nYf_contDiff.comp psi_contDiff
  have h2 : ContDiff ℝ ∞ fun s => nZf (psi s) := nZf_contDiff.comp psi_contDiff
  unfold nvec
  fun_prop

theorem line_left {s : ℝ} (h : psi s ≤ -(1 / 100)) : s ≤ -(1 / 25) := by
  have := arctan_small; have := psi_ge s
  by_contra hs; push Not at hs
  have : arctan (-(1 / 125)) < arctan (s / 5) := arctan_strictMono (by linarith)
  rw [arctan_neg] at this; linarith

theorem line_right {s : ℝ} (h : 2 * π + 1 / 100 ≤ psi s) : 1 / 25 ≤ s := by
  have := arctan_small; have := psi_le s
  by_contra hs; push Not at hs
  have : arctan (s / 5) < arctan (1 / 125) := arctan_strictMono (by linarith)
  linarith

theorem line_coords {s : ℝ} (h : psi s ≤ -(1 / 100) ∨ 2 * π + 1 / 100 ≤ psi s) :
    Xt s = 0 ∧ Yt s = 10 ∧ Zt s = s := by
  rcases h with h | h
  · have hp := psi_eq_left (line_left h)
    exact line_of_arctan (Lam_eq_zero_of_le h) (Xf_eq_zero_of_le h) (by rw [hp]) (by rw [hp])
  · have hp := psi_eq_right (line_right h)
    exact line_of_arctan (Lam_eq_zero_of_ge h) (Xf_eq_zero_of_ge h)
      (by rw [hp, cos_add_two_pi]) (by rw [hp, sin_add_two_pi])

theorem deriv_Zt_line {s : ℝ} (h : psi s < -(1 / 100) ∨ 2 * π + 1 / 100 < psi s) :
    deriv Zt s = 1 := by
  have hU : {t | psi t < -(1 / 100) ∨ 2 * π + 1 / 100 < psi t} ∈ nhds s :=
    ((isOpen_lt psi_contDiff.continuous continuous_const).union
      (isOpen_lt continuous_const psi_contDiff.continuous)).mem_nhds h
  rw [Filter.EventuallyEq.deriv_eq (f := fun x => x) ?_]
  · simp
  · filter_upwards [hU] with t ht
    exact (line_coords (ht.imp le_of_lt le_of_lt)).2.2

theorem deriv_Zt_ring {s : ℝ} (h1 : 1 / 100 < psi s) (h2 : psi s < 2 * π - 1 / 100) :
    deriv Zt s = cos (psi s) * deriv psi s := by
  have hU : {t | 1 / 100 < psi t ∧ psi t < 2 * π - 1 / 100} ∈ nhds s :=
    ((isOpen_lt continuous_const psi_contDiff.continuous).inter
      (isOpen_lt psi_contDiff.continuous continuous_const)).mem_nhds ⟨h1, h2⟩
  have hψ : HasDerivAt psi (deriv psi s) s :=
    (psi_contDiff.differentiable (by simp) s).hasDerivAt
  rw [Filter.EventuallyEq.deriv_eq (f := fun t => sin (psi t)) ?_]
  · exact hψ.sin.deriv
  · filter_upwards [hU] with t ht
    rw [Zt, Rt, Rf_eq_one (Lam_eq_one ht.1.le ht.2.le), one_mul]

/-- The normal `(nY, nZ)` is transverse to the tangent `(Y', Z')` of the curve. -/
theorem cross_normal (s : ℝ) : deriv Yt s * nZf (psi s) - deriv Zt s * nYf (psi s) < 0 := by
  have hc := cross_eq s
  have hR := one_le_Rt s
  have hp := deriv_psi_pos s
  have pi3 := pi_gt_three
  have e1 : Yt s = 2 * (Rt s * cos (psi s)) := rfl
  have e2 : Zt s = Rt s * sin (psi s) := rfl
  set φ := psi s with hφ
  obtain ⟨m0, m1⟩ := Mu_mem φ
  obtain ⟨k0, k1⟩ := Kf_mem φ
  have hkey : deriv Yt s * sin φ - 2 * deriv Zt s * cos φ = -(2 * Rt s * deriv psi s) := by
    have : Rt s * (deriv Yt s * sin φ - 2 * deriv Zt s * cos φ) =
        Rt s * (-(2 * Rt s * deriv psi s)) := by
      linear_combination -hc + deriv Zt s * e1 - deriv Yt s * e2
    exact mul_left_cancel₀ (by linarith) this
  have hD : deriv Yt s * nZf φ - deriv Zt s * nYf φ = -(2 * Mu φ * Rt s * deriv psi s) -
      (1 - Mu φ) * deriv Zt s + Mu φ * Kf φ * cos φ * deriv Zt s := by
    unfold nYf nZf; linear_combination Mu φ * hkey
  rw [hD]
  by_cases hK : Kf φ = 0
  · rw [hK]
    by_cases hM : Mu φ = 1
    · rw [hM]; nlinarith
    · have hline : φ < -(1 / 100) ∨ 2 * π + 1 / 100 < φ := by
        by_contra hn; push Not at hn
        exact hM (Mu_eq_one (by linarith [hn.1]) (by linarith [hn.2]))
      rw [deriv_Zt_line hline]
      have hM' : Mu φ < 1 := lt_of_le_of_ne m1 hM
      have : 0 ≤ Mu φ * Rt s * deriv psi s := by positivity
      nlinarith
  · have hring : 1 / 100 < φ ∧ φ < 2 * π - 1 / 100 := by
      by_contra hn; rw [not_and_or, not_lt, not_lt] at hn
      exact hK (Kf_eq_zero (hn.imp (fun h => by linarith) (fun h => by linarith)))
    rw [deriv_Zt_ring hring.1 hring.2, Mu_eq_one (by linarith) (by linarith),
      show Rt s = 1 from Rf_eq_one (Lam_eq_one hring.1.le hring.2.le)]
    have h1 : Kf φ * cos φ ^ 2 ≤ 1 := by nlinarith [cos_sq_le_one φ, sq_nonneg (cos φ)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hp.le]

theorem curve_injective (i : Fin 3) : Function.Injective (curve i) := fun s t h => by
  obtain ⟨h1, h2, h3⟩ := comb_inj h
  exact polar_inj h1 h2 h3

theorem deriv_curve (i : Fin 3) (s : ℝ) :
    deriv (curve i) s = deriv Xt s • e i + deriv Yt s • e (i + 1) + deriv Zt s • e (i + 2) := by
  have hX := (Xt_contDiff.differentiable (by simp) s).hasDerivAt
  have hY := (Yt_contDiff.differentiable (by simp) s).hasDerivAt
  have hZ := (Zt_contDiff.differentiable (by simp) s).hasDerivAt
  exact (((hX.smul_const (e i)).add (hY.smul_const (e (i + 1)))).add
    (hZ.smul_const (e (i + 2)))).deriv

theorem curve_indep (i : Fin 3) (t a b d : ℝ)
    (h : a • deriv (curve i) t + b • e i + d • nvec i t = 0) : a = 0 ∧ b = 0 ∧ d = 0 := by
  rw [deriv_curve, nvec] at h
  have h' : (a * deriv Xt t + b) • e i + (a * deriv Yt t + d * nYf (psi t)) • e (i + 1) +
      (a * deriv Zt t + d * nZf (psi t)) • e (i + 2) = (0 : ℝ) • e i + (0 : ℝ) • e (i + 1) +
      (0 : ℝ) • e (i + 2) := by
    rw [zero_smul, zero_smul, zero_smul, add_zero, add_zero, ← h]; module
  obtain ⟨h1, h2, h3⟩ := comb_inj h'
  have hne := (cross_normal t).ne
  have ha : a = 0 := by
    have : a * (deriv Yt t * nZf (psi t) - deriv Zt t * nYf (psi t)) = 0 := by
      linear_combination nZf (psi t) * h2 - nYf (psi t) * h3
    exact (mul_eq_zero.1 this).resolve_right hne
  subst ha
  have hd : d = 0 := by
    have : d * (deriv Yt t * nZf (psi t) - deriv Zt t * nYf (psi t)) = 0 := by
      linear_combination deriv Yt t * h3 - deriv Zt t * h2
    exact (mul_eq_zero.1 this).resolve_right hne
  subst hd
  exact ⟨rfl, by linarith, rfl⟩

theorem dims_eq_one (i : Fin 3) : BorromeanRings.dims 1 1 1 i = 1 := by
  fin_cases i <;> rfl

/-- The `i`-th component of the long Borromean rings, framed by `(eᵢ, nvec)`. -/
def compFramed (i : Fin 3) :
    FramedEmbedding (univ : Set (𝔼 (BorromeanRings.dims 1 1 1 i))) (1 + 1 + 1) :=
  curveFramed _ (dims_eq_one i) univ uniqueDiffOn_univ (curve i) (fun _ => e i) (nvec i)
    (curve_contDiff i)
    contDiff_const (nvec_contDiff i) (curve_injective i) (curve_indep i)

theorem compFramed_toFun (i : Fin 3) (x : (univ : Set (𝔼 (BorromeanRings.dims 1 1 1 i)))) :
    (compFramed i).toFun x = curve i (∑ k, x.1 k) :=
  curveFramed_toFun _ _ _ _ _ _ _ _ _ _ _ _ x

/-- The arc `t ↦ (10 - 8t) eᵢ₊₁`. -/
private def arc (i : Fin 3) : C(unitInterval, 𝔼 3) :=
  ⟨fun t => (10 - 8 * (t : ℝ)) • EuclideanSpace.single (i + 1) (1 : ℝ), by fun_prop⟩

private theorem arc_succ (i : Fin 3) (t : unitInterval) :
    arc i t (i + 1) = 10 - 8 * (t : ℝ) := by
  simp [arc]

private theorem arc_apply_ne (i : Fin 3) (t : unitInterval) {k : Fin 3} (hk : k ≠ i + 1) :
    arc i t k = 0 := by
  simp [arc, hk]

private theorem arc_coord (i : Fin 3) (t : unitInterval) :
    2 ≤ arc i t (i + 1) ∧ arc i t (i + 2) = 0 ∧ arc i t i = 0 :=
  ⟨by rw [arc_succ]; linarith [t.2.2],
    arc_apply_ne i t ((by decide : ∀ i : Fin 3, i + 2 ≠ i + 1) i),
    arc_apply_ne i t ((by decide : ∀ i : Fin 3, i ≠ i + 1) i)⟩

private theorem abs_coord_sub_le (P Q : 𝔼 3) (k : Fin 3) : |P k - Q k| ≤ dist P Q := by
  rw [dist_eq_norm]
  simpa using PiLp.norm_apply_le (P - Q) k

private theorem dist_le_of_coord {P Q R : 𝔼 3}
    (h : ∀ k, (P k - Q k) ^ 2 ≤ (P k - R k) ^ 2) : dist P Q ≤ dist P R := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => by
    rw [Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]; exact h k)

/-- The placement `(x, y, z) ↦ (x, y, z)` of `ℝ¹ × ℝ¹ × ℝ¹` in `ℝ³`. -/
private def placeEquiv : BorromeanRings.Ambient 1 1 1 ≃ₗ[ℝ] 𝔼 3 where
  toFun Q := !₂[Q.1 0, Q.2.1 0, Q.2.2 0]
  invFun P := (EuclideanSpace.single 0 (P 0), EuclideanSpace.single 0 (P 1),
    EuclideanSpace.single 0 (P 2))
  map_add' Q Q' := by ext k; fin_cases k <;> simp
  map_smul' r Q := by ext k; fin_cases k <;> simp
  left_inv Q := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext k <;> fin_cases k <;> simp
  right_inv P := by ext k; fin_cases k <;> simp

private theorem placeEquiv_apply (Q : BorromeanRings.Ambient 1 1 1) :
    placeEquiv Q = !₂[Q.1 0, Q.2.1 0, Q.2.2 0] := rfl

/-- The tube around the `i`-th arc. -/
def tube (i : Fin 3) : Set (𝔼 3) := thickening (1 / 2) (range (arc i))

/-- The `i`-th placed ring. -/
def ring (i : Fin 3) : Set (𝔼 3) :=
  placeEquiv '' BorromeanRings.component 1 1 1 i

/-- The `i`-th standard line `xᵢ = 0, xᵢ₊₁ = 10`. -/
def linePt (i : Fin 3) (z : ℝ) : 𝔼 3 := (0 : ℝ) • e i + (10 : ℝ) • e (i + 1) + z • e (i + 2)

theorem norm_comb_sq (i : Fin 3) (A B C : ℝ) :
    ‖A • e i + B • e (i + 1) + C • e (i + 2)‖ ^ 2 = A ^ 2 + B ^ 2 + C ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  fin_cases i <;> simp [e, Fin.sum_univ_three] <;> ring

theorem tube_mem (i : Fin 3) {X Y Z y : ℝ} (hy1 : 2 ≤ y) (hy2 : y ≤ 10)
    (h : X ^ 2 + (Y - y) ^ 2 + Z ^ 2 < 1 / 4) :
    X • e i + Y • e (i + 1) + Z • e (i + 2) ∈ tube i := by
  refine mem_thickening_iff.2 ⟨arc i ⟨(10 - y) / 8, by linarith,
    by linarith⟩, mem_range_self _, ?_⟩
  have ha : arc i ⟨(10 - y) / 8, by linarith, by linarith⟩ =
      (0 : ℝ) • e i + y • e (i + 1) + (0 : ℝ) • e (i + 2) := by
    simp only [arc, ContinuousMap.coe_mk, zero_smul, zero_add, add_zero]
    congr 1; ring
  rw [ha, dist_eq_norm]
  have hsub : X • e i + Y • e (i + 1) + Z • e (i + 2) -
      ((0 : ℝ) • e i + y • e (i + 1) + (0 : ℝ) • e (i + 2)) =
      X • e i + (Y - y) • e (i + 1) + Z • e (i + 2) := by module
  rw [hsub]
  have h2 := norm_comb_sq i X (Y - y) Z
  nlinarith [norm_nonneg (X • e i + (Y - y) • e (i + 1) + Z • e (i + 2))]

theorem tube_coords {i : Fin 3} {P : 𝔼 3} (hP : P ∈ tube i) :
    |P i| < 1 / 2 ∧ |P (i + 2)| < 1 / 2 ∧ 3 / 2 < P (i + 1) := by
  obtain ⟨a, ⟨t, rfl⟩, hd⟩ := mem_thickening_iff.1 hP
  obtain ⟨h1, h2, h3⟩ := arc_coord i t
  have k1 := abs_coord_sub_le P (arc i t) i
  have k2 := abs_coord_sub_le P (arc i t) (i + 2)
  have k3 := abs_coord_sub_le P (arc i t) (i + 1)
  rw [h3] at k1; rw [h2] at k2
  rw [sub_zero] at k1 k2
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_le] at k3; linarith [k3.1]

theorem sphere_eq (w : BorromeanRings.sphere 1 1) : w.1.1 0 ^ 2 + w.1.2 0 ^ 2 = 1 := by
  have hw : ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 = 1 := w.2
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hw
  simpa using hw

theorem ring_coords {i : Fin 3} {P : 𝔼 3} (hP : P ∈ ring i) :
    P i = 0 ∧ P (i + 1) ^ 2 / 4 + P (i + 2) ^ 2 = 1 := by
  obtain ⟨_, hQ, rfl⟩ := hP
  fin_cases i <;> simp only [BorromeanRings.component, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hQ <;> obtain ⟨w, rfl⟩ := hQ <;> have := sphere_eq w <;>
    simp [placeEquiv_apply, BorromeanRings.link] <;> linarith

private theorem abs_coord_le_two (j : Fin 3) (P : 𝔼 3) (hP : P ∈ ring j) (k : Fin 3) :
    |P k| ≤ 2 := by
  obtain ⟨h0, h1⟩ := ring_coords hP
  refine abs_le_of_sq_le_sq ?_ (by norm_num)
  rcases (by decide : ∀ j k : Fin 3, k = j ∨ k = j + 1 ∨ k = j + 2) j k with h | h | h
  · rw [h, h0]; norm_num
  · rw [h]; nlinarith [sq_nonneg (P (j + 2))]
  · rw [h]; nlinarith [sq_nonneg (P (j + 1))]

theorem ring_mem (i : Fin 3) {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) :
    (0 : ℝ) • e i + (2 * u) • e (i + 1) + v • e (i + 2) ∈ ring i := by
  have hw : ((EuclideanSpace.single 0 u : 𝔼 1), (EuclideanSpace.single 0 v : 𝔼 1)) ∈
      BorromeanRings.sphere 1 1 := by
    simp [BorromeanRings.sphere, h]
  fin_cases i
  · exact ⟨_, ⟨⟨_, hw⟩, rfl⟩, by ext k; fin_cases k <;> simp [placeEquiv_apply,
      BorromeanRings.link, e]⟩
  · exact ⟨_, ⟨⟨_, hw⟩, rfl⟩, by ext k; fin_cases k <;> simp [placeEquiv_apply,
      BorromeanRings.link, e]⟩
  · exact ⟨_, ⟨⟨_, hw⟩, rfl⟩, by ext k; fin_cases k <;> simp [placeEquiv_apply,
      BorromeanRings.link, e]⟩

theorem eq_comb (i : Fin 3) (P : 𝔼 3) :
    P = P i • e i + P (i + 1) • e (i + 1) + P (i + 2) • e (i + 2) := by
  ext k; fin_cases i <;> fin_cases k <;> simp [e]

theorem curve_ring (i : Fin 3) {s : ℝ} (h1 : 1 / 100 ≤ psi s) (h2 : psi s ≤ 2 * π - 1 / 100) :
    curve i s = (0 : ℝ) • e i + (2 * cos (psi s)) • e (i + 1) + sin (psi s) • e (i + 2) := by
  have hR : Rt s = 1 := Rf_eq_one (Lam_eq_one h1 h2)
  rw [curve, Xt, Xf_eq_zero h1 h2, Yt, Zt, hR, one_mul, one_mul]

theorem window_tube (i : Fin 3) (s θ : ℝ) (hθ : |θ| < 1 / 100) (hc : cos (psi s) = cos θ)
    (hs : sin (psi s) = sin θ) : curve i s ∈ tube i := by
  have hcos : 1 - θ ^ 2 / 2 ≤ cos θ := one_sub_sq_div_two_le_cos
  have hθ2 : θ ^ 2 < 1 / 10000 := by
    have := sq_abs θ; nlinarith [abs_nonneg θ]
  have hsin : sin θ ^ 2 ≤ θ ^ 2 := by
    rw [← sq_abs (sin θ), ← sq_abs θ]
    exact pow_le_pow_left₀ (abs_nonneg _) abs_sin_le_abs 2
  have hL : 0 < cos (psi s) := by rw [hc]; nlinarith
  have hR1 := one_le_Rt s
  have hR2 : Rt s ≤ 5 / cos (psi s) := (one_le_Rf hL).2
  have hRc : Rt s * cos θ ≤ 5 := by rw [← hc]; rwa [le_div_iff₀ hL] at hR2
  have hR3 : Rt s ≤ 51 / 10 := by nlinarith
  have hX := abs_Xf_le (psi s)
  have hX2 : Xt s ^ 2 ≤ 1 / 16 := by
    rw [Xt]; have := sq_abs (Xf (psi s)); nlinarith [abs_nonneg (Xf (psi s))]
  have hZ2 : Zt s ^ 2 ≤ 27 / 10000 := by
    rw [Zt, hs, mul_pow]
    have : Rt s ^ 2 ≤ (51 / 10) ^ 2 := pow_le_pow_left₀ (by linarith) hR3 2
    nlinarith [sq_nonneg (sin θ), sq_nonneg (Rt s)]
  have hY : Yt s = 2 * (Rt s * cos θ) := by rw [Yt, hc]
  have hc1 : cos θ ≤ 1 := cos_le_one θ
  rw [curve]
  by_cases hY2 : 2 ≤ Yt s
  · exact tube_mem i hY2 (by rw [hY]; linarith) (by rw [sub_self]; nlinarith)
  · refine tube_mem i le_rfl (by norm_num) ?_
    have : 2 - Yt s ≤ 1 / 10000 := by rw [hY]; nlinarith
    have : (Yt s - 2) ^ 2 ≤ (1 / 10000) ^ 2 := by
      rw [← neg_sub, neg_sq]; exact pow_le_pow_left₀ (by linarith) this 2
    nlinarith

theorem curve_cases (i : Fin 3) (s : ℝ) :
    curve i s ∈ tube i ∨ curve i s ∈ ring i ∨ curve i s = linePt i s := by
  have := pi_gt_three
  have ha := arctan_small
  have hge := psi_ge s
  have hle := psi_le s
  obtain ⟨b1, b2⟩ := psi_bounds s
  by_cases h1 : psi s ≤ -(1 / 100)
  · right; right
    have hs : s ≤ -(1 / 25) := by
      by_contra hs; push_neg at hs
      have : arctan (-(1 / 125)) < arctan (s / 5) := arctan_strictMono (by linarith)
      rw [arctan_neg] at this; linarith
    have hp := psi_eq_left hs
    obtain ⟨h1', h2', h3'⟩ := line_of_arctan (Lam_eq_zero_of_le h1) (Xf_eq_zero_of_le h1)
      (by rw [hp]) (by rw [hp])
    rw [curve, linePt, h1', h2', h3']
  by_cases h2 : 2 * π + 1 / 100 ≤ psi s
  · right; right
    have hs : 1 / 25 ≤ s := by
      by_contra hs; push_neg at hs
      have : arctan (s / 5) < arctan (1 / 125) := arctan_strictMono (by linarith)
      linarith
    have hp := psi_eq_right hs
    obtain ⟨h1', h2', h3'⟩ := line_of_arctan (Lam_eq_zero_of_ge h2) (Xf_eq_zero_of_ge h2)
      (by rw [hp, cos_add_two_pi]) (by rw [hp, sin_add_two_pi])
    rw [curve, linePt, h1', h2', h3']
  push_neg at h1 h2
  by_cases h3 : 1 / 100 ≤ psi s ∧ psi s ≤ 2 * π - 1 / 100
  · right; left
    rw [curve_ring i h3.1 h3.2]
    exact ring_mem i (cos_sq_add_sin_sq _)
  · left
    rw [not_and_or, not_le, not_le] at h3
    rcases h3 with h3 | h3
    · exact window_tube i s (psi s) (abs_lt.2 ⟨h1, h3⟩) rfl rfl
    · exact window_tube i s (psi s - 2 * π) (abs_lt.2 ⟨by linarith, by linarith⟩)
        (cos_sub_two_pi _).symm (sin_sub_two_pi _).symm

theorem ring_covered (i : Fin 3) {P : 𝔼 3} (hP : P ∈ ring i) (hT : P ∉ tube i) :
    ∃ s ∈ Icc (-(1 / 25) : ℝ) (1 / 25), curve i s = P := by
  have := pi_gt_three
  obtain ⟨h0, h1⟩ := ring_coords hP
  set u := P (i + 1) / 2 with hu
  set v := P (i + 2) with hv
  have huv : u ^ 2 + v ^ 2 = 1 := by rw [hu]; linarith
  have hu1 : -1 ≤ u ∧ u ≤ 1 := by constructor <;> nlinarith [sq_nonneg v]
  have hPe : P = (0 : ℝ) • e i + (2 * u) • e (i + 1) + v • e (i + 2) := by
    conv_lhs => rw [eq_comb i P]
    rw [h0, hu]; congr 2; ring
  have hsq : √(1 - u ^ 2) = |v| := by rw [← Real.sqrt_sq_eq_abs]; congr 1; linarith
  obtain ⟨θ₀, hc₀, hs₀, hb₀⟩ : ∃ θ₀, cos θ₀ = u ∧ sin θ₀ = v ∧ -π ≤ θ₀ ∧ θ₀ ≤ π := by
    have ha0 := arccos_nonneg u
    have ha1 := arccos_le_pi u
    rcases le_or_gt 0 v with hv0 | hv0
    · exact ⟨arccos u, cos_arccos hu1.1 hu1.2, by rw [sin_arccos, hsq, abs_of_nonneg hv0],
        by linarith, ha1⟩
    · exact ⟨-arccos u, by rw [cos_neg, cos_arccos hu1.1 hu1.2],
        by rw [sin_neg, sin_arccos, hsq, abs_of_neg hv0, neg_neg], by linarith, by linarith⟩
  obtain ⟨θ, hθ1, hθ2, hcθ, hsθ⟩ : ∃ θ, 1 / 100 ≤ θ ∧ θ ≤ 2 * π - 1 / 100 ∧
      cos θ = u ∧ sin θ = v := by
    by_cases hA : 1 / 100 ≤ θ₀
    · exact ⟨θ₀, hA, by linarith, hc₀, hs₀⟩
    by_cases hB : θ₀ ≤ -(1 / 100)
    · exact ⟨θ₀ + 2 * π, by linarith, by linarith, by rw [cos_add_two_pi, hc₀],
        by rw [sin_add_two_pi, hs₀]⟩
    exfalso; push_neg at hA hB
    apply hT
    rw [hPe, ← hc₀, ← hs₀]
    have hcos : 1 - θ₀ ^ 2 / 2 ≤ cos θ₀ := one_sub_sq_div_two_le_cos
    have hsin : sin θ₀ ^ 2 ≤ θ₀ ^ 2 := by
      rw [← sq_abs (sin θ₀), ← sq_abs θ₀]
      exact pow_le_pow_left₀ (abs_nonneg _) abs_sin_le_abs 2
    have hc1 := cos_le_one θ₀
    refine tube_mem i le_rfl (by norm_num) ?_
    have : 2 - 2 * cos θ₀ ≤ 1 / 10000 := by nlinarith
    have : (2 * cos θ₀ - 2) ^ 2 ≤ (1 / 10000) ^ 2 := by
      rw [← neg_sub, neg_sq]; exact pow_le_pow_left₀ (by linarith) this 2
    nlinarith
  have hlo : psi (-(1 / 25)) ≤ θ := by
    rw [psi_eq_left le_rfl]
    have : arctan (-(1 / 25) / 5) < arctan 0 := arctan_strictMono (by norm_num)
    rw [arctan_zero] at this; linarith
  have hhi : θ ≤ psi (1 / 25) := by
    rw [psi_eq_right le_rfl]
    have : arctan 0 < arctan (1 / 25 / 5) := arctan_strictMono (by norm_num)
    rw [arctan_zero] at this; linarith
  obtain ⟨s, hsI, hs⟩ := intermediate_value_Icc (by norm_num : (-(1 / 25) : ℝ) ≤ 1 / 25)
    psi_contDiff.continuous.continuousOn ⟨hlo, hhi⟩
  refine ⟨s, hsI, ?_⟩
  rw [curve_ring i (by rw [hs]; exact hθ1) (by rw [hs]; exact hθ2), hs, hcθ, hsθ, hPe]

/-- Tube, ring and line of the `i`-th component, in coordinates. -/
def Region (i : Fin 3) (P : 𝔼 3) : Prop :=
  (|P i| < 1 / 2 ∧ |P (i + 2)| < 1 / 2 ∧ 3 / 2 < P (i + 1)) ∨
    (P i = 0 ∧ P (i + 1) ^ 2 / 4 + P (i + 2) ^ 2 = 1) ∨ (P i = 0 ∧ P (i + 1) = 10)

theorem linePt_region (i : Fin 3) (z : ℝ) : Region i (linePt i z) := by
  obtain ⟨a1, a2, -⟩ := comb_apply i 0 10 z
  exact .inr (.inr ⟨a1, a2⟩)

theorem curve_region (i : Fin 3) (s : ℝ) : Region i (curve i s) := by
  rcases curve_cases i s with h | h | h
  · exact .inl (tube_coords h)
  · exact .inr (.inl (ring_coords h))
  · rw [h]; exact linePt_region i s

theorem region_key (i : Fin 3) (P : 𝔼 3) (h1 : Region i P) (h2 : Region (i + 1) P) : False := by
  have e1 : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl
  have e2 : i + 1 + 2 = i := by fin_cases i <;> rfl
  unfold Region at h1 h2
  rw [e1, e2] at h2
  rcases h1 with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases h2 with ⟨b1, b2, b3⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    simp only [abs_lt] at * <;>
    nlinarith [sq_nonneg (P (i + 1)), sq_nonneg (P (i + 2)), sq_nonneg (P i)]

theorem region_disjoint {i j : Fin 3} (hij : i ≠ j) (P : 𝔼 3) (h1 : Region i P)
    (h2 : Region j P) : False := by
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact region_key _ P h1 h2
    | exact region_key _ P h2 h1

theorem exists_sum (i : Fin 3) (s : ℝ) :
    ∃ x : (univ : Set (𝔼 (BorromeanRings.dims 1 1 1 i))), ∑ k, x.1 k = s := by
  have h := dims_eq_one i
  refine ⟨⟨EuclideanSpace.single (Fin.cast h.symm 0) s, trivial⟩, ?_⟩
  simp

/-- The standard line `t ↦ 10 eᵢ₊₁ + t eᵢ₊₂` of the `i`-th component. -/
def stdLine (i : Fin 3) : 𝔼 (BorromeanRings.dims 1 1 1 i) →ᵃ[ℝ] 𝔼 (1 + 1 + 1) :=
  (((∑ k, EuclideanSpace.proj k : 𝔼 (BorromeanRings.dims 1 1 1 i) →L[ℝ] ℝ).smulRight
    (e (i + 2)) : 𝔼 (BorromeanRings.dims 1 1 1 i) →L[ℝ] 𝔼 3) :
    𝔼 (BorromeanRings.dims 1 1 1 i) →ₗ[ℝ] 𝔼 3).toAffineMap +
    AffineMap.const ℝ _ ((10 : ℝ) • e (i + 1))

theorem stdLine_apply (i : Fin 3) (t : 𝔼 (BorromeanRings.dims 1 1 1 i)) :
    stdLine i t = linePt i (∑ k, t k) := by
  simp [stdLine, linePt, add_comm]

theorem arctan_twentieth : 1 / 20 < arctan (1 / 10) := by
  have hs : sin (1 / 20) ≤ 1 / 20 := sin_le (by norm_num)
  have hc : 1 - (1 / 20 : ℝ) ^ 2 / 2 ≤ cos (1 / 20) := one_sub_sq_div_two_le_cos
  have := pi_gt_three
  have ht : tan (1 / 20) < 1 / 10 := by
    rw [tan_eq_sin_div_cos, div_lt_iff₀ (by nlinarith)]; nlinarith
  calc (1 / 20 : ℝ) = arctan (tan (1 / 20)) := (arctan_tan (by linarith) (by linarith)).symm
    _ < arctan (1 / 10) := arctan_strictMono ht

theorem nvec_far (i : Fin 3) {s : ℝ} (hs : 1 / 2 ≤ |s|) :
    nvec i s = (0 : ℝ) • e i + (1 : ℝ) • e (i + 1) + (0 : ℝ) • e (i + 2) := by
  have h10 := arctan_twentieth
  have hM : Mu (psi s) = 0 := by
    refine Mu_eq_zero ?_
    rcases le_abs'.1 hs with h | h
    · left
      rw [psi_eq_left (by linarith)]
      have ha : arctan (s / 5) ≤ arctan (-(1 / 10)) := arctan_strictMono.monotone (by linarith)
      rw [arctan_neg] at ha; linarith
    · right
      rw [psi_eq_right (by linarith)]
      have ha : arctan (1 / 10) ≤ arctan (s / 5) := arctan_strictMono.monotone (by linarith)
      linarith
  rw [nvec, nYf, nZf, hM]; simp

theorem nvec_ring (i : Fin 3) {s : ℝ} (h1 : 3 / 25 ≤ psi s) (h2 : psi s ≤ 2 * π - 3 / 25) :
    nvec i s = (0 : ℝ) • e i + cos (psi s) • e (i + 1) + sin (psi s) • e (i + 2) := by
  have := pi_gt_three
  rw [nvec, nYf, nZf, Mu_eq_one (by linarith) (by linarith), Kf_eq_one h1 h2]
  norm_num

theorem ring_tube_near (i : Fin 3) (θ : ℝ) (hθ : |θ| < 1 / 5) :
    (0 : ℝ) • e i + (2 * cos θ) • e (i + 1) + sin θ • e (i + 2) ∈ tube i := by
  have hcos : 1 - θ ^ 2 / 2 ≤ cos θ := one_sub_sq_div_two_le_cos
  have hθ2 : θ ^ 2 < 1 / 25 := by have := sq_abs θ; nlinarith [abs_nonneg θ]
  have hsin : sin θ ^ 2 ≤ θ ^ 2 := by
    rw [← sq_abs (sin θ), ← sq_abs θ]; exact pow_le_pow_left₀ (abs_nonneg _) abs_sin_le_abs 2
  have hc1 := cos_le_one θ
  refine tube_mem i le_rfl (by norm_num) ?_
  have : 2 - 2 * cos θ ≤ 1 / 25 := by nlinarith
  have : (2 * cos θ - 2) ^ 2 ≤ (1 / 25) ^ 2 := by
    rw [← neg_sub, neg_sq]; exact pow_le_pow_left₀ (by linarith) this 2
  nlinarith

theorem curve_apply (i : Fin 3) (s : ℝ) :
    curve i s i = Xt s ∧ curve i s (i + 1) = Yt s ∧ curve i s (i + 2) = Zt s :=
  comb_apply i _ _ _

/-- On the ring and outside the tube, the angle is in `[1/5, 2π - 1/5]`. -/
theorem psi_of_ring (i : Fin 3) {s : ℝ} (hR : curve i s ∈ ring i) (hT : curve i s ∉ tube i) :
    1 / 5 ≤ psi s ∧ psi s ≤ 2 * π - 1 / 5 := by
  have := pi_gt_three
  by_cases hl : psi s ≤ -(1 / 100) ∨ 2 * π + 1 / 100 ≤ psi s
  · exfalso
    have h := (ring_coords hR).2
    rw [(curve_apply i s).2.1, (line_coords hl).2.1] at h
    nlinarith [sq_nonneg (curve i s (i + 2))]
  push Not at hl
  by_cases hw : psi s < 1 / 100 ∨ 2 * π - 1 / 100 < psi s
  · exfalso; apply hT
    rcases hw with hw | hw
    · exact window_tube i s (psi s) (abs_lt.2 ⟨by linarith [hl.1], hw⟩) rfl rfl
    · exact window_tube i s (psi s - 2 * π) (abs_lt.2 ⟨by linarith, by linarith [hl.2]⟩)
        (cos_sub_two_pi _).symm (sin_sub_two_pi _).symm
  push Not at hw
  rw [curve_ring i hw.1 hw.2] at hT
  constructor
  · by_contra h; push Not at h
    exact hT (ring_tube_near i (psi s) (abs_lt.2 ⟨by linarith, h⟩))
  · by_contra h; push Not at h
    apply hT
    have := ring_tube_near i (psi s - 2 * π) (abs_lt.2 ⟨by linarith, by linarith⟩)
    rwa [cos_sub_two_pi, sin_sub_two_pi] at this

/-- On the ring and outside the tube, the normal is the standard one `(0, y/2, z)`. -/
theorem nvec_eq_of_ring (i : Fin 3) {s : ℝ} (hR : curve i s ∈ ring i)
    (hT : curve i s ∉ tube i) : nvec i s = (0 : ℝ) • e i + (curve i s (i + 1) / 2) • e (i + 1) +
      curve i s (i + 2) • e (i + 2) := by
  obtain ⟨h1, h2⟩ := psi_of_ring i hR hT
  have := pi_gt_three
  rw [nvec_ring i (by linarith) (by linarith), curve_ring i (by linarith) (by linarith)]
  obtain ⟨-, b, c⟩ := comb_apply i 0 (2 * cos (psi s)) (sin (psi s))
  rw [b, c, mul_div_cancel_left₀ _ two_ne_zero]

/-- On the standard line and outside the tube, the parameter is far out. -/
theorem abs_of_line (i : Fin 3) {s z : ℝ} (h : curve i s = linePt i z)
    (hT : curve i s ∉ tube i) : 1 / 2 ≤ |s| := by
  rcases curve_cases i s with h' | h' | h'
  · exact absurd h' hT
  · exfalso
    have h2 := (ring_coords h').2
    rw [h, linePt, (comb_apply i 0 10 z).2.1] at h2
    nlinarith [sq_nonneg (((0 : ℝ) • e i + (10 : ℝ) • e (i + 1) + z • e (i + 2)) (i + 2))]
  · by_contra hz; push Not at hz
    apply hT; rw [h', linePt]
    refine tube_mem i (y := 10) (by norm_num) le_rfl ?_
    have := sq_abs s
    nlinarith [abs_nonneg s]

/-- `ρ(1/2)²`, a lower bound of the bump near `0`. -/
def c0 : ℝ := ρ (1 / 2) ^ 2

theorem c0_pos : 0 < c0 := pow_pos (Real.smoothTransition.pos_of_pos (by norm_num)) 2

theorem bump_ge {θ : ℝ} (h : |θ| ≤ 1 / 200) : c0 ≤ bump θ := by
  rw [abs_le] at h
  have a1 := Real.smoothTransition.monotone (show (1 / 2 : ℝ) ≤ 100 * θ + 1 by linarith)
  have a2 := Real.smoothTransition.monotone (show (1 / 2 : ℝ) ≤ 1 - 100 * θ by linarith)
  have a0 := (ρ_mem (1 / 2)).1
  unfold c0 bump; rw [sq]; exact mul_le_mul a1 a2 a0 (a0.trans a1)

/-- The radius of the cores of the tubes. -/
def coreRad : ℝ := min (c0 / 4) (1 / 400)

theorem coreRad_pos : 0 < coreRad := lt_min (by have := c0_pos; linarith) (by norm_num)

theorem coreRad_le : coreRad ≤ 1 / 400 := min_le_right _ _

theorem abs_sin_eq {φ θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) (h : sin φ = sin θ ∨ sin φ = -sin θ) :
    |sin φ| = sin θ := by
  have := sin_nonneg_of_nonneg_of_le_pi h0 h1
  rcases h with h | h <;> rw [h]
  · exact abs_of_nonneg this
  · rw [abs_neg]; exact abs_of_nonneg this

/-- The curve stays `coreRad` away from the `Y`-axis, or has `Y ≤ 0`. -/
theorem core_sep (s : ℝ) : coreRad ^ 2 ≤ Xt s ^ 2 + Zt s ^ 2 ∨ Yt s ≤ 0 := by
  have pi3 := pi_gt_three
  have pi4 := pi_le_four
  obtain ⟨b1, b2⟩ := psi_bounds s
  have hR := one_le_Rt s
  have hd0 := coreRad_pos
  have hd1 : coreRad ≤ c0 / 4 := min_le_left _ _
  have hd2 := coreRad_le
  have hZ : ∀ θ, 1 / 200 ≤ θ → θ ≤ π / 2 → |sin (psi s)| = sin θ →
      coreRad ^ 2 ≤ Xt s ^ 2 + Zt s ^ 2 := by
    intro θ h1 h2 h3
    have hs := mul_le_sin (by linarith) h2
    have h4 : 1 / 400 ≤ 2 / π * θ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; nlinarith
    have hZa : 1 / 400 ≤ |Zt s| := by
      rw [Zt, abs_mul, abs_of_pos (by linarith : 0 < Rt s), h3]; nlinarith
    have : coreRad ^ 2 ≤ Zt s ^ 2 := by
      rw [← sq_abs (Zt s)]; exact pow_le_pow_left₀ hd0.le (hd2.trans hZa) 2
    nlinarith [sq_nonneg (Xt s)]
  have hX : ∀ θ, |θ| ≤ 1 / 200 → |Xt s| = bump θ / 4 → coreRad ^ 2 ≤ Xt s ^ 2 + Zt s ^ 2 := by
    intro θ h1 h2
    have := bump_ge h1
    have h3 : coreRad ≤ |Xt s| := by rw [h2]; linarith
    have : coreRad ^ 2 ≤ Xt s ^ 2 := by
      rw [← sq_abs (Xt s)]; exact pow_le_pow_left₀ hd0.le h3 2
    nlinarith [sq_nonneg (Zt s)]
  rcases le_or_gt (psi s) (-(1 / 200)) with h | h
  · refine .inl (hZ (-psi s) (by linarith) (by linarith) (abs_sin_eq (by linarith)
      (by linarith) (.inr (by rw [sin_neg, neg_neg]))))
  rcases lt_or_ge (psi s) (1 / 200) with h' | h'
  · refine .inl (hX (psi s) (abs_le.2 ⟨by linarith, by linarith⟩) ?_)
    rw [Xt, Xf, bump_eq_zero_of_le (φ := psi s - 2 * π) (by linarith), sub_zero,
      abs_of_nonneg (by linarith [(bump_mem (psi s)).1])]
  rcases le_or_gt (psi s) (π / 2) with h2 | h2
  · exact .inl (hZ (psi s) h' h2 (abs_sin_eq (by linarith) (by linarith) (.inl rfl)))
  rcases le_or_gt (psi s) (3 * π / 2) with h3 | h3
  · right
    have := cos_nonpos_of_pi_div_two_le_of_le h2.le (by linarith)
    rw [Yt]; nlinarith
  rcases le_or_gt (psi s) (2 * π - 1 / 200) with h4 | h4
  · refine .inl (hZ (2 * π - psi s) (by linarith) (by linarith) (abs_sin_eq (by linarith)
      (by linarith) (.inr (by rw [sin_two_pi_sub, neg_neg]))))
  rcases lt_or_ge (psi s) (2 * π + 1 / 200) with h5 | h5
  · refine .inl (hX (psi s - 2 * π) (abs_le.2 ⟨by linarith, by linarith⟩) ?_)
    rw [Xt, Xf, bump_eq_zero_of_ge (φ := psi s) (by linarith), zero_sub, neg_div, abs_neg,
      abs_of_nonneg (by linarith [(bump_mem (psi s - 2 * π)).1])]
  · exact .inl (hZ (psi s - 2 * π) (by linarith) (by linarith) (abs_sin_eq (by linarith)
      (by linarith) (.inl (sin_sub_two_pi _).symm)))

theorem curve_not_mem_core (i : Fin 3) (s : ℝ) :
    curve i s ∉ thickening coreRad (range (arc i)) := by
  intro h
  obtain ⟨_, ⟨t, rfl⟩, hd⟩ := mem_thickening_iff.1 h
  have ha : arc i t = (0 : ℝ) • e i + (10 - 8 * (t : ℝ)) • e (i + 1) + (0 : ℝ) • e (i + 2) := by
    simp [arc]
  rw [ha, dist_eq_norm, curve] at hd
  have hsub : Xt s • e i + Yt s • e (i + 1) + Zt s • e (i + 2) -
      ((0 : ℝ) • e i + (10 - 8 * (t : ℝ)) • e (i + 1) + (0 : ℝ) • e (i + 2)) =
      Xt s • e i + (Yt s - (10 - 8 * t)) • e (i + 1) + Zt s • e (i + 2) := by module
  rw [hsub] at hd
  have hn := norm_comb_sq i (Xt s) (Yt s - (10 - 8 * t)) (Zt s)
  have hsq := pow_lt_pow_left₀ hd (norm_nonneg _) two_ne_zero
  have ht := t.2.2
  have hd2 := coreRad_le
  have hd0 := coreRad_pos
  rcases core_sep s with h | h
  · nlinarith [sq_nonneg (Yt s - (10 - 8 * t))]
  · have : 4 ≤ (Yt s - (10 - 8 * t)) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (Xt s), sq_nonneg (Zt s)]

theorem mem_stdLine_image {i : Fin 3} {P : 𝔼 3} (hP : P ∈ stdLine i '' univ) :
    P (i + 1) = 10 := by
  obtain ⟨t, -, rfl⟩ := hP
  rw [stdLine_apply, linePt]; exact (comb_apply i 0 10 _).2.1

theorem tube_inter_pt (i : Fin 3) {P : 𝔼 3} (hP : P (i + 1) = 10 ∨ P ∈ ring i)
    (hT : P ∈ tube i) : P ∈ ball (arc i 0) (1 / 2) ∪ ball (arc i 1) (1 / 2) := by
  obtain ⟨_, ⟨t, rfl⟩, hd⟩ := mem_thickening_iff.1 hT
  have key : ∀ s : unitInterval,
      (P (i + 1) - arc i s (i + 1)) ^ 2 ≤ (P (i + 1) - arc i t (i + 1)) ^ 2 →
      dist P (arc i s) < 1 / 2 := fun s hs =>
    (dist_le_of_coord fun k => if hk : k = i + 1 then hk ▸ hs else by
      rw [arc_apply_ne i s hk, arc_apply_ne i t hk]).trans_lt hd
  rcases hP with hP | hP
  · refine Or.inl (mem_ball.2 (key 0 ?_))
    rw [hP, arc_succ, arc_succ]
    norm_num; positivity
  · refine Or.inr (mem_ball.2 (key 1 ?_))
    have h1 := abs_coord_le_two i P hP (i + 1)
    have ht := t.2.2
    rw [abs_le] at h1
    rw [arc_succ, arc_succ]
    norm_num
    nlinarith

theorem arc_pieces (i : Fin 3) (t : unitInterval)
    (h : (∃ j : Fin 3, arc i t (j + 1) = 10) ∨ ∃ j, arc i t ∈ ring j) : t = 0 ∨ t = 1 := by
  have h1 := arc_succ i t
  rcases h with ⟨j, hj⟩ | ⟨j, hj⟩
  · by_cases hij : j = i
    · subst hij; left; exact Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith)
    · exfalso
      have : arc i t (j + 1) = 0 := arc_apply_ne i t (fun h => hij (add_right_cancel h))
      linarith
  · have h2 := abs_coord_le_two j _ hj (i + 1)
    rw [h1, abs_le] at h2
    have := t.2.2
    right; exact Subtype.ext (by simp only [Set.Icc.coe_one]; linarith)

theorem tube_not_line {i j : Fin 3} (hij : i ≠ j) {P : 𝔼 3} (hT : P ∈ tube i) (z : ℝ)
    (hP : P = linePt j z) : False :=
  region_disjoint hij P (.inl (tube_coords hT)) (hP ▸ linePt_region j z)

theorem tube_not_ring {i j : Fin 3} (hij : i ≠ j) {P : 𝔼 3} (hT : P ∈ tube i)
    (hP : P ∈ ring j) : False :=
  region_disjoint hij P (.inl (tube_coords hT)) (.inr (.inl (ring_coords hP)))

theorem place_linear_apply (Q : BorromeanRings.Ambient 1 1 1) :
    placeEquiv.toAffineEquiv.linear Q = placeEquiv Q := rfl

theorem frame_far (i : Fin 3) (x y : (univ : Set (𝔼 (BorromeanRings.dims 1 1 1 i))))
    (hx : 1 / 2 ≤ |∑ k, x.1 k|) (hy : 1 / 2 ≤ |∑ k, y.1 k|) :
    (compFramed i).frame x = (compFramed i).frame y :=
  curveFramed_frame_eq _ _ _ _ _ _ _ _ _ _ _ _ x y rfl (by rw [nvec_far i hx, nvec_far i hy])

/-- The long Borromean rings `ℝ ⊔ ℝ ⊔ ℝ → ℝ³` as a framed long link. -/
def longBorromean : FramedLongLink (BorromeanRings.dims 1 1 1) (1 + 1 + 1) where
  comp := compFramed
  disjoint i j hij := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    simp only [compFramed_toFun] at hy
    exact region_disjoint hij _ (curve_region i _) (by rw [← hy]; exact curve_region j _)
  eventually_affine i := by
    obtain ⟨x₀, hx₀⟩ := exists_sum i 1
    refine ⟨stdLine i, (compFramed i).frame x₀, 1 / 2, fun x hx => ⟨?_, ?_⟩⟩
    · have hs : 1 / 2 ≤ |∑ k, x.1 k| := by rw [abs_sum_eq_norm _ (dims_eq_one i)]; exact hx.le
      obtain ⟨h1, h2, h3⟩ := line_region hs
      rw [compFramed_toFun, stdLine_apply, curve, linePt, h1, h2, h3]
    · exact frame_far i x x₀ (by rw [abs_sum_eq_norm _ (dims_eq_one i)]; exact hx.le)
        (by rw [hx₀]; norm_num)

/- `longBorromean` carries no `BorromeanRings.BandSum`: that structure fixes the parametrization,
and puts the points of parameter `|t| ≤ 2/3` on an affine copy of the rings, while `longBorromean`
is already straight for `1/2 ≤ |t|`. The same holds of `diskBorromean` below. -/

/-- The `i`-th Borromean disk `t ↦ (3/50) · curve i (40t/3)`, `t ∈ [-1, 1]`. -/
def dcurve (i : Fin 3) (t : ℝ) : 𝔼 3 := (3 / 50 : ℝ) • curve i (40 / 3 * t)

theorem hasDerivAt_dcurve (i : Fin 3) (t : ℝ) : HasDerivAt (dcurve i)
    ((3 / 50 : ℝ) • ((40 / 3 * 1 : ℝ) • deriv (curve i) (40 / 3 * t))) t :=
  ((((curve_contDiff i).differentiable (by simp) (40 / 3 * t)).hasDerivAt).scomp t
    ((hasDerivAt_id' t).const_mul (40 / 3))).const_smul (3 / 50 : ℝ)

theorem dcurve_indep (i : Fin 3) (t a b d : ℝ)
    (h : a • deriv (dcurve i) t + b • ((3 / 50 : ℝ) • e i) +
      d • ((3 / 50 : ℝ) • nvec i (40 / 3 * t)) = 0) : a = 0 ∧ b = 0 ∧ d = 0 := by
  rw [(hasDerivAt_dcurve i t).deriv] at h
  obtain ⟨h1, h2, h3⟩ := curve_indep i (40 / 3 * t) (a * (4 / 5)) (b * (3 / 50)) (d * (3 / 50))
    (by rw [← h]; module)
  exact ⟨by linarith, by linarith, by linarith⟩

theorem dcurve_injective (i : Fin 3) : Function.Injective (dcurve i) := fun s t h => by
  have h' := curve_injective i (smul_right_injective (𝔼 3) (by norm_num : (3 / 50 : ℝ) ≠ 0) h)
  linarith

theorem exists_sum_ball (i : Fin 3) {t : ℝ} (ht : |t| ≤ 1) :
    ∃ x : closedBall (0 : 𝔼 (BorromeanRings.dims 1 1 1 i)) 1, ∑ k, x.1 k = t := by
  obtain ⟨x, hx⟩ := exists_sum i t
  refine ⟨⟨x.1, mem_closedBall_zero_iff.2 ?_⟩, hx⟩
  rw [← abs_sum_eq_norm _ (dims_eq_one i), hx]; exact ht

private theorem uniqueDiffOn_closedBall_one (p : ℕ) :
    UniqueDiffOn ℝ (closedBall (0 : 𝔼 p) 1) :=
  uniqueDiffOn_convex (convex_closedBall 0 1)
    ((nonempty_ball.2 one_pos).mono ball_subset_interior_closedBall)

/-- The `i`-th component of the Borromean disks, framed by `(3/50) (eᵢ, nvec)`. -/
def diskComp (i : Fin 3) :
    FramedEmbedding (closedBall (0 : 𝔼 (BorromeanRings.dims 1 1 1 i)) 1) (1 + 1 + 1) :=
  curveFramed _ (dims_eq_one i) _ (uniqueDiffOn_closedBall_one _) (dcurve i)
    (fun _ => (3 / 50 : ℝ) • e i) (fun t => (3 / 50 : ℝ) • nvec i (40 / 3 * t))
    (by have := curve_contDiff i; unfold dcurve; fun_prop)
    contDiff_const (by have := nvec_contDiff i; fun_prop)
    (dcurve_injective i) (dcurve_indep i)

theorem diskComp_toFun (i : Fin 3) (x : closedBall (0 : 𝔼 (BorromeanRings.dims 1 1 1 i)) 1) :
    (diskComp i).toFun x = dcurve i (∑ k, x.1 k) := by
  unfold diskComp; exact curveFramed_toFun _ _ _ _ _ _ _ _ _ _ _ _ x

theorem curve_norm_le (i : Fin 3) (s : ℝ) (hs : |s| < 1 / 2) : ‖curve i s‖ ≤ 11 := by
  rcases curve_cases i s with h | h | h
  · obtain ⟨a, ⟨t, rfl⟩, hd⟩ := mem_thickening_iff.1 h
    have ha : ‖arc i t‖ ≤ 10 := by
      simp only [arc, ContinuousMap.coe_mk, norm_smul,
        EuclideanSpace.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [t.2.1, t.2.2]
    have := dist_triangle (curve i s) (arc i t) 0
    rw [dist_zero_right, dist_zero_right] at this
    linarith
  · obtain ⟨h0, h1⟩ := ring_coords h
    have hn := norm_comb_sq i (curve i s i) (curve i s (i + 1)) (curve i s (i + 2))
    rw [← eq_comb] at hn
    nlinarith [norm_nonneg (curve i s), sq_nonneg (curve i s (i + 1)),
      sq_nonneg (curve i s (i + 2))]
  · have hn := norm_comb_sq i 0 10 s
    rw [← linePt, ← h] at hn
    have := sq_abs s
    nlinarith [norm_nonneg (curve i s), abs_nonneg s]

private theorem inner_comb (i : Fin 3) (A B C A' B' C' : ℝ) :
    inner ℝ (A • e i + B • e (i + 1) + C • e (i + 2))
      (A' • e i + B' • e (i + 1) + C' • e (i + 2)) = A * A' + B * B' + C * C' := by
  fin_cases i <;> simp [e, PiLp.inner_apply, Fin.sum_univ_three] <;> ring

/-- The disks meet the sphere transversally. -/
private theorem diskComp_transverse (i : Fin 3)
    (x : closedBall (0 : 𝔼 (BorromeanRings.dims 1 1 1 i)) 1) (hx : ‖x.1‖ = 1) :
    ∃ v, inner ℝ ((diskComp i).toFun x) (fderivWithin ℝ
      (Function.extend Subtype.val (diskComp i).toFun 0) (closedBall 0 1) x.1 v) ≠ 0 := by
  obtain ⟨L, hLa⟩ : ∃ L : 𝔼 (BorromeanRings.dims 1 1 1 i) →L[ℝ] ℝ, ∀ y, L y = ∑ k, y k :=
    ⟨∑ k, EuclideanSpace.proj k, fun y => by simp⟩
  have heq : EqOn (Function.extend Subtype.val (diskComp i).toFun 0) (dcurve i ∘ L)
      (closedBall 0 1) := fun y hy =>
    (Subtype.val_injective.extend_apply _ _ ⟨y, hy⟩).trans
      (by rw [diskComp_toFun, Function.comp_apply, hLa])
  have hd := ((hasDerivAt_dcurve i (L x.1)).hasFDerivAt).comp x.1 L.hasFDerivAt
  refine ⟨x.1, ?_⟩
  rw [fderivWithin_congr' heq x.2,
    hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_closedBall_one _ x.1 x.2), diskComp_toFun]
  change inner ℝ (dcurve i (∑ k, x.1 k)) (L x.1 • ((3 / 50 : ℝ) • ((40 / 3 * 1 : ℝ) •
    deriv (curve i) (40 / 3 * L x.1)))) ≠ 0
  rw [hLa]
  have ht : |∑ k, x.1 k| = 1 := (abs_sum_eq_norm _ (dims_eq_one i) x.1).trans hx
  generalize (∑ k, x.1 k) = t at ht ⊢
  have hs : 1 / 2 < |40 / 3 * t| := by
    rw [abs_mul, ht, abs_of_pos (by norm_num : (0 : ℝ) < 40 / 3)]; norm_num
  obtain ⟨h1, h2, h3⟩ := line_region hs.le
  obtain ⟨d1, d2⟩ := deriv_line hs
  have ht2 : t ^ 2 = 1 := by rw [← sq_abs, ht]; norm_num
  rw [dcurve, curve, deriv_curve, h1, h2, h3, d1, d2]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_comb]
  intro h
  nlinarith

theorem isNeat_diskComp (i : Fin 3) : IsNeat (diskComp i).toFun := by
  intro x
  have htr := diskComp_transverse i x
  rw [diskComp_toFun] at htr ⊢
  have ht := abs_sum_eq_norm _ (dims_eq_one i) x.1
  have hx1 : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
  set t := ∑ k, x.1 k
  have hN : ‖dcurve i t‖ = 3 / 50 * ‖curve i (40 / 3 * t)‖ := by
    rw [dcurve, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hN0 := norm_nonneg (dcurve i t)
  by_cases hs : 1 / 2 ≤ |40 / 3 * t|
  · obtain ⟨h1, h2, h3⟩ := line_region hs
    have hn := norm_comb_sq i 0 10 (40 / 3 * t)
    have hc : curve i (40 / 3 * t) = (0 : ℝ) • e i + (10 : ℝ) • e (i + 1) +
        (40 / 3 * t) • e (i + 2) := by rw [curve, h1, h2, h3]
    rw [← hc] at hn
    have hsq : ‖dcurve i t‖ ^ 2 = 9 / 25 + 16 / 25 * ‖x.1‖ ^ 2 := by
      rw [hN, mul_pow, hn, ← ht, sq_abs]; ring
    have hx0 := norm_nonneg x.1
    refine ⟨by nlinarith, ⟨fun h => ?_, fun h => ?_⟩, htr⟩
    · rw [h] at hsq; nlinarith
    · rw [h] at hsq; nlinarith
  · push Not at hs
    have hb := curve_norm_le i _ hs
    have hlt : ‖x.1‖ < 1 := by
      rw [← ht]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 40 / 3)] at hs; linarith
    refine ⟨by nlinarith, ⟨fun h => ?_, fun h => ?_⟩, htr⟩
    · nlinarith
    · linarith

/-- The Borromean disks `D¹ ⊔ D¹ ⊔ D¹ → D³` as a framed link of disks. -/
def diskBorromean : FramedDiskLink (BorromeanRings.dims 1 1 1) (1 + 1 + 1) where
  comp := diskComp
  isNeat := isNeat_diskComp
  disjoint i j hij := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    simp only [diskComp_toFun, dcurve] at hy
    have hy' := smul_right_injective (𝔼 3) (by norm_num : (3 / 50 : ℝ) ≠ 0) hy
    exact region_disjoint hij _ (curve_region i _) (by rw [← hy']; exact curve_region j _)

/-- The scaled arcs. -/
def dArc (i : Fin 3) : C(unitInterval, 𝔼 (1 + 1 + 1)) :=
  ⟨fun t => (3 / 50 : ℝ) • arc i t, by have := (arc i).continuous; fun_prop⟩

theorem mem_dtube (i : Fin 3) (P : 𝔼 3) :
    P ∈ thickening (3 / 100) (range (dArc i)) ↔ (50 / 3 : ℝ) • P ∈ tube i := by
  simp only [tube, mem_thickening_iff, exists_range_iff, dArc]
  constructor
  · rintro ⟨t, ht⟩
    change dist P ((3 / 50 : ℝ) • arc i t) < 3 / 100 at ht
    refine ⟨t, ?_⟩
    have : dist ((50 / 3 : ℝ) • P) ((50 / 3 : ℝ) • (3 / 50 : ℝ) • arc i t) =
        50 / 3 * dist P ((3 / 50 : ℝ) • arc i t) := by
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    rw [smul_smul, show (50 / 3 : ℝ) * (3 / 50) = 1 by norm_num, one_smul] at this
    rw [this]; linarith
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have : dist ((50 / 3 : ℝ) • P) ((50 / 3 : ℝ) • (3 / 50 : ℝ) • arc i t) =
        50 / 3 * dist P ((3 / 50 : ℝ) • arc i t) := by
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    rw [smul_smul, show (50 / 3 : ℝ) * (3 / 50) = 1 by norm_num, one_smul] at this
    rw [this] at ht
    show dist P ((3 / 50 : ℝ) • arc i t) < 3 / 100
    linarith

theorem mem_dthick (i : Fin 3) (r : ℝ) (P : 𝔼 3) :
    P ∈ thickening (3 / 50 * r) (range (dArc i)) ↔
      (50 / 3 : ℝ) • P ∈ thickening r (range (arc i)) := by
  simp only [mem_thickening_iff, exists_range_iff, dArc]
  have key : ∀ t, dist ((50 / 3 : ℝ) • P) (arc i t) =
      50 / 3 * dist P ((3 / 50 : ℝ) • arc i t) := by
    intro t
    have h := dist_smul₀ (50 / 3 : ℝ) P ((3 / 50 : ℝ) • arc i t)
    rw [smul_smul, show (50 / 3 : ℝ) * (3 / 50) = 1 by norm_num, one_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num)] at h
    exact h
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    change dist P ((3 / 50 : ℝ) • arc i t) < 3 / 50 * r at ht
    rw [key]; linarith
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [key] at ht
    show dist P ((3 / 50 : ℝ) • arc i t) < 3 / 50 * r
    linarith

theorem mem_dball (a P : 𝔼 3) :
    P ∈ ball ((3 / 50 : ℝ) • a) (3 / 100) ↔ (50 / 3 : ℝ) • P ∈ ball a (1 / 2) := by
  rw [mem_ball, mem_ball]
  have h := dist_smul₀ (50 / 3 : ℝ) P ((3 / 50 : ℝ) • a)
  rw [smul_smul, show (50 / 3 : ℝ) * (3 / 50) = 1 by norm_num, one_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num)] at h
  rw [h]; constructor <;> intro h' <;> linarith

theorem dframe_far (i : Fin 3) (x y : closedBall (0 : 𝔼 (BorromeanRings.dims 1 1 1 i)) 1)
    (hx : 1 / 2 ≤ |40 / 3 * ∑ k, x.1 k|) (hy : 1 / 2 ≤ |40 / 3 * ∑ k, y.1 k|) :
    (diskComp i).frame x = (diskComp i).frame y := by
  unfold diskComp
  exact curveFramed_frame_eq _ _ _ _ _ _ _ _ _ _ _ _ x y rfl
    (by beta_reduce; rw [nvec_far i hx, nvec_far i hy])

/-- The standard chord `t ↦ (3/5) eᵢ₊₁ + (4/5) t eᵢ₊₂` of `D³`. -/
def stdDisk (i : Fin 3) : 𝔼 (BorromeanRings.dims 1 1 1 i) →ᵃ[ℝ] 𝔼 (1 + 1 + 1) :=
  (((∑ k, EuclideanSpace.proj k : 𝔼 (BorromeanRings.dims 1 1 1 i) →L[ℝ] ℝ).smulRight
    ((4 / 5 : ℝ) • e (i + 2)) : 𝔼 (BorromeanRings.dims 1 1 1 i) →L[ℝ] 𝔼 3) :
    𝔼 (BorromeanRings.dims 1 1 1 i) →ₗ[ℝ] 𝔼 3).toAffineMap +
    AffineMap.const ℝ _ ((3 / 5 : ℝ) • e (i + 1))

theorem stdDisk_apply (i : Fin 3) (t : 𝔼 (BorromeanRings.dims 1 1 1 i)) :
    stdDisk i t = (3 / 50 : ℝ) • linePt i (40 / 3 * ∑ k, t k) := by
  simp [stdDisk, linePt, smul_smul, add_comm]
  first | module | (congr 2 <;> ring) | (congr 1 <;> ring) | ring_nf

/-- The placement `(x, y, z) ↦ (3/50)(x, y, z)`. -/
def dPlace : BorromeanRings.Ambient 1 1 1 ≃ᵃ[ℝ] 𝔼 (1 + 1 + 1) :=
  (placeEquiv.trans (LinearEquiv.smulOfNeZero ℝ (𝔼 3) (3 / 50) (by norm_num))).toAffineEquiv

theorem dPlace_apply (Q : BorromeanRings.Ambient 1 1 1) :
    dPlace Q = (3 / 50 : ℝ) • placeEquiv Q := rfl

theorem unscale (P : 𝔼 3) : (3 / 50 : ℝ) • (50 / 3 : ℝ) • P = P := by
  rw [smul_smul]; norm_num

theorem unscale' (P : 𝔼 3) : (50 / 3 : ℝ) • (3 / 50 : ℝ) • P = P := by
  rw [smul_smul]; norm_num

theorem dPlace_linear_apply (Q : BorromeanRings.Ambient 1 1 1) :
    dPlace.linear Q = (3 / 50 : ℝ) • placeEquiv Q := rfl

end HT.Witnesses.Geometry.Manifold.StringLink.Borromean
