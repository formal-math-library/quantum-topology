/-
The curve that follows two vertical lines and joins them below.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Standard
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The level of a gauge of a loop

The level `1` of `Standardisation.uGauge w r` is an embedded regular curve: it runs down the
line `re z = -w` to the axis, below the axis once round the origin, and up the line `re z = w`.
It is the graph of a positive function of the direction, as the gauge is homogeneous and
positive off the upward half of the second axis.

## Main results

* `Standardisation.uGauge_pos`, `Standardisation.uGauge_smul`.
* `Standardisation.exists_uCurve`: the parametrisation.
-/

noncomputable section

open Set Filter Complex
open scoped ContDiff Topology Real

namespace Standardisation

variable {w r : ℝ}

/-- The directions off the upward half of the second axis. -/
def gaugeDomain : Set ℂ := {z | z.re ≠ 0 ∨ z.im < 0}

/-- A point of the domain is not the origin. -/
theorem ne_zero_of_mem_gaugeDomain {z : ℂ} (hz : z ∈ gaugeDomain) : z ≠ 0 := by
  rintro rfl
  rcases hz with h | h <;> simp at h

/-- The domain is open. -/
theorem isOpen_gaugeDomain : IsOpen gaugeDomain :=
  (isOpen_ne_fun continuous_re continuous_const).union (isOpen_lt continuous_im continuous_const)

/-- Straight below the origin only the lower part of the gauge is seen. -/
theorem sideWeight_eq_zero {z : ℂ} (hz : z ≠ 0) (h : z.im ≤ -(‖z‖ / 2)) : sideWeight z = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have : 2 * z.im / ‖z‖ ≤ -1 := by
    rw [div_le_iff₀ hpos]
    linarith
  linarith

/-- Where the flattening is seen the point is below the origin. -/
theorem im_neg_of_flatWeight_pos {z : ℂ} (h : 0 < flatWeight z) : z.im < 0 := by
  by_contra hn
  rw [not_lt] at hn
  have hle : -40 * z.im / ‖z‖ - 191 / 5 ≤ 0 := by
    have : -40 * z.im / ‖z‖ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg _)
    linarith
  rw [flatWeight, Real.smoothTransition.zero_of_nonpos hle] at h
  exact lt_irrefl _ h

/-- The gauge is positive off the upward half of the second axis. -/
theorem uGauge_pos (hw : 0 < w) (hr : 0 < r) {z : ℂ} (hz : z ∈ gaugeDomain) :
    0 < uGauge w r z := by
  have hz0 := ne_zero_of_mem_gaugeDomain hz
  obtain ⟨hs0, hs1⟩ := sideWeight_mem z
  obtain ⟨hf0, hf1⟩ := flatWeight_mem z
  have hlow : 0 < flatWeight z * -z.im + (1 - flatWeight z) * ‖z‖ := by
    rcases hf0.lt_or_eq with h | h
    · have := im_neg_of_flatWeight_pos h
      have h2 : 0 < flatWeight z * -z.im := mul_pos h (neg_pos.2 this)
      have h3 : 0 ≤ (1 - flatWeight z) * ‖z‖ := mul_nonneg (by linarith) (norm_nonneg _)
      linarith
    · rw [← h]
      simpa using hz0
  rcases hs1.lt_or_eq with h | h
  · have h2 : 0 < (1 - sideWeight z) *
        ((flatWeight z * -z.im + (1 - flatWeight z) * ‖z‖) / r) :=
      mul_pos (by linarith) (div_pos hlow hr)
    have h3 : 0 ≤ sideWeight z * (|z.re| / w) := by positivity
    simp only [uGauge]
    linarith
  · have hre : z.re ≠ 0 := by
      rintro h0
      rcases hz with hz | hz
      · exact hz h0
      have hn : ‖z‖ = -z.im := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, h0]
        simp [Real.sqrt_sq_eq_abs, abs_of_neg hz]
      have : sideWeight z = 0 := sideWeight_eq_zero hz0 (by linarith)
      linarith
    simp only [uGauge, h, sub_self, zero_mul, add_zero, one_mul]
    positivity

/-- The gauge is homogeneous. -/
theorem uGauge_smul {a : ℝ} (ha : 0 < a) (w r : ℝ) (z : ℂ) :
    uGauge w r (a • z) = a * uGauge w r z := by
  have hn : ‖a • z‖ = a * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg ha.le]
  have hr : ∀ c : ℝ, c * (a * z.im) / (a * ‖z‖) = c * z.im / ‖z‖ := fun c => by
    rw [mul_left_comm, mul_div_mul_left _ _ ha.ne']
  simp only [uGauge, sideWeight, flatWeight, hn, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    hr, abs_mul, abs_of_pos ha]
  ring

/-- The gauge is smooth off the upward half of the second axis. -/
theorem contDiffAt_uGauge {z : ℂ} (hz : z ∈ gaugeDomain) : ContDiffAt ℝ ∞ (uGauge w r) z := by
  have hz0 := ne_zero_of_mem_gaugeDomain hz
  have hn : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) z := contDiffAt_id.norm ℝ hz0
  have hn0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz0
  have hs : ContDiffAt ℝ ∞ sideWeight z :=
    Real.smoothTransition.contDiffAt.comp z (contDiffAt_const.add
      ((contDiffAt_const.mul imCLM.contDiff.contDiffAt).div hn hn0))
  have hf : ContDiffAt ℝ ∞ flatWeight z :=
    Real.smoothTransition.contDiffAt.comp z
      (((contDiffAt_const.mul imCLM.contDiff.contDiffAt).div hn hn0).sub contDiffAt_const)
  have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => (1 - sideWeight z) *
      ((flatWeight z * -z.im + (1 - flatWeight z) * ‖z‖) / r)) z :=
    (contDiffAt_const.sub hs).mul (((hf.mul imCLM.contDiff.contDiffAt.neg).add
      ((contDiffAt_const.sub hf).mul hn)).div_const _)
  by_cases hre : z.re = 0
  · have him : z.im < 0 := hz.resolve_left (fun h => h hre)
    refine h2.congr_of_eventuallyEq ?_
    have hev : ∀ᶠ y in 𝓝 z, y ≠ 0 ∧ y.im ≤ -(‖y‖ / 2) := by
      have hlt : z.im < -(‖z‖ / 2) := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, hre]
        simp [Real.sqrt_sq_eq_abs, abs_of_neg him]
        linarith
      filter_upwards [(isOpen_ne.mem_nhds hz0 : ∀ᶠ y in 𝓝 z, y ≠ 0),
        (isOpen_lt continuous_im (continuous_norm.div_const 2).neg).mem_nhds hlt] with y hy hy'
      exact ⟨hy, le_of_lt hy'⟩
    filter_upwards [hev] with y hy
    simp [uGauge, sideWeight_eq_zero hy.1 hy.2]
  · exact (hs.mul (((reCLM.contDiff.contDiffAt (x := z)).norm ℝ hre).div_const _)).add h2

/-- The direction with angle `θ` is in the domain when `θ` is between those of the upward
direction. -/
theorem exp_mem_gaugeDomain {θ : ℝ} (h₁ : -(3 * π / 2) < θ) (h₂ : θ < π / 2) :
    exp (θ * I) ∈ gaugeDomain := by
  simp only [gaugeDomain, mem_ofPred_eq, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  rcases le_or_gt (-π) θ with h | h
  · rcases lt_or_ge (-(π / 2)) θ with h' | h'
    · exact Or.inl (Real.cos_pos_of_mem_Ioo ⟨h', h₂⟩).ne'
    · rcases h.lt_or_eq with h'' | h''
      · exact Or.inr (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_pos]) h'')
      · exact Or.inl (by rw [← h'']; simp)
  · refine Or.inl (ne_of_lt ?_)
    have h3 := Real.cos_neg_of_pi_div_two_lt_of_lt (x := -θ) (by linarith [Real.pi_pos])
      (by linarith)
    rwa [Real.cos_neg] at h3

/-- **The level of a gauge as a curve.**  It is regular and injective, is the line `re z = w`
from the parameter `1` on and the line `re z = -w` up to the parameter `-1`. -/
theorem exists_uCurve (hw : 0 < w) (hr : 0 < r) :
    ∃ U : ℝ → ℂ, ContDiff ℝ ∞ U ∧ (∀ p, deriv U p ≠ 0) ∧ Function.Injective U ∧
      (∀ p, U p ∈ gaugeDomain ∧ uGauge w r (U p) = 1) ∧
      (∀ p, 1 ≤ p → U p = ⟨w, p - 1⟩) ∧ (∀ p, p ≤ -1 → U p = ⟨-w, -(p + 1)⟩) ∧
      ∀ z ∈ gaugeDomain, uGauge w r z = 1 → z ∈ range U := by
  set f₀ : ℝ → ℝ := fun p => -π + Real.arctan ((p + 1) / w) with hf₀
  set f₁ : ℝ → ℝ := fun p => Real.arctan ((p - 1) / w) with hf₁
  have hs₀ : ContDiff ℝ ∞ f₀ :=
    contDiff_const.add (((contDiff_id.add contDiff_const).div_const w).arctan)
  have hs₁ : ContDiff ℝ ∞ f₁ := ((contDiff_id.sub contDiff_const).div_const w).arctan
  obtain ⟨θ, hθ, hθd, hθ0, hθ1⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (show (-1 : ℝ) < 1 by norm_num) isOpen_univ isOpen_univ (subset_univ _) (subset_univ _)
    hs₀.contDiffOn hs₁.contDiffOn
    (fun t _ => by
      have h : HasDerivAt f₀ _ t :=
        (((hasDerivAt_id' t).add_const 1).div_const w).arctan.const_add (-π)
      rw [h.deriv]
      positivity)
    (fun t _ => by
      have h : HasDerivAt f₁ _ t := (((hasDerivAt_id' t).sub_const 1).div_const w).arctan
      rw [h.deriv]
      positivity)
    (fun t _ => by
      show -π + Real.arctan ((t + 1) / w) ≤ Real.arctan ((t - 1) / w)
      linarith [Real.arctan_lt_pi_div_two ((t + 1) / w),
        Real.neg_pi_div_two_lt_arctan ((t - 1) / w)])
  have hmono : StrictMono θ := strictMono_of_deriv_pos hθd
  have hrange : ∀ p, -(3 * π / 2) < θ p ∧ θ p < π / 2 := fun p => by
    constructor
    · rcases le_total p (-1) with h | h
      · rw [hθ0 p h]
        simp only [hf₀]
        linarith [Real.neg_pi_div_two_lt_arctan ((p + 1) / w)]
      · refine lt_of_lt_of_le ?_ (hmono.monotone h)
        rw [hθ0 _ le_rfl]
        simp only [hf₀]
        linarith [Real.neg_pi_div_two_lt_arctan ((-1 + 1) / w)]
    · rcases le_total 1 p with h | h
      · rw [hθ1 p h]
        exact Real.arctan_lt_pi_div_two _
      · refine lt_of_le_of_lt (hmono.monotone h) ?_
        rw [hθ1 _ le_rfl]
        exact Real.arctan_lt_pi_div_two _
  set E : ℝ → ℂ := fun p => exp (θ p * I) with hE
  set R : ℝ → ℝ := fun p => (uGauge w r (E p))⁻¹ with hR
  have hdom : ∀ p, E p ∈ gaugeDomain := fun p => exp_mem_gaugeDomain (hrange p).1 (hrange p).2
  have hRpos : ∀ p, 0 < R p := fun p => inv_pos.2 (uGauge_pos hw hr (hdom p))
  have hEs : ContDiff ℝ ∞ E :=
    ((ofRealCLM.contDiff.comp hθ).mul contDiff_const).cexp
  have hRs : ContDiff ℝ ∞ R := contDiff_iff_contDiffAt.2 fun p =>
    ((contDiffAt_uGauge (hdom p)).comp p hEs.contDiffAt).inv (uGauge_pos hw hr (hdom p)).ne'
  have hU1 : ∀ p, uGauge w r (R p • E p) = 1 := fun p => by
    rw [uGauge_smul (hRpos p), hR]
    exact inv_mul_cancel₀ (uGauge_pos hw hr (hdom p)).ne'
  have hnorm : ∀ p, ‖E p‖ = 1 := fun p => Complex.norm_exp_ofReal_mul_I _
  have hUd : ∀ p, R p • E p ∈ gaugeDomain := fun p => by
    rcases hdom p with h | h
    · exact Or.inl (by simp [h, (hRpos p).ne'])
    · exact Or.inr (by simpa using mul_neg_of_pos_of_neg (hRpos p) h)
  -- a direction fixes a point of the level
  have huniq : ∀ z, uGauge w r z = 1 → ∀ (p : ℝ) (a : ℝ), 0 < a → z = a • E p → z = R p • E p := by
    intro z hz p a ha hza
    rw [hza, uGauge_smul ha] at hz
    rw [hza, show R p = a from by rw [hR]; exact inv_eq_of_mul_eq_one_left hz]
  refine ⟨fun p => R p • E p, hRs.smul hEs, fun p => ?_, fun p q h => ?_,
    fun p => ⟨hUd p, hU1 p⟩, fun p hp => ?_, fun p hp => ?_, fun z hz hz1 => ?_⟩
  · have hEd : HasDerivAt E (E p * (deriv θ p * I)) p :=
      ((hθ.differentiable (by simp) p).hasDerivAt.ofReal_comp.mul_const I).cexp
    have hUder : HasDerivAt (fun q => R q • E q) _ p :=
      (hRs.differentiable (by simp) p).hasDerivAt.smul hEd
    rw [hUder.deriv]
    intro h0
    have h1 : E p * (((deriv R p : ℝ) : ℂ) + ((R p * deriv θ p : ℝ) : ℂ) * I) = 0 := by
      rw [← h0]
      simp only [Complex.real_smul]
      push_cast
      ring
    have h2 := congrArg Complex.im
      ((mul_eq_zero.1 h1).resolve_left (Complex.exp_ne_zero _))
    simp at h2
    rcases h2 with h2 | h2
    · exact (hRpos p).ne' h2
    · exact (hθd p).ne' h2
  · replace h : R p • E p = R q • E q := h
    have hn := congrArg norm h
    simp only [norm_smul, hnorm, mul_one, Real.norm_of_nonneg (hRpos _).le] at hn
    simp only [hn] at h
    have hE' : E p = E q := smul_right_injective ℂ (hRpos q).ne' h
    obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 hE'
    have him := congrArg Complex.im hn'
    simp at him
    have h1 := hrange p
    have h2 := hrange q
    have hlt : |(n : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [Real.pi_pos]
    have hn0 : n = 0 := by
      have h3 : |n| < 1 := by exact_mod_cast hlt
      exact Int.abs_lt_one_iff.1 h3
    rw [hn0] at him
    exact hmono.injective (by simpa using him)
  · have hpos : (0 : ℝ) < Real.sqrt (1 + ((p - 1) / w) ^ 2) := by positivity
    refine (huniq ⟨w, p - 1⟩ ?_ p (w * Real.sqrt (1 + ((p - 1) / w) ^ 2))
      (by positivity) ?_).symm
    · rw [uGauge_of_im_nonneg (show (0 : ℝ) ≤ p - 1 by linarith)]
      show |w| / w = 1
      rw [abs_of_pos hw, div_self hw.ne']
    · apply Complex.ext <;>
        simp only [hE, hθ1 p hp, hf₁, Complex.smul_re, Complex.smul_im, smul_eq_mul,
          exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_arctan, Real.sin_arctan] <;>
        field_simp
  · have hpos : (0 : ℝ) < Real.sqrt (1 + ((p + 1) / w) ^ 2) := by positivity
    refine (huniq ⟨-w, -(p + 1)⟩ ?_ p (w * Real.sqrt (1 + ((p + 1) / w) ^ 2))
      (by positivity) ?_).symm
    · rw [uGauge_of_im_nonneg (show (0 : ℝ) ≤ -(p + 1) by linarith)]
      show |-w| / w = 1
      rw [abs_neg, abs_of_pos hw, div_self hw.ne']
    · apply Complex.ext <;>
        simp only [hE, hθ0 p hp, hf₀, Complex.smul_re, Complex.smul_im, smul_eq_mul,
          exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, neg_add_eq_sub, Real.cos_sub_pi,
          Real.sin_sub_pi, Real.cos_arctan, Real.sin_arctan] <;>
        field_simp
  · -- every direction of the domain is met
    have hz0 := ne_zero_of_mem_gaugeDomain hz
    have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    obtain ⟨α, hα₁, hα₂, hαz⟩ : ∃ α, -(3 * π / 2) < α ∧ α < π / 2 ∧
        z = ‖z‖ • exp (α * I) := by
      have h0 : z = ‖z‖ • exp (z.arg * I) := by
        rw [Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
      rcases lt_or_ge z.arg (π / 2) with h | h
      · exact ⟨z.arg, by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos], h, h0⟩
      · have hne : z.arg ≠ π / 2 := fun he => by
          obtain ⟨hre, him⟩ := Complex.arg_eq_pi_div_two_iff.1 he
          rcases hz with hz | hz
          · exact hz hre
          · linarith
        refine ⟨z.arg - 2 * π, ?_, ?_, ?_⟩
        · have : π / 2 < z.arg := lt_of_le_of_ne h (Ne.symm hne)
          linarith
        · linarith [Complex.arg_le_pi z, Real.pi_pos]
        · rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
          simp [← h0]
    obtain ⟨p, hp⟩ : ∃ p, θ p = α := by
      obtain ⟨p₀, hp₀⟩ : ∃ p₀, θ p₀ ≤ α := by
        by_cases h : -π ≤ α
        · exact ⟨-1, by rw [hθ0 _ le_rfl]; simpa [hf₀] using h⟩
        · rw [not_le] at h
          refine ⟨min (-1) (-1 + w * Real.tan (α + π)), ?_⟩
          rw [hθ0 _ (min_le_left _ _)]
          have hle : Real.arctan ((min (-1) (-1 + w * Real.tan (α + π)) + 1) / w) ≤
              Real.arctan (Real.tan (α + π)) := by
            refine Real.arctan_mono ?_
            rw [div_le_iff₀ hw]
            linarith [min_le_right (-1) (-1 + w * Real.tan (α + π))]
          rw [Real.arctan_tan (by linarith) (by linarith [Real.pi_pos])] at hle
          simp only [hf₀]
          linarith
      obtain ⟨p₁, hp₁⟩ : ∃ p₁, α ≤ θ p₁ := by
        by_cases h : α ≤ 0
        · exact ⟨1, by rw [hθ1 _ le_rfl]; simpa [hf₁] using h⟩
        · rw [not_le] at h
          refine ⟨max 1 (1 + w * Real.tan α), ?_⟩
          rw [hθ1 _ (le_max_left _ _)]
          have hle : Real.arctan (Real.tan α) ≤
              Real.arctan ((max 1 (1 + w * Real.tan α) - 1) / w) := by
            refine Real.arctan_mono ?_
            rw [le_div_iff₀ hw]
            linarith [le_max_right 1 (1 + w * Real.tan α)]
          rwa [Real.arctan_tan (by linarith [Real.pi_pos]) hα₂] at hle
      exact mem_range_of_exists_le_of_exists_ge hθ.continuous ⟨p₀, hp₀⟩ ⟨p₁, hp₁⟩
    exact ⟨p, (huniq z hz1 p ‖z‖ hpos (by rw [hE]; simpa [hp] using hαz)).symm⟩

end Standardisation
