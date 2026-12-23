/-
Functions on the punctured plane with given turns about the origin.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.EmbeddedContact.Twisting.Discs

/-!
# Twisted functions

A function of the direction in the plane that winds `k` times about the origin is joined, with `k`
transverse zeros, to the constant function one outside the unit disc.

## Main definitions

* `EmbeddedContact.twist`: the function for the power of the direction.

## Main results

* `EmbeddedContact.exists_twisted`: the general case.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace EmbeddedContact

/-- A function on the punctured plane that winds `k` times near the origin and is one outside the
unit disc. -/
def twist (k : ℤ) (η : ℂ) : ℂ :=
  1 + (Real.smoothTransition (2 - 2 * ‖η‖ ^ 2) : ℂ) * ((η / ‖η‖) ^ k - 1)

variable {k : ℤ} {η : ℂ}

/-- Outside the unit disc the twist is one. -/
theorem twist_of_one_le (h : 1 ≤ ‖η‖) : twist k η = 1 := by
  rw [twist, Real.smoothTransition.zero_of_nonpos (by nlinarith)]
  simp

/-- Near the origin the twist is the power of the direction. -/
theorem twist_of_le (h : ‖η‖ ^ 2 ≤ 1 / 2) : twist k η = (η / ‖η‖) ^ k := by
  rw [twist, Real.smoothTransition.one_of_one_le (by linarith)]
  simp

/-- Powers of a direction have norm one. -/
theorem norm_direction_zpow (h : η ≠ 0) : ‖(η / ‖η‖) ^ k‖ = 1 := by
  rw [norm_zpow, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h), one_zpow]

/-- The twist is bounded. -/
theorem norm_twist_le (h : η ≠ 0) : ‖twist k η‖ ≤ 3 := by
  have h1 : ‖(η / ‖η‖) ^ k - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by
    rw [norm_direction_zpow h, norm_one]
    norm_num)
  have h2 : ‖(Real.smoothTransition (2 - 2 * ‖η‖ ^ 2) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul]
  nlinarith [norm_nonneg ((η / ‖η‖) ^ k - 1)]

/-- The power of the direction is smooth off the origin. -/
theorem contDiffAt_direction_zpow (h : η ≠ 0) :
    ContDiffAt ℝ ∞ (fun η : ℂ => (η / ‖η‖) ^ k) η := by
  have h1 : ContDiffAt ℝ ∞ (fun η : ℂ => η / ‖η‖) η := by
    simp only [div_eq_mul_inv]
    exact contDiffAt_id.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp η
      (contDiffAt_norm ℝ h)).inv (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)))
  have h2 : η / ‖η‖ ≠ 0 := div_ne_zero h (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h))
  have h3 : ContDiffAt ℂ ∞ (fun w : ℂ => w ^ k) (η / ‖η‖) := (analyticAt_id.zpow h2).contDiffAt
  exact (h3.restrict_scalars ℝ).comp η h1

/-- The twist is smooth off the origin. -/
theorem contDiffAt_twist (h : η ≠ 0) : ContDiffAt ℝ ∞ (twist k) η :=
  contDiffAt_const.add ((Complex.ofRealCLM.contDiff.contDiffAt.comp η
    (Real.smoothTransition.contDiff.contDiffAt.comp η
      (contDiffAt_const.sub (contDiffAt_const.mul ((contDiffAt_norm ℝ h).pow 2))))).mul
        ((contDiffAt_direction_zpow h).sub contDiffAt_const))

/-- The zeros of the twist. -/
theorem twist_eq_zero_iff (h : η ≠ 0) :
    twist k η = 0 ↔ ‖η‖ ^ 2 = 3 / 4 ∧ (η / ‖η‖) ^ k = -1 := by
  set c := Real.smoothTransition (2 - 2 * ‖η‖ ^ 2) with hc
  have hc' : c = 1 / 2 ↔ ‖η‖ ^ 2 = 3 / 4 := by
    rw [Real.smoothTransition_eq_half_iff]
    constructor <;> intro h <;> linarith
  rw [← hc', twist, ← hc]
  constructor
  · intro h0
    have h1 : (c : ℂ) * (η / ‖η‖) ^ k = ((c - 1 : ℝ) : ℂ) := by
      push_cast
      linear_combination h0
    have h2 := congrArg norm h1
    rw [norm_mul, norm_direction_zpow h, Complex.norm_real, Complex.norm_real, mul_one,
      Real.norm_of_nonneg (Real.smoothTransition.nonneg _), Real.norm_of_nonpos
        (by linarith [Real.smoothTransition.le_one (2 - 2 * ‖η‖ ^ 2)])] at h2
    have h3 : c = 1 / 2 := by linarith
    refine ⟨h3, ?_⟩
    rw [h3] at h1
    push_cast at h1
    linear_combination 2 * h1
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    push_cast
    ring

/-- The sign of a zero of the twist. -/
theorem sign_det_of_twist_eq_zero (h : η ≠ 0) (h0 : twist k η = 0) {A : ℂ →L[ℝ] ℂ}
    (hA : HasFDerivAt (twist k) A η) : (SignType.sign A.det : ℤ) = -k.sign := by
  obtain ⟨h1, h2⟩ := (twist_eq_zero_iff h).1 h0
  have hn : (‖η‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
  -- the twist in logarithmic coordinates
  have hT : ∀ L : ℂ, twist k (η * Complex.exp L) =
      1 + (Real.smoothTransition (2 - 3 / 2 * Real.exp (2 * L.re)) : ℂ) *
        (-Complex.exp (k * L.im * Complex.I) - 1) := fun L => by
    have h3 : ‖η * Complex.exp L‖ = ‖η‖ * Real.exp L.re := by rw [norm_mul, Complex.norm_exp]
    have h4 : η * Complex.exp L / (‖η * Complex.exp L‖ : ℂ) =
        η / ‖η‖ * Complex.exp (L.im * Complex.I) := by
      rw [h3]
      have h5 : Complex.exp L = Real.exp L.re * Complex.exp (L.im * Complex.I) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
      rw [h5]
      push_cast
      have := Complex.exp_ne_zero L.re
      field_simp
    rw [twist, h4, h3, mul_zpow, h2, ← Complex.exp_int_mul, mul_pow, h1, ← Real.exp_nat_mul]
    ring_nf
  have hc : ∀ d : ℂ, HasDerivAt (fun t : ℝ => twist k (η * Complex.exp (t * d))) (A (η * d)) 0 :=
    fun d => by
      have h3 : HasDerivAt (fun t : ℝ => η * Complex.exp (t * d)) (η * d) 0 := by
        have h4 := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const d).cexp).const_mul η
        simpa using h4
      have h4 : HasFDerivAt (twist k) A (η * Complex.exp ((0 : ℝ) * d)) := by simpa using hA
      exact HasFDerivAt.comp_hasDerivAt (l := twist k)
        (f := fun t : ℝ => η * Complex.exp (t * d)) (0 : ℝ) h4 h3
  have h3 : A (η * 1) = 12 := by
    refine (hc 1).unique ?_
    simp only [hT]
    have h4 : HasDerivAt (fun t : ℝ => Real.smoothTransition (2 - 3 / 2 * Real.exp (2 * t))) (-6)
        0 := by
      have h5 : HasDerivAt (fun t : ℝ => 2 - 3 / 2 * Real.exp (2 * t)) (-3) 0 := by
        have h6 := (((hasDerivAt_id (0 : ℝ)).const_mul 2).exp.const_mul (3 / 2)).const_sub 2
        refine h6.congr_deriv ?_
        norm_num
      have h6 : HasDerivAt Real.smoothTransition 2 (2 - 3 / 2 * Real.exp (2 * 0)) := by
        convert Real.smoothTransition_hasDerivAt_half using 1
        simp
        norm_num
      have h7 := h6.comp (0 : ℝ) h5
      norm_num at h7
      exact h7
    have h5 := (h4.ofReal_comp.mul_const (-2)).const_add 1
    refine (h5.congr_deriv (by norm_num)).congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp
    norm_num
  have h4 : A (η * Complex.I) = -(k / 2) * Complex.I := by
    refine (hc Complex.I).unique ?_
    simp only [hT]
    have h5 : HasDerivAt (fun t : ℝ => Complex.exp (k * t * Complex.I)) (k * Complex.I) 0 := by
      have h6 := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (k : ℂ)).mul_const
        Complex.I).cexp
      simpa using h6
    have h6 := ((h5.neg.sub_const 1).const_mul (1 / 2 : ℂ)).const_add 1
    refine (h6.congr_deriv (by ring)).congr_of_eventuallyEq (.of_forall fun t => ?_)
    have h7 : Real.smoothTransition (2 - 3 / 2 * Real.exp (2 * ((t : ℂ) * Complex.I).re)) =
        1 / 2 := Real.smoothTransition_eq_half_iff.2 (by simp; norm_num)
    beta_reduce
    rw [h7]
    simp
  have h5 : (‖η‖ ^ 2) * A.det = -6 * k := by
    rw [(map_mul_one_and_I A η).1] at h3
    rw [(map_mul_one_and_I A η).2] at h4
    have h5 := congrArg Complex.re h3
    have h6 := congrArg Complex.im h3
    have h7 := congrArg Complex.re h4
    have h8 := congrArg Complex.im h4
    simp at h5 h6 h7 h8
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      show A.det = LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) from rfl, det_eq]
    simp only [ContinuousLinearMap.coe_coe]
    generalize A 1 = a, A Complex.I = b at *
    linear_combination (η.re * b.im - η.im * a.im) * h5 + 12 * h8 - (η.re * b.re - η.im * a.re) * h6
  have h6 : A.det = -8 * k := by
    rw [h1] at h5
    linarith
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [h6, Int.sign_eq_neg_one_of_neg hk, sign_pos (by
      have : (k : ℝ) < 0 := by exact_mod_cast hk
      linarith)]
    simp
  · simp [h6]
  · rw [h6, Int.sign_eq_one_of_pos hk, sign_neg (by
      have : (0 : ℝ) < k := by exact_mod_cast hk
      linarith)]
    simp

/-- The twist has `k` zeros. -/
theorem exists_finset_twist (k : ℤ) : ∃ Z : Finset ℂ, Z.card = k.natAbs ∧ (∀ η ∈ Z, η ≠ 0) ∧
    ∀ η ≠ 0, twist k η = 0 ↔ η ∈ Z := by
  classical
  set ρ : ℝ := Real.sqrt (3 / 4)
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by norm_num)
  have hρ2 : ρ ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
  have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hk : ∀ ξ : ℂ, ξ ^ k = -1 ↔ ξ ^ k.natAbs = -1 := fun ξ => by
    rcases Int.natAbs_eq k with h | h
    · conv_lhs => rw [h, zpow_natCast]
    · conv_lhs => rw [h, zpow_neg, zpow_natCast, inv_eq_iff_eq_inv, inv_neg, inv_one]
  have hm : ∀ ξ : ℂ, ξ ∈ Polynomial.nthRootsFinset k.natAbs (-1 : ℂ) ↔ ξ ^ k = -1 := fun ξ => by
    rcases k.natAbs.eq_zero_or_pos with h | h
    · have : k = 0 := by simpa using h
      subst this
      norm_num
    · rw [Polynomial.mem_nthRootsFinset h, hk]
  have h1 : ∀ ξ : ℂ, ξ ^ k = -1 → ‖ξ‖ = 1 := fun ξ h => by
    have h2 := congrArg norm ((hk ξ).1 h)
    rw [norm_pow, norm_neg, norm_one] at h2
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) fun h3 => ?_).1 h2
    rw [Int.natAbs_eq_zero.1 h3] at h
    norm_num at h
  refine ⟨(Polynomial.nthRootsFinset k.natAbs (-1)).image (ρ * ·), ?_, fun η hη => ?_,
    fun η hη => ?_⟩
  · rw [Finset.card_image_of_injective _ (mul_right_injective₀ hρ0), card_nthRootsFinset (by simp)]
  · obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_image.1 hη
    exact mul_ne_zero hρ0 (norm_ne_zero_iff.1 (h1 _ ((hm _).1 hξ) ▸ one_ne_zero))
  · rw [twist_eq_zero_iff hη, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : ‖η‖ = ρ := (sq_eq_sq₀ (norm_nonneg _) hρ.le).1 (h1.trans hρ2.symm)
      refine ⟨η / ‖η‖, (hm _).2 h2, ?_⟩
      rw [h3, mul_div_cancel₀ _ hρ0]
    · rintro ⟨ξ, hξ, rfl⟩
      rw [hm] at hξ
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, h1 ξ hξ, mul_one,
        mul_div_cancel_left₀ _ hρ0]
      exact ⟨hρ2, hξ⟩

/-- **Twisted functions**: a smooth function `W` of the direction without zeros that winds `k` times
is near the origin the restriction of a bounded function which is one outside the unit disc and has
`k` transverse zeros, of one sign. -/
theorem exists_twisted {W : ℂ → ℂ} {k : ℤ} (hW : ∀ η ≠ 0, ContDiffAt ℝ ∞ W η)
    (hom : ∀ η ≠ 0, W (η / ‖η‖) = W η)
    (hlog : ContinuousLog.HasLogOn (fun η => W η * η ^ (-k)) (Metric.sphere 0 1)) :
    ∃ (G : ℂ → ℂ) (B : ℝ) (Z : Finset ℂ), (∀ η ≠ 0, ContDiffAt ℝ ∞ G η) ∧
      (∀ η ≠ 0, ‖G η‖ ≤ B) ∧ (∀ η, 1 ≤ ‖η‖ → G η = 1) ∧
      (∀ η ≠ 0, ‖η‖ ≤ 1 / 2 → G η = W η) ∧ Z.card = k.natAbs ∧ (∀ η ∈ Z, η ≠ 0) ∧
      (∀ η ≠ 0, G η = 0 ↔ η ∈ Z) ∧
      ∀ η ∈ Z, ∀ A : ℂ →L[ℝ] ℂ, HasFDerivAt G A η → (SignType.sign A.det : ℤ) = -k.sign := by
  obtain ⟨φ, hφ, hφW⟩ := hlog
  have hdir : ∀ η : ℂ, η ≠ 0 → η / ‖η‖ ∈ Metric.sphere (0 : ℂ) 1 := fun η hη => by
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 hη)]
  let Φ : ℂ → ℂ := fun η => φ (η / ‖η‖)
  have hΦW : ∀ η : ℂ, η ≠ 0 → W η = (η / ‖η‖) ^ k * Complex.exp (Φ η) := fun η hη => by
    have h1 : η / ‖η‖ ≠ 0 := div_ne_zero hη (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hη))
    have h2 : W (η / ‖η‖) * (η / ‖η‖) ^ (-k) = Complex.exp (Φ η) := hφW _ (hdir η hη)
    rw [← h2, hom η hη, mul_left_comm, ← zpow_add₀ h1, add_neg_cancel, zpow_zero, mul_one]
  have hΦ : ∀ η : ℂ, η ≠ 0 → ContDiffAt ℝ ∞ Φ η := fun η hη => by
    refine ContinuousLog.contDiffAt_of_exp_eq
      ((hW η hη).mul (contDiffAt_direction_zpow hη (k := -k))) ?_ ?_
    · have h1 : ContinuousOn Φ {0}ᶜ := hφ.comp (continuousOn_id.div
        (Complex.continuous_ofReal.comp continuous_norm).continuousOn fun η hη =>
          Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hη)) hdir
      exact h1.continuousAt (isOpen_compl_singleton.mem_nhds hη)
    · filter_upwards [isOpen_compl_singleton.mem_nhds hη] with z hz
      have h1 : z / ‖z‖ ≠ 0 := div_ne_zero hz (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))
      rw [hΦW z hz, mul_right_comm, ← zpow_add₀ h1, add_neg_cancel, zpow_zero, one_mul]
  obtain ⟨C, hC⟩ := ((isCompact_sphere (0 : ℂ) 1).image_of_continuousOn hφ).isBounded.exists_norm_le
  have hΦC : ∀ η : ℂ, η ≠ 0 → ‖Φ η‖ ≤ C := fun η hη => hC _ ⟨_, hdir η hη, rfl⟩
  let χ : ℂ → ℝ := fun η => Real.smoothTransition (2 - 4 * ‖η‖ ^ 2)
  obtain ⟨Z, hZc, hZ0, hZ⟩ := exists_finset_twist k
  refine ⟨fun η => twist k η * Complex.exp (χ η * Φ η), 3 * Real.exp C, Z, fun η hη => ?_,
    fun η hη => ?_, fun η hη => ?_, fun η hη hη' => ?_, hZc, hZ0, fun η hη => ?_,
    fun η hη A hA => ?_⟩
  · refine (contDiffAt_twist hη).mul (((Complex.ofRealCLM.contDiff.contDiffAt.comp η
      (Real.smoothTransition.contDiff.contDiffAt.comp η
        (contDiffAt_const.sub (contDiffAt_const.mul ((contDiffAt_norm ℝ hη).pow 2))))).mul
          (hΦ η hη)).cexp)
  · rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul (norm_twist_le hη) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by norm_num)
    rw [Complex.re_ofReal_mul]
    have h1 := Real.smoothTransition.nonneg (2 - 4 * ‖η‖ ^ 2)
    have h2 := Real.smoothTransition.le_one (2 - 4 * ‖η‖ ^ 2)
    have h3 := (Complex.re_le_norm (Φ η)).trans (hΦC η hη)
    have h4 := (norm_nonneg (Φ η)).trans (hΦC η hη)
    change Real.smoothTransition (2 - 4 * ‖η‖ ^ 2) * (Φ η).re ≤ C
    nlinarith
  · beta_reduce
    rw [twist_of_one_le hη, show χ η = 0 from Real.smoothTransition.zero_of_nonpos (by nlinarith)]
    simp
  · beta_reduce
    rw [twist_of_le (by nlinarith [norm_nonneg η]), show χ η = 1 from
      Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg η]), hΦW η hη]
    simp
  · rw [mul_eq_zero, or_iff_left (Complex.exp_ne_zero _), hZ η hη]
  · have h1 := hZ0 η hη
    have h2 := (hZ η h1).2 hη
    refine sign_det_of_twist_eq_zero h1 h2 (hA.congr_of_eventuallyEq ?_)
    have h3 : ‖η‖ ^ 2 = 3 / 4 := ((twist_eq_zero_iff h1).1 h2).1
    have h4 : ∀ᶠ z : ℂ in 𝓝 η, 1 / 2 < ‖z‖ ^ 2 :=
      (by fun_prop : Continuous fun z : ℂ => ‖z‖ ^ 2).continuousAt.eventually_const_lt (by
        beta_reduce
        rw [h3]
        norm_num)
    filter_upwards [h4] with z hz
    rw [show χ z = 0 from Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp

end EmbeddedContact
