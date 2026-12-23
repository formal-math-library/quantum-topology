/-
The coordinate of a punctured sphere next to its puncture.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The coordinate of a punctured sphere next to its puncture

The sphere with poles `± i π c` in the coordinate `p` is a cylinder by
`exp (2 π i z) = (p + i π c) / (p - i π c)`, and near `p = ∞` this reads `z = c / p` up to terms
of higher order in `c`.  In the coordinate `u = 1 / p` the map below is exactly `c u` next to
`u = 0` and exactly the cylinder coordinate further out, and is immersed when `c` is small.

## Main results

* `DiscEmbedding.eventually_holeCoord`: for small `c` it is immersed, and stays off the puncture.
-/

open Set Filter Metric Complex Function
open scoped ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- Zero up to `|u| = √2`, one from `|u| = 2` on. -/
def holeBlend (u : ℂ) : ℝ := Real.smoothTransition ((normSq u - 2) / 2)

/-- The cylinder coordinate of the point `1 / u`. -/
def holeLog (c : ℝ) (u : ℂ) : ℂ :=
  (log (1 + (Real.pi * c : ℝ) * I * u) - log (1 - (Real.pi * c : ℝ) * I * u)) /
    (2 * Real.pi * I)

/-- `c u` next to the puncture, the cylinder coordinate further out. -/
def holeCoord (c : ℝ) (u : ℂ) : ℂ := c * u + holeBlend u • (holeLog c u - c * u)

/-- The blend is smooth. -/
theorem contDiff_holeBlend : ContDiff ℝ ∞ holeBlend := by
  refine Real.smoothTransition.contDiff.comp ((ContDiff.sub ?_ contDiff_const).div_const _)
  exact (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)

/-- Next to the puncture nothing is blended in. -/
theorem holeBlend_eq_zero {u : ℂ} (hu : normSq u ≤ 2) : holeBlend u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- Further out it is all blended in. -/
theorem holeBlend_eq_one {u : ℂ} (hu : 4 ≤ normSq u) : holeBlend u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Next to the puncture the coordinate is `c u`. -/
theorem holeCoord_of_le {c : ℝ} {u : ℂ} (hu : normSq u ≤ 2) : holeCoord c u = c * u := by
  simp [holeCoord, holeBlend_eq_zero hu]

/-- Further out it is the cylinder coordinate. -/
theorem holeCoord_of_ge {c : ℝ} {u : ℂ} (hu : 4 ≤ normSq u) : holeCoord c u = holeLog c u := by
  simp [holeCoord, holeBlend_eq_one hu]

private theorem mem_slitPlane_of_norm {w : ℂ} (hw : ‖w‖ < 1) : 1 + w ∈ slitPlane := by
  refine Or.inl ?_
  have := abs_le.1 (abs_re_le_norm w)
  simp only [add_re, one_re]
  linarith

/-- The cylinder coordinate is the cylinder coordinate. -/
theorem exp_holeLog {c : ℝ} {u : ℂ} (h : ‖((Real.pi * c : ℝ) : ℂ) * I * u‖ < 1) :
    exp (2 * Real.pi * I * holeLog c u) =
      (1 + (Real.pi * c : ℝ) * I * u) / (1 - (Real.pi * c : ℝ) * I * u) := by
  have hne : (2 * Real.pi * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  rw [holeLog, mul_div_cancel₀ _ hne, exp_sub, exp_log (slitPlane_ne_zero
    (mem_slitPlane_of_norm h)), exp_log]
  rw [sub_eq_add_neg]
  exact slitPlane_ne_zero (mem_slitPlane_of_norm (by rwa [norm_neg]))

/-- The derivative of the cylinder coordinate. -/
theorem hasDerivAt_holeLog {c : ℝ} {u : ℂ} (h : ‖((Real.pi * c : ℝ) : ℂ) * I * u‖ < 1) :
    HasDerivAt (holeLog c) ((c : ℂ) / (1 - (((Real.pi * c : ℝ) : ℂ) * I * u) ^ 2)) u := by
  set a : ℂ := ((Real.pi * c : ℝ) : ℂ) * I with ha
  have hp := mem_slitPlane_of_norm h
  have hm := mem_slitPlane_of_norm (w := -(a * u)) (by rwa [norm_neg])
  rw [← sub_eq_add_neg] at hm
  have h1 : HasDerivAt (fun z => log (1 + a * z)) (a / (1 + a * u)) u := by
    simpa using (((hasDerivAt_id u).const_mul a).const_add 1).clog (by simpa using hp)
  have h2 : HasDerivAt (fun z => log (1 - a * z)) (-a / (1 - a * u)) u := by
    simpa using (((hasDerivAt_id u).const_mul a).const_sub 1).clog (by simpa using hm)
  refine ((h1.sub h2).div_const (2 * Real.pi * I)).congr_deriv ?_
  have hpne := slitPlane_ne_zero hp
  have hmne := slitPlane_ne_zero hm
  have hq : 1 - (a * u) ^ 2 ≠ 0 := by
    rw [show 1 - (a * u) ^ 2 = (1 + a * u) * (1 - a * u) by ring]
    exact mul_ne_zero hpne hmne
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have h3 : a / (1 + a * u) - -a / (1 - a * u) = 2 * a / (1 - (a * u) ^ 2) := by
    rw [show 1 - (a * u) ^ 2 = (1 + a * u) * (1 - a * u) by ring]
    field_simp
    ring
  rw [h3, ha]
  push_cast
  field_simp

/-- The cylinder coordinate is smooth. -/
theorem contDiffAt_holeLog {c : ℝ} {u : ℂ} (h : ‖((Real.pi * c : ℝ) : ℂ) * I * u‖ < 1) :
    ContDiffAt ℝ ∞ (holeLog c) u := by
  refine ContDiffAt.restrict_scalars ℝ (𝕜' := ℂ) ?_
  have hlog : ∀ {w : ℂ}, w ∈ slitPlane → ContDiffAt ℂ ∞ log w := fun hw => contDiffAt_log hw
  have hm : 1 - ((Real.pi * c : ℝ) : ℂ) * I * u ∈ slitPlane := by
    rw [sub_eq_add_neg]
    exact mem_slitPlane_of_norm (by rwa [norm_neg])
  exact (((hlog (mem_slitPlane_of_norm h)).comp u (f := fun z : ℂ => 1 + _ * z)
    (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))).sub
    ((hlog hm).comp u (f := fun z : ℂ => 1 - _ * z)
      (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)))).div_const _

/-- **For small `c` the coordinate is immersed and stays off the puncture.** -/
theorem eventually_holeCoord : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ u ∈ ball (0 : ℂ) 9,
    ContDiffAt ℝ ∞ (holeCoord c) u ∧ Injective (fderiv ℝ (holeCoord c) u) ∧
      ‖holeCoord c u‖ ≤ 10 * c ∧ (1 < ‖u‖ → c < ‖holeCoord c u‖) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 9).exists_bound_of_continuousOn
    ((contDiff_holeBlend.continuous_fderiv (by simp)).continuousOn)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self (by norm_num)))
  set K : ℝ → ℝ := fun c => 2 * (9 * Real.pi * c) ^ 2
  have hK : Tendsto K (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have : Continuous K := by unfold K; fun_prop
    simpa [K] using this.tendsto 0
  have hsmall : ∀ᶠ c in 𝓝[>] (0 : ℝ), K c * (1 + 9 * C) < 1 ∧ 9 * K c < 1 / 10 ∧
      9 * Real.pi * c ≤ 1 / 2 := by
    have h1 : Tendsto (fun c => K c * (1 + 9 * C)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hK.mul_const (1 + 9 * C)
    have h2 : Tendsto (fun c => 9 * K c) (𝓝[>] 0) (𝓝 0) := by simpa using hK.const_mul 9
    have h3 : Tendsto (fun c : ℝ => 9 * Real.pi * c) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have h4 : Continuous fun c : ℝ => 9 * Real.pi * c := by fun_prop
      simpa using h4.tendsto 0
    exact (h1.eventually (eventually_lt_nhds one_pos)).and
      ((h2.eventually (eventually_lt_nhds (by norm_num))).and
        (h3.eventually (eventually_le_nhds (by norm_num))))
  filter_upwards [hsmall, self_mem_nhdsWithin] with c ⟨hc1, hc2, hc3⟩ hc
  replace hc : 0 < c := hc
  have hK0 : 0 ≤ K c := by positivity
  set dev : ℂ → ℂ := fun u => holeLog c u - c * u with hdev
  have hA : ∀ u ∈ ball (0 : ℂ) 9, ‖((Real.pi * c : ℝ) : ℂ) * I * u‖ ≤ 9 * Real.pi * c := by
    intro u hu
    rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_of_nonneg (by positivity)]
    nlinarith [mem_ball_zero_iff.1 hu, Real.pi_pos, mul_pos Real.pi_pos hc]
  have hA1 : ∀ u ∈ ball (0 : ℂ) 9, ‖((Real.pi * c : ℝ) : ℂ) * I * u‖ < 1 :=
    fun u hu => (hA u hu).trans_lt (by linarith)
  have hd : ∀ u ∈ ball (0 : ℂ) 9, ∃ d : ℂ, HasDerivAt dev d u ∧ ‖d‖ ≤ c * K c := by
    intro u hu
    refine ⟨_, (hasDerivAt_holeLog (hA1 u hu)).sub ((hasDerivAt_id u).const_mul (c : ℂ)), ?_⟩
    set w := (((Real.pi * c : ℝ) : ℂ) * I * u) ^ 2 with hw
    have hw1 : ‖w‖ ≤ (9 * Real.pi * c) ^ 2 := by
      rw [hw, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hA u hu) 2
    have hw2 : 1 / 2 ≤ ‖1 - w‖ := by
      have := norm_sub_norm_le (1 : ℂ) w
      rw [norm_one] at this
      nlinarith
    have hne : 1 - w ≠ 0 := norm_pos_iff.1 (by linarith)
    rw [mul_one, show (c : ℂ) / (1 - w) - c = c * w / (1 - w) by field_simp; ring, norm_div,
      norm_mul, Complex.norm_of_nonneg hc.le, div_le_iff₀ (by linarith)]
    show c * ‖w‖ ≤ c * (2 * (9 * Real.pi * c) ^ 2) * ‖1 - w‖
    nlinarith [mul_le_mul_of_nonneg_left hw1 hc.le,
      mul_le_mul_of_nonneg_left hw2 (show 0 ≤ c * (2 * (9 * Real.pi * c) ^ 2) by positivity)]
  choose! d hd hdn using hd
  have hdev0 : dev 0 = 0 := by simp [hdev, holeLog]
  have hval : ∀ u ∈ ball (0 : ℂ) 9, ‖dev u‖ ≤ 9 * (c * K c) := by
    intro u hu
    have := (convex_ball (0 : ℂ) 9).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hd x hx).hasDerivWithinAt) hdn (mem_ball_self (by norm_num)) hu
    rw [hdev0, sub_zero, sub_zero] at this
    refine this.trans ?_
    rw [mul_comm 9 (c * K c)]
    exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hu).le (by positivity)
  intro u hu
  have hb : 0 ≤ holeBlend u ∧ holeBlend u ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hsmoothdev : ContDiffAt ℝ ∞ dev u :=
    (contDiffAt_holeLog (hA1 u hu)).sub (contDiffAt_const.mul contDiffAt_id)
  have hbd : ‖holeBlend u • dev u‖ ≤ 9 * (c * K c) := by
    rw [norm_smul, Real.norm_of_nonneg hb.1]
    nlinarith [hval u hu, norm_nonneg (dev u)]
  refine ⟨(contDiffAt_const.mul contDiffAt_id).add (contDiff_holeBlend.contDiffAt.smul hsmoothdev),
    ?_, ?_, fun hu1 => ?_⟩
  · have h1 : HasFDerivAt (fun z : ℂ => (c : ℂ) * z)
        ((c : ℂ) • ContinuousLinearMap.id ℝ ℂ) u :=
      ((c : ℂ) • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt
    have h2 : HasFDerivAt dev (d u • (1 : ℂ →L[ℝ] ℂ)) u := (hd u hu).complexToReal_fderiv
    have h3 : HasFDerivAt holeBlend (fderiv ℝ holeBlend u) u :=
      (contDiff_holeBlend.differentiable (by simp) u).hasFDerivAt
    have h0 : HasFDerivAt (holeCoord c) _ u := h1.fun_add (h3.fun_smul h2)
    rw [h0.fderiv, injective_iff_map_eq_zero]
    intro v hv
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      one_apply_eq_self, smul_eq_mul] at hv
    have hn : ‖(c : ℂ) * v‖ ≤ ‖holeBlend u • (d u * v)‖ + ‖fderiv ℝ holeBlend u v • dev u‖ := by
      rw [eq_neg_of_add_eq_zero_left hv, norm_neg]
      exact norm_add_le _ _
    rw [norm_smul, norm_smul, norm_mul, norm_mul, Complex.norm_of_nonneg hc.le,
      Real.norm_of_nonneg hb.1] at hn
    have h4 : ‖fderiv ℝ holeBlend u v‖ ≤ C * ‖v‖ :=
      ((fderiv ℝ holeBlend u).le_opNorm v).trans (mul_le_mul_of_nonneg_right
        (hC u (ball_subset_closedBall hu)) (norm_nonneg _))
    have h5 : holeBlend u * (‖d u‖ * ‖v‖) ≤ c * K c * ‖v‖ :=
      (mul_le_of_le_one_left (by positivity) hb.2).trans
        (mul_le_mul_of_nonneg_right (hdn u hu) (norm_nonneg _))
    have h6 : ‖fderiv ℝ holeBlend u v‖ * ‖dev u‖ ≤ C * ‖v‖ * (9 * (c * K c)) :=
      mul_le_mul h4 (hval u hu) (norm_nonneg _) (by positivity)
    by_contra hne
    have hvpos := norm_pos_iff.2 hne
    nlinarith [mul_lt_mul_of_pos_left hc1 (mul_pos hc hvpos)]
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_of_nonneg hc.le]
    nlinarith [hbd, mem_ball_zero_iff.1 hu]
  · rcases le_or_gt (normSq u) 2 with h2 | h2
    · rw [holeCoord_of_le h2, norm_mul, Complex.norm_of_nonneg hc.le]
      exact lt_mul_of_one_lt_right hc hu1
    · have h43 : (4 / 3 : ℝ) < ‖u‖ := by
        rw [← Complex.sq_norm] at h2
        nlinarith [norm_nonneg u]
      refine lt_of_lt_of_le ?_ (norm_sub_le_norm_add _ _)
      rw [norm_mul, Complex.norm_of_nonneg hc.le]
      nlinarith [hbd]

end DiscEmbedding
