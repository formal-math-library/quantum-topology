/-
The factor by which merged levels change a map at east infinity.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.CorrectionTerm
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsPower

/-!
# The merged factor

About the merged puncture `1 + i t₀` the curves near a collision are the exponential of something
regular times one factor: inside a small disc the product of the powers at the points `δ`, outside
the merged power times the exponential of the cut off correction.  The two forms agree near the
circle between, so the factor is continuous in the points and the variable together, vanishes only
at the points, is smooth off them, solves the equation up to the term of the correction and takes
on the edge the rays of the chords.

## Main definitions

* `BorderedFloer.Strips.East.mergedFactor`: the factor.

## Main results

* `BorderedFloer.Strips.East.continuousOn_mergedFactor`: continuity.
* `BorderedFloer.Strips.East.mergedFactor_eq_zero_iff`: the zeros.
* `BorderedFloer.Strips.East.equation_mergedFactor`: the equation.
* `BorderedFloer.Strips.East.mergedFactor_axis`: the edge.
-/

open scoped ContDiff Topology Real
open Set Filter Metric Complex SectorPuncture

noncomputable section

namespace BorderedFloer.Strips.East

variable {m : ℕ} {κ δ : Fin m → ℝ} {t₀ ρ : ℝ} {φ : ℝ × ℝ → ℝ} {x : ℝ × ℝ}

open scoped Classical in
/-- The factor of the levels at `t₀ + δ`. -/
def mergedFactor (κ : Fin m → ℝ) (t₀ ρ : ℝ) (φ : ℝ × ℝ → ℝ) (δ : Fin m → ℝ) (x : ℝ × ℝ) : ℂ :=
  if ‖edgeCoord t₀ x‖ < ρ then mergedPower κ δ (edgeCoord t₀ x)
  else upperPower (∑ j, κ j) (edgeCoord t₀ x) * exp (cutCorrection κ t₀ φ δ x)

/-- The coordinate of a point left of the edge is in the closed upper half-plane. -/
theorem edgeCoord_im_nonneg (hx : x.1 ≤ 1) : 0 ≤ (edgeCoord t₀ x).im := by
  simpa [edgeCoord] using hx

/-- The norm of the points bounds each. -/
theorem abs_apply_lt (hδ : ‖δ‖ < ρ) (hρ : ρ ≤ ‖edgeCoord t₀ x‖) (j : Fin m) :
    |δ j| < ‖edgeCoord t₀ x‖ :=
  ((norm_le_pi_norm δ j).trans_lt hδ).trans_le hρ

/-- **The outer form** holds wherever the points are nearer and the cut-off is one. -/
theorem mergedFactor_eq_outer (hone : ∀ y, ‖edgeCoord t₀ y‖ < 2 * ρ → φ y = 1) (hx : x.1 ≤ 1)
    (hδ : ∀ j, |δ j| < ‖edgeCoord t₀ x‖) (h0 : edgeCoord t₀ x ≠ 0) :
    mergedFactor κ t₀ ρ φ δ x =
      upperPower (∑ j, κ j) (edgeCoord t₀ x) * exp (cutCorrection κ t₀ φ δ x) := by
  rw [mergedFactor]
  split_ifs with h
  · rw [mergedPower_eq_exp (edgeCoord_im_nonneg hx) hδ, upperPower_of_ne _ h0, cutCorrection,
      hone x (by linarith [norm_nonneg (edgeCoord t₀ x)]), ofReal_one, one_mul]
  · rfl

/-- **The inner form** holds on the double disc. -/
theorem mergedFactor_eq_inner (hone : ∀ y, ‖edgeCoord t₀ y‖ < 2 * ρ → φ y = 1) (hx : x.1 ≤ 1)
    (hδ : ‖δ‖ < ρ) (hxρ : ‖edgeCoord t₀ x‖ < 2 * ρ) :
    mergedFactor κ t₀ ρ φ δ x = mergedPower κ δ (edgeCoord t₀ x) := by
  rw [mergedFactor]
  split_ifs with h
  · rfl
  · have hb := abs_apply_lt hδ (not_lt.1 h)
    have h0 : edgeCoord t₀ x ≠ 0 := fun e => by
      rw [e, norm_zero, not_lt] at h
      linarith [norm_nonneg δ]
    rw [mergedPower_eq_exp (edgeCoord_im_nonneg hx) hb, upperPower_of_ne _ h0, cutCorrection,
      hone x hxρ, ofReal_one, one_mul]

/-- Off the support of the cut-off the factor does not see the points. -/
theorem mergedFactor_of_cutoff (hρ : ρ ≤ ‖edgeCoord t₀ x‖) (hφ : φ x = 0) :
    mergedFactor κ t₀ ρ φ δ x = upperPower (∑ j, κ j) (edgeCoord t₀ x) := by
  simp [mergedFactor, hρ.not_gt, cutCorrection, hφ]

/-- **The zeros** are the points. -/
theorem mergedFactor_eq_zero_iff (hρ : 0 < ρ) (hδ : ‖δ‖ < ρ) :
    mergedFactor κ t₀ ρ φ δ x = 0 ↔ ∃ j, κ j ≠ 0 ∧ edgeCoord t₀ x = δ j := by
  rw [mergedFactor]
  split_ifs with h
  · exact mergedPower_eq_zero_iff
  · have hne : edgeCoord t₀ x ≠ 0 := fun e => h (by rwa [e, norm_zero])
    simp only [mul_eq_zero, Complex.exp_ne_zero, or_false, upperPower_eq_zero_iff, hne, and_false,
      false_iff, not_exists, not_and]
    intro j _ e
    have := abs_apply_lt hδ (not_lt.1 h) j
    simp [e] at this

/-- The cut off correction is smooth away from the points. -/
theorem contDiffAt_cutCorrection (hφ : ContDiff ℝ ∞ φ)
    (hδ : ∀ j, |δ j| < ‖edgeCoord t₀ x‖) :
    ContDiffAt ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) => cutCorrection κ t₀ φ q.1 q.2) (δ, x) := by
  refine (ofRealCLM.contDiff.comp (hφ.comp contDiff_snd)).contDiffAt.mul ?_
  exact (contDiffAt_correction κ hδ).comp (f := fun q : (Fin m → ℝ) × (ℝ × ℝ) =>
    (q.1, edgeCoord t₀ q.2)) (δ, x)
    (contDiff_fst.prodMk (contDiff_edgeCoord.comp contDiff_snd)).contDiffAt

/-- **Continuity in the points and the variable together.** -/
theorem continuousOn_mergedFactor (hκ : ∀ j, 0 ≤ κ j) (hφ : ContDiff ℝ ∞ φ)
    (hone : ∀ y, ‖edgeCoord t₀ y‖ < 2 * ρ → φ y = 1) :
    ContinuousOn (fun q : (Fin m → ℝ) × (ℝ × ℝ) => mergedFactor κ t₀ ρ φ q.1 q.2)
      (ball 0 ρ ×ˢ {x | x.1 ≤ 1}) := by
  rintro ⟨δ, x⟩ ⟨hδ, hx⟩
  rw [mem_ball_zero_iff] at hδ
  have hρ : 0 < ρ := (norm_nonneg δ).trans_lt hδ
  have hc : Continuous fun q : (Fin m → ℝ) × (ℝ × ℝ) => (q.1, edgeCoord t₀ q.2) :=
    continuous_fst.prodMk ((contDiff_edgeCoord (n := (∞ : ℕ∞ω))).continuous.comp continuous_snd)
  rcases lt_or_ge ‖edgeCoord t₀ x‖ (2 * ρ) with hxρ | hxρ
  · have h := ((continuousAt_mergedPower hκ (δ := δ) (edgeCoord_im_nonneg (t₀ := t₀) hx)).comp
      (f := fun q : (Fin m → ℝ) × (ℝ × ℝ) => (q.1, edgeCoord t₀ q.2)) (x := (δ, x))
        hc.continuousAt).continuousWithinAt (s := ball (0 : Fin m → ℝ) ρ ×ˢ {x | x.1 ≤ 1})
    refine h.congr_of_eventuallyEq ?_ (mergedFactor_eq_inner hone hx hδ hxρ)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((isOpen_lt hc.snd.norm continuous_const).mem_nhds (x := (δ, x)) hxρ)] with q hq hqρ
    exact mergedFactor_eq_inner hone hq.2 (mem_ball_zero_iff.1 hq.1) hqρ
  · have hb : ∀ j, |δ j| < ‖edgeCoord t₀ x‖ :=
      abs_apply_lt hδ (le_trans (by linarith) hxρ)
    have h0 : edgeCoord t₀ x ≠ 0 := fun e => by rw [e, norm_zero] at hxρ; linarith
    have hsum : 0 ≤ ∑ j, κ j := Finset.sum_nonneg fun j _ => hκ j
    have h : ContinuousAt (fun q : (Fin m → ℝ) × (ℝ × ℝ) =>
        upperPower (∑ j, κ j) (edgeCoord t₀ q.2) * exp (cutCorrection κ t₀ φ q.1 q.2)) (δ, x) :=
      (((continuousAt_upperPower hsum (edgeCoord_im_nonneg hx)).comp
        (f := fun q : (Fin m → ℝ) × (ℝ × ℝ) => edgeCoord t₀ q.2) (x := (δ, x))
          hc.snd.continuousAt)).mul (contDiffAt_cutCorrection hφ hb).continuousAt.cexp
    refine h.continuousWithinAt.congr_of_eventuallyEq ?_ (mergedFactor_eq_outer hone hx hb h0)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((isOpen_lt continuous_const hc.snd.norm).mem_nhds (x := (δ, x))
        (show ρ < ‖edgeCoord t₀ x‖ by linarith))] with q hq hqρ
    exact mergedFactor_eq_outer hone hq.2 (abs_apply_lt (mem_ball_zero_iff.1 hq.1) hqρ.le)
      fun e => by rw [e, norm_zero] at hqρ; linarith

/-- **The equation.**  Left of the edge the factor is smooth and solves the equation up to the
term of the correction. -/
theorem equation_mergedFactor (hρ : 0 < ρ) (hφ : ContDiff ℝ ∞ φ)
    (hone : ∀ y, ‖edgeCoord t₀ y‖ < 2 * ρ → φ y = 1) (hδ : ‖δ‖ < ρ) (hx : x.1 < 1) :
    ContDiffAt ℝ ∞ (mergedFactor κ t₀ ρ φ δ) x ∧
      fderiv ℝ (mergedFactor κ t₀ ρ φ δ) x (1, 0) +
          I * fderiv ℝ (mergedFactor κ t₀ ρ φ δ) x (0, 1) =
        mergedFactor κ t₀ ρ φ δ x * correctionTerm κ t₀ φ δ x := by
  have hH : IsOpen {y : ℝ × ℝ | y.1 < 1} := isOpen_lt continuous_fst continuous_const
  have him : ∀ y : ℝ × ℝ, y.1 < 1 → 0 < (edgeCoord t₀ y).im := fun y hy => by
    simpa [edgeCoord] using hy
  have hne : ∀ y : ℝ × ℝ, y.1 < 1 → ∀ r : ℝ, edgeCoord t₀ y ≠ r := fun y hy r e => by
    simpa [e] using him y hy
  have hhol : ∀ {f : ℂ → ℂ}, (∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ f z) →
      ContDiffAt ℝ ∞ (fun y => f (edgeCoord t₀ y)) x ∧
      fderiv ℝ (fun y => f (edgeCoord t₀ y)) x (1, 0) +
          I * fderiv ℝ (fun y => f (edgeCoord t₀ y)) x (0, 1) = 0 := fun {f} hf => by
    have hs : ContDiffAt ℂ ∞ f (edgeCoord t₀ x) :=
      ((DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.im})
        (fun z hz => (hf z hz).differentiableWithinAt)
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (him x hx)))).contDiffAt
    refine ⟨(hs.restrict_scalars ℝ).comp x contDiff_edgeCoord.contDiffAt, ?_⟩
    have hd : HasFDerivAt (fun y => f (edgeCoord t₀ y)) _ x :=
      (hf _ (him x hx)).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_edgeCoord x)
    rw [hd.fderiv]
    simp only [smul_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe,
      Complex.equivRealProdCLM_symm_apply, ofReal_one, ofReal_zero]
    ring_nf
    simp
  rcases lt_or_ge ‖edgeCoord t₀ x‖ (2 * ρ) with hxρ | hxρ
  · have hev : mergedFactor κ t₀ ρ φ δ =ᶠ[𝓝 x] fun y => mergedPower κ δ (edgeCoord t₀ y) := by
      filter_upwards [hH.mem_nhds hx, (isOpen_lt (contDiff_edgeCoord (n := (∞ :
        ℕ∞ω))).continuous.norm
        continuous_const).mem_nhds hxρ] with y hy hyρ
      exact mergedFactor_eq_inner hone (le_of_lt hy) hδ hyρ
    obtain ⟨h1, h2⟩ := hhol (f := mergedPower κ δ) fun z hz =>
      differentiableAt_mergedPower hz.le fun j _ e => by simp [e] at hz
    have hT : correctionTerm κ t₀ φ δ x = 0 := correctionTerm_of_eventuallyEq
      (((isOpen_lt (contDiff_edgeCoord (n := (∞ : ℕ∞ω))).continuous.norm
        continuous_const).eventually_mem hxρ).mono hone)
    refine ⟨h1.congr_of_eventuallyEq hev, ?_⟩
    rw [hev.fderiv_eq, h2, hT, mul_zero]
  · have hb : ∀ j, |δ j| < ‖edgeCoord t₀ x‖ := abs_apply_lt hδ (le_trans (by linarith) hxρ)
    have hev : mergedFactor κ t₀ ρ φ δ =ᶠ[𝓝 x] fun y =>
        upperPower (∑ j, κ j) (edgeCoord t₀ y) * exp (cutCorrection κ t₀ φ δ y) := by
      filter_upwards [hH.mem_nhds hx, (isOpen_lt continuous_const
        (contDiff_edgeCoord (n := (∞ : ℕ∞ω))).continuous.norm).mem_nhds
          (show ρ < ‖edgeCoord t₀ x‖ by linarith)] with y hy hyρ
      exact mergedFactor_eq_outer hone (le_of_lt hy) (abs_apply_lt hδ hyρ.le) (by
        simpa using hne y hy 0)
    obtain ⟨h1, h2⟩ := hhol (f := upperPower (∑ j, κ j)) fun z hz =>
      differentiableAt_upperPower _ hz.le fun e => by simp [e] at hz
    have h3 : ContDiffAt ℝ ∞ (cutCorrection κ t₀ φ δ) x :=
      (contDiffAt_cutCorrection hφ hb).comp (f := fun y : ℝ × ℝ => (δ, y)) x
        (contDiffAt_const.prodMk contDiffAt_id)
    have h4 := equation_cutCorrection (κ := κ) (δ := δ) ((hφ.differentiable (by simp)) x) hb
    refine ⟨(h1.mul h3.cexp).congr_of_eventuallyEq hev, ?_⟩
    have hd : HasFDerivAt (fun y => upperPower (∑ j, κ j) (edgeCoord t₀ y) *
        exp (cutCorrection κ t₀ φ δ y)) _ x := (h1.differentiableAt (by simp)).hasFDerivAt.mul
      (h3.differentiableAt (by simp)).hasFDerivAt.cexp
    rw [hev.fderiv_eq, hev.self_of_nhds, hd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    linear_combination (exp (cutCorrection κ t₀ φ δ x)) * h2 +
      upperPower (∑ j, κ j) (edgeCoord t₀ x) * exp (cutCorrection κ t₀ φ δ x) * h4

/-- **The edge**: the argument counts the exponents of the points above, far out those of all. -/
theorem mergedFactor_axis (hone : ∀ y, ‖edgeCoord t₀ y‖ < 2 * ρ → φ y = 1) (hδ : ‖δ‖ < ρ)
    {s : ℝ} (hs : ∀ j, κ j ≠ 0 → s ≠ δ j) :
    ∃ r : ℝ, 0 < r ∧ mergedFactor κ t₀ ρ φ δ (1, t₀ + s) =
      r * exp (((π * ∑ j, if s < δ j then κ j else 0 : ℝ) : ℂ) * I) := by
  have he : edgeCoord t₀ (1, t₀ + s) = (s : ℂ) := by simp [edgeCoord_one]
  rcases lt_or_ge |s| (2 * ρ) with hsρ | hsρ
  · rw [mergedFactor_eq_inner hone le_rfl hδ (by rw [he]; simpa using hsρ), he]
    exact mergedPower_axis κ δ hs
  have hρ : 0 < ρ := (norm_nonneg δ).trans_lt hδ
  have hb : ∀ j, |δ j| < ‖edgeCoord t₀ (1, t₀ + s)‖ := fun j => by
    rw [he, norm_real, Real.norm_eq_abs]
    linarith [(norm_le_pi_norm δ j).trans_lt hδ, Real.norm_eq_abs (δ j)]
  have hs0 : s ≠ 0 := fun e => by simp [e] at hsρ; linarith
  rw [mergedFactor_eq_outer hone le_rfl hb (by rw [he]; exact ofReal_ne_zero.2 hs0), he,
    upperPower_axis _ hs0]
  refine ⟨|s| ^ (∑ j, κ j) * Real.exp (cutCorrection κ t₀ φ δ (1, t₀ + s)).re,
    mul_pos (Real.rpow_pos_of_pos (abs_pos.2 hs0) _) (Real.exp_pos _), ?_⟩
  have him := cutCorrection_im (κ := κ) (t₀ := t₀) (φ := φ) hb rfl
  have hsum : (π * ∑ j, if s < δ j then κ j else 0) = if s < 0 then π * ∑ j, κ j else 0 := by
    rcases lt_or_gt_of_ne hs0 with h | h
    · rw [if_pos h]
      congr 1
      refine Finset.sum_congr rfl fun j _ => if_pos ?_
      linarith [(abs_le.1 ((norm_le_pi_norm δ j).trans hδ.le)).1, abs_of_neg h]
    · rw [if_neg h.not_gt, Finset.sum_eq_zero, mul_zero]
      intro j _
      exact if_neg (by linarith [(abs_le.1 ((norm_le_pi_norm δ j).trans hδ.le)).2, abs_of_pos h])
  rw [hsum]
  conv_lhs => rw [← re_add_im (cutCorrection κ t₀ φ δ (1, t₀ + s)), him]
  simp only [ofReal_zero, zero_mul, add_zero, ← ofReal_exp, ofReal_mul]
  ring

end BorderedFloer.Strips.East
