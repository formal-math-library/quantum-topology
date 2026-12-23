/-
The secant homotopy of the image of the vertical field of a half space.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The secant homotopy of a map of a half space

Let `Ψ` be a continuously differentiable injective map of the open half space `⟪e, v⟫ > 0` into
itself which is the identity outside a ball. The field `v ↦ DΨ_v e` is joined to the constant
field `e` by the difference quotients `h⁻¹ • (Ψ (v + h • e) - Ψ v)`: for large `h` they have a
positive component along `e`. If `DΨ_v e` has a positive component along `e` near the boundary
plane and `Ψ` tends to the plane there, so do all quotients near the plane. So two fields of
lines which fill the half space and arrive at its boundary from the same side are homotopic
through nonvanishing fields, relative to infinity; no theorem on diffeomorphisms of the ball is
needed.

## Main results

* `FieldTheoryResults.Kuperberg.exists_vertical_homotopy`: the homotopy.
-/

open Set
open scoped RealInnerProductSpace Interval Topology

namespace FieldTheoryResults.Kuperberg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The open half space on the side of `e`. -/
def halfSpace (e : E) : Set E :=
  {v | 0 < ⟪e, v⟫}

/-- The mean of the derivative of `Ψ` along `e` over the segment from `v` to `v + h • e`, which
is the difference quotient of `Ψ` for `h ≠ 0`. -/
noncomputable def secant (Ψ : E → E) (e : E) (v : E) (h : ℝ) : E :=
  ∫ τ in (0 : ℝ)..1, fderiv ℝ Ψ (v + (τ * h) • e) e

variable {Ψ : E → E} {e : E}

/-- The half space is open. -/
theorem isOpen_halfSpace : IsOpen (halfSpace e) :=
  isOpen_lt continuous_const (continuous_const.inner continuous_id)

/-- A half space is closed under moves along its unit normal. -/
theorem add_smul_mem_halfSpace (he : ‖e‖ = 1) {v : E} (hv : v ∈ halfSpace e) {h : ℝ}
    (hh : 0 ≤ h) : v + h • e ∈ halfSpace e := by
  show 0 < ⟪e, v + h • e⟫
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
  have : 0 < ⟪e, v⟫ := hv
  linarith

/-- The derivative along the segment is continuous in its parameter. -/
theorem continuousOn_fderiv_segment (he : ‖e‖ = 1) (hΨ : ContDiffOn ℝ 1 Ψ (halfSpace e)) {v : E}
    (hv : v ∈ halfSpace e) {h : ℝ} (hh : 0 ≤ h) :
    ContinuousOn (fun τ : ℝ => fderiv ℝ Ψ (v + (τ * h) • e) e) (Icc 0 1) :=
  ((hΨ.continuousOn_fderiv_of_isOpen isOpen_halfSpace le_rfl).comp (by fun_prop)
    fun τ hτ => add_smul_mem_halfSpace he hv (mul_nonneg hτ.1 hh)).clm_apply continuousOn_const

/-- The secant spans the difference of the values at the two ends. -/
theorem smul_secant [CompleteSpace E] (he : ‖e‖ = 1) (hΨ : ContDiffOn ℝ 1 Ψ (halfSpace e)) {v : E}
    (hv : v ∈ halfSpace e) {h : ℝ} (hh : 0 ≤ h) :
    h • secant Ψ e v h = Ψ (v + h • e) - Ψ v := by
  have hd : ∀ τ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ => Ψ (v + (τ * h) • e))
        (h • fderiv ℝ Ψ (v + (τ * h) • e) e) τ := by
    intro τ hτ
    rw [uIcc_of_le zero_le_one] at hτ
    have h1 := ((hΨ.differentiableOn (by norm_num)).differentiableAt
      (isOpen_halfSpace.mem_nhds
        (add_smul_mem_halfSpace he hv (mul_nonneg hτ.1 hh)))).hasFDerivAt
    have h2 : HasDerivAt (fun τ : ℝ => v + (τ * h) • e) (h • e) τ := by
      have h3 : HasDerivAt (fun τ : ℝ => τ * h) h τ := by
        simpa using HasDerivAt.mul_const (hasDerivAt_id' τ) h
      simpa using HasDerivAt.const_add v (HasDerivAt.smul_const h3 e)
    simpa [Function.comp_def] using h1.comp_hasDerivAt τ h2
  rw [secant, ← intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact (continuousOn_fderiv_segment he hΨ hv hh).const_smul h

/-- The secant of length `0` is the derivative. -/
theorem secant_zero [CompleteSpace E] (v : E) : secant Ψ e v 0 = fderiv ℝ Ψ v e := by
  simp [secant]

/-- The secant is continuous in the point and the length. -/
theorem continuousOn_secant (he : ‖e‖ = 1) (hΨ : ContDiffOn ℝ 1 Ψ (halfSpace e)) :
    ContinuousOn (fun q : E × ℝ => secant Ψ e q.1 q.2) (halfSpace e ×ˢ Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hD := hΨ.continuousOn_fderiv_of_isOpen isOpen_halfSpace le_rfl
  set clip : ℝ → ℝ := fun τ => projIcc (0 : ℝ) 1 zero_le_one τ
  have hc : Continuous fun p : (halfSpace e ×ˢ Ici (0 : ℝ) : Set (E × ℝ)) × ℝ =>
      fderiv ℝ Ψ ((p.1 : E × ℝ).1 + (clip p.2 * (p.1 : E × ℝ).2) • e) e := by
    refine (hD.comp_continuous ?_ fun p => ?_).clm_apply continuous_const
    · have : Continuous clip := continuous_subtype_val.comp continuous_projIcc
      fun_prop
    · exact add_smul_mem_halfSpace he p.1.2.1
        (mul_nonneg (projIcc (0 : ℝ) 1 zero_le_one p.2).2.1 p.1.2.2)
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume)
    (f := fun (q : (halfSpace e ×ˢ Ici (0 : ℝ) : Set (E × ℝ))) τ =>
      fderiv ℝ Ψ ((q : E × ℝ).1 + (clip τ * (q : E × ℝ).2) • e) e) hc 0 1).congr fun q => ?_
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le zero_le_one] at hτ
  simp [clip, projIcc_of_mem _ hτ]

/-- Away from the plane a self map of the half space which is the identity outside a ball stays
away from the plane. -/
theorem exists_pos_le_inner [ProperSpace E] (he : ‖e‖ = 1) (hc : ContinuousOn Ψ (halfSpace e))
    (hm : MapsTo Ψ (halfSpace e) (halfSpace e)) {R : ℝ}
    (hout : ∀ v ∈ halfSpace e, R ≤ ‖v‖ → Ψ v = v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ v, δ ≤ ⟪e, v⟫ → η ≤ ⟪e, Ψ v⟫ := by
  have hP : ∀ v : E, δ ≤ ⟪e, v⟫ → v ∈ halfSpace e := fun v hv => hδ.trans_le hv
  set K := {v : E | δ ≤ ⟪e, v⟫} ∩ Metric.closedBall 0 (max R δ)
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_left
    (isClosed_le continuous_const (continuous_const.inner continuous_id))
  have hne : K.Nonempty := by
    refine ⟨δ • e, ?_, ?_⟩
    · show δ ≤ ⟪e, δ • e⟫
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    · simp [norm_smul, he, abs_of_pos hδ]
  have hcK : ContinuousOn (fun v => ⟪e, Ψ v⟫) K :=
    continuousOn_const.inner (hc.mono fun v hv => hP v hv.1)
  obtain ⟨v₀, hv₀, hmin⟩ := hK.exists_isMinOn hne hcK
  refine ⟨min ⟪e, Ψ v₀⟫ δ, lt_min (hm (hP v₀ hv₀.1)) hδ, fun v hv => ?_⟩
  rcases le_total ‖v‖ (max R δ) with h | h
  · exact (min_le_left _ _).trans (hmin ⟨hv, mem_closedBall_zero_iff.2 h⟩)
  · rw [hout v (hP v hv) ((le_max_left _ _).trans h)]
    exact (min_le_right _ _).trans hv

/-- The secant of an injective map does not vanish. -/
theorem secant_ne_zero [CompleteSpace E] (he : ‖e‖ = 1) (hΨ : ContDiffOn ℝ 1 Ψ (halfSpace e))
    (hinj : InjOn Ψ (halfSpace e)) (hd : ∀ v ∈ halfSpace e, fderiv ℝ Ψ v e ≠ 0) {v : E}
    (hv : v ∈ halfSpace e) {h : ℝ} (hh : 0 ≤ h) : secant Ψ e v h ≠ 0 := by
  intro h0
  rcases hh.eq_or_lt with rfl | hpos
  · exact hd v hv (secant_zero v ▸ h0)
  · have h1 := smul_secant he hΨ hv hh
    rw [h0, smul_zero, eq_comm, sub_eq_zero] at h1
    have h2 := hinj (add_smul_mem_halfSpace he hv hh) hv h1
    have h3 : h • e = 0 := by simpa using h2
    rcases smul_eq_zero.1 h3 with h4 | h4
    · exact hpos.ne' h4
    · simp [h4] at he

/-- An injective self map of the half space which is the identity outside the ball of radius `R`
moves no point by more than `2 R`. -/
theorem norm_apply_sub_le (hinj : InjOn Ψ (halfSpace e))
    (hm : MapsTo Ψ (halfSpace e) (halfSpace e)) {R : ℝ} (hR : 0 ≤ R)
    (hout : ∀ v ∈ halfSpace e, R ≤ ‖v‖ → Ψ v = v) {v : E} (hv : v ∈ halfSpace e) :
    ‖Ψ v - v‖ ≤ 2 * R := by
  rcases le_or_gt R ‖v‖ with h | h
  · rw [hout v hv h, sub_self, norm_zero]
    positivity
  · rcases le_or_gt R ‖Ψ v‖ with h' | h'
    · have e' := hinj (hm hv) hv (hout _ (hm hv) h')
      rw [e'] at h'
      exact absurd h' (not_le.2 h)
    · exact (norm_sub_le _ _).trans (by linarith)

/-- A long secant has a positive component along `e`. -/
theorem inner_secant_pos_of_long [CompleteSpace E] (he : ‖e‖ = 1)
    (hΨ : ContDiffOn ℝ 1 Ψ (halfSpace e)) (hinj : InjOn Ψ (halfSpace e))
    (hm : MapsTo Ψ (halfSpace e) (halfSpace e)) {R : ℝ} (hR : 0 ≤ R)
    (hout : ∀ v ∈ halfSpace e, R ≤ ‖v‖ → Ψ v = v) {v : E} (hv : v ∈ halfSpace e) {h : ℝ}
    (hlong : 4 * R < h) : 0 < ⟪e, secant Ψ e v h⟫ := by
  have hee : ⟪e, e⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hh : 0 < h := by linarith
  have h1 := congrArg (fun x => ⟪e, x⟫) (smul_secant he hΨ hv hh.le)
  simp only [real_inner_smul_right] at h1
  have h2 : Ψ (v + h • e) - Ψ v = h • e + ((Ψ (v + h • e) - (v + h • e)) - (Ψ v - v)) := by abel
  rw [h2, inner_add_right, real_inner_smul_right, hee, inner_sub_right] at h1
  have h3 := norm_apply_sub_le hinj hm hR hout (add_smul_mem_halfSpace he hv hh.le)
  have h4 := norm_apply_sub_le hinj hm hR hout hv
  have h5 := abs_real_inner_le_norm e (Ψ (v + h • e) - (v + h • e))
  have h6 := abs_real_inner_le_norm e (Ψ v - v)
  rw [he, one_mul, abs_le] at h5 h6
  nlinarith

/-- Near the plane every secant has a positive component along `e`, if the derivative has and the
map tends to the plane. -/
theorem exists_inner_secant_pos [CompleteSpace E] [ProperSpace E] (he : ‖e‖ = 1)
    (hΨ : ContDiffOn ℝ 1 Ψ (halfSpace e)) (hm : MapsTo Ψ (halfSpace e) (halfSpace e)) {R : ℝ}
    (hout : ∀ v ∈ halfSpace e, R ≤ ‖v‖ → Ψ v = v)
    (hnear : ∃ δ > 0, ∀ v ∈ halfSpace e, ⟪e, v⟫ < δ → 0 < ⟪e, fderiv ℝ Ψ v e⟫)
    (hlim : ∀ η > 0, ∃ δ > 0, ∀ v ∈ halfSpace e, ⟪e, v⟫ < δ → ⟪e, Ψ v⟫ < η) :
    ∃ δ > 0, ∀ v ∈ halfSpace e, ⟪e, v⟫ < δ → ∀ h : ℝ, 0 ≤ h → 0 < ⟪e, secant Ψ e v h⟫ := by
  have hee : ⟪e, e⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  obtain ⟨δ, hδ, hpos⟩ := hnear
  obtain ⟨η, hη, hlow⟩ := exists_pos_le_inner he hΨ.continuousOn hm hout hδ
  obtain ⟨δ₁, hδ₁, hup⟩ := hlim η hη
  refine ⟨min δ δ₁, lt_min hδ hδ₁, fun v hv hvδ h hh => ?_⟩
  rcases hh.eq_or_lt with rfl | hpos'
  · rw [secant_zero]
    exact hpos v hv (hvδ.trans_le (min_le_left _ _))
  by_cases hend : ⟪e, v⟫ + h < δ
  · have hseg := continuousOn_fderiv_segment he hΨ hv hh
    have hc : ContinuousOn (fun τ : ℝ => ⟪e, fderiv ℝ Ψ (v + (τ * h) • e) e⟫) (Icc 0 1) :=
      (innerSL ℝ e).continuous.comp_continuousOn hseg
    calc (0 : ℝ) < ∫ τ in (0 : ℝ)..1, ⟪e, fderiv ℝ Ψ (v + (τ * h) • e) e⟫ :=
          intervalIntegral.intervalIntegral_pos_of_pos_on
            (hc.intervalIntegrable_of_Icc zero_le_one) (fun τ hτ => hpos _
              (add_smul_mem_halfSpace he hv (mul_nonneg hτ.1.le hh)) (by
                rw [inner_add_right, real_inner_smul_right, hee, mul_one]
                nlinarith [hτ.2])) one_pos
      _ = _ := (innerSL ℝ e).intervalIntegral_comp_comm
            (hseg.intervalIntegrable_of_Icc zero_le_one)
  · have h1 := congrArg (fun x => ⟪e, x⟫) (smul_secant he hΨ hv hh)
    simp only [real_inner_smul_right, inner_sub_right] at h1
    have h2 := hlow (v + h • e) (by
      rw [inner_add_right, real_inner_smul_right, hee, mul_one]
      linarith)
    have h3 := hup v hv (hvδ.trans_le (min_le_right _ _))
    nlinarith

/-- Far away every secant of bounded length of a map which is the identity outside a ball is
`e`. -/
theorem secant_eq_of_far [CompleteSpace E] (he : ‖e‖ = 1) {R : ℝ}
    (hout : ∀ v ∈ halfSpace e, R ≤ ‖v‖ → Ψ v = v) {v : E} (hv : v ∈ halfSpace e) {h : ℝ}
    (hh : 0 ≤ h) (hfar : R + h < ‖v‖) : secant Ψ e v h = e := by
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, fderiv ℝ Ψ (v + (τ * h) • e) e = e := by
    intro τ hτ
    have hτh : τ * h ≤ h := mul_le_of_le_one_left hh hτ.2
    have hb : R < ‖v + (τ * h) • e‖ := by
      have h1 := norm_sub_norm_le v (-((τ * h) • e))
      rw [sub_neg_eq_add, norm_neg, norm_smul, he, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hτ.1 hh)] at h1
      linarith
    have hev : Ψ =ᶠ[𝓝 (v + (τ * h) • e)] id := by
      filter_upwards [isOpen_halfSpace.mem_nhds
          (add_smul_mem_halfSpace he hv (mul_nonneg hτ.1 hh)),
        (isOpen_lt continuous_const continuous_norm).mem_nhds hb] with w hw hw'
      exact hout w hw hw'.le
    rw [hev.fderiv_eq, fderiv_id]
    rfl
  rw [secant, intervalIntegral.integral_congr (g := fun _ => e) fun τ hτ =>
    hseg τ (by rwa [uIcc_of_le zero_le_one] at hτ)]
  simp

/-- **The secant homotopy.** Let `Ψ` be an injective continuously differentiable map of the
half space on the side of the unit vector `e` into itself with `DΨ e ≠ 0`, which is the identity
outside the ball of radius `R`; near the plane let `DΨ e` have a positive component along `e`,
and let the component of `Ψ` along `e` tend to `0` uniformly. Then `DΨ e` is joined to `e`
through fields without zeros, which equal `e` outside a ball and have a positive component along
`e` near the plane. -/
theorem exists_vertical_homotopy [CompleteSpace E] [ProperSpace E] (he : ‖e‖ = 1)
    (hΨ : ContDiffOn ℝ 1 Ψ (halfSpace e)) (hinj : InjOn Ψ (halfSpace e))
    (hd : ∀ v ∈ halfSpace e, fderiv ℝ Ψ v e ≠ 0)
    (hm : MapsTo Ψ (halfSpace e) (halfSpace e)) {R : ℝ} (hR : 0 < R)
    (hout : ∀ v ∈ halfSpace e, R ≤ ‖v‖ → Ψ v = v)
    (hnear : ∃ δ > 0, ∀ v ∈ halfSpace e, ⟪e, v⟫ < δ → 0 < ⟪e, fderiv ℝ Ψ v e⟫)
    (hlim : ∀ η > 0, ∃ δ > 0, ∀ v ∈ halfSpace e, ⟪e, v⟫ < δ → ⟪e, Ψ v⟫ < η) :
    ∃ (W : E × ℝ → E) (R' δ' : ℝ), 0 < δ' ∧ ContinuousOn W (halfSpace e ×ˢ Icc 0 1) ∧
      (∀ v ∈ halfSpace e, W (v, 0) = fderiv ℝ Ψ v e ∧ W (v, 1) = e) ∧
      (∀ v ∈ halfSpace e, ∀ s ∈ Icc (0 : ℝ) 1, W (v, s) ≠ 0 ∧
        (R' ≤ ‖v‖ → W (v, s) = e) ∧ (⟪e, v⟫ < δ' → 0 < ⟪e, W (v, s)⟫)) := by
  -- the secant grows to the length `h₀` and is then moved straight to `e`
  set h₀ : ℝ := 5 * R
  set len : ℝ → ℝ := fun s => h₀ * min (2 * max s 0) 1
  set mix : ℝ → ℝ := fun s => max (2 * s - 1) 0
  have hee : ⟪e, e⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hlen : ∀ s, 0 ≤ len s ∧ len s ≤ h₀ := fun s =>
    ⟨by positivity, mul_le_of_le_one_right (by positivity) (min_le_right _ _)⟩
  have hlenc : Continuous len := by fun_prop
  have hmixc : Continuous mix := by fun_prop
  have hsec : ContinuousOn (fun q : E × ℝ => secant Ψ e q.1 (len q.2))
      (halfSpace e ×ˢ Icc 0 1) :=
    (continuousOn_secant he hΨ).comp
      ((continuous_fst.prodMk (hlenc.comp continuous_snd)).continuousOn)
      fun q hq => ⟨hq.1, (hlen q.2).1⟩
  obtain ⟨δ, hδ, hcollar⟩ := exists_inner_secant_pos he hΨ hm hout hnear hlim
  refine ⟨fun q => (1 - mix q.2) • secant Ψ e q.1 (len q.2) + mix q.2 • e, R + h₀ + 1, δ, hδ,
    ?_, fun v _ => ⟨?_, ?_⟩, fun v hv s hs => ⟨?_, fun hfar => ?_, fun hvδ => ?_⟩⟩
  · exact (((continuous_const.sub (hmixc.comp continuous_snd)).continuousOn).smul hsec).add
      ((hmixc.comp continuous_snd).smul continuous_const).continuousOn
  · norm_num [mix, len, secant_zero]
  · norm_num [mix]
  · show (1 - mix s) • secant Ψ e v (len s) + mix s • e ≠ 0
    rcases le_or_gt s (1 / 2) with h | h
    · have h1 : mix s = 0 := max_eq_right (by linarith)
      simpa [h1] using secant_ne_zero he hΨ hinj hd hv (hlen s).1
    · intro h0
      have h1 := congrArg (fun x => ⟪e, x⟫) h0
      have h2 : mix s = 2 * s - 1 := max_eq_left (by linarith)
      have h3 : len s = h₀ := by
        simp only [len]
        rw [max_eq_left (by linarith : (0 : ℝ) ≤ s), min_eq_right (by linarith), mul_one]
      simp only [h2, h3, inner_add_right, real_inner_smul_right, hee, inner_zero_right,
        mul_one] at h1
      have h4 := inner_secant_pos_of_long he hΨ hinj hm hR.le hout hv
        (h := h₀) (by simp only [h₀]; linarith)
      nlinarith [hs.2]
  · show (1 - mix s) • secant Ψ e v (len s) + mix s • e = e
    rw [secant_eq_of_far he hout hv (hlen s).1 (by linarith [(hlen s).2]), ← add_smul,
      sub_add_cancel, one_smul]
  · show 0 < ⟪e, (1 - mix s) • secant Ψ e v (len s) + mix s • e⟫
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hee, mul_one]
    have h1 := hcollar v hv hvδ _ (hlen s).1
    have h2 : 0 ≤ mix s := le_max_right _ _
    have h3 : mix s ≤ 1 := max_le (by linarith [hs.2]) zero_le_one
    rcases h3.eq_or_lt with h3 | h3
    · simp [h3]
    · nlinarith

end FieldTheoryResults.Kuperberg
