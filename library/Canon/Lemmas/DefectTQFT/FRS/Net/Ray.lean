/-
A regular smooth curve leaves each of its points along a smooth ray.
-/
import Canon.Lemmas.Analysis.InverseWithin
import Canon.Lemmas.Analysis.RadialGerm
import Canon.Lemmas.DefectTQFT.FRS.Net.Polar
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Rays of regular curves

* `DefectTQFT.Net.contDiffOn_polar`, `DefectTQFT.Net.derivWithin_polar_ne_zero`: a smooth ray is a
  regular curve in its radius, up to the apex.
* `DefectTQFT.Net.exists_ray_of_curve`: a curve smooth on `[0, w]` up to the end `0` with nonzero
  velocity there is, for a short time, a smooth ray with apex its value at `0`, the radius
  increasing with the parameter. No extension of the curve beyond `0` is used.
-/

open Set Metric Real Topology Filter
open scoped ContDiff

namespace DefectTQFT.Net

noncomputable section

/-- The unit vector is a smooth function of the angle. -/
theorem contDiff_dir : ContDiff ℝ ∞ dir := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_cos
  · exact contDiff_sin

/-- The derivative of the unit vector of a varying angle. -/
theorem hasDerivAt_dir_comp {θ : ℝ → ℝ} {θ' ρ : ℝ} (h : HasDerivAt θ θ' ρ) :
    HasDerivAt (fun σ => dir (θ σ)) (θ' • dir (θ ρ + π / 2)) ρ := by
  rw [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ, hasFDerivAt_iff_hasDerivAt]
  fin_cases i
  · simpa [cos_add_pi_div_two, mul_comm] using h.cos
  · simpa [sin_add_pi_div_two, mul_comm] using h.sin

/-- A smooth ray is a smooth curve, up to the apex. -/
theorem contDiffOn_polar {θ : ℝ → ℝ} {R : ℝ} (hθ : ContDiffOn ℝ ∞ θ (Icc 0 R)) (c : Plane) :
    ContDiffOn ℝ ∞ (fun ρ => polar c ρ (θ ρ)) (Icc 0 R) :=
  contDiffOn_const.add (contDiffOn_id.smul (contDiff_dir.comp_contDiffOn hθ))

/-- The velocity of a smooth ray has component `1` along the ray. -/
theorem derivWithin_polar_ne_zero {θ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hθ : ContDiffOn ℝ ∞ θ (Icc 0 R)) (c : Plane) {ρ : ℝ} (hρ : ρ ∈ Icc 0 R) :
    derivWithin (fun σ => polar c σ (θ σ)) (Icc 0 R) ρ ≠ 0 := by
  have h1 : HasDerivWithinAt (fun σ => dir (θ σ))
      (derivWithin θ (Icc 0 R) ρ • dir (θ ρ + π / 2)) (Icc 0 R) ρ := by
    have h := (hasDerivAt_dir_comp (hasDerivAt_id (θ ρ))).scomp_hasDerivWithinAt ρ
      ((hθ.differentiableOn (by simp) ρ hρ).hasDerivWithinAt)
    simpa [Function.comp_def] using h
  have hd : HasDerivWithinAt (fun σ => polar c σ (θ σ))
      (ρ • (derivWithin θ (Icc 0 R) ρ • dir (θ ρ + π / 2)) + (1 : ℝ) • dir (θ ρ)) (Icc 0 R) ρ :=
    ((hasDerivWithinAt_id ρ _).smul h1).const_add c
  rw [hd.derivWithin (uniqueDiffOn_Icc hR ρ hρ)]
  intro h
  have h0 := congrArg (fun v : Plane => v 0 * cos (θ ρ) + v 1 * sin (θ ρ)) h
  simp [cos_add_pi_div_two, sin_add_pi_div_two] at h0
  nlinarith [sin_sq_add_cos_sq (θ ρ)]

/-- Near a nonzero vector there is a smooth angle. -/
theorem exists_smooth_angle {v : Plane} (hv : v ≠ 0) :
    ∃ α : Plane → ℝ, (∀ᶠ w in 𝓝 v, ContDiffAt ℝ ∞ α w) ∧
      ∀ᶠ w in 𝓝 v, ‖w‖ • dir (α w) = w := by
  obtain ⟨t, ht⟩ := exists_polar_eq 0 v
  have ht' : ‖v‖ • dir t = v := by simpa [polar] using ht
  set u : Plane → ℂ := fun w => ((w 0 * cos t + w 1 * sin t : ℝ) : ℂ) +
    ((w 1 * cos t - w 0 * sin t : ℝ) : ℂ) * Complex.I with hu
  have hus : ContDiff ℝ ∞ u := by
    have h0 : ContDiff ℝ ∞ fun w : Plane => w 0 :=
      (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).contDiff
    have h1 : ContDiff ℝ ∞ fun w : Plane => w 1 :=
      (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff
    exact ((Complex.ofRealCLM.contDiff.comp
      ((h0.mul contDiff_const).add (h1.mul contDiff_const)))).add
      ((Complex.ofRealCLM.contDiff.comp
        ((h1.mul contDiff_const).sub (h0.mul contDiff_const))).mul contDiff_const)
  have hnorm : ∀ w, ‖u w‖ = ‖w‖ := fun w => by
    rw [Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    congr 1
    simp [hu, -Complex.ofReal_cos, -Complex.ofReal_sin]
    linear_combination (w 0 ^ 2 + w 1 ^ 2) * sin_sq_add_cos_sq t
  have huv : u v = (‖v‖ : ℂ) := by
    conv_lhs => rw [← ht']
    apply Complex.ext
    · simp [hu, -Complex.ofReal_cos, -Complex.ofReal_sin]
      linear_combination ‖v‖ * sin_sq_add_cos_sq t
    · simp [hu, -Complex.ofReal_cos, -Complex.ofReal_sin]
      ring
  have hslit : u v ∈ Complex.slitPlane := by
    rw [huv]
    exact Or.inl (by simpa using hv)
  have hev : ∀ᶠ w in 𝓝 v, u w ∈ Complex.slitPlane :=
    hus.continuous.continuousAt.eventually_mem (Complex.isOpen_slitPlane.mem_nhds hslit)
  refine ⟨fun w => t + (Complex.log (u w)).im, hev.mono fun w hw => ?_, hev.mono fun w hw => ?_⟩
  · exact contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp w
      (((Complex.contDiffAt_log hw).restrict_scalars ℝ).comp w hus.contDiffAt))
  · have hz0 : u w ≠ 0 := Complex.slitPlane_ne_zero hw
    have hre : ‖w‖ * cos (u w).arg = w 0 * cos t + w 1 * sin t := by
      rw [Complex.cos_arg hz0, hnorm, mul_div_cancel₀ _ (hnorm w ▸ norm_ne_zero_iff.2 hz0)]
      simp [hu, -Complex.ofReal_cos, -Complex.ofReal_sin]
    have him : ‖w‖ * sin (u w).arg = w 1 * cos t - w 0 * sin t := by
      rw [Complex.sin_arg, hnorm, mul_div_cancel₀ _ (hnorm w ▸ norm_ne_zero_iff.2 hz0)]
      simp [hu, -Complex.ofReal_cos, -Complex.ofReal_sin]
    simp only [Complex.log_im]
    ext i
    fin_cases i
    · simp [cos_add]
      linear_combination cos t * hre - sin t * him + w 0 * sin_sq_add_cos_sq t
    · simp [sin_add]
      linear_combination sin t * hre + cos t * him + w 1 * sin_sq_add_cos_sq t

/-- **The ray of a curve.** A curve `γ` that is smooth on `[0, w]`, up to the end `0`, with
nonzero velocity at `0` is a smooth ray with apex `γ 0` for a short time: its distance from `γ 0`
increases on `[0, δ]` up to `R` and takes the value `ρ` at `τ ρ`, where the curve is the point of
angle `θ ρ`; the ray starts in the direction of the velocity. -/
theorem exists_ray_of_curve {γ : ℝ → Plane} {w : ℝ} (hw : 0 < w)
    (hγ : ContDiffOn ℝ ∞ γ (Icc 0 w)) (hv : derivWithin γ (Icc 0 w) 0 ≠ 0) :
    ∃ (θ τ : ℝ → ℝ) (δ R : ℝ), 0 < R ∧ 0 < δ ∧ δ ≤ w ∧ Continuous θ ∧
      ContDiffOn ℝ ∞ θ (Icc 0 R) ∧ Continuous τ ∧ τ 0 = 0 ∧
      ‖derivWithin γ (Icc 0 w) 0‖ • dir (θ 0) = derivWithin γ (Icc 0 w) 0 ∧
      StrictMonoOn (fun t => dist (γ t) (γ 0)) (Icc 0 δ) ∧ dist (γ δ) (γ 0) = R ∧
      (∀ ρ ∈ Icc 0 R, τ ρ ∈ Icc 0 δ ∧ γ (τ ρ) = polar (γ 0) ρ (θ ρ)) ∧
      ∀ t ∈ Icc 0 δ, τ (dist (γ t) (γ 0)) = t := by
  set v := derivWithin γ (Icc 0 w) 0 with hvdef
  obtain ⟨q, hqs, hq0, hzq⟩ := exists_contDiffOn_smul_eq (z := fun t => γ t - γ 0) hw
    (hγ.sub contDiffOn_const) (sub_self _)
  have hq0v : q 0 = v := by rw [hq0, derivWithin_sub_const]
  obtain ⟨α, hα, hαdir⟩ := exists_smooth_angle (hq0v ▸ hv)
  have h0w : (0 : ℝ) ∈ Icc 0 w := left_mem_Icc.2 hw.le
  -- the radius as a function of the parameter
  set r : ℝ → ℝ := fun t => t * ‖q t‖ with hr
  obtain ⟨e₁, he₁, he₁sub⟩ := Metric.mem_nhdsWithin_iff.1 ((hqs.continuousOn 0 h0w).eventually
    ((eventually_ne_nhds (hq0v ▸ hv : q 0 ≠ 0)).and (hα.and hαdir)))
  set e₀ := min (e₁ / 2) w with he₀
  have he₀0 : 0 < e₀ := by positivity
  have he₀w : e₀ ≤ w := min_le_right _ _
  have hsub₀ : Icc 0 e₀ ⊆ Icc 0 w := Icc_subset_Icc_right he₀w
  have hev : ∀ t ∈ Icc 0 e₀, q t ≠ 0 ∧ ContDiffAt ℝ ∞ α (q t) ∧
      ‖q t‖ • dir (α (q t)) = q t := fun t ht => he₁sub ⟨by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    have : e₀ ≤ e₁ / 2 := min_le_left _ _
    linarith [ht.2], hsub₀ ht⟩
  have hrOn : ContDiffOn ℝ ∞ r (Icc 0 e₀) :=
    contDiffOn_id.mul ((hqs.mono hsub₀).norm ℝ fun t ht => (hev t ht).1)
  have hu₀ := uniqueDiffOn_Icc he₀0
  have h00 : (0 : ℝ) ∈ Icc 0 e₀ := left_mem_Icc.2 he₀0.le
  have hr0' : derivWithin r (Icc 0 e₀) 0 = ‖v‖ := by
    have h : HasDerivWithinAt r (1 * ‖q 0‖ + 0 * derivWithin (fun t => ‖q t‖) (Icc 0 e₀) 0)
        (Icc 0 e₀) 0 :=
      (hasDerivWithinAt_id 0 _).mul ((((hqs.mono hsub₀).norm ℝ fun t ht => (hev t ht).1)
        |>.differentiableOn (by simp) 0 h00).hasDerivWithinAt)
    rw [h.derivWithin (hu₀ 0 h00), hq0v]
    ring
  have hdc : ContinuousOn (derivWithin r (Icc 0 e₀)) (Icc 0 e₀) :=
    hrOn.continuousOn_derivWithin hu₀ (by simp)
  obtain ⟨e₂, he₂, he₂sub⟩ := Metric.mem_nhdsWithin_iff.1
    ((hdc 0 h00).eventually_const_lt (u := 0) (by rw [hr0']; exact norm_pos_iff.2 hv))
  set e := min (e₂ / 2) e₀ with he
  have he0 : 0 < e := by positivity
  have hee : e ≤ e₀ := min_le_right _ _
  have hsub : Icc 0 e ⊆ Icc 0 e₀ := Icc_subset_Icc_right hee
  have hpos : ∀ t ∈ Icc 0 e, HasDerivWithinAt r (derivWithin r (Icc 0 e₀) t) (Icc 0 e) t ∧
      0 < derivWithin r (Icc 0 e₀) t := fun t ht =>
    ⟨(hrOn.differentiableOn (by simp) t (hsub ht)).hasDerivWithinAt.mono hsub, he₂sub ⟨by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      have : e ≤ e₂ / 2 := min_le_left _ _
      linarith [ht.2], hsub ht⟩⟩
  have hrc : ContinuousOn r (Icc 0 e) := (hrOn.continuousOn).mono hsub
  have hmono : StrictMonoOn r (Icc 0 e) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hrc
      (f' := derivWithin r (Icc 0 e₀)) (fun t ht => ?_) fun t ht => (hpos t (interior_subset ht)).2
    exact (hpos t (interior_subset ht)).1.mono interior_subset
  have hr00 : r 0 = 0 := by simp [hr]
  have himg : r '' Icc 0 e = Icc 0 (r e) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨hr00 ▸ hmono.monotoneOn (left_mem_Icc.2 he0.le) ht ht.1,
        hmono.monotoneOn ht (right_mem_Icc.2 he0.le) ht.2⟩
    · conv_lhs => rw [← hr00]
      exact intermediate_value_Icc he0.le hrc
  have hre : 0 < r e := hr00 ▸ hmono (left_mem_Icc.2 he0.le) (right_mem_Icc.2 he0.le) he0
  -- the inverse of the radius, on the line by clamping
  have hbij : BijOn r (Icc 0 e) (Icc 0 (r e)) := himg ▸ hmono.injOn.bijOn_image
  let E : Icc 0 e ≃ Icc 0 (r e) := BijOn.equiv r hbij
  have hEc : Continuous E := by
    refine Continuous.subtype_mk ?_ _
    exact hrc.domRestrict
  let Ψ := hEc.homeoOfEquivCompactToT2
  set τ : ℝ → ℝ := fun ρ => (Ψ.symm (projIcc 0 (r e) hre.le ρ) : ℝ) with hτ
  have hτc : Continuous τ := by
    rw [hτ]
    fun_prop
  have hτmem : ∀ ρ, τ ρ ∈ Icc 0 e := fun ρ => (Ψ.symm _).2
  have hrτ : ∀ ρ ∈ Icc 0 (r e), r (τ ρ) = ρ := fun ρ hρ => by
    have h := Ψ.apply_symm_apply (projIcc 0 (r e) hre.le ρ)
    exact (congrArg Subtype.val h).trans (congrArg Subtype.val (projIcc_of_mem hre.le hρ))
  have hτr : ∀ t ∈ Icc 0 e, τ (r t) = t := fun t ht =>
    hmono.injOn (hτmem _) ht (hrτ _ (himg ▸ mem_image_of_mem r ht))
  have hτs : ContDiffOn ℝ ∞ τ (Icc 0 (r e)) := by
    refine (hrOn.mono hsub).of_leftInverse (uniqueDiffOn_Icc he0) (fun t ht => ?_)
      hτc.continuousOn (fun ρ _ => hτmem ρ) hrτ
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (hpos t ht).2.ne'), ?_⟩
    have hL : ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (hpos t ht).2.ne') :
        ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) =
        ContinuousLinearMap.toSpanSingleton ℝ (derivWithin r (Icc 0 e₀) t) := by
      ext
      simp
    rw [hL]
    exact (hpos t ht).1.hasFDerivWithinAt
  have hmem0 : ∀ ρ, τ ρ ∈ Icc 0 e₀ := fun ρ => hsub (hτmem ρ)
  have hθc : Continuous fun ρ => α (q (τ ρ)) := continuous_iff_continuousAt.2 fun ρ =>
    (hev _ (hmem0 ρ)).2.1.continuousAt.comp (f := fun σ => q (τ σ))
      ((hqs.continuousOn.comp_continuous hτc fun σ => hsub₀ (hmem0 σ)).continuousAt)
  have hdist : ∀ t ∈ Icc 0 e, dist (γ t) (γ 0) = r t := fun t ht => by
    have h := hzq t (hsub₀ (hsub ht))
    rw [dist_eq_norm, h, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  have hτ0 : τ 0 = 0 := by
    have h := hτr 0 (left_mem_Icc.2 he0.le)
    rwa [hr00] at h
  refine ⟨fun ρ => α (q (τ ρ)), τ, e, r e, hre, he0, hee.trans he₀w, hθc, ?_, hτc, ?_, ?_, ?_,
    ?_, fun ρ hρ => ⟨hτmem ρ, ?_⟩, fun t ht => ?_⟩
  · exact fun ρ hρ => (hev _ (hmem0 ρ)).2.1.comp_contDiffWithinAt ρ
      ((hqs _ (hsub₀ (hmem0 ρ))).comp ρ (hτs ρ hρ) fun σ _ => hsub₀ (hmem0 σ))
  · exact hτ0
  · simp only
    rw [hτ0]
    have := (hev 0 h00).2.2
    rwa [hq0v] at this ⊢
  · exact hmono.congr fun t ht => (hdist t ht).symm
  · exact hdist e (right_mem_Icc.2 he0.le)
  · have h := hzq (τ ρ) (hsub₀ (hmem0 ρ))
    rw [polar, ← sub_eq_iff_eq_add', h]
    conv_lhs => rw [← (hev _ (hmem0 ρ)).2.2, smul_smul]
    rw [show τ ρ * ‖q (τ ρ)‖ = ρ from hrτ ρ hρ]
  · rw [hdist t ht]
    exact hτr t ht

end

end DefectTQFT.Net
