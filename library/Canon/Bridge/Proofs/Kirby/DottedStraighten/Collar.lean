/-
The straightening near the sphere is smooth and orientation preserving along radii.
-/
import Canon.Bridge.Proofs.Kirby.DottedStraighten.Germ
import Canon.Bridge.Proofs.Kirby.DottedStraighten.Straighten
import Canon.Lemmas.Analysis.NormalInterpolation

/-!
# The straightening on the collar

At a point `x` of the sphere that the moving of the dots
keeps off the great circle `w = 0`, the
straightening agrees on the radius below `x` with a continuously differentiable map that fixes
the sphere near `x` and pushes nothing faster than linearly towards it; so its Jacobian is
positive at the points `s x` for `s < 1` near `1`.

## Main results

* `Kirby.Straightening.det_pos_of_fixes_sphere`
* `Kirby.Straightening.eventually_straighten_det_pos`
-/

noncomputable section

open Set Metric Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace

namespace Kirby.Straightening

/-- A map that fixes the unit sphere near `x` and sends the radius below `x` at least linearly
into the ball has positive Jacobian at `x`. -/
theorem det_pos_of_fixes_sphere {H : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) (hH : DifferentiableAt ℝ H x)
    (hfix : ∀ᶠ p in 𝓝 x, ‖p‖ = 1 → H p = p) {c : ℝ} (hc : 0 < c)
    (hin : ∀ᶠ s in 𝓝[<] (1 : ℝ), ‖H (s • x)‖ ^ 2 ≤ 1 - c * (1 - s)) :
    0 < LinearMap.det (fderiv ℝ H x : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _) := by
  set L := fderiv ℝ H x
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have hx0 : H x = x := hfix.self_of_nhds hx
  have htan : ∀ v, ⟪x, v⟫ = 0 → L v = v := by
    intro v hv
    have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hn : HasDerivAt (fun t : ℝ => ‖x + t • v‖⁻¹) 0 0 := by
      have h := (hl.norm_sq.sqrt (by simp [hx])).fun_inv (by simp [hx])
      simpa [hv] using h
    set γ : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => ‖x + t • v‖⁻¹ • (x + t • v) with hγ
    have hγd : HasDerivAt γ v 0 := by simpa [hγ, hx] using hn.fun_smul hl
    have hγ0 : γ 0 = x := by simp [hγ, hx]
    have hγn : ∀ᶠ t in 𝓝 (0 : ℝ), ‖γ t‖ = 1 := by
      filter_upwards [hl.continuousAt.norm.eventually
        (eventually_gt_nhds (by simp [hx] : (0 : ℝ) < ‖x + (0 : ℝ) • v‖))] with t ht
      simp only [hγ, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ht.ne']
    have h1 := hH.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγd hγ0.symm
    refine (h1.congr_of_eventuallyEq ?_).unique hγd
    filter_upwards [hγn, (hγ0 ▸ hγd.continuousAt.tendsto).eventually hfix] with t ht hft
    exact (hft ht).symm
  have hL : (L : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _) = LinearMap.id +
      ((innerSL ℝ x).toLinearMap).smulRight (L x - x) := by
    refine LinearMap.ext fun y => ?_
    have h := htan (y - ⟪x, y⟫ • x) (by
      rw [inner_sub_right, real_inner_smul_right, hxx, mul_one, sub_self])
    rw [map_sub, map_smul, sub_eq_iff_eq_add] at h
    simp only [ContinuousLinearMap.coe_coe, LinearMap.add_apply, LinearMap.id_coe, id_eq,
      LinearMap.smulRight_apply, innerSL_apply_apply]
    rw [h, smul_sub]
    abel
  rw [hL, LinearMap.det_id_add_smulRight]
  have hg : HasDerivAt (fun s : ℝ => ‖H (s • x)‖ ^ 2) (2 * ⟪x, L x⟫) 1 := by
    have := (hH.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ)
      ((hasDerivAt_id (1 : ℝ)).smul_const x) (by simp)).norm_sq
    simpa [hx0] using this
  have hle : c ≤ 2 * ⟪x, L x⟫ := by
    refine ge_of_tendsto (hg.tendsto_slope.mono_left (nhdsLT_le_nhdsNE 1)) ?_
    filter_upwards [hin, self_mem_nhdsWithin] with s hs (hs1 : s < 1)
    rw [slope_def_field, le_div_iff_of_neg (by linarith), one_smul, hx0, hx, one_pow]
    linarith
  simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_sub_right, hxx]
  linarith

variable {φ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ} {a : ℝ}

/-- The map over `φ⁻¹` keeps the defect above a multiple of itself near a point of the disc. -/
theorem eventually_le_one_sub_norm_fibreMap_sq (ha : a < 1)
    (hid : ∀ w, a < ‖w‖ → φ w = w) (p₀ : EuclideanSpace ℝ (Fin 4)) :
    ∃ c > 0, ∀ᶠ p in 𝓝 p₀, ‖p‖ < 1 → c * (1 - ‖p‖ ^ 2) ≤ 1 - ‖fibreMap φ p‖ ^ 2 := by
  have hball : ∀ w : ℂ, ‖w‖ < 1 → ‖φ w‖ < 1 :=
    fun _ => norm_lt_one_of_fixed φ.injective ha hid
  have hpos : 0 < stretch φ (secondCoord p₀) := by
    rw [stretch]
    split_ifs with h
    · have h1 := hball _ h
      exact Real.sqrt_pos.2 (div_pos (by nlinarith [norm_nonneg (φ (secondCoord p₀))])
        (by nlinarith [norm_nonneg (secondCoord p₀)]))
    · exact one_pos
  have hc : ContinuousAt (fun p => stretch φ (secondCoord p) ^ 2) p₀ :=
    (((continuousOn_stretch ha isOpen_univ φ.contMDiff.contDiff.continuous.continuousOn
      fun w _ => hid w).continuousAt univ_mem).comp continuous_secondCoord'.continuousAt).pow 2
  refine ⟨stretch φ (secondCoord p₀) ^ 2 / 2, by positivity, ?_⟩
  filter_upwards [hc.eventually (eventually_gt_nhds (half_lt_self (pow_pos hpos 2)))] with p hp hp1
  have hw : ‖secondCoord p‖ < 1 := by
    nlinarith [norm_sq_eq p, norm_nonneg (secondCoord p), norm_nonneg p]
  have h := norm_fibreMap_sub_one hw (hball _ hw)
  have hs : stretch φ (secondCoord p) ^ 2 =
      (1 - ‖φ (secondCoord p)‖ ^ 2) / (1 - ‖secondCoord p‖ ^ 2) := by
    rw [stretch, if_pos hw, Real.sq_sqrt (div_nonneg (by
      nlinarith [hball _ hw, norm_nonneg (φ (secondCoord p))])
      (by nlinarith [norm_nonneg (secondCoord p)]))]
  rw [← hs] at h
  have h1 : 0 ≤ 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  linarith [mul_le_mul_of_nonneg_right hp.le h1]

/-- Near its value at a point of the sphere off `w = 0` the cone over the dots and the slide have
a differentiable germ from inside. -/
theorem exists_straighten_germ (ha : a < 1) (hid : ∀ w, a < ‖w‖ → φ w = w)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) (hw : φ (secondCoord x) ≠ 0) :
    ∃ H : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4), ContDiffAt ℝ 1 H x ∧
      (∀ᶠ p in 𝓝 x, ‖p‖ = 1 → H p = p) ∧
      ∀ᶠ s in 𝓝[<] (1 : ℝ), straighten ha hid =ᶠ[𝓝 (s • x)] H := by
  set F := fibreMap φ with hF
  have hFx : ‖F x‖ = 1 := norm_fibreMap_diffeo ha hid hx
  have hwF : secondCoord (F x) ≠ 0 := by rwa [hF, secondCoord_fibreMap]
  have hz : ‖firstCoord (F x)‖ < 1 := by
    have h := norm_sq_eq (F x)
    rw [hFx] at h
    nlinarith [norm_pos_iff.2 hwF, norm_nonneg (firstCoord (F x))]
  obtain ⟨κ, hκ, hκd, hκe⟩ := exists_factorGerm hz
  have hFd : ContDiff ℝ 1 F := (contDiff_fibreMap ha φ.contMDiff.contDiff
    (fun _ => norm_lt_one_of_fixed φ.injective ha hid) hid).of_le (by simp)
  have hF'd : ContDiff ℝ 1 (fibreMap φ.symm) := (contDiff_fibreMap ha φ.symm.contMDiff.contDiff
    (fun _ => norm_lt_one_of_fixed φ.symm.injective ha (symm_fixed hid))
      (symm_fixed hid)).of_le (by simp)
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hn : ContDiffAt ℝ 1 (fun p : EuclideanSpace ℝ (Fin 4) => ‖p‖) x := contDiffAt_norm ℝ hx0
  have hcone : ContDiffAt ℝ 1 (cone F) x := hn.smul
    (hFd.contDiffAt.comp x ((hn.inv (by rw [hx]; norm_num)).smul contDiffAt_id))
  have hconex : cone F x = F x := cone_of_norm hx
  have hgerm : ContDiffAt ℝ 1 (slideGerm κ) (cone F x) := by
    rw [hconex]
    exact contDiffAt_slideGerm hFx hwF hκ.ne' hκd
  refine ⟨fun p => fibreMap φ.symm (slideGerm κ (cone F p)),
    hF'd.contDiffAt.comp x (hgerm.comp x hcone), ?_, ?_⟩
  · have h1 : ∀ᶠ p in 𝓝 x, secondCoord (F p) ≠ 0 ∧ 0 < κ ‖firstCoord (F p)‖ :=
      ((continuous_secondCoord'.comp hFd.continuous).continuousAt.eventually_ne hwF).and
        ((hκd.continuousAt.comp (f := fun p => firstCoord (F p))
          (continuous_firstCoord.comp hFd.continuous).continuousAt).eventually
            (eventually_gt_nhds hκ))
    filter_upwards [h1] with p hp hp1
    rw [cone_of_norm hp1, slideGerm_of_norm (norm_fibreMap_diffeo ha hid hp1) hp.1 hp.2.ne',
      fibreMap_symm_apply ha hid]
  · have hs0 : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 ≤ s ∧ s < 1 :=
      ((eventually_ge_nhds one_pos).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    filter_upwards [hκe, hs0] with s hs hs1
    have hsn : ‖s • x‖ < 1 := by rw [norm_smul, hx, mul_one, Real.norm_of_nonneg hs1.1]; exact hs1.2
    have hr : ‖firstCoord (cone F (s • x))‖ = s * ‖firstCoord (F x)‖ := by
      rw [cone_smul hx hs1.1, firstCoord_smul, norm_smul, Real.norm_of_nonneg hs1.1]
    have hc : ContinuousAt (fun p => ‖firstCoord (cone F p)‖) (s • x) :=
      (continuous_firstCoord.comp (continuous_cone hFd.continuous
        fun _ => norm_fibreMap_diffeo ha hid)).norm.continuousAt
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hsn,
      (hr ▸ hc.tendsto).eventually hs] with p hp hpk
    have hpc : ‖cone F p‖ < 1 := (norm_cone (fun _ => norm_fibreMap_diffeo ha hid) p).trans_lt hp
    show (if ‖p‖ ≤ 1 then fibreMap φ.symm (slide pushFactor (cone F p)) else p) = _
    rw [if_pos hp.le, slide_eq_slideGerm hpc (hpk (norm_nonneg _))]

/-- **The Jacobian on the collar.**  Below a point of the sphere that the moving of the dots keeps
off `w = 0` the straightening is differentiable with positive Jacobian. -/
theorem eventually_straighten_det_pos (ha : a < 1) (hid : ∀ w, a < ‖w‖ → φ w = w)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) (hw : φ (secondCoord x) ≠ 0) :
    ∀ᶠ s in 𝓝[<] (1 : ℝ), DifferentiableAt ℝ (straighten ha hid) (s • x) ∧
      0 < LinearMap.det
        (fderiv ℝ (straighten ha hid) (s • x) : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _) := by
  obtain ⟨H, hH, hfix, heq⟩ := exists_straighten_germ ha hid hx hw
  have hF : ∀ y, ‖y‖ = 1 → ‖fibreMap φ y‖ = 1 := fun _ => norm_fibreMap_diffeo ha hid
  set F := fibreMap φ with hFdef
  -- the straightening moves the radius at least linearly into the ball
  obtain ⟨c₁, hc₁, hev₁⟩ :=
    eventually_le_one_sub_norm_fibreMap_sq (φ := φ.symm) ha (symm_fixed hid) (F x)
  set r := ‖firstCoord (F x)‖
  have hr : r < 1 := by
    have h := norm_sq_eq (F x)
    rw [hF x hx] at h
    have : 0 < ‖secondCoord (F x)‖ := norm_pos_iff.2 (by rwa [hFdef, secondCoord_fibreMap])
    nlinarith [norm_nonneg (firstCoord (F x))]
  have hk := pushFactor_pos r
  set c₂ := (1 - r ^ 2) / (2 * (1 + (pushFactor r + 1)))
  have hc₂ : 0 < c₂ := div_pos (by nlinarith [norm_nonneg (firstCoord (F x))]) (by linarith)
  have hsx : Tendsto (fun s : ℝ => s • x) (𝓝[<] 1) (𝓝 x) := by
    simpa using ((tendsto_id (α := ℝ)).smul_const x).mono_left (nhdsWithin_le_nhds (a := 1))
  have hslide : Tendsto (fun s : ℝ => slide pushFactor (cone F (s • x))) (𝓝[<] 1) (𝓝 (F x)) := by
    have h := ((continuous_slide continuous_pushFactor pushFactor_pos).comp
      (continuous_cone (continuous_fibreMap_diffeo ha hid) hF)).continuousAt.tendsto.comp hsx
    simpa [Function.comp_def, cone_of_norm hx, hFdef,
      slide_of_one_le pushFactor (show 1 ≤ ‖fibreMap φ x‖ from (hF x hx).ge)] using h
  have hk1 : ∀ᶠ s in 𝓝[<] (1 : ℝ), pushFactor (s * r) < pushFactor r + 1 := by
    have h := (continuous_pushFactor.tendsto r).comp
      (show Tendsto (fun s : ℝ => s * r) (𝓝[<] 1) (𝓝 r) by
        simpa using ((tendsto_id (α := ℝ)).mul_const r).mono_left (nhdsWithin_le_nhds (a := 1)))
    exact h.eventually (eventually_lt_nhds (lt_add_one _))
  have hin : ∀ᶠ s in 𝓝[<] (1 : ℝ), ‖H (s • x)‖ ^ 2 ≤ 1 - c₁ * c₂ * (1 - s) := by
    filter_upwards [heq, hslide.eventually hev₁, hk1, self_mem_nhdsWithin,
      (eventually_ge_nhds one_pos).filter_mono nhdsWithin_le_nhds] with s he h1 h2
      (hs1 : s < 1) hs0
    rw [← he.self_of_nhds]
    show ‖if ‖s • x‖ ≤ 1 then fibreMap φ.symm (slide pushFactor (cone F (s • x))) else s • x‖ ^ 2
      ≤ _
    have hn : ‖s • x‖ = s := by rw [norm_smul, hx, mul_one, Real.norm_of_nonneg hs0]
    rw [if_pos (hn.le.trans hs1.le)]
    have hpc : ‖cone F (s • x)‖ < 1 := by rw [norm_cone hF, hn]; exact hs1
    have h3 := le_one_sub_norm_slide_sq pushFactor_pos hpc
    rw [norm_cone hF, hn, cone_smul hx hs0, firstCoord_smul, norm_smul,
      Real.norm_of_nonneg hs0] at h3
    have h4 := h1 (norm_slide_lt_one pushFactor_pos hpc)
    rw [cone_smul hx hs0] at h4 ⊢
    have h5 : c₂ * (1 - s) ≤ 1 - ‖slide pushFactor (s • F x)‖ ^ 2 := by
      refine le_trans ?_ h3
      have e1 : 1 - r ^ 2 ≤ 1 - (s * r) ^ 2 := by
        have : s * r ≤ r := mul_le_of_le_one_left (norm_nonneg _) hs1.le
        nlinarith [mul_nonneg hs0 (norm_nonneg (firstCoord (F x)))]
      have e2 : 1 - s ≤ 1 - s ^ 2 := by nlinarith
      refine mul_le_mul (div_le_div₀ ((sub_nonneg.2 (by nlinarith [norm_nonneg (firstCoord (F x))]))
        |>.trans e1) e1 (by linarith [pushFactor_pos (s * r)]) (by linarith)) e2 (by linarith)
        (div_nonneg ((sub_nonneg.2 (by nlinarith [norm_nonneg (firstCoord (F x))])).trans e1)
          (by linarith [pushFactor_pos (s * r)]))
    nlinarith [mul_le_mul_of_nonneg_left h5 hc₁.le]
  have hdet := det_pos_of_fixes_sphere hx (hH.differentiableAt one_ne_zero) hfix
    (mul_pos hc₁ hc₂) hin
  have hcont : ContinuousAt (fun p => LinearMap.det
      (fderiv ℝ H p : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _)) x :=
    ContinuousLinearMap.continuous_det.continuousAt.comp'
      (hH.fderiv_right (m := 0) le_rfl).continuousAt
  have hev : ∀ᶠ p in 𝓝 x, DifferentiableAt ℝ H p ∧
      0 < LinearMap.det (fderiv ℝ H p : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _) :=
    ((hH.eventually (by decide)).mono fun p hp => hp.differentiableAt one_ne_zero).and
      (hcont.eventually (eventually_gt_nhds hdet))
  filter_upwards [heq, hsx.eventually hev] with s hs hd
  exact ⟨hd.1.congr_of_eventuallyEq hs, by rw [hs.fderiv_eq]; exact hd.2⟩

end Kirby.Straightening

end
