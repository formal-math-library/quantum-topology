/-
Coordinates in which a sheet of a surface is flat and lines are graphs.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.SheetBox

/-!
# Lines near one sheet of a surface

Near a point at which a surface is not parallel to the levels of a linear function `l` there are
coordinates of the whole space in which the surface is a plane and lines remain graphs over the axis
of `l`.  In them a line crosses the surface where its height has a simple zero.

## Main definitions

* `RefinedNotions.EmbeddedLocal.IsSheetChart`: such coordinates.

## Main results

* `RefinedNotions.EmbeddedLocal.exists_isSheetChart`: they exist.
* `RefinedNotions.EmbeddedLocal.IsSheetChart.crossesAt_iff`: crossings are simple zeros.
* `RefinedNotions.EmbeddedLocal.IsSheetChart.sameSide`: curves on one side of the sheet.
-/

open Set Function Filter Metric Topology FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {Ω U : Set (ℂ × ℝ)} {l : ℂ × ℝ →L[ℝ] ℝ} {p : ℂ × ℝ} {γ γ' : ℝ → ℂ × ℝ}

/-- Coordinates `Ψ` of space, with inverse `Φ`, in which lines remain graphs over the axis of `l`,
and the surface `U` is a plane in the ball of radius `r`. -/
structure IsSheetChart (Ω U : Set (ℂ × ℝ)) (l : ℂ × ℝ →L[ℝ] ℝ) (c r : ℝ) (Φ Ψ : ℂ × ℝ → ℂ × ℝ) :
    Prop where
  contDiff : ContDiff ℝ ∞ Φ
  contDiff_inv : ContDiff ℝ ∞ Ψ
  leftInverse : LeftInverse Ψ Φ
  rightInverse : RightInverse Ψ Φ
  apply_eq : ∀ q, l (Φ q) = c + q.1.im
  mem : ∀ q ∈ ball (0 : ℂ × ℝ) r, Φ q ∈ Ω
  mem_iff : ∀ q ∈ ball (0 : ℂ × ℝ) r, Φ q ∈ U ↔ q.2 = 0

namespace IsSheetChart

variable {Φ Ψ : ℂ × ℝ → ℂ × ℝ} {c r t : ℝ}

theorem mem_iff_inv (h : IsSheetChart Ω U l c r Φ Ψ) (hp : Ψ p ∈ ball (0 : ℂ × ℝ) r) :
    p ∈ U ↔ (Ψ p).2 = 0 := by
  rw [← h.mem_iff _ hp, h.rightInverse]

theorem im_inv (h : IsSheetChart Ω U l c r Φ Ψ) (p : ℂ × ℝ) : (Ψ p).1.im = l p - c := by
  rw [eq_sub_iff_add_eq', ← h.apply_eq, h.rightInverse]

/-- A curve crosses the sheet where its height has a simple zero. -/
theorem crossesAt_iff (h : IsSheetChart Ω U l c r Φ Ψ) (hγ : DifferentiableAt ℝ γ t)
    (ht : Ψ (γ t) ∈ ball (0 : ℂ × ℝ) r) (h0 : (Ψ (γ t)).2 = 0) :
    CrossesAt U (deriv γ t) (γ t) ↔ deriv (fun t => (Ψ (γ t)).2) t ≠ 0 := by
  have hΨ := h.contDiff_inv.differentiable (by simp)
  have hΦ := h.contDiff.differentiable (by simp)
  have hd : HasDerivAt (fun t => Ψ (γ t)) (fderiv ℝ Ψ (γ t) (deriv γ t)) t :=
    (hΨ _).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  have hd2 : HasDerivAt (fun t => (Ψ (γ t)).2) (fderiv ℝ Ψ (γ t) (deriv γ t)).2 t :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t hd
  rw [hd2.deriv]
  constructor
  · rintro ⟨V, f, hV, hpV, hf, hUf, hne⟩ h2
    set u := fderiv ℝ Ψ (γ t) (deriv γ t) with hu
    refine hne ?_
    -- a curve in the surface with the same velocity
    have hκ : HasDerivAt (fun s : ℝ => Φ (Ψ (γ t) + s • (u.1, (0 : ℝ)))) (deriv γ t) 0 := by
      have h3 : HasDerivAt (fun s : ℝ => Ψ (γ t) + s • (u.1, (0 : ℝ))) (u.1, 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (u.1, (0 : ℝ))).const_add (Ψ (γ t))
      refine (HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hΦ (Ψ (γ t))).hasFDerivAt h3
        (by simp)).congr_deriv ?_
      rw [show (u.1, (0 : ℝ)) = u from Prod.ext rfl h2.symm, hu]
      have h5 : HasFDerivAt (Φ ∘ Ψ) ((fderiv ℝ Φ (Ψ (γ t))).comp (fderiv ℝ Ψ (γ t))) (γ t) :=
        (hΦ _).hasFDerivAt.comp _ (hΨ _).hasFDerivAt
      rw [h.rightInverse.comp_eq_id] at h5
      exact DFunLike.congr_fun (h5.unique (hasFDerivAt_id _)) (deriv γ t)
    have hc : Tendsto (fun s : ℝ => Ψ (γ t) + s • (u.1, (0 : ℝ))) (𝓝 0) (𝓝 (Ψ (γ t))) := by
      have : Continuous fun s : ℝ => Ψ (γ t) + s • (u.1, (0 : ℝ)) := by fun_prop
      simpa using this.tendsto 0
    have hfκ : HasDerivAt (fun s : ℝ => f (Φ (Ψ (γ t) + s • (u.1, (0 : ℝ)))))
        (fderiv ℝ f (γ t) (deriv γ t)) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        ((hf.contDiffAt (hV.mem_nhds hpV)).differentiableAt (by simp)).hasFDerivAt hκ
        (by simp [h.rightInverse _])
    refine hfκ.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    have hVn : ∀ᶠ q in 𝓝 (Ψ (γ t)), Φ q ∈ V := h.contDiff.continuous.continuousAt.eventually
      (hV.mem_nhds (by rwa [h.rightInverse]))
    filter_upwards [hc.eventually (isOpen_ball.mem_nhds ht), hc.eventually hVn] with s h3 h4
    rw [← hUf _ h4, h.mem_iff _ h3]
    simp [h0]
  · intro hne
    refine ⟨Ψ ⁻¹' ball 0 r, fun p => (Ψ p).2, isOpen_ball.preimage h.contDiff_inv.continuous, ht,
      h.contDiff_inv.snd.contDiffOn, fun p hp => h.mem_iff_inv hp, ?_⟩
    rwa [(hΨ (γ t)).hasFDerivAt.snd.fderiv]

end IsSheetChart

/-- Near a point of the surface at which some vector on which `l` is `1` does not cross it there are
coordinates in which the surface is a plane and lines remain graphs. -/
theorem exists_isSheetChart {x v : ℂ × ℝ} (hΩ : IsOpen Ω) (hxΩ : x ∈ Ω) (hxU : x ∈ U)
    (hs : IsSurfaceAt U x) (hv : l v = 1) (h : ¬ CrossesAt U v x) :
    ∃ Φ Ψ r, 0 < r ∧ IsSheetChart Ω U l (l x) r Φ Ψ ∧ ∀ ρ > 0, ∀ᶠ p in 𝓝 x, Ψ p ∈ ball 0 ρ := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, h1, h2, h0, hl, r, hr, hb⟩ := exists_sheetBox hΩ hxΩ hxU hs hv h
  refine ⟨Φ, Ψ, r, hr, ⟨hΦ, hΨ, h1, h2, hl, fun q hq => (hb q hq).1, fun q hq => (hb q hq).2⟩,
    fun ρ hρ => hΨ.continuous.continuousAt.preimage_mem_nhds ?_⟩
  rw [← h0, h1]
  exact ball_mem_nhds _ hρ

/-- A multiple of a vector that crosses the surface crosses it. -/
theorem CrossesAt.smul {v p : ℂ × ℝ} {k : ℝ} (h : CrossesAt U v p) (hk : k ≠ 0) :
    CrossesAt U (k • v) p := by
  obtain ⟨V, f, hV, hpV, hf, hUf, hd⟩ := h
  exact ⟨V, f, hV, hpV, hf, hUf, by rw [map_smul]; exact smul_ne_zero hk hd⟩

/-- The derivative at a simple zero tells the sign on one side. -/
theorem deriv_mul_sub_mul_pos {k : ℝ → ℝ} {t c y : ℝ} (hk : DifferentiableAt ℝ k t) (h0 : k t = 0)
    (hd : deriv k t ≠ 0) (htc : t ≠ c) (h : ∀ s ∈ uIcc t c, s ≠ t → 0 < k s * y) :
    0 < deriv k t * ((c - t) * y) := by
  have hy : y ≠ 0 := fun hy => by simpa [hy] using h c right_mem_uIcc htc.symm
  refine lt_of_le_of_ne ?_ (mul_ne_zero hd (mul_ne_zero (sub_ne_zero.2 htc.symm) hy)).symm
  -- the slopes towards `c`
  have h1 : Tendsto (fun s : ℝ => t + s * (c - t)) (𝓝[>] 0) (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun s : ℝ => t + s * (c - t) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simpa [sub_eq_zero, htc.symm] using (show s ≠ 0 from (mem_Ioi.1 hs).ne')
  have h2 := ((hasDerivAt_iff_tendsto_slope.1 hk.hasDerivAt).comp h1).mul_const ((c - t) * y)
  refine ge_of_tendsto h2 ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with s hs
  have h3 : t + s * (c - t) ∈ uIcc t c := by
    simpa using (convex_uIcc t c).add_smul_sub_mem left_mem_uIcc right_mem_uIcc ⟨hs.1.le, hs.2⟩
  have h4 := h _ h3 (by simpa [sub_eq_zero, htc.symm] using hs.1.ne')
  simp only [comp_apply, slope_def_field, h0, sub_zero, add_sub_cancel_left]
  have h5 : k (t + s * (c - t)) / (s * (c - t)) * ((c - t) * y) = k (t + s * (c - t)) * y / s := by
    have h6 : c - t ≠ 0 := sub_ne_zero.2 htc.symm
    have h7 : s ≠ 0 := hs.1.ne'
    field_simp
  rw [h5]
  exact div_nonneg h4.le hs.1.le

namespace IsSheetChart

variable {Φ Ψ : ℂ × ℝ → ℂ × ℝ} {c r s t d : ℝ}

/-- A curve near the sheet that meets it only at its start stays on one side. -/
theorem mul_pos_of_mem_uIcc (h : IsSheetChart Ω U l c r Φ Ψ) (hγ : ContDiff ℝ ∞ γ)
    (hb : ∀ s ∈ uIcc t d, Ψ (γ s) ∈ ball (0 : ℂ × ℝ) r) (hU : ∀ s ∈ uIcc t d, γ s ∈ U ↔ s = t)
    (hs : s ∈ uIcc t d) (hst : s ≠ t) : 0 < (Ψ (γ s)).2 * (Ψ (γ d)).2 := by
  by_contra! hle
  have hc : Continuous fun s => (Ψ (γ s)).2 := (h.contDiff_inv.comp hγ).continuous.snd
  have h0 : (0 : ℝ) ∈ uIcc (Ψ (γ s)).2 (Ψ (γ d)).2 := by
    rcases mul_nonpos_iff.1 hle with h1 | h1
    · exact mem_uIcc.2 (Or.inr ⟨h1.2, h1.1⟩)
    · exact mem_uIcc.2 (Or.inl h1)
  obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc hc.continuousOn h0
  have hu' : u ∈ uIcc t d := uIcc_subset_uIcc hs right_mem_uIcc hu
  have hut : u = t := (hU u hu').1 ((h.mem_iff_inv (hb u hu')).2 hu0)
  exact hst (eq_of_mem_uIcc_of_mem_uIcc hs (hut ▸ hu))

/-- Two curves near the sheet that meet it only at their start, transversally, and have the same end
stay on the same side. -/
theorem sameSide (h : IsSheetChart Ω U l c r Φ Ψ) (hγ : ContDiff ℝ ∞ γ) (hγ' : ContDiff ℝ ∞ γ')
    (hb : ∀ s ∈ uIcc t d, Ψ (γ s) ∈ ball (0 : ℂ × ℝ) r)
    (hb' : ∀ s ∈ uIcc t d, Ψ (γ' s) ∈ ball (0 : ℂ × ℝ) r) (hU : ∀ s ∈ uIcc t d, γ s ∈ U ↔ s = t)
    (hU' : ∀ s ∈ uIcc t d, γ' s ∈ U ↔ s = t) (hc : CrossesAt U (deriv γ t) (γ t))
    (hc' : CrossesAt U (deriv γ' t) (γ' t)) (htd : t ≠ d) (hd : γ d = γ' d) (hs : s ∈ uIcc t d) :
    0 < (Ψ (γ s)).2 * (Ψ (γ' s)).2 ∨ ((Ψ (γ s)).2 = 0 ∧ (Ψ (γ' s)).2 = 0 ∧
      0 < deriv (fun t => (Ψ (γ t)).2) s * deriv (fun t => (Ψ (γ' t)).2) s) := by
  have key : ∀ {x y z : ℝ}, 0 < x * z → 0 < y * z → 0 < x * y := fun {x y z} h1 h2 => by
    have h3 := mul_pos h1 h2
    have h4 : 0 < z * z := mul_self_pos.2 fun hz => by simp [hz] at h1
    nlinarith
  have hp := fun s hs hst => h.mul_pos_of_mem_uIcc hγ hb hU (s := s) hs hst
  have hp' := fun s hs hst => h.mul_pos_of_mem_uIcc hγ' hb' hU' (s := s) hs hst
  rw [← hd] at hp'
  by_cases hst : s = t
  · subst hst
    have h0 := (h.mem_iff_inv (hb s hs)).1 ((hU s hs).2 rfl)
    have h0' := (h.mem_iff_inv (hb' s hs)).1 ((hU' s hs).2 rfl)
    have h1 := (h.crossesAt_iff (hγ.differentiable (by simp) s) (hb s hs) h0).1 hc
    have h1' := (h.crossesAt_iff (hγ'.differentiable (by simp) s) (hb' s hs) h0').1 hc'
    have hΨ := fun {f : ℝ → ℂ × ℝ} (hf : ContDiff ℝ ∞ f) =>
      (h.contDiff_inv.comp hf).snd.differentiable (by simp) s
    exact Or.inr ⟨h0, h0', key (deriv_mul_sub_mul_pos (hΨ hγ) h0 h1 htd hp)
      (deriv_mul_sub_mul_pos (hΨ hγ') h0' h1' htd hp')⟩
  · exact Or.inl (key (hp s hs hst) (hp' s hs hst))

end IsSheetChart

end RefinedNotions.EmbeddedLocal
