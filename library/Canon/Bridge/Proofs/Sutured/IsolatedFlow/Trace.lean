/-
The traces on the edge of the discs out of zeros of a flow across a side.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.BackwardLimit
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.LinearBox

/-!
# Exit traces of linear zeros

The disc out of a linear zero with one falling direction meets the edge in a curve, provided no
orbit in the open side runs into the zero; near each of its points this curve is all of the set
of edge points whose backward orbits stay in the side.  The line out of a zero with two falling
directions meets the edge in at most two points.

## Main results

* `Canon.Sutured.IsEdgeFlow.exists_backwardFun`, `IsEdgeFlow.exists_chart_exitTrace`
* `Canon.Sutured.IsEdgeFlow.finite_exitTrace`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- A smaller cube about the origin. -/
theorem coordBox_mono {n : ℕ} {a b : ℝ} (hab : a ≤ b) :
    (coordBox a : Set (EuclideanSpace ℝ (Fin n))) ⊆ coordBox b := fun _ hy l => (hy l).trans hab

/-- Backwards the linear flow of one falling direction shrinks the other two coordinates. -/
theorem linFlow_mem_coordBox_backwards {y : EuclideanSpace ℝ (Fin 3)} {ρ u : ℝ}
    (hy : y ∈ coordBox ρ) (h0 : y 0 = 0) (hu : u ≤ 0) : linFlow 1 u y ∈ coordBox ρ := fun l => by
  rw [linFlow_apply, abs_mul, Real.abs_exp]
  fin_cases l
  · simpa [h0] using (abs_nonneg _).trans (hy 0)
  all_goals
    refine le_trans (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)) (hy _)
    simpa [morseSign] using hu

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h s : N → ℝ} {X : N → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → N → N}
  {p : N} {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))}

namespace IsEdgeFlow

/-- If the orbit of a point at the edge of a cube about a zero cannot stay in the side backwards,
no orbit near the zero off its plane of rising directions stays there backwards. -/
theorem exists_box_leaves (hE : IsEdgeFlow h s X φ) (hc : IsLinearChart X p 1 c)
    {r : ℝ} (hr : 0 < r) (hbox : coordBox r ⊆ c.target)
    (hleave : ∀ y : EuclideanSpace ℝ (Fin 3), |y 0| = r → y 1 = 0 → y 2 = 0 →
      ∃ u ≤ 0, h (φ u (c.symm y)) < 0) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ r ∧
      ∀ y ∈ coordBox ρ, y 0 ≠ 0 → ∃ u ≤ 0, h (φ u (c.symm y)) < 0 := by
  set S : Set (EuclideanSpace ℝ (Fin 3)) :=
    {y ∈ c.target | ∃ u ≤ 0, h (φ u (c.symm y)) < 0} with hS
  have hSo : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hy, u, hu, hneg⟩
    have hcont : ContinuousAt (fun z => h (φ u (c.symm z))) y :=
      ((hE.side.contMDiff.continuous.comp (hE.continuous_time u)).continuousAt).comp
        (c.continuousAt_symm hy)
    filter_upwards [c.open_target.mem_nhds hy, hcont.preimage_mem_nhds (Iio_mem_nhds hneg)]
      with z hz hz'
    exact ⟨hz, u, hu, hz'⟩
  let ψ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun a y =>
    (EuclideanSpace.equiv (Fin 3) ℝ).symm ![a, y 1, y 2]
  have hψ : ∀ a, |a| = r → ψ a 0 ∈ S := fun a ha => by
    refine ⟨hbox fun l => ?_, hleave _ (by simp [ψ, ha]) (by simp [ψ]) (by simp [ψ])⟩
    fin_cases l <;> simp [ψ, ha, hr.le]
  have hnear : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), ψ r y ∈ S ∧ ψ (-r) y ∈ S := by
    have hcψ : ∀ a, Continuous (ψ a) := fun a =>
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun l => by
        fin_cases l
        · exact continuous_const
        · exact (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
        · exact (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous)
    exact ((hcψ r).continuousAt.eventually_mem
      (hSo.mem_nhds (hψ r (abs_of_pos hr)))).and ((hcψ (-r)).continuousAt.eventually_mem
      (hSo.mem_nhds (hψ (-r) (by rw [abs_neg, abs_of_pos hr]))))
  obtain ⟨ρ₀, hρ₀, hsub⟩ := exists_coordBox_subset hnear
  refine ⟨min ρ₀ r, lt_min hρ₀ hr, min_le_right _ _, fun y hy hy0 => ?_⟩
  have hy0' : 0 < |y 0| := abs_pos.2 hy0
  set τ : ℝ := Real.log (r / |y 0|) with hτ
  have hexp : Real.exp τ = r / |y 0| := Real.exp_log (div_pos hr hy0')
  have hτ0 : 0 ≤ τ := Real.log_nonneg <| by
    rw [le_div_iff₀ hy0', one_mul]
    exact (hy 0).trans (min_le_right _ _)
  set z := linFlow 1 (-τ) y with hz
  have hz0 : z 0 = y 0 * (r / |y 0|) := by
    simp [hz, morseSign, hexp, mul_comm]
  have hzabs : |z 0| = r := by
    rw [hz0, abs_mul, abs_div, abs_abs, abs_of_pos hr]
    field_simp
  have hzsmall : ∀ l : Fin 3, l ≠ 0 → |z l| ≤ min ρ₀ r := fun l hl => by
    rw [hz, linFlow_apply, abs_mul, Real.abs_exp]
    refine le_trans (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)) (hy l)
    have : (morseSign 1 l : ℝ) = 1 := by
      simp [morseSign, hl]
    rw [this, one_mul]
    linarith
  have hzbox : z ∈ coordBox r := fun l => by
    by_cases hl : l = 0
    · exact hl ▸ hzabs.le
    · exact (hzsmall l hl).trans (min_le_right _ _)
  set w : EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, z 1, z 2] with hw
  have hwmem : w ∈ coordBox ρ₀ := fun l => by
    fin_cases l
    · simp [hw, hρ₀.le]
    · simpa [hw] using (hzsmall 1 (by decide)).trans (min_le_left _ _)
    · simpa [hw] using (hzsmall 2 (by decide)).trans (min_le_left _ _)
  have hzψ : ∀ a, z 0 = a → ψ a w = z := fun a ha => by
    ext l; fin_cases l <;> simp [ψ, hw, ha]
  have hzS : z ∈ S := by
    rcases (abs_eq hr.le).1 hzabs with he | he
    · exact hzψ r he ▸ (hsub hwmem).1
    · exact hzψ (-r) he ▸ (hsub hwmem).2
  obtain ⟨-, u, hu, hneg⟩ := hzS
  refine ⟨u + -τ, by linarith, ?_⟩
  rw [hE.isFlow.map_add, hc.flow_symm hE.isFlow hE.contMDiff_field hbox
    ((coordBox_mono (min_le_right _ _)) hy) hzbox]
  exact hneg

/-- Near a point whose backward orbit tends to a zero with one falling direction, into which no
orbit in the open side runs, a function constant along the orbits vanishes exactly where the
backward orbits tend to the zero inside the side from some time on; elsewhere they leave it. -/
theorem exists_backwardFun (hE : IsEdgeFlow h s X φ) (hp : 0 < h p) (hp1 : IsLinearZero X p 1)
    (hno : ∀ q, q ≠ p → (∀ t, 0 < h (φ t q)) → ¬ Tendsto (fun t => φ t q) atTop (𝓝 p))
    {x : N} (hlim : Tendsto (fun t => φ t x) atBot (𝓝 p)) :
    ∃ t₀ < 0, ∃ (V : Set N) (g : N → ℝ), IsOpen V ∧ x ∈ V ∧ g x = 0 ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ g V ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0 ∧
      rateAlong X g x = 0 ∧ ∀ x' ∈ V,
        (g x' ≠ 0 → ∃ u ≤ t₀, h (φ u x') < 0) ∧
        (g x' = 0 → (∀ u ≤ t₀, 0 < h (φ u x')) ∧
          Tendsto (fun t => φ t x') atBot (𝓝 p)) := by
  obtain ⟨c, hc⟩ := hp1.exists_chart
  have hφ := hE.isFlow
  have hnhd : c.target ∩ c.symm ⁻¹' {z | 0 < h z} ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 3)) := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ c.target :=
      hc.map_center ▸ c.map_source hc.mem_source
    refine (c.isOpen_inter_preimage_symm hE.side.isOpen_pos).mem_nhds ⟨h0, ?_⟩
    show 0 < h (c.symm 0)
    rwa [← hc.map_center, c.left_inv hc.mem_source]
  obtain ⟨r, hr, hrsub⟩ := exists_coordBox_subset hnhd
  have hbox : coordBox r ⊆ c.target := fun y hy => (hrsub hy).1
  -- the ends of the falling line leave the side backwards
  have hleave : ∀ y : EuclideanSpace ℝ (Fin 3), |y 0| = r → y 1 = 0 → y 2 = 0 →
      ∃ u ≤ 0, h (φ u (c.symm y)) < 0 := by
    intro y hy0 hy1 hy2
    by_contra hall
    push Not at hall
    have hyb : y ∈ coordBox r := fun l => by
      fin_cases l <;> simp [hy0, hy1, hy2, hr.le]
    have hyc := hbox hyb
    have hfwd : ∀ t, 0 ≤ t → linFlow 1 t y ∈ coordBox r := fun t ht l => by
      rw [linFlow_apply, abs_mul, Real.abs_exp]
      fin_cases l
      · refine le_trans (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)) (hyb 0)
        simpa [morseSign] using ht
      · simpa [hy1] using hr.le
      · simpa [hy2] using hr.le
    refine hno (c.symm y) (fun he => ?_) (fun t => ?_) ?_
    · have := congrArg c he
      rw [c.right_inv hyc, hc.map_center] at this
      simp [this] at hy0
      linarith
    · rcases le_or_gt 0 t with ht | ht
      · rw [hc.flow_symm hφ hE.contMDiff_field hbox hyb (hfwd t ht)]
        exact (hrsub (hfwd t ht)).2
      refine (hall t ht.le).lt_of_ne fun h0 => ?_
      rcases le_total (s (φ t (c.symm y))) 0 with hs | hs
      · obtain ⟨u, hneg, hu⟩ :=
          ((hE.eventually_neg_before h0.symm hs).and self_mem_nhdsWithin).exists
        rw [← hφ.map_add] at hneg
        exact (hall _ (by linarith [show u < 0 from hu])).not_gt hneg
      · obtain ⟨u, hneg, hu⟩ := ((hE.eventually_neg_after h0.symm hs).and
          (Ioo_mem_nhdsGT (show (0 : ℝ) < -t by linarith))).exists
        rw [← hφ.map_add] at hneg
        exact (hall _ (by linarith [hu.2])).not_gt hneg
    · refine (hc.tendsto_atTop_iff hφ hE.contMDiff_field hr hbox).2 ⟨0, ?_⟩
      rw [hφ.map_zero, c.right_inv hyc]
      refine ⟨c.map_target hyc, hyb, fun l hl => ?_⟩
      fin_cases l
      · simp [morseSign] at hl
        norm_num at hl
      · exact hy1
      · exact hy2
  obtain ⟨ρ, hρ, hρr, hleaves⟩ := hE.exists_box_leaves hc hr hbox hleave
  -- a time at which the orbit of `x` is in the plane of rising directions near the zero
  obtain ⟨t₁, ht1, ht2, ht3⟩ := (hc.tendsto_atBot_iff hφ hE.contMDiff_field (half_pos hρ)
    fun y hy => hbox (coordBox_mono (by linarith) hy)).1 hlim
  set y₁ := c (φ t₁ x) with hy₁
  have hy10 : y₁ 0 = 0 := ht3 0 (by simp [morseSign])
  set t₀ := min t₁ (-1) with ht₀
  have ht₀neg : t₀ < 0 := (min_le_right _ _).trans_lt (by norm_num)
  have hback : linFlow 1 (t₀ - t₁) y₁ ∈ coordBox (ρ / 2) :=
    linFlow_mem_coordBox_backwards ht2 hy10 (by simp [ht₀])
  have hflow0 : φ t₀ x = c.symm (linFlow 1 (t₀ - t₁) y₁) := by
    rw [← hc.flow_eq hφ hE.contMDiff_field (r := r) hbox ht1
      (coordBox_mono (by linarith) ht2) (coordBox_mono (by linarith) hback), ← hφ.map_add,
      sub_add_cancel]
  have hb0 : linFlow 1 (t₀ - t₁) y₁ ∈ c.target := hbox (coordBox_mono (by linarith) hback)
  set z₀ := c (φ t₀ x) with hz₀
  have hz₀eq : z₀ = linFlow 1 (t₀ - t₁) y₁ := by rw [hz₀, hflow0, c.right_inv hb0]
  have hz₀0 : z₀ 0 = 0 := by simp [hz₀eq, hy10]
  have hx0s : φ t₀ x ∈ c.source := hflow0 ▸ c.map_target hb0
  -- near `x`
  set g : N → ℝ := fun x' => c (φ t₀ x') 0 with hg
  set V : Set N := φ t₀ ⁻¹' (c.source ∩ c ⁻¹' interior (coordBox ρ)) with hV
  have hVo : IsOpen V :=
    (c.isOpen_inter_preimage isOpen_interior).preimage (hE.continuous_time t₀)
  have hxV : x ∈ V := by
    have hz₀mem : z₀ ∈ interior (Metric.ball z₀ (ρ / 2)) := by
      rw [Metric.isOpen_ball.interior_eq]
      exact Metric.mem_ball_self (half_pos hρ)
    refine ⟨hx0s, interior_mono ?_ hz₀mem⟩
    intro y hy l
    have h1 : |y l - z₀ l| ≤ ρ / 2 :=
      le_trans (PiLp.norm_apply_le (y - z₀) l) (mem_ball_iff_norm.1 hy).le
    have h2 : |z₀ l| ≤ ρ / 2 := hz₀eq ▸ hback l
    have h3 := abs_add_le (y l - z₀ l) (z₀ l)
    rw [sub_add_cancel] at h3
    linarith
  have hgs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ g V := by
    have h1 : ContMDiff (𝓡 3) (𝓡 3) ∞ (φ t₀) :=
      hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    exact ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff
      ).comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas hc.mem_atlas).comp h1.contMDiffOn
        fun y hy => hy.1)
  -- the differential
  have hgd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x :=
    (hgs.contMDiffAt (hVo.mem_nhds hxV)).mdifferentiableAt (by simp)
  have hXg : rateAlong X g x = 0 := by
    have hd : HasDerivAt (fun u => g (φ u x)) (rateAlong X g (φ 0 x)) 0 := by
      have hgd0 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g (φ 0 x) := by rwa [hφ.map_zero]
      have h := hgd0.hasMFDerivAt.comp (0 : ℝ) (hφ.isIntegralCurve x 0)
      rw [hasMFDerivAt_iff_hasFDerivAt] at h
      have h1 : HasFDerivAt (fun u => g (φ u x))
          ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (φ 0 x)).comp
            ((1 : ℝ →L[ℝ] ℝ).smulRight (X (φ 0 x)))) 0 := h
      refine h1.hasDerivAt.congr_deriv ?_
      show (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (φ 0 x))
        (((1 : ℝ →L[ℝ] ℝ).smulRight (X (φ 0 x))) 1) = rateAlong X g (φ 0 x)
      rw [ContinuousLinearMap.smulRight_apply, show ((1 : ℝ →L[ℝ] ℝ) 1) = 1 from rfl, one_smul]
      rfl
    have hzero : (fun u => g (φ u x)) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      have hlin : ∀ᶠ u in 𝓝 (0 : ℝ), linFlow 1 u z₀ ∈ coordBox ρ := by
        have hcl : Continuous fun u => linFlow 1 u z₀ :=
          (contDiff_linFlow (i := 1)).continuous.comp (continuous_id.prodMk continuous_const)
        refine hcl.continuousAt.eventually_mem (?_ : coordBox ρ ∈ 𝓝 (linFlow 1 0 z₀))
        rw [linFlow_zero]
        exact mem_interior_iff_mem_nhds.1 hxV.2
      filter_upwards [hlin] with u hu
      show c (φ t₀ (φ u x)) 0 = 0
      rw [← hφ.map_add, add_comm, hφ.map_add, hc.flow_eq hφ hE.contMDiff_field hbox hx0s
        (coordBox_mono hρr (interior_subset hxV.2)) (coordBox_mono hρr hu),
        c.right_inv (hbox (coordBox_mono hρr hu))]
      simp [hz₀0]
    have := hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)
    rwa [hφ.map_zero] at this
  have hgne : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0 := by
    intro hz
    set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    set γ : ℝ → N := fun u => φ (-t₀) (c.symm (z₀ + u • e₀)) with hγ
    have hline : HasDerivAt (fun u : ℝ => z₀ + u • e₀) e₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add z₀
    have hzt : z₀ + (0 : ℝ) • e₀ ∈ c.target := by simpa [hz₀] using c.map_source hx0s
    have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ 0 := by
      refine MDifferentiableAt.comp (0 : ℝ)
        ((hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable
          (by simp) _) ?_
      exact MDifferentiableAt.comp (0 : ℝ)
        ((contMDiffOn_symm_of_mem_maximalAtlas hc.mem_atlas).contMDiffAt
          (c.open_target.mem_nhds hzt) |>.mdifferentiableAt (by simp))
        hline.differentiableAt.mdifferentiableAt
    have hγ0 : γ 0 = x := by
      show φ (-t₀) (c.symm (z₀ + (0 : ℝ) • e₀)) = x
      rw [zero_smul, add_zero, hz₀, c.left_inv hx0s, ← hφ.map_add, neg_add_cancel, hφ.map_zero]
    have hev : (g ∘ γ) =ᶠ[𝓝 0] fun u => u := by
      filter_upwards [hline.continuousAt.eventually_mem (c.open_target.mem_nhds hzt)] with u hu
      show c (φ t₀ (φ (-t₀) (c.symm (z₀ + u • e₀)))) 0 = u
      rw [← hφ.map_add, add_neg_cancel, hφ.map_zero, c.right_inv hu]
      simp [e₀, hz₀0]
    have h1 : HasFDerivAt (g ∘ γ) (0 : ℝ →L[ℝ] ℝ) 0 := by
      have hgd' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g (γ 0) := by rwa [hγ0]
      have h := hgd'.hasMFDerivAt.comp (0 : ℝ) hγd.hasMFDerivAt
      rw [hasMFDerivAt_iff_hasFDerivAt] at h
      refine h.congr_fderiv ?_
      rw [hγ0, hz]
      exact ContinuousLinearMap.zero_comp _
    simpa using ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hev).unique h1.hasDerivAt
  refine ⟨t₀, ht₀neg, V, g, hVo, hxV, hz₀0, hgs, hgne, hXg, fun x' hx'V => ?_⟩
  have hxb : c (φ t₀ x') ∈ coordBox ρ := interior_subset hx'V.2
  refine ⟨fun h0 => ?_, fun hg0 => ⟨fun u hu => ?_, ?_⟩⟩
  · obtain ⟨u, hu, hneg⟩ := hleaves _ hxb h0
    rw [c.left_inv hx'V.1, ← hφ.map_add] at hneg
    exact ⟨_, by linarith, hneg⟩
  · have hmem := linFlow_mem_coordBox_backwards hxb hg0 (show u - t₀ ≤ 0 by linarith)
    have heq := hc.flow_eq hφ hE.contMDiff_field hbox hx'V.1 (coordBox_mono hρr hxb)
      (coordBox_mono hρr hmem)
    rw [← hφ.map_add, sub_add_cancel] at heq
    rw [heq]
    exact (hrsub (coordBox_mono hρr hmem)).2
  · refine (hc.tendsto_atBot_iff hφ hE.contMDiff_field hρ fun y hy =>
      hbox (coordBox_mono hρr hy)).2 ⟨t₀, hx'V.1, hxb, fun l hl => ?_⟩
    have : l = 0 := by
      by_contra hl0
      simp [morseSign, hl0] at hl
      norm_num at hl
    exact this ▸ hg0

/-- At a point of the exit trace of a zero with one falling direction, into which no orbit in the
open side runs, the edge points whose backward orbits stay in the side form a curve: in a chart
the height of the side is the first coordinate and they are the zeros of the first two. -/
theorem exists_chart_exitTrace (hE : IsEdgeFlow h s X φ) (hp : 0 < h p) (hp1 : IsLinearZero X p 1)
    (hno : ∀ q, q ≠ p → (∀ t, 0 < h (φ t q)) → ¬ Tendsto (fun t => φ t q) atTop (𝓝 p))
    {x : N} (hx : x ∈ exitTrace h φ p) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, x ∈ e.source ∧ e x = 0 ∧
      (∀ y ∈ e.source, e y 0 = h y) ∧
      ∀ y ∈ e.source, (y ∈ backwardInside h φ ↔ e y 0 = 0 ∧ e y 1 = 0) ∧
        (y ∈ backwardInside h φ → y ∈ exitTrace h φ p) := by
  obtain ⟨t₀, ht₀neg, V, g, hVo, hxV, hgx, hgs, hgne, hXg, hV⟩ :=
    hE.exists_backwardFun hp hp1 hno hx.2.2
  have hφ := hE.isFlow
  have hgd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x :=
    (hgs.contMDiffAt (hVo.mem_nhds hxV)).mdifferentiableAt (by simp)
  -- between `t₀` and `0` the orbits near `x` are inside
  have hs0 : 0 < s x := (hE.pos_of_mem (hE.exitTrace_subset p hx)).1
  obtain ⟨cr, -, hcr⟩ := hE.rate_edge
  have hneg0 : rateAlong X h (φ 0 x) < 0 := by
    rw [hφ.map_zero, (hcr x hx.1).2, neg_lt_zero]
    exact mul_pos (hcr x hx.1).1 hs0
  have hrc : Continuous fun q : ℝ × N => rateAlong X h (φ q.1 q.2) :=
    (contMDiff_rateAlong hE.side.contMDiff hE.contMDiff_field).continuous.comp hφ.continuous
  obtain ⟨I, hI, W₀, hW₀, hIW⟩ := mem_nhds_prod_iff.1
    (hrc.continuousAt.preimage_mem_nhds (x := ((0 : ℝ), x)) (Iio_mem_nhds hneg0))
  obtain ⟨δ, hδ, hδI⟩ := Metric.mem_nhds_iff.1 hI
  have hmid : ∀ᶠ x' in 𝓝 x, ∀ u ∈ Icc t₀ (-(δ / 2)), 0 < h (φ u x') := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => ?_
    refine (hE.side.contMDiff.continuous.comp (hφ.continuous.comp
      (continuous_snd.prodMk continuous_fst))).continuousAt.eventually (Ioi_mem_nhds ?_)
    exact hx.2.1 u (by linarith [hu.2])
  obtain ⟨W, hWsub, hWo, hxW⟩ := mem_nhds_iff.1 (inter_mem hW₀ hmid)
  have hinside : ∀ x' ∈ W, h x' = 0 → ∀ u ∈ Ico t₀ 0, 0 < h (φ u x') := by
    intro x' hx' hx'0 u hu
    rcases le_or_gt u (-(δ / 2)) with h' | h'
    · exact (hWsub hx').2 u ⟨hu.1, h'⟩
    have hd := fun v => hE.hasDerivAt_height x' v
    have hm : StrictAntiOn (fun v => h (φ v x')) (Icc u 0) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun v _ => (hd v).continuousAt.continuousWithinAt) fun v hv => ?_
      rw [interior_Icc] at hv
      rw [(hd v).deriv]
      refine hIW (show (v, x') ∈ I ×ˢ W₀ from ⟨hδI ?_, (hWsub hx').1⟩)
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_lt]
      constructor <;> linarith [hv.1, hv.2]
    simpa [hφ.map_zero, hx'0] using
      hm (left_mem_Icc.2 hu.2.le) (right_mem_Icc.2 hu.2.le) hu.2
  have hkey : ∀ y ∈ V ∩ W, (y ∈ backwardInside h φ ↔ h y = 0 ∧ g y = 0) ∧
      (y ∈ backwardInside h φ → y ∈ exitTrace h φ p) := by
    rintro x' ⟨hx'V, hx'W⟩
    have h1 : x' ∈ backwardInside h φ → h x' = 0 ∧ g x' = 0 := fun hb => by
      refine ⟨hb.1, by_contra fun h0 => ?_⟩
      obtain ⟨u, hu, hneg⟩ := (hV x' hx'V).1 h0
      exact (hb.2 u (hu.trans ht₀neg.le)).not_gt hneg
    have h2 : h x' = 0 → g x' = 0 → x' ∈ exitTrace h φ p := fun he hg0 => by
      obtain ⟨hpos, hl⟩ := (hV x' hx'V).2 hg0
      refine ⟨he, fun u hu => ?_, hl⟩
      rcases le_or_gt t₀ u with h' | h'
      · exact hinside x' hx'W he u ⟨h', hu⟩
      · exact hpos u h'.le
    exact ⟨⟨h1, fun h0 => hE.exitTrace_subset p (h2 h0.1 h0.2)⟩,
      fun hb => h2 (h1 hb).1 (h1 hb).2⟩
  have hsurj : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, g y)) x) := by
    have hh := (hE.side.contMDiff x).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
    have hXh : rateAlong X h x ≠ 0 := by simpa [hφ.map_zero] using hneg0.ne
    have hsw := surjective_mfderiv_pair hgd hh hgne (v := X x) hXg hXh
    intro w
    obtain ⟨v, hv⟩ := hsw ((show ℝ × ℝ from w).2, (show ℝ × ℝ from w).1)
    refine ⟨v, (mfderiv_pair_apply hh hgd v).trans ?_⟩
    have h' := (mfderiv_pair_apply hgd hh v).symm.trans hv
    exact Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h')
  obtain ⟨e, he, hxe, hsub, he2, hev⟩ := exists_chart_two_functions (hVo.inter hWo) ⟨hxV, hxW⟩
    hE.side.contMDiff.contMDiffOn (hgs.mono inter_subset_left) hsurj
  refine ⟨e, he, hxe, ?_, fun y hy => (hev y hy).1, fun y hy => ?_⟩
  · ext l
    fin_cases l
    · simpa using (hev x hxe).1.trans hx.1
    · simpa using (hev x hxe).2.trans hgx
    · simpa using he2
  · rw [(hev y hy).1, (hev y hy).2]
    exact hkey y (hsub hy)

/-- The exit trace of a zero with two falling directions is finite. -/
theorem finite_exitTrace (hE : IsEdgeFlow h s X φ) (hp : 0 < h p) (hp2 : IsLinearZero X p 2) :
    (exitTrace h φ p).Finite := by
  obtain ⟨c, hc⟩ := hp2.exists_chart
  have hφ := hE.isFlow
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ c.target := hc.map_center ▸ c.map_source hc.mem_source
  obtain ⟨r, hr, hbox⟩ := exists_coordBox_subset (c.open_target.mem_nhds h0)
  let q : Bool → N := fun b =>
    c.symm (EuclideanSpace.single 2 (if b then r else -r))
  have hrep : ∀ x ∈ exitTrace h φ p, ∃ b τ, x = φ τ (q b) := by
    intro x hx
    obtain ⟨t, ht1, ht2, ht3⟩ :=
      (hc.tendsto_atBot_iff hφ hE.contMDiff_field hr hbox).1 hx.2.2
    set y := c (φ t x) with hy
    have hy0 : y 0 = 0 := ht3 0 (by simp [morseSign])
    have hy1 : y 1 = 0 := ht3 1 (by simp [morseSign])
    have hy2 : y 2 ≠ 0 := fun h2 => by
      have hyp : φ t x = p := by
        have : y = 0 := by ext l; fin_cases l <;> simp [hy0, hy1, h2]
        rw [← c.left_inv ht1, ← hy, this, ← hc.map_center, c.left_inv hc.mem_source]
      have hxp : x = p := by
        have h1 := congrArg (φ (-t)) hyp
        rwa [← hφ.map_add, neg_add_cancel, hφ.map_zero, hc.flow_center hφ hE.contMDiff_field]
          at h1
      exact hp.ne' (hxp ▸ hx.1)
    set a := Real.log (r / |y 2|) with ha
    have hexp : Real.exp a = r / |y 2| := Real.exp_log (div_pos hr (abs_pos.2 hy2))
    have hend : linFlow 2 a y = EuclideanSpace.single 2 (if 0 < y 2 then r else -r) := by
      ext l
      fin_cases l
      · simp [hy0]
      · simp [hy1]
      · simp only [linFlow_apply]
        rcases lt_or_gt_of_ne hy2 with hs | hs
        · simp [morseSign, hexp, hs.not_gt, abs_of_neg hs]
          field_simp
        · simp [morseSign, hexp, hs, abs_of_pos hs]
          field_simp
    have hmem : linFlow 2 a y ∈ coordBox r := fun l => by
      rw [hend]
      fin_cases l <;> split_ifs <;> simp [abs_of_pos hr, hr.le]
    have heq := hc.flow_eq hφ hE.contMDiff_field hbox ht1 ht2 hmem
    refine ⟨decide (0 < y 2), -(a + t), ?_⟩
    have hq : q (decide (0 < y 2)) = φ (a + t) x := by
      rw [hφ.map_add, heq, hend]
      simp [q]
    rw [hq, ← hφ.map_add, neg_add_cancel, hφ.map_zero]
  have hsub : ∀ b, ({x | x ∈ exitTrace h φ p ∧ ∃ τ, x = φ τ (q b)}).Subsingleton := by
    intro b
    have key : ∀ x x' τ τ', x ∈ exitTrace h φ p → x' ∈ exitTrace h φ p → x = φ τ (q b) →
        x' = φ τ' (q b) → ¬ τ < τ' := by
      rintro x x' τ τ' hx hx' rfl rfl hlt
      have h1 := hx'.2.1 (τ - τ') (by linarith)
      rw [← hφ.map_add, sub_add_cancel, hx.1] at h1
      exact lt_irrefl _ h1
    rintro x ⟨hx, τ, hτ⟩ x' ⟨hx', τ', hτ'⟩
    rcases lt_trichotomy τ τ' with hl | hl | hl
    · exact absurd hl (key x x' τ τ' hx hx' hτ hτ')
    · rw [hτ, hτ', hl]
    · exact absurd hl (key x' x τ' τ hx' hx hτ' hτ)
  refine ((hsub true).finite.union (hsub false).finite).subset fun x hx => ?_
  obtain ⟨b, τ, hτ⟩ := hrep x hx
  cases b
  · exact Or.inr ⟨hx, τ, hτ⟩
  · exact Or.inl ⟨hx, τ, hτ⟩

end IsEdgeFlow

end Canon.Sutured

end
