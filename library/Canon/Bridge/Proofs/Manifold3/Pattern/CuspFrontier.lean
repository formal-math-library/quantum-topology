/-
The outside of a subsurface near a point of its frontier.
-/
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Manifold3.DiscNhds
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion

/-!
# Outside a subsurface

A part of a surface that is an embedded disc near one of its frontier points is a round disc in a
suitable chart, by the Schoenflies theorem. So that point has arbitrarily small neighbourhoods
whose points outside the part form a connected set.

## Main results

* `Manifold3.exists_nhds_isPreconnected_diff`: the neighbourhoods.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Metric Topology Filter Canon

namespace Manifold3

/-- A curvilinear box round a point of a circle is connected outside the circle. -/
private theorem exists_nhds_isPreconnected_diff_closedBall {r : ℝ} (hr : 0 < r) {q : ℂ}
    (hq : ‖q‖ = r) {G : Set ℂ} (hG : G ∈ 𝓝 q) :
    ∃ N ∈ 𝓝 q, N ⊆ G ∧ IsPreconnected (N \ closedBall 0 r) := by
  have hq0 : q ≠ 0 := norm_ne_zero_iff.1 (hq ▸ hr.ne')
  set u : ℂ := q / r
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hu : u ≠ 0 := div_ne_zero hq0 hr0
  have hun : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, hq, div_self hr.ne']
  let f : ℝ × ℝ → ℂ := fun z => (z.1 : ℂ) * u * Complex.exp ((z.2 : ℂ) * Complex.I)
  have hf : Continuous f := by fun_prop
  have hfq : f (r, 0) = q := by simp [f, u, mul_div_cancel₀ _ hr0]
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (hf.continuousAt.preimage_mem_nhds
    (show G ∈ 𝓝 (f (r, 0)) from hfq.symm ▸ hG))
  set δ := min ε r
  have hδ : 0 < δ := lt_min hε hr
  set B : Set (ℝ × ℝ) := Ioo (r - δ) (r + δ) ×ˢ Ioo (-δ) δ
  have hBsub : B ⊆ f ⁻¹' G := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    refine hsub (mem_ball.2 (max_lt ?_ ?_))
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, min_le_left ε r]
    · rw [Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hs.1, hs.2, min_le_left ε r]
  have hnorm : ∀ z ∈ B, ‖f z‖ = z.1 := fun z hz => by
    have : 0 < z.1 := by linarith [hz.1.1, min_le_right ε r]
    simp [f, Complex.norm_exp_ofReal_mul_I, hun, abs_of_pos this]
  refine ⟨f '' B, ?_, image_subset_iff.2 hBsub, ?_⟩
  · let g : ℂ → ℝ × ℝ := fun z => (‖z‖, Complex.arg (z / u))
    have hfg : ∀ z, f (g z) = z := fun z => by
      have h := Complex.norm_mul_exp_arg_mul_I (z / u)
      rw [norm_div, hun, div_one] at h
      show (‖z‖ : ℂ) * u * _ = z
      rw [mul_right_comm, h, div_mul_cancel₀ _ hu]
    have hqu : q / u = (r : ℂ) := by
      simp only [u]
      field_simp
    have hg : ContinuousAt g q := continuous_norm.continuousAt.prodMk
      ((Complex.continuousAt_arg (by rw [hqu]; exact Complex.ofReal_mem_slitPlane.2 hr)).comp
        (continuous_id.div_const u).continuousAt)
    have hgq : g q ∈ B := by
      simp [g, B, hq, hqu, Complex.arg_ofReal_of_nonneg hr.le, hδ]
    filter_upwards [hg.preimage_mem_nhds ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hgq)] with z hz
    exact ⟨g z, hz, hfg z⟩
  · have he : f '' B \ closedBall 0 r = f '' (Ioo r (r + δ) ×ˢ Ioo (-δ) δ) := by
      ext z
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hout⟩
        rw [mem_closedBall_zero_iff, hnorm w hw, not_le] at hout
        exact ⟨w, ⟨⟨hout, hw.1.2⟩, hw.2⟩, rfl⟩
      · rintro ⟨w, ⟨hw₁, hw₂⟩, rfl⟩
        have hw : w ∈ B := ⟨⟨by linarith [hw₁.1], hw₁.2⟩, hw₂⟩
        refine ⟨mem_image_of_mem f hw, ?_⟩
        rw [mem_closedBall_zero_iff, hnorm w hw, not_le]
        exact hw₁.1
    rw [he]
    exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ hf.continuousOn

/-- **Outside a subsurface**: near a frontier point where a part of a surface is an embedded disc,
the points outside the part are connected. -/
theorem exists_nhds_isPreconnected_diff {X : Type*} [TopologicalSpace X] (hX : HasPlaneCharts X)
    {C : Set X} {x : X} (hxC : x ∈ C) (hx : x ∈ closure Cᶜ) (hC : HasDiscNhds C) {U : Set X}
    (hU : U ∈ 𝓝 x) : ∃ N ∈ 𝓝 x, N ⊆ U ∧ IsPreconnected (N \ C) := by
  obtain ⟨φ, hxφ⟩ := hX x
  obtain ⟨γ₀, hγ₀, hγ₀x⟩ := hC ⟨x, hxC⟩
  obtain ⟨γ, hγ, hγx, hγsub⟩ := exists_isEmbedding_closedBall_subset hγ₀ hγ₀x
    (U := Subtype.val ⁻¹' φ.source)
    (continuous_subtype_val.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hxφ))
  obtain ⟨O, hO, hOC, hxO⟩ : ∃ O : Set X, IsOpen O ∧ (∀ y : C, (y : X) ∈ O → y ∈ range γ) ∧
      x ∈ O := by
    obtain ⟨V, hVsub, hV, hxV⟩ := mem_nhds_iff.1 hγx
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hV
    exact ⟨O, hO, fun y hy => hVsub hy, hxV⟩
  have hmem : ∀ y : closedBall (0 : ℂ) 1, (γ y : X) ∈ φ.source := fun y =>
    hγsub (mem_range_self y)
  classical
  let z₀ : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  let d : ℂ → ℂ := fun z =>
    if h : z ∈ closedBall (0 : ℂ) 1 then φ (γ ⟨z, h⟩) else φ (γ z₀)
  have hd : ∀ y : closedBall (0 : ℂ) 1, d y = φ (γ y) := fun y => by
    simp only [d, dif_pos y.2, Subtype.coe_eta]
  have hdc : ContinuousOn d (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (φ.continuousOn.comp_continuous (continuous_subtype_val.comp hγ.continuous) hmem).congr
      fun y => (hd y).symm
  have hdi : InjOn d (closedBall 0 1) := fun a ha b hb h => by
    rw [show d a = φ (γ ⟨a, ha⟩) from hd ⟨a, ha⟩, show d b = φ (γ ⟨b, hb⟩) from hd ⟨b, hb⟩] at h
    exact congrArg Subtype.val (hγ.injective (Subtype.ext (φ.injOn (hmem _) (hmem _) h)))
  have hdk := (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hdc
  obtain ⟨R, hR⟩ := hdk.isBounded.subset_ball 0
  have hR0 : 0 < R := pos_of_mem_ball (hR ⟨0, mem_closedBall_self zero_le_one, rfl⟩)
  obtain ⟨Ψ, -, hΨ⟩ := Jordan.exists_homeomorph_image_ball (half_pos hR0) (by linarith) hdc hdi
    fun z hz => hR (mem_image_of_mem d hz)
  set r := R / 2
  have hr : 0 < r := half_pos hR0
  let e : OpenPartialHomeomorph X ℂ := φ.transHomeomorph Ψ
  have hes : e.source = φ.source := rfl
  have hdisc : Ψ '' (d '' closedBall 0 1) = closedBall 0 r := by
    refine Subset.antisymm ?_ ?_
    · rw [image_image, ← closure_ball (0 : ℂ) one_ne_zero, ← closure_ball (0 : ℂ) hr.ne',
        ← hΨ, image_image]
      refine ContinuousOn.image_closure ?_
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact Ψ.continuous.comp_continuousOn hdc
    · rw [← closure_ball (0 : ℂ) hr.ne', ← hΨ]
      exact closure_minimal (image_mono (image_mono ball_subset_closedBall))
        ((hdk.image Ψ.continuous).isClosed)
  have hrange : ∀ y ∈ e.source, e y ∈ closedBall 0 r → y ∈ Subtype.val '' range γ := by
    intro y hy hey
    obtain ⟨_, ⟨z, hz, rfl⟩, hzy⟩ := hdisc.ge hey
    refine ⟨γ ⟨z, hz⟩, mem_range_self _, φ.injOn (hmem _) hy (Ψ.injective ?_)⟩
    rw [← hd]
    exact hzy
  have hin : ∀ y : C, y ∈ range γ → e y ∈ closedBall 0 r := by
    rintro _ ⟨z, rfl⟩
    rw [← hdisc]
    exact ⟨d z, mem_image_of_mem d z.2, congrArg Ψ (hd z)⟩
  have hxe : x ∈ e.source := hxφ
  have hq : ‖e x‖ = r := by
    refine (mem_closedBall_zero_iff.1 (hin ⟨x, hxC⟩ (mem_of_mem_nhds hγx))).antisymm
      (not_lt.1 fun hlt => ?_)
    obtain ⟨y, hy, hyC⟩ := mem_closure_iff.1 hx (e.source ∩ e ⁻¹' ball 0 r)
      (e.isOpen_inter_preimage isOpen_ball) ⟨hxe, mem_ball_zero_iff.2 hlt⟩
    obtain ⟨z, -, rfl⟩ := hrange y hy.1 (ball_subset_closedBall hy.2)
    exact hyC z.2
  set G : Set ℂ := e.target ∩ e.symm ⁻¹' (U ∩ O)
  have hG : G ∈ 𝓝 (e x) := inter_mem (e.open_target.mem_nhds (e.map_source hxe))
    ((e.continuousAt_symm (e.map_source hxe)).preimage_mem_nhds (by
      rw [e.left_inv hxe]
      exact inter_mem hU (hO.mem_nhds hxO)))
  obtain ⟨N, hN, hNG, hNc⟩ := exists_nhds_isPreconnected_diff_closedBall hr hq hG
  refine ⟨e.symm '' N, ?_, image_subset_iff.2 fun z hz => (hNG hz).2.1, ?_⟩
  · have := e.symm.image_mem_nhds (x := e x) (by simpa using e.map_source hxe) hN
    rwa [e.left_inv hxe] at this
  · have heq : e.symm '' N \ C = e.symm '' (N \ closedBall 0 r) := by
      ext y
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hyC⟩
        refine ⟨z, ⟨hz, fun hzr => hyC ?_⟩, rfl⟩
        obtain ⟨w, -, hw⟩ := hrange _ (e.map_target (hNG hz).1)
          (by rw [e.right_inv (hNG hz).1]; exact hzr)
        exact hw ▸ w.2
      · rintro ⟨z, ⟨hz, hzr⟩, rfl⟩
        refine ⟨mem_image_of_mem _ hz, fun hzC => hzr ?_⟩
        have := hin ⟨_, hzC⟩ (hOC ⟨_, hzC⟩ (hNG hz).2.2)
        rwa [e.right_inv (hNG hz).1] at this
    rw [heq]
    exact hNc.image _ (e.continuousOn_symm.mono fun z hz => (hNG hz.1).1)

end Manifold3
