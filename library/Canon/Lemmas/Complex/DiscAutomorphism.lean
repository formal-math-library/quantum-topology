import Canon.Lemmas.Complex.DiscMoebiusValues
import Canon.Lemmas.Complex.InverseHolomorphic
import Mathlib.Analysis.Complex.Schwarz

/-!
# Holomorphic homeomorphisms of the closed unit disc are Möbius transformations

A homeomorphism of the closed unit disc onto itself which maps the open disc onto itself and is
complex differentiable there is `z ↦ (c z + a) / (1 + ā c z)` with `‖a‖ < 1` and `‖c‖ = 1`
(Schwarz's lemma for the map and for its inverse, after moving the image of `0` back to `0`).
-/

open Set
open scoped ComplexConjugate

namespace Complex

/-- For `‖a‖ < 1` the map `w ↦ (w - a) / (1 - ā w)` sends the open unit disc into itself. -/
theorem norm_sub_div_one_sub_conj_mul_lt_one {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    ‖(w - a) / (1 - conj a * w)‖ < 1 := by
  have hden := one_sub_conj_mul_ne_zero ha hw.le
  rw [norm_div, div_lt_one (norm_pos_iff.2 hden)]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [Complex.sq_norm, Complex.sq_norm]
  have ha' : a.re * a.re + a.im * a.im < 1 := by
    have := Complex.sq_norm a
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg a]
  have hw' : w.re * w.re + w.im * w.im < 1 := by
    have := Complex.sq_norm w
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg w]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  nlinarith [mul_pos (sub_pos.2 ha') (sub_pos.2 hw')]

/-- A bijection `k` of the closed unit disc onto itself which is continuous there, maps the open
disc onto itself and is complex differentiable on it, is a Möbius transformation of the disc. -/
theorem exists_moebius_of_bijOn_closedBall {k : ℂ → ℂ}
    (hk : BijOn k (Metric.closedBall 0 1) (Metric.closedBall 0 1))
    (hc : ContinuousOn k (Metric.closedBall 0 1))
    (hb : BijOn k (Metric.ball 0 1) (Metric.ball 0 1))
    (hd : DifferentiableOn ℂ k (Metric.ball 0 1)) :
    ∃ a c : ℂ, ‖a‖ < 1 ∧ ‖c‖ = 1 ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, k z = (c * z + a) / (1 + conj a * c * z) := by
  classical
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hsub : Metric.ball (0 : ℂ) 1 ⊆ Metric.closedBall 0 1 := Metric.ball_subset_closedBall
  set a : ℂ := k 0 with ha_def
  have ha : ‖a‖ < 1 := mem_ball_zero_iff.1 (hb.mapsTo h0)
  -- the inverse of `k` on the closed disc is continuous, and complex differentiable inside
  set g : ℂ → ℂ := Function.invFunOn k (Metric.closedBall 0 1) with hg_def
  have hgk : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, g (k z) = z := fun z hz =>
    hk.injOn.leftInvOn_invFunOn hz
  have hkg : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, k (g w) = w := fun w hw =>
    Function.invFunOn_eq (hk.surjOn hw)
  have hgmem : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, g w ∈ Metric.closedBall (0 : ℂ) 1 :=
    fun w hw => Function.invFunOn_mem (hk.surjOn hw)
  have hgball : MapsTo g (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hb.surjOn hw
    rw [hgk z (hsub hz)]
    exact hz
  have hgcont : ContinuousOn g (Metric.closedBall 0 1) := by
    rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨k '' (t ∩ Metric.closedBall 0 1), ?_, ?_⟩
    · exact (((isCompact_closedBall (0 : ℂ) 1).inter_left ht).image_of_continuousOn
        (hc.mono inter_subset_right)).isClosed
    · ext w
      constructor
      · rintro ⟨hw1, hw2⟩
        exact ⟨⟨g w, ⟨hw1, hgmem w hw2⟩, hkg w hw2⟩, hw2⟩
      · rintro ⟨⟨z, ⟨hz1, hz2⟩, rfl⟩, hw2⟩
        refine ⟨?_, hw2⟩
        rw [mem_preimage, hgk z hz2]
        exact hz1
  have hgdiff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    differentiableOn_of_bijOn_of_invOn Metric.isOpen_ball Metric.isOpen_ball hd hb
      ⟨fun z hz => hgk z (hsub hz), fun w hw => hkg w (hsub hw)⟩ (hgcont.mono hsub)
  -- `G = φ ∘ k` fixes `0`, so Schwarz's lemma bounds it
  set G : ℂ → ℂ := fun z => (k z - a) / (1 - conj a * k z) with hG_def
  have hGdiff : DifferentiableOn ℂ G (Metric.ball 0 1) := by
    refine DifferentiableOn.div (hd.sub_const a)
      ((differentiableOn_const 1).sub ((differentiableOn_const _).mul hd)) ?_
    intro z hz
    exact one_sub_conj_mul_ne_zero ha (mem_ball_zero_iff.1 (hb.mapsTo hz)).le
  have hGmaps : MapsTo G (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz =>
    mem_ball_zero_iff.2
      (norm_sub_div_one_sub_conj_mul_lt_one ha (mem_ball_zero_iff.1 (hb.mapsTo hz)))
  have hG0 : G 0 = 0 := by simp [hG_def, ha_def]
  have hGle : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖G z‖ ≤ ‖z‖ := fun z hz =>
    norm_le_norm_of_mapsTo_ball hGdiff (hGmaps.mono_right hsub) hG0 (mem_ball_zero_iff.1 hz)
  -- `H = k⁻¹ ∘ φ⁻¹` fixes `0` too
  set H : ℂ → ℂ := fun u => g ((u + a) / (1 + conj a * u)) with hH_def
  have hψmaps : MapsTo (fun u : ℂ => (u + a) / (1 + conj a * u)) (Metric.ball 0 1)
      (Metric.ball 0 1) := by
    intro u hu
    have h := norm_sub_div_one_sub_conj_mul_lt_one (a := -a) (by simpa using ha)
      (mem_ball_zero_iff.1 hu)
    rw [mem_ball_zero_iff]
    simpa using h
  have hψden : ∀ u ∈ Metric.ball (0 : ℂ) 1, 1 + conj a * u ≠ 0 := fun u hu =>
    one_add_conj_mul_ne_zero ha (mem_ball_zero_iff.1 hu).le
  have hHdiff : DifferentiableOn ℂ H (Metric.ball 0 1) :=
    hgdiff.comp (DifferentiableOn.div (differentiableOn_id.add_const a)
      ((differentiableOn_const 1).add ((differentiableOn_const _).mul differentiableOn_id))
      hψden) hψmaps
  have hH0 : H 0 = 0 := by
    simp only [hH_def, zero_add, mul_zero, add_zero, div_one]
    exact hgk 0 (hsub h0)
  have hHle : ∀ u ∈ Metric.ball (0 : ℂ) 1, ‖H u‖ ≤ ‖u‖ := fun u hu =>
    norm_le_norm_of_mapsTo_ball hHdiff (fun v hv => hsub (hgball (hψmaps hv))) hH0
      (mem_ball_zero_iff.1 hu)
  have hHG : ∀ z ∈ Metric.ball (0 : ℂ) 1, H (G z) = z := by
    intro z hz
    have hden := one_sub_conj_mul_ne_zero ha (mem_ball_zero_iff.1 (hb.mapsTo hz)).le
    have h2 : 1 + conj a * ((k z - a) / (1 - conj a * k z)) ≠ 0 := hψden _ (hGmaps hz)
    have h3 : (G z + a) / (1 + conj a * G z) = k z := by
      simp only [hG_def]
      rw [div_eq_iff h2, div_eq_mul_inv]
      linear_combination (k z - a) * mul_inv_cancel₀ hden
    simp only [hH_def]
    rw [h3]
    exact hgk z (hsub hz)
  have hGeq : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖G z‖ = ‖z‖ := fun z hz =>
    le_antisymm (hGle z hz) (by simpa [hHG z hz] using hHle (G z) (hGmaps hz))
  -- the equality case of Schwarz's lemma
  have hhalf : (2⁻¹ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_inv, Complex.norm_ofNat]
    norm_num
  obtain ⟨c, hc1, hGc⟩ := affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' (R₂ := 1) hGdiff
    (by rw [hG0]; exact hGmaps.mono_right hsub)
    ⟨2⁻¹, hhalf, by
      rw [dslope_of_ne _ (by norm_num), slope_def_field, hG0, sub_zero, sub_zero, norm_div,
        hGeq _ hhalf]
      norm_num⟩
  have hc1' : ‖c‖ = 1 := by simpa using hc1
  have hden2 : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 1 + conj a * c * z ≠ 0 := by
    intro z hz
    have h := one_add_conj_mul_ne_zero (w := c * z) ha
      (by rw [norm_mul, hc1', one_mul]; exact mem_closedBall_zero_iff.1 hz)
    rwa [← mul_assoc] at h
  refine ⟨a, c, ha, hc1', ?_⟩
  have hball : EqOn k (fun z => (c * z + a) / (1 + conj a * c * z)) (Metric.ball 0 1) := by
    intro z hz
    have h1 := hGc hz
    simp only [hG0, zero_add, sub_zero, smul_eq_mul] at h1
    have hden := one_sub_conj_mul_ne_zero ha (mem_ball_zero_iff.1 (hb.mapsTo hz)).le
    simp only [hG_def] at h1
    rw [div_eq_iff hden] at h1
    change k z = (c * z + a) / (1 + conj a * c * z)
    rw [eq_div_iff (hden2 z (hsub hz))]
    linear_combination h1
  have hcl : Metric.closedBall (0 : ℂ) 1 ⊆ closure (Metric.ball 0 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
  exact hball.of_subset_closure hc
    (ContinuousOn.div (by fun_prop) (by fun_prop) hden2) hsub hcl

end Complex
