/-
The two sides of a closed arc.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Basic
import Canon.Lemmas.Jordan.NestedIsotopy
import Canon.Lemmas.Jordan.PlaneSchoenflies

/-!
# The two sides of a closed arc

Near a closed arc of a picture there is nothing but the arc and its two sides: a connected set
inside it and one outside it, both as close to the arc as wanted.

## Main results

* `BarNatan.HoledDisc.exists_closed_sides`.
-/

open Set Metric Filter Topology

/-- A round annulus of the plane is connected. -/
private theorem isPreconnected_norm_mem_Ioo {a b : ℝ} (ha : 0 ≤ a) :
    IsPreconnected {w : ℂ | ‖w‖ ∈ Ioo a b} := by
  have e : {w : ℂ | ‖w‖ ∈ Ioo a b} =
      (fun p : Circle × ℝ => (p.2 : ℂ) * p.1) '' univ ×ˢ Ioo a b := by
    ext w
    constructor
    · intro hw
      have h0 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast (ha.trans_lt hw.1).ne'
      exact ⟨(⟨w / ‖w‖, by simpa [Submonoid.unitSphere] using div_self h0⟩, ‖w‖), ⟨mem_univ _, hw⟩,
        mul_div_cancel₀ w h0⟩
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      show ‖(p.2 : ℂ) * p.1‖ ∈ Ioo a b
      rwa [Jordan.norm_ofReal_mul_circle (ha.trans hp.1.le)]
  rw [e]
  exact (isPreconnected_univ.prod isPreconnected_Ioo).image _ (by fun_prop)

namespace BarNatan.HoledDisc

/-- **The two sides of a closed arc.** -/
theorem exists_closed_sides {ι : Type} [Finite ι] (H : HoledDisc ι) {L U : Set ℂ}
    (hL : Jordan.IsJordanCurve L) (hin : L ⊆ H.inner) (hU : IsOpen U) (hLU : L ⊆ U) :
    ∃ R R' : Set ℂ, IsPreconnected R ∧ IsPreconnected R' ∧ R ⊆ H.inner ∩ U ∩ Jordan.inside L ∧
      R' ⊆ H.inner ∩ U ∩ Jordan.outside L ∧ ∀ z ∈ L, ∀ᶠ p in 𝓝 z, p ∈ L ∪ R ∪ R' := by
  obtain ⟨Ψ, hΨ⟩ := hL.exists_homeomorph_image_eq_sphere
  have hV : IsOpen (H.inner ∩ U) :=
    (isOpen_ball.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)).inter hU
  obtain ⟨δ, hδ, hδ1, hV'⟩ := Jordan.exists_annulus_subset (Ψ.isOpen_image.2 hV) one_pos le_rfl (by
    rw [closedBall_sdiff_ball, ← hΨ]
    exact image_mono (subset_inter hin hLU))
  have hsub : ∀ z, ‖Ψ z‖ ∈ Ioo (1 - δ) (1 + δ) → z ∈ H.inner ∩ U := fun z hz =>
    (Ψ.injective.mem_set_image).1 (hV' ⟨mem_closedBall_zero_iff.2 hz.2.le, fun h =>
      (mem_ball_zero_iff.1 h).not_gt hz.1⟩)
  have hins : ∀ z, z ∈ Jordan.inside L ↔ ‖Ψ z‖ < 1 := fun z => by
    rw [← Ψ.injective.mem_set_image, ← Jordan.inside_image, hΨ, Jordan.inside_sphere one_pos,
      mem_ball_zero_iff]
  have hmem : ∀ z, z ∈ L ↔ ‖Ψ z‖ = 1 := fun z => by
    rw [← Ψ.injective.mem_set_image, hΨ, mem_sphere_zero_iff_norm]
  refine ⟨Ψ ⁻¹' {w | ‖w‖ ∈ Ioo (1 - δ) 1}, Ψ ⁻¹' {w | ‖w‖ ∈ Ioo 1 (1 + δ)},
    Ψ.isPreconnected_preimage.2 (isPreconnected_norm_mem_Ioo (by linarith)),
    Ψ.isPreconnected_preimage.2 (isPreconnected_norm_mem_Ioo zero_le_one), fun z hz => ?_,
    fun z hz => ?_, fun z hz => ?_⟩
  · exact ⟨hsub z ⟨hz.1, by linarith [hz.2]⟩, (hins z).2 hz.2⟩
  · exact ⟨hsub z ⟨by linarith [hz.1], hz.2⟩, (Jordan.mem_inside_or_mem_outside fun h =>
      hz.1.ne' ((hmem z).1 h)).resolve_left fun h => hz.1.not_gt ((hins z).1 h)⟩
  · have h1 : Ioo (1 - δ) (1 + δ) ∈ 𝓝 ‖Ψ z‖ := by
      rw [(hmem z).1 hz]
      exact Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [(continuous_norm.comp Ψ.continuous).continuousAt h1] with p hp
    rcases lt_trichotomy ‖Ψ p‖ 1 with h | h | h
    · exact Or.inl (Or.inr ⟨hp.1, h⟩)
    · exact Or.inl (Or.inl ((hmem p).2 h))
    · exact Or.inr ⟨h, hp.2⟩

end BarNatan.HoledDisc
