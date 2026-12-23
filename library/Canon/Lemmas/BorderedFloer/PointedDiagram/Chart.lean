/-
The plane squeezed into the disc, and crossing charts carried along local homeomorphisms.
-/
import Canon.Manifold3.PointedHeegaardDiagram
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Discs and crossing charts

## Main definitions

* `BorderedFloer.squeeze`: the plane squeezed into the open unit disc, the unit disc onto the disc
  of radius one half.

## Main results

* `BorderedFloer.exists_isCrossingChart`: crossing charts carried along local homeomorphisms.
-/

open Set Metric Topology

noncomputable section

namespace BorderedFloer

/-- The plane squeezed into the open unit disc along the rays. -/
def squeeze : OpenPartialHomeomorph ℂ ℂ where
  toFun z := (1 + ‖z‖)⁻¹ • z
  invFun w := (1 - ‖w‖)⁻¹ • w
  source := univ
  target := ball 0 1
  map_source' z _ := by
    have := norm_nonneg z
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_lt_one₀ (by positivity)]
    linarith
  map_target' _ _ := mem_univ _
  left_inv' z _ := by
    have := norm_nonneg z
    have h : 1 - ‖(1 + ‖z‖)⁻¹ • z‖ = (1 + ‖z‖)⁻¹ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
      field_simp
      ring
    rw [h, inv_inv, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  right_inv' w hw := by
    have h0 : 0 < 1 - ‖w‖ := by linarith [mem_ball_zero_iff.1 hw]
    have h : 1 + ‖(1 - ‖w‖)⁻¹ • w‖ = (1 - ‖w‖)⁻¹ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le]
      field_simp
      ring
    rw [h, inv_inv, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
  open_source := isOpen_univ
  open_target := isOpen_ball
  continuousOn_toFun := (ContinuousOn.inv₀ (f := fun z : ℂ => 1 + ‖z‖) (by fun_prop)
    fun z _ => by have := norm_nonneg z; positivity).smul continuousOn_id
  continuousOn_invFun := (ContinuousOn.inv₀ (f := fun w : ℂ => 1 - ‖w‖) (by fun_prop)
    fun w hw => by have := mem_ball_zero_iff.1 hw; linarith).smul continuousOn_id

theorem squeeze_apply (z : ℂ) : squeeze z = (1 + ‖z‖)⁻¹ • z :=
  rfl

theorem squeeze_circle (w : Circle) : squeeze w = w / 2 := by
  rw [squeeze_apply, Circle.norm_coe, Complex.real_smul]
  push_cast
  ring

theorem norm_squeeze_lt_iff (z : ℂ) : ‖squeeze z‖ < 1 / 2 ↔ ‖z‖ < 1 := by
  have := norm_nonneg z
  rw [squeeze_apply, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
    inv_mul_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {S A B : Set M} {T A' B' : Set N}

/-- **A crossing chart carried along a local homeomorphism** of the surfaces that is defined at the
crossing and respects the curves. -/
theorem exists_isCrossingChart (Φ : OpenPartialHomeomorph S T) {x : S} (hx : x ∈ Φ.source)
    (hΦ : ∀ y ∈ Φ.source, ((y : M) ∈ A ↔ (Φ y : N) ∈ A') ∧ ((y : M) ∈ B ↔ (Φ y : N) ∈ B'))
    (h : ∃ c, Manifold3.IsCrossingChart S A B x c) :
    ∃ c, Manifold3.IsCrossingChart T A' B' (Φ x) c := by
  obtain ⟨c, hc, hc0, hcx⟩ := h
  have h0 : c.symm 0 = x := Subtype.ext hc0
  have h0t : (0 : ℂ) ∈ c.target := hc ▸ mem_ball_self one_pos
  obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff_ball.1
    (((c.continuousAt_symm h0t).eventually_mem (Φ.open_source.mem_nhds (h0 ▸ hx))).and
      (isOpen_ball.eventually_mem (hc ▸ h0t)))
  let L : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (ρ : ℂ) (by exact_mod_cast hρ.ne')
  have hL : ∀ z ∈ ball (0 : ℂ) 1, L z ∈ ball (0 : ℂ) ρ := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    change ‖(ρ : ℂ) * z‖ < ρ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    nlinarith
  let k : OpenPartialHomeomorph T ℂ :=
    (((Φ.symm.trans c).transHomeomorph L.symm).symm.restrOpen (ball 0 1) isOpen_ball).symm
  have hk : ∀ z, k.symm z = Φ (c.symm (L z)) := fun z => rfl
  refine ⟨k, inter_eq_right.2 fun z hz => ?_, ?_, fun z hz => ?_⟩
  · exact ⟨hc ▸ (hρs _ (hL z hz)).2, (hρs _ (hL z hz)).1⟩
  · rw [hk, show L 0 = 0 from mul_zero _, h0]
  · obtain ⟨h1, h2⟩ := hcx (L z) (hρs _ (hL z hz)).2
    obtain ⟨h3, h4⟩ := hΦ _ (hρs _ (hL z hz)).1
    have hre : (L z).re = ρ * z.re := by simp [L]
    have him : (L z).im = ρ * z.im := by simp [L]
    rw [hk, ← h3, ← h4, h1, h2, hre, him, mul_eq_zero, mul_eq_zero]
    simp [hρ.ne']

end BorderedFloer
