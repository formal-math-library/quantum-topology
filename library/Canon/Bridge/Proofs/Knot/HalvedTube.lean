/-
Tubes obtained by halving an embedded solid torus.
-/
import Canon.Bridge.Proofs.Knot.Tame
import Canon.Lemmas.Manifold3.SolidTorusSurgeryHomeomorph

/-!
# Halved solid tori as tubes

A tube in the sense of `Canon.IsTube` extends to an open embedding of `S¹ × ℂ`.  An embedding `ν`
of the solid torus with open image of the open solid torus becomes one after halving the thickness.

## Main results

* `Knot.isTubeBridge_comp_solidTorusShrink`: the halved embedding is a tube of the other part of the library.
* `Knot.tubeCore_comp_solidTorusShrink`: halving does not change the core.
-/

open Set Metric Topology

namespace Knot

variable {X : Type*} [TopologicalSpace X]

/-- The plane is mapped homeomorphically onto the open unit disc by a map that halves the closed
unit disc. -/
theorem exists_homeomorph_ball_halving :
    ∃ e : ℂ ≃ₜ ball (0 : ℂ) 1, ∀ w : ℂ, ‖w‖ ≤ 1 → (e w : ℂ) = w / 2 := by
  have hpos : ∀ w : ℂ, (0 : ℝ) < 1 + max 1 ‖w‖ := fun w => by
    linarith [le_max_left (1 : ℝ) ‖w‖]
  have hnorm : ∀ w : ℂ, ‖(1 + max 1 ‖w‖)⁻¹ • w‖ = ‖w‖ / (1 + max 1 ‖w‖) := fun w => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hpos w).le, inv_mul_eq_div]
  have hlt : ∀ y : ball (0 : ℂ) 1, ‖(y : ℂ)‖ < 1 := fun y => mem_ball_zero_iff.1 y.2
  refine ⟨{ toFun := fun w => ⟨(1 + max 1 ‖w‖)⁻¹ • w, ?_⟩
            invFun := fun y => max 2 (1 - ‖(y : ℂ)‖)⁻¹ • (y : ℂ)
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, ?_⟩
  · rw [mem_ball_zero_iff, hnorm, div_lt_one (hpos w)]
    linarith [le_max_right (1 : ℝ) ‖w‖]
  · intro w
    simp only [hnorm, smul_smul]
    have h := hpos w
    rcases le_total ‖w‖ 1 with hw | hw
    · rw [max_eq_left hw, max_eq_left]
      · norm_num
      · rw [inv_le_comm₀ (by linarith) two_pos]
        linarith
    · rw [max_eq_right hw] at h ⊢
      rw [max_eq_right]
      · rw [one_sub_div h.ne', add_sub_cancel_right, inv_div, div_one, mul_inv_cancel₀ h.ne',
          one_smul]
      · rw [one_sub_div h.ne', add_sub_cancel_right, inv_div, div_one]
        linarith
  · intro y
    apply Subtype.ext
    have h := hlt y
    have h1 : 0 < 1 - ‖(y : ℂ)‖ := by linarith
    have hn : ‖max 2 (1 - ‖(y : ℂ)‖)⁻¹ • (y : ℂ)‖ = max 2 (1 - ‖(y : ℂ)‖)⁻¹ * ‖(y : ℂ)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (le_trans two_pos.le (le_max_left _ _))]
    simp only [hn, smul_smul]
    rcases le_total ‖(y : ℂ)‖ (1 / 2) with hy | hy
    · have h2 : (1 - ‖(y : ℂ)‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ h1 two_pos]
        linarith
      rw [max_eq_left h2, max_eq_left (by linarith)]
      norm_num
    · have h2 : 2 ≤ (1 - ‖(y : ℂ)‖)⁻¹ := by
        rw [le_inv_comm₀ two_pos h1]
        linarith
      rw [max_eq_right h2, max_eq_right (by rw [le_inv_mul_iff₀ h1]; linarith)]
      have h3 : (1 + (1 - ‖(y : ℂ)‖)⁻¹ * ‖(y : ℂ)‖)⁻¹ * (1 - ‖(y : ℂ)‖)⁻¹ = 1 := by
        rw [← mul_inv, inv_eq_one]
        field_simp
        ring
      rw [h3, one_smul]
  · exact (((continuous_const.add (continuous_const.max continuous_norm)).inv₀
      fun w => (hpos w).ne').smul continuous_id).subtype_mk _
  · exact (continuous_const.max ((continuous_const.sub continuous_subtype_val.norm).inv₀
      fun y => (sub_pos.2 (hlt y)).ne')).smul continuous_subtype_val
  · intro w hw
    change (1 + max 1 ‖w‖)⁻¹ • w = w / 2
    rw [max_eq_left hw, Complex.real_smul]
    push_cast
    ring

/-- An embedding of the solid torus that maps the open solid torus onto an open set becomes, at
half the thickness, a tube in the sense of the other part of the library. -/
theorem isTubeBridge_comp_solidTorusShrink {ν : Circle × closedBall (0 : ℂ) 1 → X}
    (hν : IsEmbedding ν) (hopen : IsOpen (ν '' {x | ‖(x.2 : ℂ)‖ < 1})) :
    Canon.IsTube (ν ∘ Manifold3.solidTorusShrink) := by
  obtain ⟨e, he⟩ := exists_homeomorph_ball_halving
  let g : Circle × ball (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1 :=
    Prod.map id (Set.inclusion ball_subset_closedBall)
  have hg : IsEmbedding g := IsEmbedding.id.prodMap (IsEmbedding.inclusion _)
  have hr : range (ν ∘ g) = ν '' {x | ‖(x.2 : ℂ)‖ < 1} := by
    rw [range_comp]
    congr 1
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact mem_ball_zero_iff.1 p.2.2
    · intro hx
      exact ⟨(x.1, ⟨x.2, mem_ball_zero_iff.2 hx⟩), rfl⟩
  refine ⟨fun p => ν (g (p.1, e p.2)), ?_, fun p => ?_⟩
  · exact (IsOpenEmbedding.mk (hν.comp hg) (hr ▸ hopen)).comp
      ((Homeomorph.refl Circle).prodCongr e).isOpenEmbedding
  · change ν (Manifold3.solidTorusShrink p) = ν (g (p.1, e p.2))
    refine congrArg ν (Prod.ext rfl (Subtype.ext ?_))
    exact (he _ (mem_closedBall_zero_iff.1 p.2.2)).symm

omit [TopologicalSpace X] in
/-- Halving the thickness of an embedded solid torus does not change its core. -/
theorem tubeCore_comp_solidTorusShrink {K : Set X} {ν : Circle × closedBall (0 : ℂ) 1 → X}
    (hK : ν '' {p | (p.2 : ℂ) = 0} = K) :
    Canon.tubeCore (ν ∘ Manifold3.solidTorusShrink) = K := by
  rw [tubeCore_eq_image, image_comp, Manifold3.image_solidTorusShrink_core, hK]

end Knot
