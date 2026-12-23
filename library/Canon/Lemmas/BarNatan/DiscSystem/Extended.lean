/-
Cobordisms in the cylinder, continued over all of space.
-/
import Canon.Lemmas.BarNatan.DiscSystem.Cylinder
import Canon.Lemmas.BarNatan.DiskCob3.Flat
import Canon.Lemmas.BarNatan.DiskCob3.Rays

/-!
# Cobordisms continued over space

A cobordism in the cylinder is vertical near its boundary, so it is a part of a closed locally flat
surface in space.

## Main definitions and results

* `BarNatan.DiscSystem.extended C`: the points of space whose nearest point of the cylinder is on
  the surface `C`.
* `BarNatan.DiscSystem.hasFlatChartAt_extended`: this surface is locally flat.
-/

open Set Metric Topology TopManifold

noncomputable section

namespace BarNatan.DiscSystem

open CylinderCobordism (solidCylinder)
open DiskCob3 (openCylinder IsCobordism)

/-- The points of space whose nearest point of the cylinder is in the set `C`. -/
def extended (C : Set (ℂ × ℝ)) : Set (ℂ × ℝ) := {p | incl (toCylinder p) ∈ C}

/-- In the cylinder nothing is added. -/
theorem mem_extended {C : Set (ℂ × ℝ)} {p : ℂ × ℝ} (hp : p ∈ solidCylinder) :
    p ∈ extended C ↔ p ∈ C := by
  rw [extended, mem_ofPred_eq, incl_toCylinder hp]

theorem isClosed_extended {C : Set (ℂ × ℝ)} (hC : IsClosed C) : IsClosed (extended C) :=
  hC.preimage (continuous_incl.comp continuous_toCylinder)

theorem norm_toDisc (z : ℂ) : ‖(toDisc z : ℂ)‖ = (max 1 ‖z‖)⁻¹ * ‖z‖ := by
  have h : 0 < max 1 ‖z‖ := zero_lt_one.trans_le (le_max_left _ _)
  rw [toDisc, norm_smul, norm_inv, Real.norm_of_nonneg h.le]

/-- The nearest point of the disc is on the same ray. -/
theorem toDisc_mem_rays {B : Set ℂ} {z : ℂ} : (toDisc z : ℂ) ∈ rays B ↔ z ∈ rays B := by
  have h : 0 < max 1 ‖z‖ := zero_lt_one.trans_le (le_max_left _ _)
  refine exists_congr fun b => and_congr_right fun _ => ?_
  rw [norm_toDisc, toDisc, Complex.ofReal_mul, mul_assoc, ← Complex.real_smul]
  exact (smul_right_injective ℂ (inv_pos.2 h).ne').eq_iff

/-- **A cobordism continued over space is locally flat.** -/
theorem hasFlatChartAt_extended {B : Set ℂ} (hB : B.Finite) (hB1 : ∀ b ∈ B, ‖b‖ = 1)
    {S S' : DiskCob3 B} {C : Set (ℂ × ℝ)} (hC : IsCobordism S S' C) {p : ℂ × ℝ}
    (hp : p ∈ extended C) : HasFlatChartAt 3 2 (extended C) p := by
  obtain ⟨z, t⟩ := p
  rcases lt_or_ge ‖z‖ 1 with hz | hz
  · have hz' : ∀ w : ℂ, ‖w‖ < 1 → ∀ s, (w, s) ∈ extended C ↔
        (w, ((projIcc 0 1 zero_le_one s : unitInterval) : ℝ)) ∈ C := fun w hw s => by
      rw [extended, mem_ofPred_eq, incl, toCylinder, toDisc_of_norm_le hw.le]
    have level : ∀ {T : DiskCob3 B} {W : Set ℝ}, IsOpen W → t ∈ W →
        (∀ w s, s ∈ W → ((w, ((projIcc 0 1 zero_le_one s : unitInterval) : ℝ)) ∈ C ↔
          w ∈ T.curve)) → HasFlatChartAt 3 2 (extended C) (z, t) := fun {T W} hW ht h => by
      refine ((T.isFlat z ((h z t ht).1 ((hz' z hz t).1 hp)) hz).preimage_fst t).of_inter_eq
        (W := ball 0 1 ×ˢ W) (isOpen_ball.prod hW) ⟨mem_ball_zero_iff.2 hz, ht⟩ ?_
      ext ⟨w, s⟩
      refine and_congr_left fun hw => ?_
      rw [hz' w (mem_ball_zero_iff.1 hw.1), h w s hw.2]
      rfl
    rcases le_or_gt t 0 with h0 | h0
    · obtain ⟨ε, hε, h⟩ := hC.exists_bottom
      refine level (T := S') (W := Iio ε) isOpen_Iio (h0.trans_lt hε) fun w s hs => ?_
      refine h w _ (projIcc 0 1 zero_le_one s).2.1 ?_
      rw [coe_projIcc]
      exact max_lt hε ((min_le_right _ _).trans_lt hs)
    rcases le_or_gt 1 t with h1 | h1
    · obtain ⟨ε, hε, h⟩ := hC.exists_top
      refine level (T := S) (W := Ioi (1 - ε)) isOpen_Ioi (by simp; linarith) fun w s hs => ?_
      refine h w _ ?_ (projIcc 0 1 zero_le_one s).2.2
      rw [coe_projIcc]
      exact lt_max_of_lt_right (lt_min (by linarith) hs)
    · have hin : (z, t) ∈ openCylinder := DiskCob3.mem_openCylinder.2 ⟨hz, h0, h1⟩
      refine (hC.isFlat _ ((mem_extended (DiskCob3.openCylinder_subset hin)).1 hp) hin).of_inter_eq
        DiskCob3.isOpen_openCylinder hin ?_
      ext q
      exact and_congr_left fun hq => (mem_extended (DiskCob3.openCylinder_subset hq)).symm
  · obtain ⟨r, hr, h⟩ := hC.exists_radial
    have key : ∀ w s, max r 0 < ‖w‖ → ((w, s) ∈ extended C ↔ w ∈ rays B) := fun w s hw => by
      rw [← toDisc_mem_rays]
      refine h (toDisc w) _ ?_ (mem_closedBall_zero_iff.1 (toDisc w).2)
        (projIcc 0 1 zero_le_one s).2.1 (projIcc 0 1 zero_le_one s).2.2
      rcases le_total ‖w‖ 1 with hw1 | hw1
      · rw [toDisc_of_norm_le hw1]
        exact (le_max_left _ _).trans_lt hw
      · rw [norm_toDisc, max_eq_right hw1, inv_mul_cancel₀ (by positivity)]
        exact hr
    have hzr : max r 0 < ‖z‖ := (max_lt hr one_pos).trans_le hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((le_max_right _ _).trans_lt hzr)
    refine ((hasFlatChartAt_rays hB hB1 ((key z t hzr).1 hp) hz0).preimage_fst t).of_inter_eq
      (W := {q : ℂ × ℝ | max r 0 < ‖q.1‖}) (isOpen_lt continuous_const (by fun_prop)) hzr ?_
    ext ⟨w, s⟩
    exact and_congr_left fun hw => (key w s hw).symm

end BarNatan.DiscSystem
