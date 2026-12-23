/-
The strands of a closed braid, with a dip of the last one.
-/
import Canon.Lemmas.Braid.MeridianStrand.Loop

/-!
# A closed braid whose last strand dips

Without the new strand the deformed loop of `Canon.Lemmas.Braid.MeridianStrand.Loop` is homotopic to
the closed braid of the old word.

## Main results

* `Braid.MeridianStrand.confHomotopic_dip`: the homotopy.
* `Braid.MeridianStrand.dip_zero`, `Braid.MeridianStrand.deriv_dip`: the dip.
-/

open scoped ContDiff

noncomputable section

namespace Braid

namespace MeridianStrand

open ClosedBraid

variable {n : ℕ} (u : List (Fin (n + 1 - 1) × Bool)) (b : Bool)

/-- **The dip**: the closed braid of the old word is homotopic to the old strands of the deformed
loop. -/
theorem confHomotopic_dip :
    ConfHomotopic (strandPerm u) (fun k θ => (strandPos u k θ).1)
      (fun k θ => (strandPos u k θ).2) (fun a => radius u a.castSucc)
      (fun a => height u b a.castSucc) := by
  have H₁ := confHomotopic_strandPos_pathLoop u (Λ := u.length + 2) (by linarith) (by positivity)
  have hd : ∀ a : Fin (n + 1), radiusAt u a.castSucc = fun θ => oldRadius u a θ +
      (4 - 3 * dipAt u a θ) := fun a => by
    simp [radiusAt]
  have H₂ : ConfHomotopic (strandPerm u) (oldRadius u) (oldHeight u)
      (fun a => radiusAt u a.castSucc) (oldHeight u) := by
    refine ConfHomotopic.of_pattern_Ico (isConfLoop_old u) (fun a => contDiff_radiusAt u _)
      (isConfLoop_old u).contDiff_z (fun a => radiusAt_pos u _) (fun a θ => ?_)
      (isConfLoop_old u).shift_z fun θ hθ a c hac => ?_
    · rw [← strandPerm_twisted_castSucc u (Fin.last n) b, ← radiusAt_add_two_pi u _ b]
    · rcases le_total θ (centre u - halfWidth u) with hle | hge
      · simp only [hd, dipAt, bump_of_le_twist u hθ.1 hle, zero_mul, mul_zero, sub_zero,
          add_sub_add_right_eq_sub]
        rcases (isConfLoop_old u).ne_or_ne θ hac with h | h
        · exact Or.inl (mul_self_pos.2 (sub_ne_zero.2 h))
        · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 h))
      · left
        have hold := fun a => (oldRadius_of_twist u a hθ.1 hθ.2.le hge).1
        have hdip := fun a => dipAt_of_twist u a hθ.1 hθ.2.le hge
        have hb0 := bump_nonneg (halfWidth u) (θ - centre u)
        have hlt : ∀ a : Fin (n + 1), strandPerm u a ≠ Fin.last n →
            ((strandPerm u a).val : ℝ) + 1 ≤ n := fun a ha => by
          exact_mod_cast lt_of_le_of_ne (Nat.lt_succ_iff.1 (strandPerm u a).isLt)
            fun e => ha (Fin.ext (by simpa using e))
        have hac' : strandPerm u a ≠ strandPerm u c := fun e => hac ((strandPerm u).injective e)
        simp only [hd, hold, hdip]
        by_cases ha : strandPerm u a = Fin.last n
        · have hc : strandPerm u c ≠ Fin.last n := fun e => hac' (ha.trans e.symm)
          rw [if_pos ha, if_neg hc, ha, Fin.val_last]
          have := hlt c hc
          refine mul_pos_of_neg_of_neg ?_ ?_ <;> linarith
        · by_cases hc : strandPerm u c = Fin.last n
          · rw [if_pos hc, if_neg ha, hc, Fin.val_last]
            have := hlt a ha
            refine mul_pos ?_ ?_ <;> linarith
          · rw [if_neg ha, if_neg hc, add_sub_add_right_eq_sub]
            refine mul_self_pos.2 (sub_ne_zero.2 fun e => hac' (Fin.ext ?_))
            exact_mod_cast (sub_right_injective e : ((strandPerm u a).val : ℝ) = _)
  have e : (fun a => height u b a.castSucc) = fun a θ => oldHeight u a (θ + centre u) :=
    funext₂ (height_castSucc u b)
  rw [e]
  exact H₁.trans (H₂.trans (ConfHomotopic.comp_reparam H₂.isConfLoop_right
    (φ := fun θ => θ + centre u) (contDiff_id.add contDiff_const) fun θ => by ring))

variable (hlast : strandPerm u (Fin.last n) = Fin.last n)
include hlast

/-- At the angle `0` the last strand is at the distance `2` from the axis, at height `0`. -/
theorem dip_zero : radius u (Fin.last n).castSucc 0 = 2 ∧
    height u b (Fin.last n).castSucc 0 = 0 := by
  have hb := bump_of_cos_eq_one (halfWidth_pos u) (halfWidth_le_pi u) Real.cos_zero
  obtain ⟨h1, h2⟩ := oldRadius_last_of_bump u hlast (θ := 0 + centre u) (by
    rw [add_sub_cancel_right, hb]; exact one_ne_zero)
  rw [radius_castSucc u hlast, height_castSucc, h1, h2, if_pos rfl, hb]
  norm_num

/-- At the angle `0` the last strand runs horizontally around the axis. -/
theorem deriv_dip : deriv (radius u (Fin.last n).castSucc) 0 = 0 ∧
    deriv (height u b (Fin.last n).castSucc) 0 = 0 := by
  have hb := bump_of_cos_eq_one (halfWidth_pos u) (halfWidth_le_pi u) Real.cos_zero
  have h : ∀ᶠ θ in nhds (0 : ℝ), radius u (Fin.last n).castSucc θ =
      5 - 3 * bump (halfWidth u) θ ∧ height u b (Fin.last n).castSucc θ = 0 := by
    filter_upwards [(contDiff_bump (halfWidth u)).continuous.continuousAt.eventually_ne
      (hb.trans_ne one_ne_zero)] with θ hθ
    obtain ⟨h1, h2⟩ := oldRadius_last_of_bump u hlast (θ := θ + centre u) (by
      rwa [add_sub_cancel_right])
    rw [radius_castSucc u hlast, height_castSucc, h1, h2, if_pos rfl]
    exact ⟨by ring, rfl⟩
  refine ⟨IsLocalMin.deriv_eq_zero ?_, ?_⟩
  · filter_upwards [h] with θ hθ
    rw [(dip_zero u b hlast).1, hθ.1]
    linarith [bump_le_one (halfWidth u) θ]
  · exact (Filter.EventuallyEq.deriv_eq (h.mono fun θ hθ => hθ.2)).trans (deriv_const _ _)

end MeridianStrand

end Braid
