/-
An open disc less finitely many disjoint small discs is connected.
-/
import Canon.Lemmas.Topology.DiscHomogeneous
import Mathlib.Analysis.Complex.Basic

/-!
# Holed discs are connected

The open unit disc less finitely many disjoint open round holes is connected: pushing each point
of a hole radially onto the circle of the hole retracts the disc less the centres onto it.

## Main results

* `DiscEmbedding.isPreconnected_holedDisc`.
-/

open Set Metric

noncomputable section

namespace DiscEmbedding

/-- The open disc less round holes, disjoint and inside it, is connected. -/
theorem isPreconnected_holedDisc {S : Set ℂ} (hS : S.Finite) {r : ℝ} (hr : 0 < r)
    (hsep : S.Pairwise fun c d => 2 * r < ‖c - d‖) (hin : ∀ c ∈ S, ‖c‖ + r < 1) :
    IsPreconnected {x : ℂ | ‖x‖ < 1 ∧ ∀ c ∈ S, r ≤ ‖x - c‖} := by
  classical
  set T := hS.toFinset
  set ρ : ℂ → ℂ := fun x => x + ∑ c ∈ T, (max 0 (r / ‖x - c‖ - 1) : ℝ) • (x - c)
  have hD : IsPreconnected (ball (0 : ℂ) 1 \ S) := DiscHomogeneous.isPreconnected_ball_diff hS
  have hρc : ContinuousOn ρ (ball (0 : ℂ) 1 \ S) := by
    refine continuousOn_id.add (continuousOn_finsetSum T fun c hc => ?_)
    refine ContinuousOn.smul (f := fun x : ℂ => (max 0 (r / ‖x - c‖ - 1) : ℝ)) ?_
      (show ContinuousOn (fun x : ℂ => x - c) _ from continuousOn_id.sub continuousOn_const)
    exact continuousOn_const.sup ((continuousOn_const.div (by fun_prop) fun x hx =>
      norm_ne_zero_iff.2 (sub_ne_zero.2 fun h =>
        hx.2 (h ▸ hS.mem_toFinset.1 hc))).sub continuousOn_const)
  have hterm : ∀ x c : ℂ, r ≤ ‖x - c‖ → (max 0 (r / ‖x - c‖ - 1) : ℝ) = 0 := fun x c h =>
    max_eq_left (sub_nonpos.2 ((div_le_one (hr.trans_le h)).2 h))
  have hfix : ∀ x, (∀ c ∈ S, r ≤ ‖x - c‖) → ρ x = x := fun x hx => by
    show x + _ = x
    rw [add_eq_left]
    exact Finset.sum_eq_zero fun c hc => by rw [hterm x c (hx c (hS.mem_toFinset.1 hc)), zero_smul]
  convert hD.image ρ hρc using 1
  ext x
  refine ⟨fun ⟨h1, h2⟩ => ⟨x, ⟨mem_ball_zero_iff.2 h1, fun hxS => ?_⟩, hfix x h2⟩, ?_⟩
  · simpa [hr.not_ge] using h2 x hxS
  rintro ⟨x, ⟨hx1, hxS⟩, rfl⟩
  rw [mem_ball_zero_iff] at hx1
  by_cases hnear : ∃ c ∈ S, ‖x - c‖ < r
  · obtain ⟨c, hc, hlt⟩ := hnear
    have hd := norm_pos_iff.2 (sub_ne_zero.2 fun h : x = c => hxS (h ▸ hc))
    have hρx : ρ x = c + (r / ‖x - c‖) • (x - c) := by
      show x + _ = _
      rw [Finset.sum_eq_single c (fun c' hc' hne => ?_) (fun h => absurd (hS.mem_toFinset.2 hc) h),
        max_eq_right (sub_nonneg.2 ((one_le_div hd).2 hlt.le)), sub_smul, one_smul]
      · abel
      · rw [hterm x c' ?_, zero_smul]
        linarith [hsep hc (hS.mem_toFinset.1 hc') (Ne.symm hne),
          norm_sub_le_norm_sub_add_norm_sub c x c', norm_sub_rev c x]
    have ha : ‖(r / ‖x - c‖) • (x - c)‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hd.ne']
    rw [hρx]
    refine ⟨(norm_add_le _ _).trans_lt (by rw [ha]; exact hin c hc), fun c' hc' => ?_⟩
    rcases eq_or_ne c' c with rfl | hne
    · rw [add_sub_cancel_left, ha]
    · have h1 := norm_sub_norm_le (c - c') (-((r / ‖x - c‖) • (x - c)))
      rw [norm_neg, ha, sub_neg_eq_add,
        show c - c' + (r / ‖x - c‖) • (x - c) = c + (r / ‖x - c‖) • (x - c) - c' by abel] at h1
      linarith [hsep hc hc' (Ne.symm hne)]
  · push Not at hnear
    rw [hfix x hnear]
    exact ⟨hx1, hnear⟩

end DiscEmbedding
