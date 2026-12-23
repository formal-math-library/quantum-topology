/-
A gluing diffeomorphism symmetric about the defect points.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.Collapse

/-!
# A symmetric gluing diffeomorphism

A squeeze of the circle that commutes with the mirror `t ↦ 2 - t`, after the quarter turn, glues:
it reads as the same collapse above and below, which may be any collapse that is the identity
from `-2/3` on.

## Main results

* `FieldTheoryResults.ConformalNets.exists_symmetric_gluing`: the squeeze of a collapse.
-/

open Set ConformalNet
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.ConformalNets

/-- **A symmetric squeeze glues**, with any collapse that is the identity from `-2/3` on as the
one collapse for both halves. -/
theorem exists_symmetric_gluing {c : ℝ → ℝ} (hc : IsGapCollapse c)
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) : ∃ g : ℝ → ℝ, IsCircleDiffeo g ∧
    (∀ t, g (2 - t) = 2 - g t) ∧ g 1 = 1 ∧ g (-1) = -1 ∧
      (∀ t ∈ Icc (1 : ℝ) 3, g (t - 1) = (2 * t - 1) / 3) ∧
        (∀ x ∈ Icc (-1 : ℝ) (1 / 3), g (3 / 2 * (c (x - 2 / 3) + 1) - 1) = x) ∧
          ∀ x ∈ Icc (-(7 / 3) : ℝ) (-1), g (3 / 2 * (-1 - c (-x - 8 / 3)) - 1) = x := by
  obtain ⟨hcp, η, hη, hlo, -⟩ := id hc
  let h : ℝ → ℝ := fun x => 3 / 2 * c (x - 2 / 3) + 1 / 2
  have hs : ContDiff ℝ ∞ h :=
    (contDiff_const.mul (hcp.contDiff.comp (contDiff_id.sub contDiff_const))).add contDiff_const
  have hd : ∀ x, 0 < deriv h x := fun x => by
    rw [deriv_add_const, deriv_const_mul_field, deriv_comp_sub_const]
    exact mul_pos (by norm_num) (hcp.deriv_pos _)
  have hfar : ∀ x, 0 ≤ x → h x = (3 * x - 1) / 2 := fun x hx => by
    show 3 / 2 * c (x - 2 / 3) + 1 / 2 = _
    rw [hid _ (by linarith)]
    ring
  have hnear : ∀ x, x < -1 + η → h x = (3 * x + 1) / 2 := fun x hx => by
    show 3 / 2 * c (x - 2 / 3) + 1 / 2 = _
    rw [hlo _ (by linarith)]
    ring
  -- above `1` the squeeze is the mirror image of the part below
  let H : ℝ → ℝ := fun x => if x < 1 then h x else 2 - h (2 - x)
  have e₁ : ∀ x : ℝ, x < 2 → H x = h x := fun x hx => by
    show ite _ _ _ = _
    split_ifs with h'
    · rfl
    · rw [hfar x (by linarith), hfar (2 - x) (by linarith)]
      ring
  have e₂ : ∀ x : ℝ, 0 < x → H x = 2 - h (2 - x) := fun x hx => by
    show ite _ _ _ = _
    split_ifs with h'
    · rw [hfar x hx.le, hfar (2 - x) (by linarith)]
      ring
    · rfl
  have v₁ : ∀ x : ℝ, x < 2 → H =ᶠ[𝓝 x] h := fun x hx => by
    filter_upwards [eventually_lt_nhds hx] with y hy using e₁ y hy
  have v₂ : ∀ x : ℝ, 0 < x → H =ᶠ[𝓝 x] fun y => 2 - h (2 - y) := fun x hx => by
    filter_upwards [eventually_gt_nhds hx] with y hy using e₂ y hy
  have hH : ContDiff ℝ ∞ H := contDiff_iff_contDiffAt.2 fun x => by
    rcases lt_or_ge x 1 with hx | hx
    · exact hs.contDiffAt.congr_of_eventuallyEq (v₁ x (by linarith))
    · exact (contDiff_const.sub (hs.comp (contDiff_const.sub contDiff_id))).contDiffAt
        |>.congr_of_eventuallyEq (v₂ x (by linarith))
  have hH' : ∀ x, 0 < deriv H x := fun x => by
    rcases lt_or_ge x 1 with hx | hx
    · rw [(v₁ x (by linarith)).deriv_eq]
      exact hd x
    · rw [(v₂ x (by linarith)).deriv_eq, deriv_const_sub, deriv_comp_const_sub, neg_neg]
      exact hd _
  obtain ⟨G, hG, hGeq⟩ := exists_circleDiffeo_of_arc hH hH' (a := -1) (η := min η 1)
    (lt_min hη one_pos) fun x hx => by
      obtain ⟨h₁, h₂⟩ := abs_lt.1 hx
      have := min_le_left η 1
      have := min_le_right η 1
      rw [e₁ x (by linarith), e₂ (x + 4) (by linarith), hnear x (by linarith),
        hnear _ (show 2 - (x + 4) < -1 + η by linarith)]
      ring
  have hsym : ∀ x, G (2 - x) = 2 - G x := fun x => by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, x - 4 * (k : ℝ) ∈ Icc (-1 : ℝ) 3 :=
      ⟨⌊(x + 1) / 4⌋, by
        constructor <;> linarith [Int.floor_le ((x + 1) / 4), Int.lt_floor_add_one ((x + 1) / 4)]⟩
    have h₁ : G x = H (x - 4 * (k : ℝ)) + 4 * (k : ℝ) := by
      have e := hG.map_add_int (x - 4 * (k : ℝ)) k
      rw [sub_add_cancel] at e
      rw [e, hGeq _ (by constructor <;> linarith [hk.1, hk.2])]
    have h₂ : G (2 - x) = H (2 - (x - 4 * (k : ℝ))) - 4 * (k : ℝ) := by
      have e := hG.map_add_int (2 - x) k
      rw [show 2 - x + 4 * (k : ℝ) = 2 - (x - 4 * (k : ℝ)) by ring,
        hGeq _ (by constructor <;> linarith [hk.1, hk.2])] at e
      linarith
    rw [h₁, h₂]
    rcases lt_or_ge (x - 4 * (k : ℝ)) 1 with hy | hy
    · rw [e₁ _ (show x - 4 * (k : ℝ) < 2 by linarith),
        e₂ _ (show 0 < 2 - (x - 4 * (k : ℝ)) by linarith), sub_sub_cancel]
      ring
    · rw [e₂ _ (show 0 < x - 4 * (k : ℝ) by linarith),
        e₁ _ (show 2 - (x - 4 * (k : ℝ)) < 2 by linarith)]
      ring
  have hone : G 1 = 1 ∧ G (-1) = -1 := by
    refine ⟨?_, ?_⟩
    · have e := hsym 1
      rw [show (2 : ℝ) - 1 = 1 by norm_num] at e
      linarith
    rw [hGeq _ ⟨le_rfl, by norm_num⟩, e₁ _ (by norm_num), hnear _ (by linarith)]
    norm_num
  obtain ⟨g, hg, hl, hr⟩ := hG.exists_inverse
  have hback : ∀ x ∈ Icc (-1 : ℝ) (1 / 3), G x = 3 / 2 * (c (x - 2 / 3) + 1) - 1 := fun x hx => by
    rw [hGeq x ⟨hx.1, by linarith [hx.2]⟩, e₁ x (by linarith [hx.2])]
    show 3 / 2 * c (x - 2 / 3) + 1 / 2 = _
    ring
  refine ⟨g, hg, fun t => ?_, ?_, ?_, fun t ht => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have e := hsym (g t)
    rw [hr] at e
    rw [← e]
    exact hl _
  · nth_rw 1 [← hone.1]
    exact hl _
  · nth_rw 1 [← hone.2]
    exact hl _
  · have e : G ((2 * t - 1) / 3) = t - 1 := by
      rw [hGeq _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, e₁ _ (by linarith [ht.2]),
        hfar _ (by linarith [ht.1])]
      ring
    rw [← e]
    exact hl _
  · rw [← hback x hx]
    exact hl _
  · have e₃ : G x = 3 / 2 * (-1 - c (-x - 8 / 3)) - 1 := by
      have e := hback (-2 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have e' := hsym (x + 4)
      rw [show 2 - (x + 4) = -2 - x by ring, hG.map_add_four, e,
        show -2 - x - 2 / 3 = -x - 8 / 3 by ring] at e'
      linarith
    rw [← e₃]
    exact hl _

end FieldTheoryResults.ConformalNets
