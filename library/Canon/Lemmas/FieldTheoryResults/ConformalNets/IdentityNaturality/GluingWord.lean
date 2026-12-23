/-
A gluing diffeomorphism that is a product of commutators.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.CircleCommutators

/-!
# The gluing diffeomorphism as a product of commutators

The diffeomorphism gluing a circle of the vacuum matters only through the two collapses it reads
as. Away from a small arc over the upper collapse it agrees with a product of commutators, and on
that arc the collapse may be changed, so a product of commutators glues as well.

## Main results

* `FieldTheoryResults.ConformalNets.exists_gluing_word`, `FieldTheoryResults.ConformalNets.exists_gluing_word_right`:
  the products of commutators with their two collapses, for gluing from either side.
-/

open Set ConformalNet
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.ConformalNets

/-- A diffeomorphism of the circle turned by two reflections is one. -/
theorem isCircleDiffeo_turn {Φ : ℝ → ℝ} (hΦ : IsCircleDiffeo Φ) :
    IsCircleDiffeo fun t => -Φ (2 - t) := by
  refine ⟨(hΦ.contDiff.comp (contDiff_const.sub contDiff_id)).neg, fun t => ?_, fun t => ?_⟩
  · rw [deriv.fun_neg, deriv_comp_const_sub, neg_neg]
    exact hΦ.deriv_pos _
  · show -Φ (2 - (t + 4)) = -Φ (2 - t) + 4
    have h := hΦ.map_add_four (2 - (t + 4))
    rw [show 2 - (t + 4) + 4 = 2 - t by ring] at h
    linarith

/-- A diffeomorphism that agrees with a gluing one outside a small arc over the upper collapse
glues too, with the upper collapse changed there. -/
theorem exists_gapCollapse_of_eqOn {Φ Φ' Ψ c d : ℝ → ℝ} (hΨ : IsCircleDiffeo Ψ)
    (hl : ∀ t, Ψ (Φ t) = t) (hr : ∀ t, Φ (Ψ t) = t) (hc : IsGapCollapse c)
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hlin : ∀ t ∈ Icc (1 : ℝ) 3, Φ t = (2 * t - 1) / 3)
    (hinv : ∀ x ∈ Icc (-1 : ℝ) (1 / 3), Φ (3 / 2 * (c (x - 2 / 3) + 1)) = x)
    (hinv' : ∀ x ∈ Icc (-(7 / 3) : ℝ) (-1), Φ (3 / 2 * (-1 - d (-x - 8 / 3))) = x)
    (hΦ' : IsCircleDiffeo Φ')
    (hagree : ∀ t ∈ Icc (Ψ (-(1 / 2))) (Ψ (-(3 / 4)) + 4), Φ' t = Φ t) :
    ∃ c', IsGapCollapse c' ∧ (∀ y, -(2 / 3) ≤ y → c' y = y) ∧
      (∀ t ∈ Icc (1 : ℝ) 3, Φ' t = (2 * t - 1) / 3) ∧
        (∀ x ∈ Icc (-1 : ℝ) (1 / 3), Φ' (3 / 2 * (c' (x - 2 / 3) + 1)) = x) ∧
          ∀ x ∈ Icc (-(7 / 3) : ℝ) (-1), Φ' (3 / 2 * (-1 - d (-x - 8 / 3))) = x := by
  obtain ⟨hcp, η, hη, hc₁, hc₂⟩ := hc
  have hm := hΨ.strictMono
  obtain ⟨Ψ', hΨ', hl', hr'⟩ := hΦ'.exists_inverse
  -- outside the small arc the inverses agree
  have hout : ∀ x, -(1 / 2) ≤ x → x ≤ -(3 / 4) + 4 → Ψ' x = Ψ x := fun x h₁ h₂ => by
    have e := hagree (Ψ x) ⟨hm.monotone h₁, (hm.monotone h₂).trans_eq (hΨ.map_add_four _)⟩
    rw [hr] at e
    rw [← e, hl', e]
  have hlow : ∀ x, -(9 / 2) ≤ x → x ≤ -(3 / 4) → Ψ' x = Ψ x := fun x h₁ h₂ => by
    have e := hout (x + 4) (by linarith) (by linarith)
    rw [hΨ.map_add_four, hΨ'.map_add_four] at e
    linarith
  let new : ℝ → ℝ := fun y => 2 / 3 * Ψ' (y + 2 / 3) - 1
  let c' : ℝ → ℝ := fun y => if y ∈ Ioo (-(5 / 3) : ℝ) (-(1 / 3)) then new y else c y
  have hread : ∀ x ∈ Icc (-1 : ℝ) (1 / 3), c (x - 2 / 3) = 2 / 3 * Ψ x - 1 := fun x hx => by
    have e := congrArg Ψ (hinv x hx)
    rw [hl] at e
    linarith
  have hsame : ∀ y, y ∉ Ioo (-(17 / 12) : ℝ) (-(7 / 6)) → c' y = c y := fun y hy => by
    show ite _ _ _ = _
    split_ifs with h
    · show 2 / 3 * Ψ' (y + 2 / 3) - 1 = c y
      have e : Ψ' (y + 2 / 3) = Ψ (y + 2 / 3) := by
        rcases le_or_gt y (-(17 / 12)) with hl | hl
        · exact hlow _ (by linarith [h.1]) (by linarith)
        · have : -(7 / 6) ≤ y := not_lt.1 fun hh => hy ⟨hl, hh⟩
          exact hout _ (by linarith) (by linarith [h.2])
      have e' := hread (y + 2 / 3) ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [add_sub_cancel_right] at e'
      rw [e, e']
    · rfl
  have hnew : ∀ y ∈ Ioo (-(5 / 3) : ℝ) (-(1 / 3)), c' =ᶠ[𝓝 y] new := fun y hy => by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    exact if_pos hz
  have hold : ∀ y ∉ Ioo (-(5 / 3) : ℝ) (-(1 / 3)), c' =ᶠ[𝓝 y] c := fun y hy => by
    have hy' : y ∈ (Icc (-(17 / 12) : ℝ) (-(7 / 6)))ᶜ := fun h =>
      hy ⟨by linarith [h.1], by linarith [h.2]⟩
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hy'] with z hz
    exact hsame z fun h => hz ⟨h.1.le, h.2.le⟩
  have hnews : ContDiff ℝ ∞ new :=
    (contDiff_const.mul (hΨ'.contDiff.comp (contDiff_id.add contDiff_const))).sub contDiff_const
  have hc's : ContDiff ℝ ∞ c' := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ Ioo (-(5 / 3) : ℝ) (-(1 / 3))
    · exact hnews.contDiffAt.congr_of_eventuallyEq (hnew y hy)
    · exact hcp.contDiff.contDiffAt.congr_of_eventuallyEq (hold y hy)
  have hc'd : ∀ y, 0 < deriv c' y := fun y => by
    by_cases hy : y ∈ Ioo (-(5 / 3) : ℝ) (-(1 / 3))
    · rw [(hnew y hy).deriv_eq]
      show 0 < deriv (fun y => 2 / 3 * Ψ' (y + 2 / 3) - 1) y
      rw [deriv_sub_const, deriv_const_mul_field, deriv_comp_add_const]
      exact mul_pos (by norm_num) (hΨ'.deriv_pos _)
    · rw [(hold y hy).deriv_eq]
      exact hcp.deriv_pos y
  obtain ⟨-, -, ⟨ε, hε, hnear⟩, hle, hge⟩ := id hcp
  have hsame₁ : ∀ y : ℝ, -(7 / 6) ≤ y → c' y = c y := fun y hy =>
    hsame y fun h => absurd h.2 (not_lt.2 hy)
  have hsame₂ : ∀ y : ℝ, y ≤ -(17 / 12) → c' y = c y := fun y hy =>
    hsame y fun h => absurd h.1 (not_lt.2 hy)
  have hpad : IsPadCollapse unitGap 0 c' :=
    ⟨hc's, hc'd, ⟨min ε (1 / 4), lt_min hε (by norm_num), fun x hx => by
      rw [hsame₁ x (by linarith [(abs_lt.1 hx).1, min_le_right ε (1 / 4)])]
      exact hnear x (hx.trans_le (min_le_left _ _))⟩, fun x hx => by
      rw [hsame₂ x (by rw [coe_unitGap] at hx; linarith)]
      exact hle x hx, fun x hx => by
      rw [hsame₁ x (by rw [NNReal.coe_zero] at hx; linarith)]
      exact hge x hx⟩
  have hgap : IsGapCollapse c' := ⟨hpad, min η (1 / 4), lt_min hη (by norm_num), fun y hy => by
      rw [hsame₂ y (by linarith [min_le_right η (1 / 4)])]
      exact hc₁ y (by linarith [min_le_left η (1 / 4)]), fun y hy => by
      rw [hsame₁ y (by linarith [min_le_right η (1 / 4)])]
      exact hc₂ y (by linarith [min_le_left η (1 / 4)])⟩
  refine ⟨c', hgap, fun y hy => (hsame₁ y (by linarith)).trans (hid y hy),
    fun t ht => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have e₁ : Φ t ∈ Icc (1 / 3 : ℝ) (5 / 3) := by
      rw [hlin t ht]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hagree t, hlin t ht]
    rw [← hl t]
    exact ⟨hm.monotone (by linarith [e₁.1]),
      (hm.monotone (by linarith [e₁.2])).trans_eq (hΨ.map_add_four _)⟩
  · have hw' : c' (x - 2 / 3) = 2 / 3 * Ψ' x - 1 := by
      by_cases hy : x - 2 / 3 ∈ Ioo (-(5 / 3) : ℝ) (-(1 / 3))
      · rw [show c' (x - 2 / 3) = new (x - 2 / 3) from if_pos hy]
        show 2 / 3 * Ψ' (x - 2 / 3 + 2 / 3) - 1 = _
        rw [sub_add_cancel]
      · rw [hsame _ fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩, hread x hx]
        have hx' : x = -1 ∨ x = 1 / 3 := by
          by_contra hne
          push Not at hne
          exact hy ⟨by linarith [lt_of_le_of_ne hx.1 (Ne.symm hne.1)],
            by linarith [lt_of_le_of_ne hx.2 hne.2]⟩
        rcases hx' with rfl | rfl
        · rw [hlow _ (by norm_num) (by norm_num)]
        · rw [hout _ (by norm_num) (by norm_num)]
    rw [hw', show 3 / 2 * (2 / 3 * Ψ' x - 1 + 1) = Ψ' x by ring, hr']
  · have e := congrArg Ψ (hinv' x hx)
    rw [hl] at e
    rw [e, ← hlow x (by linarith [hx.1]) (by linarith [hx.2]), hr']

/-- **A product of commutators glues**, reading as one collapse above and as one below. -/
theorem exists_gluing_word : ∃ (l : List ((ℝ → ℝ) × (ℝ → ℝ))) (c d : ℝ → ℝ), IsCircleWord l ∧
    IsGapCollapse c ∧ IsGapCollapse d ∧ (∀ y, -(2 / 3) ≤ y → c y = y) ∧
      (∀ y, -(2 / 3) ≤ y → d y = y) ∧ (∀ t ∈ Icc (1 : ℝ) 3, wordFun l t = (2 * t - 1) / 3) ∧
        (∀ x ∈ Icc (-1 : ℝ) (1 / 3), wordFun l (3 / 2 * (c (x - 2 / 3) + 1)) = x) ∧
          ∀ x ∈ Icc (-(7 / 3) : ℝ) (-1), wordFun l (3 / 2 * (-1 - d (-x - 8 / 3))) = x := by
  obtain ⟨Φ, c, d, hΦ, hc, hd, hid, hid', hlin, hinv, hinv'⟩ := exists_gluing_collapses
  obtain ⟨Ψ, hΨ, hl, hr⟩ := hΦ.exists_inverse
  obtain ⟨l, hw, hagree⟩ := exists_word_eqOn hΦ (Ψ (-(1 / 2))) (Ψ (-(3 / 4)) + 4)
    (by linarith [hΨ.strictMono (show (-(3 / 4) : ℝ) < -(1 / 2) by norm_num)])
  obtain ⟨c', hc', hid₁, h₁, h₂, h₃⟩ := exists_gapCollapse_of_eqOn hΨ hl hr hc hid hlin hinv hinv'
    (isCircleDiffeo_wordFun hw) hagree
  exact ⟨l, c', d, hw, hc', hd, hid₁, hid', h₁, h₂, h₃⟩

/-- **A product of commutators glues from the right**: turned by the two reflections it reads as
one collapse above and as one below. -/
theorem exists_gluing_word_right : ∃ (l : List ((ℝ → ℝ) × (ℝ → ℝ))) (c d : ℝ → ℝ),
    IsCircleWord l ∧ IsGapCollapse c ∧ IsGapCollapse d ∧ (∀ y, -(2 / 3) ≤ y → c y = y) ∧
      (∀ y, -(2 / 3) ≤ y → d y = y) ∧
        (∀ t ∈ Icc (1 : ℝ) 3, -wordFun l (2 - t) = (2 * t - 1) / 3) ∧
          (∀ x ∈ Icc (-1 : ℝ) (1 / 3), -wordFun l (2 - 3 / 2 * (c (x - 2 / 3) + 1)) = x) ∧
            ∀ x ∈ Icc (-(7 / 3) : ℝ) (-1),
              -wordFun l (2 - 3 / 2 * (-1 - d (-x - 8 / 3))) = x := by
  obtain ⟨Φ, c, d, hΦ, hc, hd, hid, hid', hlin, hinv, hinv'⟩ := exists_gluing_collapses
  obtain ⟨Ψ, hΨ, hl, hr⟩ := hΦ.exists_inverse
  obtain ⟨l, hw, hagree⟩ := exists_word_eqOn (Φ := fun t => -Φ (2 - t)) (isCircleDiffeo_turn hΦ)
    (2 - (Ψ (-(3 / 4)) + 4)) (2 - Ψ (-(1 / 2)))
    (by linarith [hΨ.strictMono (show (-(3 / 4) : ℝ) < -(1 / 2) by norm_num)])
  obtain ⟨c', hc', hid₁, h₁, h₂, h₃⟩ := exists_gapCollapse_of_eqOn hΨ hl hr hc hid hlin hinv hinv'
    (Φ' := fun t => -wordFun l (2 - t)) (isCircleDiffeo_turn (isCircleDiffeo_wordFun hw))
    fun t ht => by
      rw [hagree (2 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
      simp only [neg_neg, sub_sub_cancel]
  exact ⟨l, c', d, hw, hc', hd, hid₁, hid', h₁, h₂, h₃⟩

end FieldTheoryResults.ConformalNets
