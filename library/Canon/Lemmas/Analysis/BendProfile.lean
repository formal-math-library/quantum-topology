/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HandleCalculus.Corner.SoftMax

/-!
# The profile of a bend

An even bump that is one within `κ` of zero, zero outside the unit interval and otherwise, outside
two short corners, falls affinely with the distance from zero.  So a translation faded by it bends
a straight segment into two straight segments with rounded corners.

## Main definitions

* `Real.bendProfile`: the profile.

## Main results

* `Real.bendProfile.of_abs_le`, `of_one_le`, `eq_line`: the three parts.
* `Real.bendProfile.antitoneOn`, `mem`: it falls and stays between zero and one.
* `Real.bendProfile.abs_sub_le`: it is near the roof over the unit interval.
-/

open Set HandleCalculus
open scoped ContDiff

noncomputable section

namespace Real

/-- The profile of a bend with corners of the width `κ`. -/
def bendProfile (κ s : ℝ) : ℝ :=
  (softAbs κ (s + (1 - κ)) + softAbs κ (s - (1 - κ)) - softAbs κ (s + 2 * κ) -
    softAbs κ (s - 2 * κ)) / (2 * (1 - 3 * κ))

namespace bendProfile

variable {κ s : ℝ}

theorem contDiff (κ : ℝ) : ContDiff ℝ ∞ (bendProfile κ) := by
  have h : ∀ c : ℝ, ContDiff ℝ ∞ fun s : ℝ => softAbs κ (s + c) := fun c =>
    (contDiff_softAbs κ).comp (contDiff_id.add contDiff_const)
  unfold bendProfile
  simp only [sub_eq_add_neg]
  exact (((h _).add (h _)).add (h _).neg).add (h _).neg |>.div_const _

theorem neg (κ s : ℝ) : bendProfile κ (-s) = bendProfile κ s := by
  have e : ∀ c : ℝ, softAbs κ (-s + c) = softAbs κ (s - c) := fun c => by
    rw [← softAbs_neg κ (s - c)]
    ring_nf
  rw [bendProfile, bendProfile, e, e, show -s - (1 - κ) = -s + -(1 - κ) by ring,
    show -s - 2 * κ = -s + -(2 * κ) by ring, e, e, sub_neg_eq_add, sub_neg_eq_add]
  ring

theorem abs (κ s : ℝ) : bendProfile κ |s| = bendProfile κ s := by
  rcases abs_choice s with h | h <;> rw [h]
  exact neg κ s

variable (hκ : 0 < κ) (hκ' : κ ≤ 1 / 6)
include hκ hκ'

/-- **Near zero it is one.** -/
theorem of_abs_le (hs : |s| ≤ κ) : bendProfile κ s = 1 := by
  obtain ⟨h₀, h₁⟩ := abs_le.1 hs
  rw [bendProfile, softAbs_eq_abs hκ (le_abs.2 (Or.inl (by linarith))),
    softAbs_eq_abs hκ (le_abs.2 (Or.inr (by linarith))),
    softAbs_eq_abs hκ (le_abs.2 (Or.inl (by linarith))),
    softAbs_eq_abs hκ (le_abs.2 (Or.inr (by linarith))),
    abs_of_nonneg (by linarith : 0 ≤ s + (1 - κ)), abs_of_nonpos (by linarith : s - (1 - κ) ≤ 0),
    abs_of_nonneg (by linarith : 0 ≤ s + 2 * κ), abs_of_nonpos (by linarith : s - 2 * κ ≤ 0),
    div_eq_one_iff_eq (by linarith)]
  ring

/-- **Outside the unit interval it is zero.** -/
theorem of_one_le (hs : 1 ≤ |s|) : bendProfile κ s = 0 := by
  rw [← abs κ s]
  set r := |s|
  rw [bendProfile, softAbs_eq_abs hκ (le_abs.2 (Or.inl (by linarith))),
    softAbs_eq_abs hκ (le_abs.2 (Or.inl (by linarith))),
    softAbs_eq_abs hκ (le_abs.2 (Or.inl (by linarith))),
    softAbs_eq_abs hκ (le_abs.2 (Or.inl (by linarith))),
    abs_of_nonneg (by linarith : 0 ≤ r + (1 - κ)), abs_of_nonneg (by linarith : 0 ≤ r - (1 - κ)),
    abs_of_nonneg (by linarith : 0 ≤ r + 2 * κ), abs_of_nonneg (by linarith : 0 ≤ r - 2 * κ)]
  ring

/-- **Between the corners it is affine.** -/
theorem eq_line (h₀ : 3 * κ ≤ |s|) (h₁ : |s| ≤ 1 - 2 * κ) :
    bendProfile κ s = (1 - κ - |s|) / (1 - 3 * κ) := by
  conv_lhs => rw [← abs κ s]
  set r := |s|
  rw [bendProfile, softAbs_eq_abs hκ (le_abs.2 (Or.inl (by linarith))),
    softAbs_eq_abs hκ (le_abs.2 (Or.inr (by linarith))),
    softAbs_eq_abs hκ (le_abs.2 (Or.inl (by linarith))),
    softAbs_eq_abs hκ (le_abs.2 (Or.inl (by linarith))),
    abs_of_nonneg (by linarith : 0 ≤ r + (1 - κ)), abs_of_nonpos (by linarith : r - (1 - κ) ≤ 0),
    abs_of_nonneg (by linarith : 0 ≤ r + 2 * κ), abs_of_nonneg (by linarith : 0 ≤ r - 2 * κ)]
  field_simp
  ring

/-- **It falls away from zero.** -/
theorem antitoneOn : AntitoneOn (bendProfile κ) (Ici 0) := by
  have hmono : ∀ x y : ℝ, x ≤ y → softSign κ x ≤ softSign κ y := fun x y h =>
    sub_le_sub (smoothTransition.monotone (by gcongr))
      (smoothTransition.monotone (by gcongr))
  have hd : ∀ x, HasDerivAt (bendProfile κ)
      ((softSign κ (x + (1 - κ)) + softSign κ (x - (1 - κ)) - softSign κ (x + 2 * κ) -
        softSign κ (x - 2 * κ)) / (2 * (1 - 3 * κ))) x := fun x => by
    have h : ∀ c : ℝ, HasDerivAt (fun x => softAbs κ (x + c)) (softSign κ (x + c)) x := fun c =>
      HasDerivAt.comp_add_const x c (hasDerivAt_softAbs κ (x + c))
    have h' : ∀ c : ℝ, HasDerivAt (fun x => softAbs κ (x - c)) (softSign κ (x - c)) x := fun c =>
      HasDerivAt.comp_sub_const x c (hasDerivAt_softAbs κ (x - c))
    exact ((((h _).add (h' _)).sub (h _)).sub (h' _)).div_const _
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (contDiff κ).continuous.continuousOn (fun x _ => (hd x).hasDerivWithinAt) fun x hx => ?_
  rw [interior_Ici, mem_Ioi] at hx
  rw [softSign_eq_one hκ (show κ ≤ x + (1 - κ) by linarith),
    softSign_eq_one hκ (show κ ≤ x + 2 * κ by linarith)]
  exact div_nonpos_of_nonpos_of_nonneg
    (by linarith [hmono (x - (1 - κ)) (x - 2 * κ) (by linarith)]) (by linarith)

theorem mem (s : ℝ) : bendProfile κ s ∈ Icc (0 : ℝ) 1 := by
  rw [← abs κ s]
  refine ⟨?_, ?_⟩
  · have h := antitoneOn hκ hκ' (mem_Ici.2 (abs_nonneg s))
      (mem_Ici.2 (le_max_of_le_right zero_le_one))
      (le_max_left |s| 1)
    rwa [of_one_le hκ hκ' ((le_abs_self _).trans' (le_max_right _ _))] at h
  · have h := antitoneOn hκ hκ' (mem_Ici.2 le_rfl) (mem_Ici.2 (abs_nonneg s)) (abs_nonneg s)
    rwa [of_abs_le hκ hκ' (show |(0 : ℝ)| ≤ κ by rw [abs_zero]; exact hκ.le)] at h

/-- **It is near the roof over the unit interval.** -/
theorem abs_sub_le (s : ℝ) : |bendProfile κ s - max 0 (1 - |s|)| ≤ 4 * κ := by
  have hr : ∀ r, 0 ≤ r → |bendProfile κ r - max 0 (1 - r)| ≤ 4 * κ := fun r hr => by
    obtain ⟨q₀, q₁⟩ := mem hκ hκ' r
    have hd : 0 < 1 - 3 * κ := by linarith
    rcases le_total 1 r with h | h
    · rw [of_one_le hκ hκ' (h.trans (le_abs_self r)), max_eq_left (by linarith), sub_zero,
        abs_zero]
      linarith
    rw [max_eq_right (by linarith), _root_.abs_le]
    rcases le_total r (3 * κ) with h₀ | h₀
    · have hq := antitoneOn hκ hκ' (mem_Ici.2 hr) (mem_Ici.2 (by linarith)) h₀
      have h3 : |3 * κ| = 3 * κ := abs_of_pos (by linarith)
      rw [eq_line hκ hκ' (le_abs_self (3 * κ)) (h3.le.trans (by linarith)), h3] at hq
      have : 1 - 2 * κ ≤ (1 - κ - 3 * κ) / (1 - 3 * κ) := by
        rw [le_div_iff₀ hd]
        nlinarith
      constructor <;> linarith
    rcases le_total r (1 - 2 * κ) with h₁ | h₁
    · rw [eq_line hκ hκ' (h₀.trans (le_abs_self r)) (by rwa [abs_of_nonneg hr]),
        abs_of_nonneg hr, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hd, div_le_iff₀ hd]
      constructor <;> nlinarith
    · have hq := antitoneOn hκ hκ' (mem_Ici.2 (by linarith)) (mem_Ici.2 hr) h₁
      rw [eq_line hκ hκ' (by rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - 2 * κ)]; linarith)
        (abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - 2 * κ)).le,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - 2 * κ)] at hq
      have : (1 - κ - (1 - 2 * κ)) / (1 - 3 * κ) ≤ 2 * κ := by
        rw [div_le_iff₀ hd]
        nlinarith
      constructor <;> linarith
  simpa [abs κ s] using hr |s| (abs_nonneg s)

end bendProfile

end Real

end
