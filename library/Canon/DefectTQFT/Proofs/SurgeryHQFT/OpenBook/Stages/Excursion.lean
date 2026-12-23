/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Book
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Word

/-!
# Excursions do not change the monodromy

At the end of its time the map of a letter turns the large disc about the middle of the two slots
half round, so it carries the small discs about the slots to each other and the turns inside them
with it.  The map of the inverse letter therefore undoes the map of a letter exactly.

## Main results

* `monodromy_excursion_append`: excursions before a word keep its monodromy.
-/

open Function
open Complex (normSq I)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

variable {n : ℕ}

/-- A half turn about the middle of two neighbouring points carries the turns about either of
them to the turns about the other one. -/
theorem rot_rot_of_half {i j c : ℂ} (hc : i + j = 2 * c) (hi : ‖i - c‖ = 1 / 2) {φ : ℝ}
    (hφ : Complex.exp (φ * I) = -1) (α : ℝ) (p : ℂ) :
    rot c ((5 / 8) ^ 2) ((7 / 8) ^ 2) φ (rot i ((1 / 10) ^ 2) ((1 / 8) ^ 2) α p) =
      rot j ((1 / 10) ^ 2) ((1 / 8) ^ 2) α (rot c ((5 / 8) ^ 2) ((7 / 8) ^ 2) φ p) := by
  have hsmall : ((1 : ℝ) / 10) ^ 2 < (1 / 8) ^ 2 := by norm_num
  have hbig : ((5 : ℝ) / 8) ^ 2 < (7 / 8) ^ 2 := by norm_num
  have near : ∀ {k q : ℂ}, ‖k - c‖ = 1 / 2 → normSq (q - k) ≤ (1 / 8 : ℝ) ^ 2 →
      normSq (q - c) ≤ (5 / 8 : ℝ) ^ 2 := fun {k q} hk hq => by
    rw [Complex.normSq_eq_norm_sq] at hq ⊢
    have h₁ := norm_sub_le_norm_sub_add_norm_sub q k c
    have h₂ : ‖q - k‖ ≤ 1 / 8 := (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 hq
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  have flip : ∀ {ψ : ℝ} {k q : ℂ}, Complex.exp (ψ * I) = -1 → ‖k - c‖ = 1 / 2 →
      normSq (q - k) ≤ (1 / 8 : ℝ) ^ 2 →
      rot c ((5 / 8) ^ 2) ((7 / 8) ^ 2) ψ q = 2 * c - q := fun {ψ k q} hψ hk hq => by
    rw [rot_of_le _ hbig (near hk hq), hψ]
    ring
  have hj : ‖j - c‖ = 1 / 2 := by
    rw [show j - c = -(i - c) by linear_combination hc, norm_neg, hi]
  by_cases hp : normSq (p - i) ≤ (1 / 8 : ℝ) ^ 2
  · have hq : normSq (rot i ((1 / 10) ^ 2) ((1 / 8) ^ 2) α p - i) ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [rot, add_sub_cancel_left, Complex.normSq_mul, Complex.normSq_eq_norm_sq (Complex.exp _),
        Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
      exact hp
    rw [flip hφ hi hq, flip hφ hi hp, rot, rot,
      show 2 * c - p - j = -(p - i) by linear_combination -hc, Complex.normSq_neg]
    linear_combination -hc
  · have hp' := (not_le.1 hp).le
    rw [rot_of_ge _ hsmall hp', rot_of_ge _ hsmall]
    by_contra h
    set q := rot c ((5 / 8) ^ 2) ((7 / 8) ^ 2) φ p with hq
    have hψ : Complex.exp ((-φ : ℝ) * I) = -1 := by
      push_cast
      rw [neg_mul, Complex.exp_neg, hφ]
      norm_num
    have e := flip hψ hj (not_le.1 h).le
    rw [hq, rot_neg_rot, ← hq] at e
    refine hp ?_
    rw [show p - i = -(q - j) by linear_combination e - hc, Complex.normSq_neg]
    exact (not_le.1 h).le

/-- **The inverse letter undoes a letter.** -/
theorem letterTurn_not (a : Fin (n - 1) × Bool) (p : ℂ) :
    letterTurn (a.1, !a.2) 1 (letterTurn a 1 p) = p := by
  have hφ := Braid.exp_turnAngle_of_one_le a.2 (le_refl (1 : ℝ))
  have hneg : Braid.turnAngle (!a.2) 1 = -Braid.turnAngle a.2 1 := by
    cases a.2 <;> simp [Braid.turnAngle]
  have hc : (a.1.val : ℂ) + ((a.1.val + 1 : ℕ) : ℂ) = 2 * centre a := by
    rw [centre]
    push_cast
    ring
  have hi : ‖(a.1.val : ℂ) - centre a‖ = 1 / 2 := by
    rw [centre, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]
    norm_num
  have hj : ‖((a.1.val + 1 : ℕ) : ℂ) - centre a‖ = 1 / 2 := by
    rw [centre]
    push_cast
    rw [show (a.1.val : ℂ) + 1 - (a.1.val + 1 / 2) = 1 / 2 by ring]
    norm_num
  have cancel : ∀ (x q : ℂ) (u v φ : ℝ), rot x u v φ (rot x u v (-φ) q) = q := fun x q u v φ => by
    simpa using rot_neg_rot x q u v (-φ)
  simp only [letterTurn, hneg, neg_neg, show centre (a.1, !a.2) = centre a from rfl]
  set φ := Braid.turnAngle a.2 1
  rw [← rot_rot_of_half hc hi hφ φ, ← rot_rot_of_half ((add_comm _ _).trans hc) hj hφ φ,
    rot_neg_rot, cancel, cancel]

/-- The monodromy of a word from its first letter on. -/
theorem monodromy_cons (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) (p : ℂ) :
    monodromy (a :: w) p = monodromy w (letterTurn a 1 p) := by
  have h : (1 : ℝ) ≤ ((a :: w).length : ℝ) := by simp
  rw [monodromy, monodromy, turn,
    show letterTurn a ((a :: w).length : ℝ) p = letterTurn a 1 p by
      simp only [letterTurn, turnAngle_of_one_le a.2 h]]
  simp

/-- **Excursions before a word keep its monodromy.** -/
theorem monodromy_excursion_append : ∀ (l w : List (Fin (n - 1) × Bool)) (p : ℂ),
    monodromy (excursion l ++ w) p = monodromy w p
  | [], _, _ => rfl
  | a :: l, w, p => by
    rw [excursion_cons, List.cons_append, List.cons_append, monodromy_cons, monodromy_cons,
      letterTurn_not, monodromy_excursion_append l w]

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
