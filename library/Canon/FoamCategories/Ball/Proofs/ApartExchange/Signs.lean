/-
The inversions of two numberings of points in a square of four.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Inversions of two numberings around a square

The points of one corner of the square are outer ones, those of a first disc, numbered last by
the first numbering, and those of a second disc, numbered last by the second.  Two points in the
two discs are always inverted, and the other inversions are shared by two corners each, or by the
four for two outer points.

## Main results

* `FloerLinks.LocalMaps.inversions_sum`: the inversions at one corner.
* `FloerLinks.LocalMaps.inversions_square`: the four corners together.
-/

noncomputable section

namespace FloerLinks.LocalMaps

variable {X O P Q : Type*} [Fintype X] [Fintype O] [Fintype P] [Fintype Q]

/-- The weighted inversions of two numberings, modulo two. -/
def inversions (a b : X → ℕ) (w : X → ZMod 2) : ZMod 2 :=
  ∑ x, ∑ y, if a x < a y ∧ b y < b x then w x * w y else 0

/-- The weighted pairs of an earlier point of the second family and a later one of the first. -/
def crossed (a : O → ℕ) (b : P → ℕ) (v : O → ZMod 2) (w : P → ZMod 2) : ZMod 2 :=
  ∑ x, ∑ y, if b y < a x then v x * w y else 0

/-- Inversions are read through any indexing of the points. -/
theorem inversions_comp {Y : Type*} [Fintype Y] (e : Y ≃ X) (a b : X → ℕ) (w : X → ZMod 2) :
    inversions a b w = inversions (a ∘ e) (b ∘ e) (w ∘ e) := by
  simp only [inversions, Function.comp_apply, ← e.sum_comp]

/-- Only the order of the first numbering matters. -/
theorem inversions_congr {a a' : X → ℕ} (b : X → ℕ) (w : X → ZMod 2)
    (h : ∀ x y, a x < a y ↔ a' x < a' y) : inversions a b w = inversions a' b w := by
  simp only [inversions, h]

/-- Only the order of the second numbering matters. -/
theorem inversions_congr_right (a : X → ℕ) {b b' : X → ℕ} (w : X → ZMod 2)
    (h : ∀ x y, b x < b y ↔ b' x < b' y) : inversions a b w = inversions a b' w := by
  simp only [inversions, h]

/-- **Inversions at one corner.** -/
theorem inversions_sum (a b : O ⊕ (P ⊕ Q) → ℕ) (w : O ⊕ (P ⊕ Q) → ZMod 2)
    (hoP : ∀ o p, a (.inl o) < a (.inr (.inl p)))
    (hQP : ∀ p q, a (.inr (.inr q)) < a (.inr (.inl p)))
    (hoQ : ∀ o q, b (.inl o) < b (.inr (.inr q)))
    (hPQ : ∀ p q, b (.inr (.inl p)) < b (.inr (.inr q))) :
    inversions a b w =
      inversions (a ∘ .inl) (b ∘ .inl) (w ∘ .inl) +
      crossed (b ∘ .inl) (fun p => b (.inr (.inl p))) (w ∘ .inl) (fun p => w (.inr (.inl p))) +
      crossed (a ∘ .inl) (fun q => a (.inr (.inr q))) (w ∘ .inl) (fun q => w (.inr (.inr q))) +
      inversions (fun p => a (.inr (.inl p))) (fun p => b (.inr (.inl p)))
        (fun p => w (.inr (.inl p))) +
      inversions (fun q => a (.inr (.inr q))) (fun q => b (.inr (.inr q)))
        (fun q => w (.inr (.inr q))) +
      (∑ p, w (.inr (.inl p))) * ∑ q, w (.inr (.inr q)) := by
  simp only [inversions, crossed, Fintype.sum_sum_type, Finset.sum_add_distrib,
    Function.comp_apply, hoP, hQP, hoQ, hPQ, not_lt.2 (hoP _ _).le, not_lt.2 (hQP _ _).le,
    not_lt.2 (hoQ _ _).le, not_lt.2 (hPQ _ _).le, true_and, and_true, false_and, and_false,
    if_false, if_true, Finset.sum_const_zero, zero_add, Finset.sum_mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Q)) (t := (Finset.univ : Finset O)),
    Finset.sum_comm (s := (Finset.univ : Finset Q)) (t := (Finset.univ : Finset P))]
  simp only [show ∀ q o, w (.inr (.inr q)) * w (.inl o) = w (.inl o) * w (.inr (.inr q)) from
    fun _ _ => mul_comm _ _, show ∀ q p, w (.inr (.inr q)) * w (.inr (.inl p)) =
    w (.inr (.inl p)) * w (.inr (.inr q)) from fun _ _ => mul_comm _ _]
  ring

/-- Two numberings on either side cross four times in an even number of pairs. -/
theorem inversions_four {a a' b b' : O → ℕ} (w : O → ZMod 2) (ha : a.Injective)
    (ha' : a'.Injective) (hb : b.Injective) (hb' : b'.Injective) :
    inversions a b w + inversions a b' w + inversions a' b w + inversions a' b' w = 0 := by
  classical
  rw [inversions, inversions, inversions, inversions]
  simp only [← Fintype.sum_prod_type', ← Finset.sum_add_distrib]
  let t : O × O → ZMod 2 := fun x =>
    (if a x.1 < a x.2 ∧ b x.2 < b x.1 then w x.1 * w x.2 else 0) +
    (if a x.1 < a x.2 ∧ b' x.2 < b' x.1 then w x.1 * w x.2 else 0) +
    (if a' x.1 < a' x.2 ∧ b x.2 < b x.1 then w x.1 * w x.2 else 0) +
    (if a' x.1 < a' x.2 ∧ b' x.2 < b' x.1 then w x.1 * w x.2 else 0)
  show ∑ x, t x = 0
  refine Finset.sum_involution (fun x _ => x.swap) (fun x _ => ?_) (fun x _ hx e => hx ?_)
    (fun _ _ => Finset.mem_univ _) (fun x _ => x.swap_swap)
  · obtain ⟨x, y⟩ := x
    rcases eq_or_ne x y with rfl | hne
    · exact CharTwo.add_self_eq_zero _
    have two := CharTwo.two_eq_zero (R := ZMod 2)
    rcases lt_or_gt_of_ne (ha.ne hne) with h₁ | h₁ <;>
      rcases lt_or_gt_of_ne (ha'.ne hne) with h₂ | h₂ <;>
        rcases lt_or_gt_of_ne (hb.ne hne) with h₃ | h₃ <;>
          rcases lt_or_gt_of_ne (hb'.ne hne) with h₄ | h₄ <;>
            simp [t, h₁, h₂, h₃, h₄, not_lt.2 h₁.le, not_lt.2 h₂.le, not_lt.2 h₃.le,
              not_lt.2 h₄.le, mul_comm (w y), CharTwo.add_self_eq_zero]
  · obtain ⟨x, y⟩ := x
    obtain rfl : x = y := (Prod.ext_iff.1 e).2
    simp [t]

variable {P₁ P₂ Q₁ Q₂ : Type*} [Fintype P₁] [Fintype P₂] [Fintype Q₁] [Fintype Q₂]

/-- **The four corners.**  Neighbours across a change in the first disc share the first numbering
of outer points and all that is in the second, and conversely; what is left are the pairs of a
point in each disc. -/
theorem inversions_square {a₀₀ b₀₀ : O ⊕ (P₁ ⊕ Q₁) → ℕ} {a₁₀ b₁₀ : O ⊕ (P₂ ⊕ Q₁) → ℕ}
    {a₀₁ b₀₁ : O ⊕ (P₁ ⊕ Q₂) → ℕ} {a₁₁ b₁₁ : O ⊕ (P₂ ⊕ Q₂) → ℕ}
    (wO : O → ZMod 2) (wP₁ : P₁ → ZMod 2) (wP₂ : P₂ → ZMod 2) (wQ₁ : Q₁ → ZMod 2)
    (wQ₂ : Q₂ → ZMod 2)
    (hA₀ : ∀ o, a₁₀ (.inl o) = a₀₀ (.inl o)) (hA₁ : ∀ o, a₁₁ (.inl o) = a₀₁ (.inl o))
    (hAQ₁ : ∀ q, a₁₀ (.inr (.inr q)) = a₀₀ (.inr (.inr q)))
    (hAQ₂ : ∀ q, a₁₁ (.inr (.inr q)) = a₀₁ (.inr (.inr q)))
    (hAP₁ : ∀ p p', a₀₁ (.inr (.inl p)) < a₀₁ (.inr (.inl p')) ↔
      a₀₀ (.inr (.inl p)) < a₀₀ (.inr (.inl p')))
    (hAP₂ : ∀ p p', a₁₁ (.inr (.inl p)) < a₁₁ (.inr (.inl p')) ↔
      a₁₀ (.inr (.inl p)) < a₁₀ (.inr (.inl p')))
    (hB₀ : ∀ o, b₀₁ (.inl o) = b₀₀ (.inl o)) (hB₁ : ∀ o, b₁₁ (.inl o) = b₁₀ (.inl o))
    (hBP₁ : ∀ p, b₀₁ (.inr (.inl p)) = b₀₀ (.inr (.inl p)))
    (hBP₂ : ∀ p, b₁₁ (.inr (.inl p)) = b₁₀ (.inr (.inl p)))
    (hBQ₁ : ∀ q q', b₁₀ (.inr (.inr q)) < b₁₀ (.inr (.inr q')) ↔
      b₀₀ (.inr (.inr q)) < b₀₀ (.inr (.inr q')))
    (hBQ₂ : ∀ q q', b₁₁ (.inr (.inr q)) < b₁₁ (.inr (.inr q')) ↔
      b₀₁ (.inr (.inr q)) < b₀₁ (.inr (.inr q')))
    (hinj : Function.Injective (a₀₀ ∘ Sum.inl) ∧ Function.Injective (a₀₁ ∘ Sum.inl) ∧
      Function.Injective (b₀₀ ∘ Sum.inl) ∧ Function.Injective (b₁₀ ∘ Sum.inl))
    (h₀₀ : (∀ o p, a₀₀ (.inl o) < a₀₀ (.inr (.inl p))) ∧
      (∀ p q, a₀₀ (.inr (.inr q)) < a₀₀ (.inr (.inl p))) ∧
      (∀ o q, b₀₀ (.inl o) < b₀₀ (.inr (.inr q))) ∧
      ∀ p q, b₀₀ (.inr (.inl p)) < b₀₀ (.inr (.inr q)))
    (h₁₀ : (∀ o p, a₁₀ (.inl o) < a₁₀ (.inr (.inl p))) ∧
      (∀ p q, a₁₀ (.inr (.inr q)) < a₁₀ (.inr (.inl p))) ∧
      (∀ o q, b₁₀ (.inl o) < b₁₀ (.inr (.inr q))) ∧
      ∀ p q, b₁₀ (.inr (.inl p)) < b₁₀ (.inr (.inr q)))
    (h₀₁ : (∀ o p, a₀₁ (.inl o) < a₀₁ (.inr (.inl p))) ∧
      (∀ p q, a₀₁ (.inr (.inr q)) < a₀₁ (.inr (.inl p))) ∧
      (∀ o q, b₀₁ (.inl o) < b₀₁ (.inr (.inr q))) ∧
      ∀ p q, b₀₁ (.inr (.inl p)) < b₀₁ (.inr (.inr q)))
    (h₁₁ : (∀ o p, a₁₁ (.inl o) < a₁₁ (.inr (.inl p))) ∧
      (∀ p q, a₁₁ (.inr (.inr q)) < a₁₁ (.inr (.inl p))) ∧
      (∀ o q, b₁₁ (.inl o) < b₁₁ (.inr (.inr q))) ∧
      ∀ p q, b₁₁ (.inr (.inl p)) < b₁₁ (.inr (.inr q))) :
    inversions a₁₀ b₁₀ (Sum.elim wO (Sum.elim wP₂ wQ₁)) +
      inversions a₀₀ b₀₀ (Sum.elim wO (Sum.elim wP₁ wQ₁)) +
      inversions a₀₁ b₀₁ (Sum.elim wO (Sum.elim wP₁ wQ₂)) +
      inversions a₁₁ b₁₁ (Sum.elim wO (Sum.elim wP₂ wQ₂)) =
    ((∑ p, wP₁ p) + ∑ p, wP₂ p) * ((∑ q, wQ₁ q) + ∑ q, wQ₂ q) := by
  rw [inversions_sum _ _ _ h₀₀.1 h₀₀.2.1 h₀₀.2.2.1 h₀₀.2.2.2,
    inversions_sum _ _ _ h₁₀.1 h₁₀.2.1 h₁₀.2.2.1 h₁₀.2.2.2,
    inversions_sum _ _ _ h₀₁.1 h₀₁.2.1 h₀₁.2.2.1 h₀₁.2.2.2,
    inversions_sum _ _ _ h₁₁.1 h₁₁.2.1 h₁₁.2.2.1 h₁₁.2.2.2]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, hA₀, hA₁, hAQ₁, hAQ₂, hB₀, hB₁,
    hBP₁, hBP₂]
  rw [inversions_congr _ wP₁ hAP₁, inversions_congr _ wP₂ hAP₂,
    inversions_congr_right _ wQ₁ hBQ₁, inversions_congr_right _ wQ₂ hBQ₂]
  have h4 := inversions_four wO hinj.1 hinj.2.1 hinj.2.2.1 hinj.2.2.2
  simp only [Function.comp_def] at h4
  have two := CharTwo.two_eq_zero (R := ZMod 2)
  linear_combination h4 +
    (crossed (fun o => b₀₀ (.inl o)) (fun p => b₀₀ (.inr (.inl p))) wO wP₁ +
      crossed (fun o => b₁₀ (.inl o)) (fun p => b₁₀ (.inr (.inl p))) wO wP₂ +
      crossed (fun o => a₀₀ (.inl o)) (fun q => a₀₀ (.inr (.inr q))) wO wQ₁ +
      crossed (fun o => a₀₁ (.inl o)) (fun q => a₀₁ (.inr (.inr q))) wO wQ₂ +
      inversions (fun p => a₀₀ (.inr (.inl p))) (fun p => b₀₀ (.inr (.inl p))) wP₁ +
      inversions (fun p => a₁₀ (.inr (.inl p))) (fun p => b₁₀ (.inr (.inl p))) wP₂ +
      inversions (fun q => a₀₀ (.inr (.inr q))) (fun q => b₀₀ (.inr (.inr q))) wQ₁ +
      inversions (fun q => a₀₁ (.inr (.inr q))) (fun q => b₀₁ (.inr (.inr q))) wQ₂) * two

end FloerLinks.LocalMaps

end
