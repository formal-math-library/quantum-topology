/-
The numbers of letters in powers of an element of a free group.
-/
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The growth of the numbers of letters

The number of letters `a` and `a⁻¹` in a reduced word is subadditive, so its growth along the
powers of an element does not see multiplication by bounded elements.  When it grows like `k a`
times the exponent, `k` is determined by the element, and a power multiplies it by the absolute
value of its exponent.

## Main definitions

* `FreeGroup.letterCount`: the number of letters `a` and `a⁻¹` in the reduced word.
* `FreeGroup.HasCountGrowth`: the numbers of letters grow linearly along the powers.

## Main results

* `FreeGroup.HasCountGrowth.unique`
* `FreeGroup.HasCountGrowth.zpow`
-/

namespace FreeGroup

variable {α : Type*} [DecidableEq α]

/-- The number of letters `a` and `a⁻¹` in the reduced word of an element. -/
def letterCount (a : α) (x : FreeGroup α) : ℕ := (x.toWord.map Prod.fst).count a

/-- An element and its inverse have equal numbers of letters. -/
@[simp]
lemma letterCount_inv (a : α) (x : FreeGroup α) : letterCount a x⁻¹ = letterCount a x := by
  simp [letterCount, toWord_inv, invRev, Function.comp_def]

/-- The number of letters is subadditive. -/
lemma letterCount_mul_le (a : α) (x y : FreeGroup α) :
    letterCount a (x * y) ≤ letterCount a x + letterCount a y := by
  rw [letterCount, letterCount, letterCount, ← List.count_append, ← List.map_append]
  exact ((toWord_mul_sublist x y).map Prod.fst).count_le a

/-- A factor changes the number of letters of the product by at most its own. -/
lemma letterCount_le_mul (a : α) (x y z : FreeGroup α) :
    letterCount a y ≤ letterCount a x + letterCount a (x * y * z) + letterCount a z := by
  have h₁ := letterCount_mul_le a (x⁻¹ * (x * y * z)) z⁻¹
  have h₂ := letterCount_mul_le a x⁻¹ (x * y * z)
  rw [show x⁻¹ * (x * y * z) * z⁻¹ = y by group, letterCount_inv] at h₁
  rw [letterCount_inv] at h₂
  omega

/-- A reduced word gives the numbers of letters of its element. -/
lemma letterCount_mk {L : List (α × Bool)} (h : IsReduced L) (a : α) :
    letterCount a (mk L) = (L.map Prod.fst).count a := by
  rw [letterCount, toWord_mk, h.reduce_eq]

/-- Along the powers of `x` the number of each letter `a` grows like `k a` times the exponent. -/
def HasCountGrowth (x : FreeGroup α) (k : α → ℕ) : Prop :=
  ∀ a, ∃ C, ∀ n : ℕ,
    letterCount a (x ^ n) ≤ n * k a + C ∧ n * k a ≤ letterCount a (x ^ n) + C

namespace HasCountGrowth

variable {x : FreeGroup α} {k k' : α → ℕ}

/-- The growth is determined by the element. -/
lemma unique (h : HasCountGrowth x k) (h' : HasCountGrowth x k') : k = k' := by
  funext a
  obtain ⟨C, hC⟩ := h a
  obtain ⟨C', hC'⟩ := h' a
  obtain ⟨h₁, h₂⟩ := hC (C + C' + 1)
  obtain ⟨h₃, h₄⟩ := hC' (C + C' + 1)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt <;> nlinarith

/-- The inverse has the same growth. -/
lemma inv (h : HasCountGrowth x k) : HasCountGrowth x⁻¹ k := fun a => by
  simpa [inv_pow] using h a

/-- A power multiplies the growth by the absolute value of its exponent. -/
lemma zpow (h : HasCountGrowth x k) (d : ℤ) :
    HasCountGrowth (x ^ d) fun a => d.natAbs * k a := by
  have key : ∀ m : ℕ, HasCountGrowth (x ^ m) fun a => m * k a := fun m a => by
    obtain ⟨C, hC⟩ := h a
    refine ⟨C, fun n => ?_⟩
    rw [← pow_mul, show n * (m * k a) = m * n * k a by ring]
    exact hC (m * n)
  rcases d.natAbs_eq with e | e <;> nth_rw 1 [e]
  · rw [zpow_natCast]
    exact key _
  · rw [zpow_neg, zpow_natCast]
    exact (key _).inv

/-- Bounded factors do not change the growth. -/
lemma of_le {y : FreeGroup α}
    (h : ∀ a, ∃ C, ∀ n : ℕ, 1 ≤ n →
      letterCount a (y ^ n) ≤ n * k a + C ∧ n * k a ≤ letterCount a (y ^ n) + C) :
    HasCountGrowth y k := fun a => by
  obtain ⟨C, hC⟩ := h a
  refine ⟨C, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [letterCount]
  · exact hC n hn

end HasCountGrowth

end FreeGroup
