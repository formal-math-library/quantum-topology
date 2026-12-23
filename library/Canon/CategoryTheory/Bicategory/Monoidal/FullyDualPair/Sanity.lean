import Canon.CategoryTheory.Bicategory.Monoidal.FullyDualPair
import Canon.Lemmas.Bicategory.OrderedMonoidDualPair
import Mathlib.Algebra.Order.Ring.Nat

/-!
# Tests for monoidal bicategories with duals

* In a monoidal bicategory with duals the evaluation and the coevaluation of every dual pair have
  two-sided chains of adjoints.
* The monoidal bicategory of the natural numbers under multiplication does not have duals: the
  object `2` is the left object of no dual pair.
-/

namespace CategoryTheory.Bicategory.MonoidalBicategory.FullyDualPairSanity

open CategoryTheory Bicategory OrderedMonoidGray OrderedMonoidDualPair

universe w v u

/-- In a monoidal bicategory with duals the evaluation and the coevaluation of every dual pair
have two-sided chains of adjoints. -/
theorem mem_adjointChainClass_of_hasDuals {B : Type u} [Bicategory.{w, v} B]
    (M : MonoidalBicategory B) (h : M.HasDuals) (P : M.DualPair) :
    (adjointChainClass B).mem P.ev ∧ (adjointChainClass B).mem P.coev :=
  ⟨h.2.2 P.ev, h.2.2 P.coev⟩

attribute [local instance] monoidalCategory

/-- The natural numbers under multiplication have no duals: a dual pair on `2` would need a
natural number `b` with `1 ≤ b * 2` and `2 * b ≤ 1`. -/
theorem not_hasDuals_nat : ¬ (bicat ℕ).HasDuals := by
  rintro ⟨hl, -, -⟩
  obtain ⟨P, hP⟩ := hl ⟨2⟩
  have h := le_of_dualPair P
  rw [hP] at h
  have h₁ : 2 * P.right.as ≤ 1 := h.1
  have h₂ : 1 ≤ P.right.as * 2 := h.2
  omega

end CategoryTheory.Bicategory.MonoidalBicategory.FullyDualPairSanity
