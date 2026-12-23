import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.Tactic.NormNum

/-!
# Idempotents in the completion under finite direct sums

A trace on a preadditive category shows that `Mat_` need not be idempotent complete.
-/

namespace CategoryTheory

/-- The sum completion of a category with a trace that takes the value `2` on every identity
has no image of an idempotent of trace `1`. -/
theorem Mat_.not_isIdempotentComplete_of_trace {C : Type*} [Category C] [Preadditive C] {O : C}
    (q : O ⟶ O) (hp : q ≫ q = q) (t : ∀ X : C, (X ⟶ X) →+ ℚ)
    (hcomm : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), t X (f ≫ g) = t Y (g ≫ f))
    (hid : ∀ X, t X (𝟙 X) = 2) (hq : t O q = 1) : ¬ IsIdempotentComplete (Mat_ C) := by
  intro hc
  let M : Mat_ C := ⟨PUnit.{1}, fun _ => O⟩
  have hpp : ∀ p : M ⟶ M, (∀ i j, p i j = q) → p ≫ p = p := fun p h => DMatrix.ext fun i j => by
    rw [Mat_.comp_apply, Fintype.sum_unique, h]
    exact hp
  obtain ⟨Y, i, r, hir, hri⟩ := hc.idempotents_split M (fun _ _ => q) (hpp _ fun _ _ => rfl)
  -- the trace of each summand of the splitting is that of an identity, which is `2`
  have h₁ : ∀ j, t O (r PUnit.unit j ≫ i j PUnit.unit) = 2 := fun j => by
    have h := congrFun (congrFun hir j) j
    rw [Mat_.comp_apply, Mat_.id_apply_self, Fintype.sum_unique] at h
    exact (hcomm O (Y.X j) _ _).trans ((congrArg (t (Y.X j)) h).trans (hid _))
  have h₂ : ∑ j, t O (r PUnit.unit j ≫ i j PUnit.unit) = 1 := by
    have h := congrFun (congrFun hri PUnit.unit) PUnit.unit
    rw [Mat_.comp_apply] at h
    exact ((map_sum (t O) _ Finset.univ).symm.trans (congrArg (t O) h)).trans hq
  simp only [h₁, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h₂
  have key' : 2 * Fintype.card Y.ι = 1 := by
    exact_mod_cast (show ((2 * Fintype.card Y.ι : ℕ) : ℚ) = ((1 : ℕ) : ℚ) by
      push_cast; rw [mul_comm]; exact h₂)
  omega


end CategoryTheory
