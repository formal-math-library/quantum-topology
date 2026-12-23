/-
The modified dimension of the modules `V_α` of the unrolled quantum group of `sl(2)`, from the
Hopf link.
-/
import Canon.Lemmas.CGP.ModifiedTrace

/-!
# The modified dimension and the two cuts of the Hopf link

A Hopf link with components coloured `V_α` and `V_β` can be cut open at either component. Each cut
leaves a scalar, and the renormalised invariant multiplies it by a number that depends on the colour
of the component that was cut. The result does not depend on the cut exactly when these numbers are
a common multiple of the modified dimensions `d(α)`. So the function `d` is determined up to one
factor, and the value `d(0) = (-1) ^ (r - 1)` fixes the factor.

## Main definitions

* `Checks.UnrolledSl2.colours r`: the set `(ℂ ∖ ℤ) ∪ rℤ` of colours.
* `Checks.UnrolledSl2.IsCut α β a`: cutting the Hopf link at `V_α` leaves the scalar `a`.

## Main results

* `Checks.UnrolledSl2.forall_cut_eq_iff`: the functions for which the two cuts agree.
* `Checks.UnrolledSl2.eq_modifiedDim_of_cut`: the modified dimension is the only such function with
  the value `(-1) ^ (r - 1)` at `0`.
-/

open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.UnrolledSl2

namespace Checks.UnrolledSl2

/-- The set `(ℂ ∖ ℤ) ∪ rℤ`.  Its elements `α` colour the edges of a ribbon graph by `V_α`. -/
def colours (r : ℕ) : Set ℂ :=
  {α | (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r}

variable {r : ℕ} [NeZero r]

/-- The Hopf link with components coloured `V_α` and `V_β`, cut open at the component `V_α`, is the
scalar `a`. -/
def IsCut (r : ℕ) [NeZero r] (α β a : ℂ) : Prop :=
  ModifiedTrace.rightPartialTrace (WeightModuleB.twist r) (typicalModule r β)
    ((β_ (typicalModule r α) (typicalModule r β)).hom ≫
      (β_ (typicalModule r β) (typicalModule r α)).hom) = a • 𝟙 (typicalModule r α)

/-- The scalar left by the Hopf link cut at `V_α`. -/
theorem isCut_iff (α β a : ℂ) :
    IsCut r α β a ↔
      a = CGP.qPow r (α * β) * ∑ j ∈ Finset.range r, CGP.qPow r (α * (r - 1 - 2 * j)) := by
  rw [IsCut, WeightModuleB.rightPartialTrace_monodromy_typicalModule _ CGP.ribbonSum_twist,
    WeightModuleB.sum_qPow_mul_add_eq]
  exact ⟨fun h => ((typicalModule_smul_id_bijective (NeZero.pos r) α).1 h).symm, fun h => by rw [h]⟩

/-- **The modified dimension from the Hopf link.** Let the cut of the Hopf link at a component of
colour `V_α` be multiplied by a number `f α`. The two cuts of every Hopf link give the same result
exactly when `f` is a multiple of the modified dimension. -/
theorem forall_cut_eq_iff (f : ℂ → ℂ) :
    (∀ α ∈ colours r, ∀ β ∈ colours r, ∀ a b : ℂ, IsCut r α β a → IsCut r β α b →
        f α * a = f β * b) ↔
      ∃ c : ℂ, ∀ α ∈ colours r, f α = c * CGP.modifiedDim r α := by
  have hr : r ≠ 0 := NeZero.ne r
  have hd : ∀ α ∈ colours r, CGP.modifiedDim r α *
      ∑ j ∈ Finset.range r, CGP.qPow r (α * (r - 1 - 2 * j)) = (-1) ^ (r - 1) * r :=
    fun α hα => WeightModuleB.modifiedDim_mul_sum_qPow hr hα
  have hs : ((-1 : ℂ) ^ (r - 1)) * (-1) ^ (r - 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  constructor
  · intro h
    refine ⟨(-1) ^ (r - 1) * f 0, fun α hα => ?_⟩
    have h1 := h α hα 0 (Or.inr ⟨0, by simp⟩) _ _ ((isCut_iff _ _ _).mpr rfl)
      ((isCut_iff _ _ _).mpr rfl)
    have h2 : ∑ j ∈ Finset.range r, CGP.qPow r (0 * (r - 1 - 2 * j)) = r := by
      simp [CGP.qPow_zero_eq_one]
    rw [mul_zero, zero_mul, CGP.qPow_zero_eq_one, one_mul, one_mul, h2] at h1
    refine mul_right_cancel₀ (WeightModuleB.sum_qPow_ne_zero hr hα) ?_
    rw [h1, mul_assoc, hd α hα]
    linear_combination (-(f 0 * r)) * hs
  · rintro ⟨c, hc⟩ α hα β hβ a b ha hb
    rw [(isCut_iff _ _ _).mp ha, (isCut_iff _ _ _).mp hb, hc α hα, hc β hβ, mul_comm β α]
    linear_combination (c * CGP.qPow r (α * β)) * (hd α hα - hd β hβ)

/-- The modified dimension is the only function on the colours for which the two cuts of every Hopf
link give the same result and whose value at `0` is `(-1) ^ (r - 1)`. -/
theorem eq_modifiedDim_of_cut {f : ℂ → ℂ} (h0 : f 0 = (-1) ^ (r - 1))
    (h : ∀ α ∈ colours r, ∀ β ∈ colours r, ∀ a b : ℂ, IsCut r α β a → IsCut r β α b →
      f α * a = f β * b) {α : ℂ} (hα : α ∈ colours r) : f α = CGP.modifiedDim r α := by
  obtain ⟨c, hc⟩ := (forall_cut_eq_iff f).mp h
  have h1 := hc 0 (Or.inr ⟨0, by simp⟩)
  rw [h0, show CGP.modifiedDim r 0 = _ from CGP.ModifiedDim.zero r, eq_comm,
    mul_eq_right₀ (pow_ne_zero _ (by norm_num))] at h1
  rw [hc α hα, h1, one_mul]

end Checks.UnrolledSl2
