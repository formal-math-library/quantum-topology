/-
The image of a Jones–Wenzl element on a tensor power: proof.
-/
import Canon.Export.Invariant.FinrankRangeLe.Statements
import Canon.Lemmas.Export.Invariant.HookKernel

/-!
# The image of a Jones–Wenzl element on a tensor power: proof

A vector in the image is killed by every cup after cap, hence by every cap, as the cup has a
coordinate equal to one; and vectors killed by all caps are fixed by their coordinates at the
`n + 1` words without a descent.
-/

noncomputable section

namespace Export

/-- **A Jones–Wenzl element acts with an image of dimension at most `n + 1`.**

Route: as in `finrank_range_le` of the older part of the library
(`Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.WeylProjection`): the image is killed
by the caps, and such vectors form a space of dimension at most `n + 1`. The departure is that
the second step is redone over any field, of any characteristic, for the action, in
`Export.finrank_le_of_descentRelation`; the generators act by `TemperleyLieb.Model.lift_e`. -/
theorem finrank_range_tlTensorAction_le_proved (k : Type*) [Field k] (ζ : kˣ) (n : ℕ)
    (x : TemperleyLieb k (-(ζ : k) - ((ζ⁻¹ : kˣ) : k)) n)
    (hx : ∀ i : Fin (n - 1), TemperleyLieb.e k _ n i * x = 0) :
    Module.finrank k (LinearMap.range (tlTensorAction ζ n x)) ≤ n + 1 := by
  refine finrank_le_of_descentRelation (ζ : k) _ ?_
  rintro _ ⟨y, rfl⟩ s i j hij hi hj
  have h := congrFun (LinearMap.congr_fun
    ((map_mul (tlTensorAction ζ n) _ x).symm.trans
      ((congrArg _ (hx ⟨i, by omega⟩)).trans (map_zero _))) y) s
  simp only [Module.End.mul_apply, tlTensorAction, TemperleyLieb.Model.lift_e, cupCapOp_apply,
    LinearMap.zero_apply, Pi.zero_apply] at h
  have hl : leftPos (⟨i, by omega⟩ : Fin (n - 1)) = i := Fin.ext rfl
  have hr : rightPos (⟨i, by omega⟩ : Fin (n - 1)) = j := Fin.ext hij
  have hne : i ≠ j := fun e => by subst e; omega
  have hswap : setLetters s i j 0 1 = s ∘ Equiv.swap i j := funext fun c => by
    by_cases ha : c = i
    · subst ha; simp [setLetters_left hne, hj]
    by_cases hb : c = j
    · subst hb; simp [setLetters_right, hi]
    simp [setLetters_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne ha hb]
  have hself : setLetters s i j 1 0 = s := funext fun c => by
    by_cases ha : c = i
    · subst ha; simp [setLetters_left hne, hi]
    by_cases hb : c = j
    · subst hb; simp [setLetters_right, hj]
    simp [setLetters_of_ne ha hb]
  rw [hl, hr, hi, hj, hswap, hself, (cupWeight_values ζ).2.2.1, one_mul, sub_eq_zero] at h
  simp only [tlTensorAction] at h ⊢
  rw [h, ← mul_assoc, Units.mul_inv, one_mul]

end Export
