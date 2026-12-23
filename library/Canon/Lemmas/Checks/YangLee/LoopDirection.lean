/-
The loop operators of the golden string nets do not depend on the direction of the plaquette.
-/
import Canon.YangLee.StringNet

/-!
# The direction of a plaquette in the loop operators

The matrix entries of the plaquette terms of the golden string nets are products of one F-symbol
for each corner. Freedman, Gukelberger, Hastings, Trebst, Troyer and Wang write the factor of the
corner with the leg `a` between the sides `ζ` and `α` as `(F^{α' s ζ}_a)_α^{ζ'}`, with the sides
`α, …, ζ` in cyclic order; `loopOperator` takes each corner in the opposite direction. The single
factors differ, the products around the plaquette are the same.

## Main results

* `Checks.YangLee.prod_fSymbol_reverse`: the two products around a hexagon agree.
* `Checks.YangLee.loopOperator_eq_previous`: the loop operator with the source's matrix entries.
-/

noncomputable section

namespace Checks.YangLee

open _root_.YangLee.StringNet

/-- The factor of one side in the comparison of the two directions. -/
private def sideFactor (s : ℂ) (a x x' : Bool) : ℂ :=
  if a then (if x' then s else 1) / (if x then s else 1) else 1

private theorem sideFactor_ne_zero {s : ℂ} (hs : s ≠ 0) (a x x' : Bool) :
    sideFactor s a x x' ≠ 0 := by
  cases a <;> cases x <;> cases x' <;> simp [sideFactor, hs]

/-- One corner in both directions: the F-symbols differ by the factors of the two sides. -/
private theorem fSymbol_corner {s : ℂ} (hs : s ≠ 0) (a l x y x' y' : Bool) :
    fSymbol s y' a x l y x' * sideFactor s a y y' =
      fSymbol s x' a y l x y' * sideFactor s a x x' := by
  cases a <;> cases l <;> cases x <;> cases y <;> cases x' <;> cases y' <;>
    simp [fSymbol, sideFactor, vertexAllowed, hs] <;> field_simp

private theorem prod_fSymbol_reverse_of_ne_zero {s : ℂ} (hs : s ≠ 0) (a : Bool)
    (l x x' : Fin 6 → Bool) :
    ∏ k, fSymbol s (x' (k + 1)) a (x k) (l k) (x (k + 1)) (x' k) =
      ∏ k, fSymbol s (x' k) a (x (k + 1)) (l k) (x k) (x' (k + 1)) := by
  have h : ∏ k, sideFactor s a (x (k + 1)) (x' (k + 1)) = ∏ k, sideFactor s a (x k) (x' k) :=
    Equiv.prod_comp (Equiv.addRight (1 : Fin 6)) fun k => sideFactor s a (x k) (x' k)
  have h0 : ∏ k, sideFactor s a (x k) (x' k) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => sideFactor_ne_zero hs _ _ _
  refine mul_right_cancel₀ h0 ?_
  nth_rw 1 [← h]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => fSymbol_corner hs _ _ _ _ _ _

/-- At `s = 0` an F-symbol is `1` where the one at `s = 2` is `1`, and `0` where the latter is
smaller. -/
private theorem fSymbol_zero (a b c e m n : Bool) :
    (fSymbol 2 a b c e m n = 1 ∧ fSymbol 0 a b c e m n = 1) ∨
      (‖fSymbol 2 a b c e m n‖ < 1 ∧ fSymbol 0 a b c e m n = 0) := by
  cases a <;> cases b <;> cases c <;> cases e <;> cases m <;> cases n <;>
    simp [fSymbol, vertexAllowed] <;> norm_num

/-- A product of numbers that are `1` or smaller is `1` only if all of them are. -/
private theorem prod_eq_ite (f g : Fin 6 → ℂ)
    (h : ∀ i, (f i = 1 ∧ g i = 1) ∨ (‖f i‖ < 1 ∧ g i = 0)) :
    ∏ i, g i = if ∏ i, f i = 1 then 1 else 0 := by
  by_cases hf : ∀ i, f i = 1 ∧ g i = 1
  · simp [hf]
  · obtain ⟨i, hi⟩ := not_forall.1 hf
    obtain ⟨h1, h0⟩ := (h i).resolve_left hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, if_neg]
    intro hp
    have hle : ∏ j ∈ Finset.univ.erase i, ‖f j‖ ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _) fun j _ =>
        (h j).elim (fun hj => by simp [hj.1]) fun hj => hj.1.le
    have hn : ‖f i‖ * ∏ j ∈ Finset.univ.erase i, ‖f j‖ = 1 := by
      rw [Finset.mul_prod_erase _ (fun j => ‖f j‖) (Finset.mem_univ i), ← norm_prod, hp, norm_one]
    exact (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h1 hle).ne hn

/-- Around a hexagon the product of the F-symbols that fuse a loop with the label `a` into the
sides `x`, with the legs `l`, is the same in both directions. -/
theorem prod_fSymbol_reverse (s : ℂ) (a : Bool) (l x x' : Fin 6 → Bool) :
    ∏ k, fSymbol s (x' (k + 1)) a (x k) (l k) (x (k + 1)) (x' k) =
      ∏ k, fSymbol s (x' k) a (x (k + 1)) (l k) (x k) (x' (k + 1)) := by
  by_cases hs : s = 0
  · subst hs
    rw [prod_eq_ite _ _ fun k => fSymbol_zero _ _ _ _ _ _,
      prod_eq_ite _ _ fun k => fSymbol_zero _ _ _ _ _ _,
      prod_fSymbol_reverse_of_ne_zero two_ne_zero]
  · exact prod_fSymbol_reverse_of_ne_zero hs a l x x'

/-- **The matrix entries of the source**: with the sides `α, β, …, ζ` of a plaquette in cyclic
order, the corner between the side `ζ` and the next side `α`, with the leg `a`, contributes
`(F^{α' s ζ}_a)_α^{ζ'}`, and so on around the plaquette. -/
theorem loopOperator_eq_previous {L : ℕ} [NeZero L] (s : ℂ) (a : Bool) (p : ZMod L × ZMod L) :
    loopOperator s a p = Matrix.toEuclideanLin (Matrix.of fun c' c : Labelling L =>
      if ∀ e, (∀ k, plaquetteSide p k ≠ e) → c'.1 e = c.1 e then
        ∏ k, fSymbol s (c'.1 (plaquetteSide p (k + 1))) a (c.1 (plaquetteSide p k))
          (c.1 (plaquetteLeg p k)) (c.1 (plaquetteSide p (k + 1))) (c'.1 (plaquetteSide p k))
      else 0) := by
  unfold loopOperator
  congr 2
  funext c' c
  rw [prod_fSymbol_reverse s a (fun k => c.1 (plaquetteLeg p k))
    (fun k => c.1 (plaquetteSide p k)) fun k => c'.1 (plaquetteSide p k)]

end Checks.YangLee
