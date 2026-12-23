/-
Negating the variables of a Drinfeld associator with parameter one.
-/
import Canon.Lemmas.DrinfeldCategory.AssociatorEval

/-!
# Negating the variables of a Drinfeld associator

`Associator.IsDrinfeldAssociator.rescale_neg_one`: with `Φ(A, B)` also `Φ(-A, -B)` is a Drinfeld
associator with parameter `1`.  The hexagon relation of `Φ(-A, -B)` is the inverse of that of `Φ`
at `(-B, -A)`, since `Φ(b, a)` is the inverse of `Φ(a, b)`.
-/

open PowerSeries

namespace Associator

/-- When a Drinfeld associator `Φ(A, B)` has parameter `1`, so does `Φ(-A, -B)`. -/
theorem IsDrinfeldAssociator.rescale_neg_one {k : Type*} [CommRing k] [Algebra ℚ k]
    {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}
    (h : IsDrinfeldAssociator (1 : k) Φ) :
    IsDrinfeldAssociator (1 : k) (Associator.rescale (-1 : k) (Fin 2) Φ) where
  pentagon := (h.rescale (-1)).pentagon
  groupLike := (h.rescale (-1)).groupLike
  swap_mul := (h.rescale (-1)).swap_mul
  hexagon := by
    set A := FreeAlgebra.ι k (0 : Fin 2)
    set B := FreeAlgebra.ι k (1 : Fin 2)
    -- the hexagon relation of `Φ` at `(-B, -A)`
    have H := congrArg (PowerSeries.map (FreeAlgebra.lift k ![-B, -A]).toRingHom) h.hexagon
    simp only [map_mul, map_eval, expSeries_half, PowerSeries.map_halfExp, map_one, map_sub,
      map_neg, FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg] at H
    rw [show B - -A = -(-A - B) by abel] at H
    simp only [expSeries_half, eval_rescale, neg_smul, one_smul]
    -- its factors, with their inverses
    set C := -A - B
    have eA := PowerSeries.halfExp_mul_neg k A
    have eB := PowerSeries.halfExp_mul_neg k B
    have eC := PowerSeries.halfExp_mul_neg k C
    have s1 := h.eval_swap_mul (-C) (-B)
    have s2 := h.eval_swap_mul (-A) (-C)
    have s3 := h.eval_swap_mul (-B) (-A)
    have s3' := h.eval_swap_mul (-A) (-B)
    -- the inverse of the hexagon relation at `(-B, -A)`, from the right
    refine (congrArg (· * eval Φ (-A) (-B)) (?_ :
      PowerSeries.halfExp k A * eval Φ (-C) (-A) * PowerSeries.halfExp k C *
        eval Φ (-B) (-C) * PowerSeries.halfExp k B = eval Φ (-B) (-A))).trans s3'
    -- the first five factors are the inverse of the first five of the relation
    set X := PowerSeries.halfExp k (-B) * eval Φ (-C) (-B) * PowerSeries.halfExp k (-C) *
      eval Φ (-A) (-C) * PowerSeries.halfExp k (-A) with hX
    set Y := PowerSeries.halfExp k A * eval Φ (-C) (-A) * PowerSeries.halfExp k C *
      eval Φ (-B) (-C) * PowerSeries.halfExp k B with hY
    have hYX : Y * X = 1 := by
      rw [hX, hY]
      simp only [mul_assoc]
      rw [← mul_assoc (PowerSeries.halfExp k B), eB, one_mul,
        ← mul_assoc (eval Φ (-B) (-C)), s1, one_mul,
        ← mul_assoc (PowerSeries.halfExp k C), eC, one_mul,
        ← mul_assoc (eval Φ (-C) (-A)), s2, one_mul, eA]
    exact left_inv_eq_right_inv hYX H

end Associator
