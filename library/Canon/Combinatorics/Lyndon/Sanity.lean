import Canon.Combinatorics.Lyndon
import Mathlib.Order.Fin.Basic

/-- The necklace (1, 2, 2) gives the Lyndon word `x₁x₂x₂` (letters `0 < 1` of `Fin 2`),
and its other rotations are not Lyndon. -/
theorem FreeMonoid.isLyndon_x1x2x2 :
    (FreeMonoid.ofList [(0 : Fin 2), 1, 1]).IsLyndon ∧
      ¬ (FreeMonoid.ofList [(1 : Fin 2), 1, 0]).IsLyndon ∧
      ¬ (FreeMonoid.ofList [(1 : Fin 2), 0, 1]).IsLyndon := by decide

/-- Non-instance: the periodic word `x₁x₂x₁x₂` is not Lyndon. -/
theorem FreeMonoid.not_isLyndon_periodic :
    ¬ (FreeMonoid.ofList [(0 : Fin 2), 1, 0, 1]).IsLyndon := by
  decide

/-- Degenerate: the empty word is not Lyndon; a single letter is. -/
theorem FreeMonoid.isLyndon_degenerate :
    ¬ (FreeMonoid.ofList ([] : List (Fin 2))).IsLyndon ∧
      (FreeMonoid.ofList [(1 : Fin 2)]).IsLyndon := by
  decide
