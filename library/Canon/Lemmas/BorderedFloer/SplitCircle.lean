/-
The pointed matched circle of genus two that is two tori side by side.
-/
import Canon.BorderedFloer.PointedMatchedCircle
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

/-!
# The split pointed matched circle of genus two

Eight points matched in the alternating pattern of the torus on each half.
-/

namespace BorderedFloer.DiagramModels

/-- The split circle of genus two: pairs `0, 1` on the first four points, `2, 3` on the others. -/
def splitCircle : PointedMatchedCircle 2 where
  matching := ![0, 1, 0, 1, 2, 3, 2, 3]
  card_fiber := by decide
  connected p q := by
    have h : ∀ p q, ∃ j : Fin 8,
        (surgeryNext ![(0 : Fin 4), 1, 0, 1, 2, 3, 2, 3])^[(j : ℕ)] p = q := by
      decide +kernel
    obtain ⟨j, hj⟩ := h p q
    exact ⟨j, hj⟩

end BorderedFloer.DiagramModels
