/-
The ribbon graph of a pillow on a face.
-/
import Canon.RibbonGraph.Graph
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# The graph of a pillow

Two coupons, the lower one above the bottom end, are joined by two ribbons, and a third ribbon
leaves the top base of the upper coupon on the left and returns to the bottom base of the lower
one.  It is the graph of the left partial trace of their composite.

## Main definitions

* `RibbonGraphB.pillowGraph`: the graph.
-/

namespace RibbonGraphB

/-- The graph: the ribbons are the bottom end, the loop, the two middle ribbons and the top end. -/
def pillowGraph : RibbonGraphB where
  ribbons := 5
  coupons := 2
  dir _ := true
  annular _ := false
  legs c top :=
    if c = 0 then (if top then [(2, false), (3, false)] else [(1, true), (0, true)])
    else (if top then [(1, false), (4, false)] else [(2, true), (3, true)])
  legs_nodup := by decide
  legs_disjoint := by
    intro c top c' top' h b hb hb'
    fin_cases c <;> cases top <;> fin_cases c' <;> cases top' <;> simp at h hb hb' <;>
      rcases hb with rfl | rfl <;> simp at hb'
  annular_not_leg := fun _ _ _ _ h => Bool.noConfusion h

theorem isFree_pillowGraph (r : Fin 5) (e : Bool) :
    pillowGraph.IsFree (r, e) ↔ r = 0 ∧ e = false ∨ r = 4 ∧ e = true := by
  constructor
  · rintro ⟨-, h⟩
    fin_cases r <;> cases e <;> first
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr ⟨rfl, rfl⟩
      | exact absurd (by decide) (h (0 : Fin 2) false)
      | exact absurd (by decide) (h (0 : Fin 2) true)
      | exact absurd (by decide) (h (1 : Fin 2) false)
      | exact absurd (by decide) (h (1 : Fin 2) true)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨rfl, fun c top => ?_⟩ <;>
      revert c top <;> decide

end RibbonGraphB
