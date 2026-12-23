/-
The 3-sphere as two balls glued along a 2-sphere through a great circle.
-/
import Canon.Lemmas.CGP.UnitBall.Halves

/-!
# A great circle on the equator

The 3-sphere is glued from two balls along its equator, and the great circle of the round unknot
lies on the equator.

* `CGP.UnitBall.exists_isGluing_circle_subset`: two balls glued along a 2-sphere through the great
  circle.
-/

open BordismB Set

namespace CGP.UnitBall

/-- The 3-sphere is glued from two balls along a 2-sphere that contains the great circle
`x₂ = x₃ = 0`. -/
theorem exists_isGluing_circle_subset :
    ∃ (B : BordismB (ClosedOrientedManifold.sphere 2) (ClosedOrientedManifold.empty 2))
      (j₁ : B.reverse.carrier → (BordismB.sphere 2).carrier)
      (j₂ : B.carrier → (BordismB.sphere 2).carrier),
      IsGluing B.reverse B (BordismB.sphere 2) j₁ j₂ ∧
        {x : (BordismB.sphere 2).carrier | ballVal x 2 = 0 ∧ ballVal x 3 = 0} ⊆
          range (j₁ ∘ B.reverse.outEnd) := by
  obtain ⟨D, hβ, hg, -, ha⟩ := exists_ballCut
  obtain ⟨-, j₁, -, -, -, -, h, -⟩ := exists_isGluing_ballCut D hβ hg ha
  refine ⟨D.bordism, j₁, D.incl, h, ?_⟩
  intro x hx
  have h3 : ballVal x 3 = 0 := hx.2
  have h0 : D.g x = 0 := by
    rw [hg]
    exact le_antisymm (not_lt.1 fun h => ((ballg_pos_iff _).1 h).ne h3)
      ((ballg_nonneg_iff _).2 h3.le)
  obtain ⟨y, hy⟩ := D.exists_inCollar_eq (x := D.point _ h0.ge) h0
  exact ⟨y, ((h.eq_iff _ _).2 ⟨y, rfl, rfl⟩).trans (congrArg D.incl hy)⟩

end CGP.UnitBall
