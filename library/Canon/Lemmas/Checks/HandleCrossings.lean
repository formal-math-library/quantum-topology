/-
Crossings of identity cobordisms that are not the braiding.
-/
import Canon.Lemmas.FurtherTheory.HandleSlide.Crossing
import Canon.Lemmas.FurtherTheory.HandleSlide.NotSymmetric

/-!
# Relative cobordisms that are no braiding

Two punctured tori side by side have one braiding, in which the first passes in front of the second.
Neither the identity cobordism nor the crossing of the other sign, in which the first passes behind,
is this braiding.

## Main results

* `Checks.HandleCrossings.not_isCobordismBraiding_id`: the identity is no braiding.
* `Checks.HandleCrossings.IsCobordismBraiding.not_of_comp_eq_id`: nor is the inverse of the
  braiding.
-/

open CategoryTheory MonoidalCategory StatementNotions

namespace Checks.HandleCrossings

open FurtherTheory

open RelativeCobordismCat

/-- The identity cobordism of two punctured tori is not their braiding. -/
theorem not_isCobordismBraiding_id : ¬ IsCobordismBraiding 1 1 (𝟙 (of 1 ⊗ of 1)) :=
  fun h => (isCobordismBraiding_iff.1 h).comp_self_ne (Category.comp_id _)

/-- **The crossing of the other sign is no braiding**: the inverse of the braiding of two punctured
tori, in which the first passes behind the second, is not their braiding. -/
theorem IsCobordismBraiding.not_of_comp_eq_id {c c' : of 1 ⊗ of 1 ⟶ of 1 ⊗ of 1}
    (h : IsCobordismBraiding 1 1 c) (hc : c ≫ c' = 𝟙 _) : ¬ IsCobordismBraiding 1 1 c' := by
  intro h'
  obtain ⟨d, hd, rfl⟩ := isCobordismBraiding_iff.1 h
  obtain ⟨d', hd', rfl⟩ := isCobordismBraiding_iff.1 h'
  rw [hd'.unique (show 0 + 1 + 1 ≤ 1 + 1 by omega) hd] at hc
  exact (isCobordismBraiding_iff.1 h).comp_self_ne hc

end Checks.HandleCrossings
