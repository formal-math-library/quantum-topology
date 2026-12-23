/-
Functors to a group that are trivial up to a change of gauge.
-/
import Mathlib.CategoryTheory.SingleObj

/-!
# Coboundaries

A function `g` on the objects of a category with values in a group gives the functor
`α ↦ g(t(α)) g(s(α))⁻¹` to the group.
-/

open CategoryTheory

namespace ComplementaryLemmas.RelativeCharacter

/-- The functor `α ↦ g(t(α)) g(s(α))⁻¹` to a group. -/
def coboundary {C G : Type*} [Category C] [Group G] (g : C → G) : C ⥤ SingleObj G where
  obj _ := SingleObj.star _
  map {x y} _ := (g y * (g x)⁻¹ : G)
  map_id x := mul_inv_cancel (g x)
  map_comp {x y z} _ _ := by
    change g z * (g x)⁻¹ = g z * (g y)⁻¹ * (g y * (g x)⁻¹)
    rw [mul_assoc, inv_mul_cancel_left]

end ComplementaryLemmas.RelativeCharacter
