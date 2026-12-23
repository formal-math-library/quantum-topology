import Canon.AlgebraicTopology.HomotopyColimit.Borel
import Mathlib.CategoryTheory.Action.Concrete

namespace BorelWidening.MonoidSingleObj

open CategoryTheory

/-- In the one-object category `SingleObj ℕ` of the multiplicative monoid `ℕ`, the arrow `0` is
not an isomorphism; in the `BG`-diagram of `ℕ` acting on itself by multiplication, an object of
`Action (Type) ℕ`, the action `ρ 0` (sending every `n` to `0`) is not an isomorphism; and `ℕ` is
not a group: its element `0` is not a unit.
Catalogue: ht-def-classifying-category-of-a-group-g-action. -/
theorem not_isIso_zero_and_not_isUnit_zero :
    ¬ IsIso (SingleObj.toEnd ℕ 0) ∧ ¬ IsIso ((Action.ofMulAction ℕ ℕ).ρ 0) ∧
      ¬ IsUnit (0 : ℕ) := by
  refine ⟨fun h => ?_, fun h => ?_, not_isUnit_zero⟩
  · have h1 := IsIso.hom_inv_id (SingleObj.toEnd ℕ 0)
    rw [SingleObj.comp_as_mul, SingleObj.id_as_one] at h1
    have h4 : (show ℕ from inv (SingleObj.toEnd ℕ 0)) * (0 : ℕ) = 1 := h1
    rw [mul_zero] at h4
    exact zero_ne_one h4
  · have h2 := ((isIso_iff_bijective _).1 h).1
    have h3 : (0 : ℕ) = 1 := h2 (show 0 * 0 = 0 * 1 from rfl)
    exact zero_ne_one h3

/-- The printed case: for a group `G` every arrow of `SingleObj G` is an isomorphism, and so is
the action `A.ρ g` of every element on every `BG`-diagram `A` in a category `V : Type 1` with
`Category.{0} V`; here `G : Type`.
Catalogue: ht-def-classifying-category-of-a-group-g-action. -/
theorem isIso_of_group (G : Type) [Group G] (V : Type 1) [Category.{0} V] (A : Action V G)
    (g : G) : IsIso (SingleObj.toEnd G g) ∧ IsIso (A.ρ g) :=
  ⟨inferInstance, Iso.isIso_hom (A.ρAut g)⟩

end BorelWidening.MonoidSingleObj
