import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Defs

universe u v w

open CategoryTheory

namespace BGAgreement

/-- A `BG`-diagram in `M` is the same thing as an object of `M` with a map of monoids
`G → M(X, X)`: the functor part of Mathlib's `Action.functorCategoryEquivalence` is a bijection
from `Action M G` (an object `V` with `ρ : G →* End V`) onto the functors `SingleObj G ⥤ M`, and
the functor attached to `A` sends the single object to `A.V` and the arrow `g` to `A.ρ g`.
The action is a left one (`g` then `h` acts as `h * g`), and maps of `BG`-diagrams are exactly
the maps of `Action M G` (the functor part is bijective on morphisms).
See more: Dugger, Primer, §14.12.
Catalogue: ht-def-classifying-category-of-a-group-g-action. -/
theorem action_functorCategoryEquivalence_agreement (G : Type u) [Group G] (M : Type w)
    [Category.{v} M] :
    Function.Bijective (Action.functorCategoryEquivalence M G).functor.obj ∧
    (∀ (A : Action M G) (g : G),
      ((Action.functorCategoryEquivalence M G).functor.obj A).obj (SingleObj.star G) = A.V ∧
      ((Action.functorCategoryEquivalence M G).functor.obj A).map (SingleObj.toEnd G g) =
        A.ρ g) ∧
    (∀ (A : Action M G) (g h : G), A.ρ (h * g) = A.ρ g ≫ A.ρ h) ∧
    ∀ A B : Action M G,
      Function.Bijective ((Action.functorCategoryEquivalence M G).functor.map :
        (A ⟶ B) → _) := by
  have hleft : Function.LeftInverse (Action.functorCategoryEquivalence M G).inverse.obj
      (Action.functorCategoryEquivalence M G).functor.obj := fun _ => rfl
  have hright : Function.RightInverse (Action.functorCategoryEquivalence M G).inverse.obj
      (Action.functorCategoryEquivalence M G).functor.obj := fun _ => rfl
  refine ⟨⟨hleft.injective, hright.surjective⟩, fun A g => ⟨rfl, rfl⟩, fun A g h => ?_,
    fun A B => (Action.functorCategoryEquivalence M G).fullyFaithfulFunctor.map_bijective A B⟩
  rw [map_mul, End.mul_def]

/-- In the groupoid `SingleObj G` of a group `G`, the inverse of the arrow `g` (both Mathlib's
`Groupoid.inv` and the categorical `inv`) is the arrow `g⁻¹`, and `g⁻¹` is the only arrow that
is a left or a right inverse of `g`.
See more: Riehl, Example 1.1.6; uniqueness of the inverse is ours.
Catalogue: ht-def-classifying-category-of-a-group-g-action. -/
theorem singleObj_groupoid_inv_agreement (G : Type u) [Group G] (g : G) :
    Groupoid.inv (g : SingleObj.star G ⟶ SingleObj.star G) = SingleObj.toEnd G g⁻¹ ∧
    inv (g : SingleObj.star G ⟶ SingleObj.star G) = SingleObj.toEnd G g⁻¹ ∧
    (∀ h : G, SingleObj.toEnd G g ≫ SingleObj.toEnd G h = 𝟙 (SingleObj.star G) ↔ h = g⁻¹) ∧
    ∀ h : G, SingleObj.toEnd G h ≫ SingleObj.toEnd G g = 𝟙 (SingleObj.star G) ↔ h = g⁻¹ := by
  refine ⟨rfl, SingleObj.inv_as_inv (G := G) (x := SingleObj.star G) (y := SingleObj.star G) g,
    fun h => ?_, fun h => ?_⟩
  · rw [SingleObj.comp_as_mul, SingleObj.id_as_one]
    exact mul_eq_one_iff_eq_inv
  · rw [SingleObj.comp_as_mul, SingleObj.id_as_one]
    exact mul_eq_one_iff_inv_eq.trans eq_comm

/-- A value: in `B(ℤ/3)` (the group `ZMod 3` written multiplicatively) the inverse of the arrow
`1` is the arrow `2`, not `1` itself and not the identity.
See more: none printed; our value for the notion of Riehl, Example 1.1.6.
Catalogue: ht-def-classifying-category-of-a-group-g-action. -/
theorem singleObj_groupoid_inv_zmod_three :
    Groupoid.inv ((Multiplicative.ofAdd 1 : Multiplicative (ZMod 3)) :
        SingleObj.star (Multiplicative (ZMod 3)) ⟶ SingleObj.star (Multiplicative (ZMod 3))) =
      SingleObj.toEnd (Multiplicative (ZMod 3)) (Multiplicative.ofAdd 2) ∧
    (Multiplicative.ofAdd 2 : Multiplicative (ZMod 3)) ≠ Multiplicative.ofAdd 1 ∧
    (Multiplicative.ofAdd 2 : Multiplicative (ZMod 3)) ≠ 1 := by
  refine ⟨?_, by decide, by decide⟩
  rw [(singleObj_groupoid_inv_agreement _ _).1]
  exact (by decide : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 3))⁻¹ =
    Multiplicative.ofAdd 2)

end BGAgreement
