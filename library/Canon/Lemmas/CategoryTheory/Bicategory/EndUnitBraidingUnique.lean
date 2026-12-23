/-
The braiding of the endomorphisms of the unit object of a Gray monoid is determined by the
interchange.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.EndUnitBraided

/-!
# The braiding given by the interchange

* `CategoryTheory.Bicategory.GrayMonoid.eq_endUnitBraided_iff`: a braiding of the endomorphisms of
  the unit object is the canonical one exactly when it consists of the interchange 2-isomorphisms.
-/

namespace CategoryTheory.Bicategory.GrayMonoid

open MonoidalOpposite

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (M : GrayMonoid B)

/-- **The canonical braiding of the endomorphisms of the unit object.** Let the tensor product of
two endomorphisms `f` and `g` of the unit object be `f` after `g`. A braiding of this monoidal
category is the canonical one exactly when for all `f` and `g` its 2-isomorphism from `f` after `g`
to `g` after `f` is the interchange from `(f ⊗ 1) ∘ (1 ⊗ g)` to `(1 ⊗ g) ∘ (f ⊗ 1)`, the inverse
of `M.interchange f g`. -/
theorem eq_endUnitBraided_iff (b : BraidedCategory (EndMonoidal M.tensorUnit)ᴹᵒᵖ) :
    b = M.endUnitBraided ↔ ∀ f g : M.tensorUnit ⟶ M.tensorUnit,
      HEq (b.braiding (mop f) (mop g)).hom.unmop (M.interchange f g).inv := by
  refine ⟨fun h f g => h ▸ M.endUnitBraiding_inv f g, fun h => ?_⟩
  have key : b.braiding = M.endUnitBraided.braiding := funext fun f => funext fun g =>
    Iso.ext <| Quiver.Hom.unmop_inj <|
      eq_of_heq ((h f.unmop g.unmop).trans (M.endUnitBraiding_inv f.unmop g.unmop).symm)
  cases b
  generalize M.endUnitBraided = c at key ⊢
  cases c
  congr

end CategoryTheory.Bicategory.GrayMonoid
