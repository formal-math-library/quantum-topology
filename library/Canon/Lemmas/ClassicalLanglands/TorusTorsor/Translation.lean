import Canon.AlgebraicGeometry.Group.Torsor
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Simply transitive actions

When the square of `(p, g) ↦ p` and `(p, g) ↦ p g` over `π : P → Y` is cartesian, two points of
`P` over the same point of `Y` differ by a unique point of the group.

## Main results

* `CategoryTheory.RightActObj.existsUnique_translation`: the translation between two points.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace CategoryTheory.RightActObj

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {G P Y : C} [MonObj G]
  [RightActObj G P] {π : P ⟶ Y}

/-- Two points over the same point of the base differ by a unique point of the group. -/
theorem existsUnique_translation
    (h : IsPullback (RightActObj.act (M := G) (X := P)) (fst P G) π π) {T : C} (x y : T ⟶ P)
    (hxy : x ≫ π = y ≫ π) : ∃! g : T ⟶ G, lift x g ≫ RightActObj.act = y := by
  refine ⟨h.lift y x hxy.symm ≫ snd P G, ?_, fun g hg ↦ ?_⟩
  · have e : h.lift y x hxy.symm = lift x (h.lift y x hxy.symm ≫ snd P G) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    exact (congrArg (· ≫ _) e.symm).trans (h.lift_fst y x hxy.symm)
  · have e : lift x g = h.lift y x hxy.symm := h.hom_ext (by simpa using hg) (by simp)
    simp [← e]

end CategoryTheory.RightActObj
