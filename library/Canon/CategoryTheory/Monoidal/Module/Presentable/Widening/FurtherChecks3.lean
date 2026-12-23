import Canon.CategoryTheory.Monoidal.Module.Presentable
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

universe w v u

namespace CategoryTheory.Pr

open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction

variable {k : Type w} [CommRing k] {A M : Pr.{w, v, u} k} [MonoidalCategory A]

/-- The pentagon of a right action in the direction of α in Definition 2.18: with the inverse
`(αᵣ m a b).inv : (m ⊙ᵣ a) ⊙ᵣ b ⟶ m ⊙ᵣ (a ⊗ b)` of Mathlib's constraint as the module
associativity constraint, the two ways from `((m ⊙ᵣ a) ⊙ᵣ b) ⊙ᵣ c` to `m ⊙ᵣ (a ⊗ (b ⊗ c))`
agree. Proved from Mathlib's `actionHom_associator`.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.22.
Catalogue: qt-def-module-category-over-a-tensor-category-in-pr. -/
theorem rightAction_printed_pentagon [MonoidalRightAction A M] (m : M) (a b c : A) :
    (αᵣ m a b).inv ⊵ᵣ c ≫ (αᵣ m (a ⊗ b) c).inv ≫ m ⊴ᵣ (α_ a b c).hom =
      (αᵣ (m ⊙ᵣ a) b c).inv ≫ (αᵣ m a (b ⊗ c)).inv := by
  rw [← cancel_mono (αᵣ m a (b ⊗ c)).hom, ← cancel_mono (αᵣ (m ⊙ᵣ a) b c).hom]
  simp only [Category.assoc, actionHom_associator, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    MonoidalRightAction.inv_hom_actionHomLeft, Category.comp_id]

/-- The unit triangle of a right action in the direction of α in Definition 2.18:
`(αᵣ m (𝟙_ A) a).inv` followed by `m ⊴ᵣ λ_ a` is `ρᵣ m ⊵ᵣ a`, as maps
`(m ⊙ᵣ 𝟙_ A) ⊙ᵣ a ⟶ m ⊙ᵣ a`. Proved from Mathlib's `actionHom_leftUnitor`.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.22.
Catalogue: qt-def-module-category-over-a-tensor-category-in-pr. -/
theorem rightAction_triangle_printed [MonoidalRightAction A M] (m : M) (a : A) :
    (αᵣ m (𝟙_ A) a).inv ≫ m ⊴ᵣ (λ_ a).hom = (ρᵣ m).hom ⊵ᵣ a := by
  rw [actionHom_leftUnitor, Iso.inv_hom_id_assoc]

/-- Read through Mathlib's left action `monoidalOppositeLeftAction A M` of `Aᴹᵒᵖ` on `M`
(`mop a ⊙ₗ m = m ⊙ᵣ a`), the left associativity constraint at `mop b`, `mop a`, `m` is the right
constraint `αᵣ m a b`, by definition.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.21.
Catalogue: qt-def-module-category-over-a-tensor-category-in-pr. -/
theorem rightAction_assoc_mop [MonoidalRightAction A M] (m : M) (a b : A) :
    letI := MonoidalLeftAction.monoidalOppositeLeftAction A M
    αₗ (MonoidalOpposite.mop b) (MonoidalOpposite.mop a) m = αᵣ m a b :=
  rfl

end CategoryTheory.Pr
