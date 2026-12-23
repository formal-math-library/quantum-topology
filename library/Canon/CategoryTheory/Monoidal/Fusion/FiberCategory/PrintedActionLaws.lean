import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.PrintedForm

noncomputable section

universe v₁ u₁

open CategoryTheory MonoidalCategory CategoryTheory.MonObj

namespace CategoryTheory.CentralCommAlgebra

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] {𝔸 : CentralCommAlgebra D}

/-- THE UNIT LAW of the printed action: `(m₁ ⊗ m₂)(1 ⊗ 1) = m₁ ⊗ m₂`, the unit of `A ⊗ A` being
`𝟙 ≅ 𝟙 ⊗ 𝟙 ⟶ A ⊗ A` (`η ⊗ η`).
See more: DGNO, On braided fusion categories I, §4.2.4, formula (68). -/
theorem printedAction_one (M₁ M₂ : Mod D 𝔸.obj.1) :
    (M₁.X ⊗ M₂.X) ◁ ((λ_ (𝟙_ D)).inv ≫ (η[𝔸.obj.1] ⊗ₘ η[𝔸.obj.1])) ≫
      𝔸.printedAction M₁ M₂ = (ρ_ _).hom := by
  have e : (λ_ (𝟙_ D)).inv ≫ (η[𝔸.obj.1] ⊗ₘ η[𝔸.obj.1]) =
      η[𝔸.obj.1] ≫ (ρ_ 𝔸.obj.1).inv ≫ 𝔸.obj.1 ◁ η[𝔸.obj.1] := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.unitors_inv_equal,
      ← MonoidalCategory.rightUnitor_inv_naturality_assoc]
  rw [e, MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    printedAction_one_right, actFirst_one]

end CategoryTheory.CentralCommAlgebra

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
