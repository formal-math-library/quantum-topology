/-
The calculus of squares in a bicategory: pasting side by side, pasting one above the other, and
the change of the vertical legs.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FullyDualPair

/-!
# Pasting of squares in a bicategory

A *square* in a bicategory is an invertible 2-cell `σ : u ≫ y ≅ x ≫ u'`, read with the legs `u`,
`u'` vertical and `x` (top), `y` (bottom) horizontal.  Squares are pasted side by side along a
common leg (`MonoidalBicategory.FullyDualPair.sqPaste2`, `sqPaste3`, `sqPaste5`) and one above
the other along a common horizontal 1-cell (`Bicategory.sqVPaste`).

## Main results

* `Bicategory.sqPaste2_legs`, `sqPaste5_legs`: 2-cells between the legs that commute with the
  squares commute with their pasting.
* `Bicategory.sqPaste2_sqVPaste`, `sqPaste5_sqVPaste`: the interchange of the two pastings.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- Two squares `σ : u ≫ y ≅ x ≫ u'` and `τ : v ≫ z ≅ y ≫ v'` pasted one above the other along
the common horizontal 1-cell `y`. -/
def sqVPaste {a a' b b' c c' : B} {u : a ⟶ b} {u' : a' ⟶ b'} {v : b ⟶ c} {v' : b' ⟶ c'}
    {x : a ⟶ a'} {y : b ⟶ b'} {z : c ⟶ c'} (σ : u ≫ y ≅ x ≫ u') (τ : v ≫ z ≅ y ≫ v') :
    (u ≫ v) ≫ z ≅ x ≫ u' ≫ v' :=
  α_ u v z ≪≫ whiskerLeftIso u τ ≪≫ (α_ u y v').symm ≪≫ whiskerRightIso σ v' ≪≫ α_ x u' v'

theorem sqPaste3_eq {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : B} {u₀ : a₀ ⟶ b₀} {u₁ : a₁ ⟶ b₁}
    {u₂ : a₂ ⟶ b₂} {u₃ : a₃ ⟶ b₃} {x₁ : a₀ ⟶ a₁} {x₂ : a₁ ⟶ a₂} {x₃ : a₂ ⟶ a₃}
    {y₁ : b₀ ⟶ b₁} {y₂ : b₁ ⟶ b₂} {y₃ : b₂ ⟶ b₃} (σ₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁)
    (σ₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂) (σ₃ : u₂ ≫ y₃ ≅ x₃ ≫ u₃) :
    FullyDualPair.sqPaste3 σ₁ σ₂ σ₃ =
      FullyDualPair.sqPaste2 σ₁ (FullyDualPair.sqPaste2 σ₂ σ₃) :=
  rfl

theorem sqPaste5_eq {a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ : B} {u₀ : a₀ ⟶ b₀}
    {u₁ : a₁ ⟶ b₁} {u₂ : a₂ ⟶ b₂} {u₃ : a₃ ⟶ b₃} {u₄ : a₄ ⟶ b₄} {u₅ : a₅ ⟶ b₅}
    {x₁ : a₀ ⟶ a₁} {x₂ : a₁ ⟶ a₂} {x₃ : a₂ ⟶ a₃} {x₄ : a₃ ⟶ a₄} {x₅ : a₄ ⟶ a₅}
    {y₁ : b₀ ⟶ b₁} {y₂ : b₁ ⟶ b₂} {y₃ : b₂ ⟶ b₃} {y₄ : b₃ ⟶ b₄} {y₅ : b₄ ⟶ b₅}
    (σ₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁) (σ₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂) (σ₃ : u₂ ≫ y₃ ≅ x₃ ≫ u₃)
    (σ₄ : u₃ ≫ y₄ ≅ x₄ ≫ u₄) (σ₅ : u₄ ≫ y₅ ≅ x₅ ≫ u₅) :
    FullyDualPair.sqPaste5 σ₁ σ₂ σ₃ σ₄ σ₅ =
      FullyDualPair.sqPaste2 σ₁ (FullyDualPair.sqPaste2 σ₂
        (FullyDualPair.sqPaste2 σ₃ (FullyDualPair.sqPaste2 σ₄ σ₅))) :=
  rfl

/-- 2-cells between the vertical legs of two pairs of squares, commuting with the squares,
commute with the squares pasted side by side. -/
theorem sqPaste2_legs {a₀ a₁ a₂ b₀ b₁ b₂ : B} {u₀ u₀' : a₀ ⟶ b₀} {u₁ u₁' : a₁ ⟶ b₁}
    {u₂ u₂' : a₂ ⟶ b₂} {x₁ : a₀ ⟶ a₁} {x₂ : a₁ ⟶ a₂} {y₁ : b₀ ⟶ b₁} {y₂ : b₁ ⟶ b₂}
    {σ₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁} {σ₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂} {σ₁' : u₀' ≫ y₁ ≅ x₁ ≫ u₁'}
    {σ₂' : u₁' ≫ y₂ ≅ x₂ ≫ u₂'} {μ₀ : u₀ ⟶ u₀'} {μ₁ : u₁ ⟶ u₁'} {μ₂ : u₂ ⟶ u₂'}
    (h₁ : μ₀ ▷ y₁ ≫ σ₁'.hom = σ₁.hom ≫ x₁ ◁ μ₁)
    (h₂ : μ₁ ▷ y₂ ≫ σ₂'.hom = σ₂.hom ≫ x₂ ◁ μ₂) :
    μ₀ ▷ (y₁ ≫ y₂) ≫ (FullyDualPair.sqPaste2 σ₁' σ₂').hom =
      (FullyDualPair.sqPaste2 σ₁ σ₂).hom ≫ (x₁ ≫ x₂) ◁ μ₂ := by
  simp only [FullyDualPair.sqPaste2, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h₁,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, h₂,
    whiskerLeft_comp_assoc, associator_inv_naturality_right]

/-- 2-cells between the vertical legs of two rows of five squares, commuting with the squares,
commute with the pasted rows. -/
theorem sqPaste5_legs {a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ : B} {u₀ u₀' : a₀ ⟶ b₀}
    {u₁ u₁' : a₁ ⟶ b₁} {u₂ u₂' : a₂ ⟶ b₂} {u₃ u₃' : a₃ ⟶ b₃} {u₄ u₄' : a₄ ⟶ b₄}
    {u₅ u₅' : a₅ ⟶ b₅} {x₁ : a₀ ⟶ a₁} {x₂ : a₁ ⟶ a₂} {x₃ : a₂ ⟶ a₃} {x₄ : a₃ ⟶ a₄}
    {x₅ : a₄ ⟶ a₅} {y₁ : b₀ ⟶ b₁} {y₂ : b₁ ⟶ b₂} {y₃ : b₂ ⟶ b₃} {y₄ : b₃ ⟶ b₄}
    {y₅ : b₄ ⟶ b₅} {σ₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁} {σ₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂}
    {σ₃ : u₂ ≫ y₃ ≅ x₃ ≫ u₃} {σ₄ : u₃ ≫ y₄ ≅ x₄ ≫ u₄} {σ₅ : u₄ ≫ y₅ ≅ x₅ ≫ u₅}
    {σ₁' : u₀' ≫ y₁ ≅ x₁ ≫ u₁'} {σ₂' : u₁' ≫ y₂ ≅ x₂ ≫ u₂'} {σ₃' : u₂' ≫ y₃ ≅ x₃ ≫ u₃'}
    {σ₄' : u₃' ≫ y₄ ≅ x₄ ≫ u₄'} {σ₅' : u₄' ≫ y₅ ≅ x₅ ≫ u₅'} {μ₀ : u₀ ⟶ u₀'}
    {μ₁ : u₁ ⟶ u₁'} {μ₂ : u₂ ⟶ u₂'} {μ₃ : u₃ ⟶ u₃'} {μ₄ : u₄ ⟶ u₄'} {μ₅ : u₅ ⟶ u₅'}
    (h₁ : μ₀ ▷ y₁ ≫ σ₁'.hom = σ₁.hom ≫ x₁ ◁ μ₁)
    (h₂ : μ₁ ▷ y₂ ≫ σ₂'.hom = σ₂.hom ≫ x₂ ◁ μ₂)
    (h₃ : μ₂ ▷ y₃ ≫ σ₃'.hom = σ₃.hom ≫ x₃ ◁ μ₃)
    (h₄ : μ₃ ▷ y₄ ≫ σ₄'.hom = σ₄.hom ≫ x₄ ◁ μ₄)
    (h₅ : μ₄ ▷ y₅ ≫ σ₅'.hom = σ₅.hom ≫ x₅ ◁ μ₅) :
    μ₀ ▷ (y₁ ≫ y₂ ≫ y₃ ≫ y₄ ≫ y₅) ≫ (FullyDualPair.sqPaste5 σ₁' σ₂' σ₃' σ₄' σ₅').hom =
      (FullyDualPair.sqPaste5 σ₁ σ₂ σ₃ σ₄ σ₅).hom ≫ (x₁ ≫ x₂ ≫ x₃ ≫ x₄ ≫ x₅) ◁ μ₅ :=
  sqPaste2_legs h₁ (sqPaste2_legs h₂ (sqPaste2_legs h₃ (sqPaste2_legs h₄ h₅)))

/-- Two rows of five squares with the same outer legs, whose inner legs are joined by 2-cells
commuting with the squares, have the same pasting. -/
theorem sqPaste5_eq_of_legs {a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ : B} {u₀ : a₀ ⟶ b₀}
    {u₁ u₁' : a₁ ⟶ b₁} {u₂ u₂' : a₂ ⟶ b₂} {u₃ u₃' : a₃ ⟶ b₃} {u₄ u₄' : a₄ ⟶ b₄}
    {u₅ : a₅ ⟶ b₅} {x₁ : a₀ ⟶ a₁} {x₂ : a₁ ⟶ a₂} {x₃ : a₂ ⟶ a₃} {x₄ : a₃ ⟶ a₄}
    {x₅ : a₄ ⟶ a₅} {y₁ : b₀ ⟶ b₁} {y₂ : b₁ ⟶ b₂} {y₃ : b₂ ⟶ b₃} {y₄ : b₃ ⟶ b₄}
    {y₅ : b₄ ⟶ b₅} {σ₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁} {σ₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂}
    {σ₃ : u₂ ≫ y₃ ≅ x₃ ≫ u₃} {σ₄ : u₃ ≫ y₄ ≅ x₄ ≫ u₄} {σ₅ : u₄ ≫ y₅ ≅ x₅ ≫ u₅}
    {σ₁' : u₀ ≫ y₁ ≅ x₁ ≫ u₁'} {σ₂' : u₁' ≫ y₂ ≅ x₂ ≫ u₂'} {σ₃' : u₂' ≫ y₃ ≅ x₃ ≫ u₃'}
    {σ₄' : u₃' ≫ y₄ ≅ x₄ ≫ u₄'} {σ₅' : u₄' ≫ y₅ ≅ x₅ ≫ u₅}
    {μ₁ : u₁ ⟶ u₁'} {μ₂ : u₂ ⟶ u₂'} {μ₃ : u₃ ⟶ u₃'} {μ₄ : u₄ ⟶ u₄'}
    (h₁ : 𝟙 u₀ ▷ y₁ ≫ σ₁'.hom = σ₁.hom ≫ x₁ ◁ μ₁)
    (h₂ : μ₁ ▷ y₂ ≫ σ₂'.hom = σ₂.hom ≫ x₂ ◁ μ₂)
    (h₃ : μ₂ ▷ y₃ ≫ σ₃'.hom = σ₃.hom ≫ x₃ ◁ μ₃)
    (h₄ : μ₃ ▷ y₄ ≫ σ₄'.hom = σ₄.hom ≫ x₄ ◁ μ₄)
    (h₅ : μ₄ ▷ y₅ ≫ σ₅'.hom = σ₅.hom ≫ x₅ ◁ 𝟙 u₅) :
    FullyDualPair.sqPaste5 σ₁' σ₂' σ₃' σ₄' σ₅' = FullyDualPair.sqPaste5 σ₁ σ₂ σ₃ σ₄ σ₅ := by
  ext
  simpa using sqPaste5_legs h₁ h₂ h₃ h₄ h₅

/-- Two rows of seven squares with the same outer legs, whose inner legs are joined by 2-cells
commuting with the squares, have the same pasting. -/
theorem sqPaste7_eq_of_legs {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : B}
    {u₀ : a₀ ⟶ b₀} {u₁ u₁' : a₁ ⟶ b₁} {u₂ u₂' : a₂ ⟶ b₂} {u₃ u₃' : a₃ ⟶ b₃}
    {u₄ u₄' : a₄ ⟶ b₄} {u₅ u₅' : a₅ ⟶ b₅} {u₆ u₆' : a₆ ⟶ b₆} {u₇ : a₇ ⟶ b₇}
    {x₁ : a₀ ⟶ a₁} {x₂ : a₁ ⟶ a₂} {x₃ : a₂ ⟶ a₃} {x₄ : a₃ ⟶ a₄} {x₅ : a₄ ⟶ a₅}
    {x₆ : a₅ ⟶ a₆} {x₇ : a₆ ⟶ a₇} {y₁ : b₀ ⟶ b₁} {y₂ : b₁ ⟶ b₂} {y₃ : b₂ ⟶ b₃}
    {y₄ : b₃ ⟶ b₄} {y₅ : b₄ ⟶ b₅} {y₆ : b₅ ⟶ b₆} {y₇ : b₆ ⟶ b₇}
    {σ₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁} {σ₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂} {σ₃ : u₂ ≫ y₃ ≅ x₃ ≫ u₃}
    {σ₄ : u₃ ≫ y₄ ≅ x₄ ≫ u₄} {σ₅ : u₄ ≫ y₅ ≅ x₅ ≫ u₅} {σ₆ : u₅ ≫ y₆ ≅ x₆ ≫ u₆}
    {σ₇ : u₆ ≫ y₇ ≅ x₇ ≫ u₇} {σ₁' : u₀ ≫ y₁ ≅ x₁ ≫ u₁'} {σ₂' : u₁' ≫ y₂ ≅ x₂ ≫ u₂'}
    {σ₃' : u₂' ≫ y₃ ≅ x₃ ≫ u₃'} {σ₄' : u₃' ≫ y₄ ≅ x₄ ≫ u₄'} {σ₅' : u₄' ≫ y₅ ≅ x₅ ≫ u₅'}
    {σ₆' : u₅' ≫ y₆ ≅ x₆ ≫ u₆'} {σ₇' : u₆' ≫ y₇ ≅ x₇ ≫ u₇}
    {μ₁ : u₁ ⟶ u₁'} {μ₂ : u₂ ⟶ u₂'} {μ₃ : u₃ ⟶ u₃'} {μ₄ : u₄ ⟶ u₄'} {μ₅ : u₅ ⟶ u₅'}
    {μ₆ : u₆ ⟶ u₆'}
    (h₁ : 𝟙 u₀ ▷ y₁ ≫ σ₁'.hom = σ₁.hom ≫ x₁ ◁ μ₁)
    (h₂ : μ₁ ▷ y₂ ≫ σ₂'.hom = σ₂.hom ≫ x₂ ◁ μ₂)
    (h₃ : μ₂ ▷ y₃ ≫ σ₃'.hom = σ₃.hom ≫ x₃ ◁ μ₃)
    (h₄ : μ₃ ▷ y₄ ≫ σ₄'.hom = σ₄.hom ≫ x₄ ◁ μ₄)
    (h₅ : μ₄ ▷ y₅ ≫ σ₅'.hom = σ₅.hom ≫ x₅ ◁ μ₅)
    (h₆ : μ₅ ▷ y₆ ≫ σ₆'.hom = σ₆.hom ≫ x₆ ◁ μ₆)
    (h₇ : μ₆ ▷ y₇ ≫ σ₇'.hom = σ₇.hom ≫ x₇ ◁ 𝟙 u₇) :
    FullyDualPair.sqPaste2 σ₁' (FullyDualPair.sqPaste2 σ₂'
        (FullyDualPair.sqPaste5 σ₃' σ₄' σ₅' σ₆' σ₇')) =
      FullyDualPair.sqPaste2 σ₁ (FullyDualPair.sqPaste2 σ₂
        (FullyDualPair.sqPaste5 σ₃ σ₄ σ₅ σ₆ σ₇)) := by
  ext
  simpa using sqPaste2_legs h₁ (sqPaste2_legs h₂ (sqPaste5_legs h₃ h₄ h₅ h₆ h₇))

/-- The interchange of the two pastings of squares: four squares pasted first one above the
other and then side by side, or first side by side and then one above the other. -/
theorem sqPaste2_sqVPaste {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : B} {u₀ : a₀ ⟶ b₀} {u₁ : a₁ ⟶ b₁}
    {u₂ : a₂ ⟶ b₂} {v₀ : b₀ ⟶ c₀} {v₁ : b₁ ⟶ c₁} {v₂ : b₂ ⟶ c₂} {x₁ : a₀ ⟶ a₁}
    {x₂ : a₁ ⟶ a₂} {y₁ : b₀ ⟶ b₁} {y₂ : b₁ ⟶ b₂} {z₁ : c₀ ⟶ c₁} {z₂ : c₁ ⟶ c₂}
    (σ₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁) (σ₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂) (τ₁ : v₀ ≫ z₁ ≅ y₁ ≫ v₁)
    (τ₂ : v₁ ≫ z₂ ≅ y₂ ≫ v₂) :
    FullyDualPair.sqPaste2 (sqVPaste σ₁ τ₁) (sqVPaste σ₂ τ₂) =
      sqVPaste (FullyDualPair.sqPaste2 σ₁ σ₂) (FullyDualPair.sqPaste2 τ₁ τ₂) := by
  ext
  simp only [FullyDualPair.sqPaste2, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ u₀ ◁ τ₁.hom ▷ z₂ ⊗≫ (σ₁.hom ▷ (v₁ ≫ z₂) ≫ (x₁ ≫ u₁) ◁ τ₂.hom) ⊗≫
          x₁ ◁ σ₂.hom ▷ v₂ ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ u₀ ◁ τ₁.hom ▷ z₂ ⊗≫ ((u₀ ≫ y₁) ◁ τ₂.hom ≫ σ₁.hom ▷ (y₂ ≫ v₂)) ⊗≫
          x₁ ◁ σ₂.hom ▷ v₂ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      bicategory

/-- The interchange of the two pastings for two rows of five squares. -/
theorem sqPaste5_sqVPaste {a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ c₀ c₁ c₂ c₃ c₄ c₅ : B}
    {u₀ : a₀ ⟶ b₀} {u₁ : a₁ ⟶ b₁} {u₂ : a₂ ⟶ b₂} {u₃ : a₃ ⟶ b₃} {u₄ : a₄ ⟶ b₄}
    {u₅ : a₅ ⟶ b₅} {v₀ : b₀ ⟶ c₀} {v₁ : b₁ ⟶ c₁} {v₂ : b₂ ⟶ c₂} {v₃ : b₃ ⟶ c₃}
    {v₄ : b₄ ⟶ c₄} {v₅ : b₅ ⟶ c₅} {x₁ : a₀ ⟶ a₁} {x₂ : a₁ ⟶ a₂} {x₃ : a₂ ⟶ a₃}
    {x₄ : a₃ ⟶ a₄} {x₅ : a₄ ⟶ a₅} {y₁ : b₀ ⟶ b₁} {y₂ : b₁ ⟶ b₂} {y₃ : b₂ ⟶ b₃}
    {y₄ : b₃ ⟶ b₄} {y₅ : b₄ ⟶ b₅} {z₁ : c₀ ⟶ c₁} {z₂ : c₁ ⟶ c₂} {z₃ : c₂ ⟶ c₃}
    {z₄ : c₃ ⟶ c₄} {z₅ : c₄ ⟶ c₅}
    (σ₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁) (σ₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂) (σ₃ : u₂ ≫ y₃ ≅ x₃ ≫ u₃)
    (σ₄ : u₃ ≫ y₄ ≅ x₄ ≫ u₄) (σ₅ : u₄ ≫ y₅ ≅ x₅ ≫ u₅)
    (τ₁ : v₀ ≫ z₁ ≅ y₁ ≫ v₁) (τ₂ : v₁ ≫ z₂ ≅ y₂ ≫ v₂) (τ₃ : v₂ ≫ z₃ ≅ y₃ ≫ v₃)
    (τ₄ : v₃ ≫ z₄ ≅ y₄ ≫ v₄) (τ₅ : v₄ ≫ z₅ ≅ y₅ ≫ v₅) :
    FullyDualPair.sqPaste5 (sqVPaste σ₁ τ₁) (sqVPaste σ₂ τ₂) (sqVPaste σ₃ τ₃) (sqVPaste σ₄ τ₄)
        (sqVPaste σ₅ τ₅) =
      sqVPaste (FullyDualPair.sqPaste5 σ₁ σ₂ σ₃ σ₄ σ₅)
        (FullyDualPair.sqPaste5 τ₁ τ₂ τ₃ τ₄ τ₅) := by
  simp only [sqPaste5_eq, sqPaste2_sqVPaste]

/-- The interchange of the two pastings for two rows of seven squares. -/
theorem sqPaste7_sqVPaste {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ c₀ c₁ c₂ c₃ c₄ c₅
    c₆ c₇ : B} {u₀ : a₀ ⟶ b₀} {u₁ : a₁ ⟶ b₁} {u₂ : a₂ ⟶ b₂} {u₃ : a₃ ⟶ b₃} {u₄ : a₄ ⟶ b₄}
    {u₅ : a₅ ⟶ b₅} {u₆ : a₆ ⟶ b₆} {u₇ : a₇ ⟶ b₇} {v₀ : b₀ ⟶ c₀} {v₁ : b₁ ⟶ c₁}
    {v₂ : b₂ ⟶ c₂} {v₃ : b₃ ⟶ c₃} {v₄ : b₄ ⟶ c₄} {v₅ : b₅ ⟶ c₅} {v₆ : b₆ ⟶ c₆}
    {v₇ : b₇ ⟶ c₇} {x₁ : a₀ ⟶ a₁} {x₂ : a₁ ⟶ a₂} {x₃ : a₂ ⟶ a₃} {x₄ : a₃ ⟶ a₄}
    {x₅ : a₄ ⟶ a₅} {x₆ : a₅ ⟶ a₆} {x₇ : a₆ ⟶ a₇} {y₁ : b₀ ⟶ b₁} {y₂ : b₁ ⟶ b₂}
    {y₃ : b₂ ⟶ b₃} {y₄ : b₃ ⟶ b₄} {y₅ : b₄ ⟶ b₅} {y₆ : b₅ ⟶ b₆} {y₇ : b₆ ⟶ b₇}
    {z₁ : c₀ ⟶ c₁} {z₂ : c₁ ⟶ c₂} {z₃ : c₂ ⟶ c₃} {z₄ : c₃ ⟶ c₄} {z₅ : c₄ ⟶ c₅}
    {z₆ : c₅ ⟶ c₆} {z₇ : c₆ ⟶ c₇}
    (σ₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁) (σ₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂) (σ₃ : u₂ ≫ y₃ ≅ x₃ ≫ u₃)
    (σ₄ : u₃ ≫ y₄ ≅ x₄ ≫ u₄) (σ₅ : u₄ ≫ y₅ ≅ x₅ ≫ u₅) (σ₆ : u₅ ≫ y₆ ≅ x₆ ≫ u₆)
    (σ₇ : u₆ ≫ y₇ ≅ x₇ ≫ u₇)
    (τ₁ : v₀ ≫ z₁ ≅ y₁ ≫ v₁) (τ₂ : v₁ ≫ z₂ ≅ y₂ ≫ v₂) (τ₃ : v₂ ≫ z₃ ≅ y₃ ≫ v₃)
    (τ₄ : v₃ ≫ z₄ ≅ y₄ ≫ v₄) (τ₅ : v₄ ≫ z₅ ≅ y₅ ≫ v₅) (τ₆ : v₅ ≫ z₆ ≅ y₆ ≫ v₆)
    (τ₇ : v₆ ≫ z₇ ≅ y₇ ≫ v₇) :
    FullyDualPair.sqPaste2 (sqVPaste σ₁ τ₁) (FullyDualPair.sqPaste2 (sqVPaste σ₂ τ₂)
        (FullyDualPair.sqPaste5 (sqVPaste σ₃ τ₃) (sqVPaste σ₄ τ₄) (sqVPaste σ₅ τ₅)
          (sqVPaste σ₆ τ₆) (sqVPaste σ₇ τ₇))) =
      sqVPaste
        (FullyDualPair.sqPaste2 σ₁ (FullyDualPair.sqPaste2 σ₂
          (FullyDualPair.sqPaste5 σ₃ σ₄ σ₅ σ₆ σ₇)))
        (FullyDualPair.sqPaste2 τ₁ (FullyDualPair.sqPaste2 τ₂
          (FullyDualPair.sqPaste5 τ₃ τ₄ τ₅ τ₆ τ₇))) := by
  simp only [sqPaste5_eq, sqPaste2_sqVPaste]

end CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- The image of a square `σ : u ≫ y ≅ x ≫ u'` under a pseudofunctor, a square on the images of
the four 1-cells. -/
def mapSq (F : B ⥤ᵖ C) {a a' b b' : B} {u : a ⟶ b} {u' : a' ⟶ b'} {x : a ⟶ a'} {y : b ⟶ b'}
    (σ : u ≫ y ≅ x ≫ u') : F.map u ≫ F.map y ≅ F.map x ≫ F.map u' :=
  (F.mapComp u y).symm ≪≫ F.map₂Iso σ ≪≫ F.mapComp x u'

/-- The image of a square under a pseudofunctor commutes with 2-cells between the legs. -/
theorem mapSq_legs (F : B ⥤ᵖ C) {a a' b b' : B} {u₀ u₁ : a ⟶ b} {u₀' u₁' : a' ⟶ b'}
    {x : a ⟶ a'} {y : b ⟶ b'} {σ : u₀ ≫ y ≅ x ≫ u₀'} {σ' : u₁ ≫ y ≅ x ≫ u₁'} {μ : u₀ ⟶ u₁}
    {μ' : u₀' ⟶ u₁'} (h : μ ▷ y ≫ σ'.hom = σ.hom ≫ x ◁ μ') :
    F.map₂ μ ▷ F.map y ≫ (F.mapSq σ').hom = (F.mapSq σ).hom ≫ F.map x ◁ F.map₂ μ' := by
  have e₁ : F.map₂ μ ▷ F.map y ≫ (F.mapComp u₁ y).inv =
      (F.mapComp u₀ y).inv ≫ F.map₂ (μ ▷ y) := by simp
  have e₂ : F.map₂ (x ◁ μ') ≫ (F.mapComp x u₁').hom =
      (F.mapComp x u₀').hom ≫ F.map x ◁ F.map₂ μ' := by simp
  simp only [mapSq, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc]
  rw [reassoc_of% e₁, ← F.map₂_comp_assoc, h, F.map₂_comp_assoc, e₂]

/-- A pseudofunctor carries squares pasted one above the other to the pasting of their images,
up to its composition constraints on the legs. -/
theorem mapSq_sqVPaste (F : B ⥤ᵖ C) {a a' b b' c c' : B} {u : a ⟶ b} {u' : a' ⟶ b'}
    {v : b ⟶ c} {v' : b' ⟶ c'} {x : a ⟶ a'} {y : b ⟶ b'} {z : c ⟶ c'} (σ : u ≫ y ≅ x ≫ u')
    (τ : v ≫ z ≅ y ≫ v') :
    (F.mapComp u v).inv ▷ F.map z ≫ (F.mapSq (sqVPaste σ τ)).hom =
      (sqVPaste (F.mapSq σ) (F.mapSq τ)).hom ≫ F.map x ◁ (F.mapComp u' v').inv := by
  simp only [mapSq, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, F.map₂_associator,
    F.map₂_whisker_left, F.map₂_whisker_right]
  have e : (F.mapComp u (y ≫ v')).inv ≫ F.map₂ (α_ u y v').inv ≫ (F.mapComp (u ≫ y) v').hom =
      F.map u ◁ (F.mapComp y v').hom ≫ (α_ (F.map u) (F.map y) (F.map v')).inv ≫
        (F.mapComp u y).inv ▷ F.map v' := by
    rw [Iso.inv_comp_eq, ← cancel_mono ((F.mapComp u y).hom ▷ F.map v'),
      ← cancel_mono (α_ (F.map u) (F.map y) (F.map v')).hom]
    simp only [Category.assoc, ← F.mapComp_assoc_right_hom]
    simp
  simp [reassoc_of% e]

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- The naturality square of a strong transformation at a composite is the two naturality
squares pasted one above the other, up to the composition constraints on the legs. -/
theorem naturality_sqVPaste {F G : B ⥤ᵖ C} (η : StrongTrans F G) {a b c : B} (f : a ⟶ b)
    (g : b ⟶ c) :
    (F.mapComp f g).inv ▷ η.app c ≫ (η.naturality (f ≫ g)).hom =
      (sqVPaste (η.naturality f) (η.naturality g)).hom ≫ η.app a ◁ (G.mapComp f g).inv := by
  have h := η.naturality_comp f g
  rw [← cancel_mono (η.app a ◁ (G.mapComp f g).hom), Category.assoc, h]
  simp [sqVPaste]

end CategoryTheory.Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.TensorAssociator

open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

variable {M : Type u} [Bicategory.{w, v} M] (S : TensorAssociator M)

theorem tensorNat_eq_mapSq {a b a' b' c d c' d' : M} {u : a ⟶ a'} {u' : b ⟶ b'} {x : a ⟶ b}
    {x' : a' ⟶ b'} {v : c ⟶ c'} {v' : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'} (σ : u ≫ x' ≅ x ≫ u')
    (τ : v ≫ y' ≅ y ≫ v') :
    S.tensorNat σ τ = S.tensor.mapSq (u := u ×ₘ v) (u' := u' ×ₘ v') (x := x ×ₘ y) (y := x' ×ₘ y')
      (Iso.prod σ τ) :=
  rfl

/-- The tensor of two squares commutes with 2-cells between the legs. -/
theorem tensorNat_legs {a b a' b' c d c' d' : M} {u₀ u₁ : a ⟶ a'} {u₀' u₁' : b ⟶ b'}
    {x : a ⟶ b} {x' : a' ⟶ b'} {v₀ v₁ : c ⟶ c'} {v₀' v₁' : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'}
    {σ : u₀ ≫ x' ≅ x ≫ u₀'} {σ' : u₁ ≫ x' ≅ x ≫ u₁'} {τ : v₀ ≫ y' ≅ y ≫ v₀'}
    {τ' : v₁ ≫ y' ≅ y ≫ v₁'} {μ : u₀ ⟶ u₁} {μ' : u₀' ⟶ u₁'} {ν : v₀ ⟶ v₁} {ν' : v₀' ⟶ v₁'}
    (h : μ ▷ x' ≫ σ'.hom = σ.hom ≫ x ◁ μ') (h' : ν ▷ y' ≫ τ'.hom = τ.hom ≫ y ◁ ν') :
    S.tensor.map₂ (μ ×ₘ ν) ▷ S.tensorHom x' y' ≫ (S.tensorNat σ' τ').hom =
      (S.tensorNat σ τ).hom ≫ S.tensorHom x y ◁ S.tensor.map₂ (μ' ×ₘ ν') := by
  rw [tensorNat_eq_mapSq, tensorNat_eq_mapSq]
  exact S.tensor.mapSq_legs (Prod.ext h h')

/-- The tensor of squares pasted one above the other is the pasting of the tensors, up to the
tensorators on the legs. -/
theorem tensorNat_sqVPaste {a a' b b' c c' d d' e e' f f' : M} {u : a ⟶ b} {u' : a' ⟶ b'}
    {v : b ⟶ c} {v' : b' ⟶ c'} {x : a ⟶ a'} {y : b ⟶ b'} {z : c ⟶ c'} {p : d ⟶ e}
    {p' : d' ⟶ e'} {q : e ⟶ f} {q' : e' ⟶ f'} {r : d ⟶ d'} {s : e ⟶ e'} {t : f ⟶ f'}
    (σ : u ≫ y ≅ x ≫ u') (τ : v ≫ z ≅ y ≫ v') (σ₂ : p ≫ s ≅ r ≫ p') (τ₂ : q ≫ t ≅ s ≫ q') :
    (tensorator S.tensor u v p q).hom ▷ S.tensorHom z t ≫
        (S.tensorNat (sqVPaste σ τ) (sqVPaste σ₂ τ₂)).hom =
      (sqVPaste (S.tensorNat σ σ₂) (S.tensorNat τ τ₂)).hom ≫
        S.tensorHom x r ◁ (tensorator S.tensor u' v' p' q').hom := by
  rw [tensorNat_eq_mapSq, tensorNat_eq_mapSq, tensorNat_eq_mapSq]
  exact S.tensor.mapSq_sqVPaste (u := u ×ₘ p) (u' := u' ×ₘ p') (v := v ×ₘ q) (v' := v' ×ₘ q')
    (x := x ×ₘ r) (y := y ×ₘ s) (z := z ×ₘ t) (Iso.prod σ σ₂) (Iso.prod τ τ₂)

/-- The composition constraint of `A ⊗ (B ⊗ C)` through the tensorators. -/
theorem tensorRightAssoc_mapComp_inv {X Y Z X' Y' Z' X'' Y'' Z'' : M} (f : X ⟶ X')
    (g : Y ⟶ Y') (h : Z ⟶ Z') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') (h' : Z' ⟶ Z'') :
    ((tensorRightAssoc S.tensor).mapComp ((f ×ₘ g) ×ₘ h) ((f' ×ₘ g') ×ₘ h')).inv =
      (tensorator S.tensor f f' (S.tensorHom g h) (S.tensorHom g' h')).hom ≫
        S.tensor.map₂ (𝟙 (f ≫ f') ×ₘ (tensorator S.tensor g g' h h').hom) := by
  refine Eq.trans (b := ((tensorator S.tensor f f' (S.tensorHom g h) (S.tensorHom g' h')).hom ≫
        S.tensor.map₂ (𝟙 (f ≫ f') ×ₘ (tensorator S.tensor g g' h h').hom)) ≫
      (((Pseudofunctor.id M).prod S.tensor).comp S.tensor).map₂
        (𝟙 ((Prod.reassoc M M M).map (((f ×ₘ g) ×ₘ h) ≫ ((f' ×ₘ g') ×ₘ h'))))) rfl ?_
  rw [PrelaxFunctor.map₂_id]
  exact Category.comp_id _

/-- The naturality square of the associator at a composite. -/
theorem assocNat_comp {X Y Z X' Y' Z' X'' Y'' Z'' : M} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')
    (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') (h' : Z' ⟶ Z'') :
    ((tensorator S.tensor (S.tensorHom f g) (S.tensorHom f' g') h h').hom ≫
          S.tensor.map₂ ((tensorator S.tensor f f' g g').hom ×ₘ 𝟙 (h ≫ h'))) ▷
          S.assocApp X'' Y'' Z'' ≫
        (S.assocNat (f ≫ f') (g ≫ g') (h ≫ h')).hom =
      (sqVPaste (S.assocNat f g h) (S.assocNat f' g' h')).hom ≫
        S.assocApp X Y Z ◁ ((tensorator S.tensor f f' (S.tensorHom g h) (S.tensorHom g' h')).hom ≫
          S.tensor.map₂ (𝟙 (f ≫ f') ×ₘ (tensorator S.tensor g g' h h').hom)) := by
  have e := S.associator.hom.naturality_sqVPaste ((f ×ₘ g) ×ₘ h) ((f' ×ₘ g') ×ₘ h')
  rw [S.tensorRightAssoc_mapComp_inv] at e
  exact e

end CategoryTheory.Bicategory.TensorAssociator
