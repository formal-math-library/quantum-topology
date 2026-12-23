/-
Values of mates, of pasted squares and of tensor products of squares in the bicategory of integers.
-/
import Canon.Lemmas.Bicategory.IntegerModelAdjunction
import Canon.CategoryTheory.Bicategory.Monoidal.FullyDualPair

/-!
# Pastings in the integer model

In the symmetric monoidal bicategory of integers `IntegerModel.intSym` a 2-cell is an integer,
and the value of a pasting is the sum of the values of its cells:

* `IntegerModel.val_mateEquiv`: the mate of a 2-cell under two adjunctions;
* `IntegerModel.val_sqPaste2`, `IntegerModel.val_sqPaste5`: two and five squares side by side;
* `IntegerModel.val_tensorNat`: the tensor product of two squares.
-/

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.IntegerModel

/-- The mate of a 2-cell under two adjunctions of the integer model has the value of the 2-cell
plus the values of the unit of the second and of the counit of the first adjunction. -/
theorem val_mateEquiv {c d e f : GModel.{0}} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c}
    {l₂ : e ⟶ f} {r₂ : f ⟶ e} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : g ≫ l₂ ⟶ l₁ ≫ h) :
    val (mateEquiv adj₁ adj₂ α) = val adj₂.unit + val α + val adj₁.counit := by
  rw [mateEquiv_apply']
  show 0 + (0 + (val adj₂.unit + (0 + (val α + (0 + (val adj₁.counit + (0 + 0))))))) = _
  omega

/-- The value of two squares pasted side by side is the sum of their values. -/
theorem val_sqPaste2 {a₀ a₁ a₂ b₀ b₁ b₂ : GModel.{0}} {u₀ : a₀ ⟶ b₀} {u₁ : a₁ ⟶ b₁}
    {u₂ : a₂ ⟶ b₂} {x₁ : a₀ ⟶ a₁} {x₂ : a₁ ⟶ a₂} {y₁ : b₀ ⟶ b₁} {y₂ : b₁ ⟶ b₂}
    (σ₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁) (σ₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂) :
    val (MonoidalBicategory.FullyDualPair.sqPaste2 σ₁ σ₂).hom = val σ₁.hom + val σ₂.hom := by
  show 0 + (val σ₁.hom + (0 + (val σ₂.hom + 0))) = _
  omega

/-- The value of five squares pasted side by side is the sum of their values. -/
theorem val_sqPaste5 {a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ : GModel.{0}} {u₀ : a₀ ⟶ b₀}
    {u₁ : a₁ ⟶ b₁} {u₂ : a₂ ⟶ b₂} {u₃ : a₃ ⟶ b₃} {u₄ : a₄ ⟶ b₄} {u₅ : a₅ ⟶ b₅}
    {x₁ : a₀ ⟶ a₁} {x₂ : a₁ ⟶ a₂} {x₃ : a₂ ⟶ a₃} {x₄ : a₃ ⟶ a₄} {x₅ : a₄ ⟶ a₅}
    {y₁ : b₀ ⟶ b₁} {y₂ : b₁ ⟶ b₂} {y₃ : b₂ ⟶ b₃} {y₄ : b₃ ⟶ b₄} {y₅ : b₄ ⟶ b₅}
    (σ₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁) (σ₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂) (σ₃ : u₂ ≫ y₃ ≅ x₃ ≫ u₃)
    (σ₄ : u₃ ≫ y₄ ≅ x₄ ≫ u₄) (σ₅ : u₄ ≫ y₅ ≅ x₅ ≫ u₅) :
    val (MonoidalBicategory.FullyDualPair.sqPaste5 σ₁ σ₂ σ₃ σ₄ σ₅).hom =
      val σ₁.hom + val σ₂.hom + val σ₃.hom + val σ₄.hom + val σ₅.hom := by
  show 0 + (val σ₁.hom + (0 + ((0 + (val σ₂.hom + (0 + ((0 + (val σ₃.hom + (0 +
    ((0 + (val σ₄.hom + (0 + (val σ₅.hom + 0)))) + 0)))) + 0)))) + 0))) = _
  omega

/-- The value of the tensor product of two squares is the sum of their values. -/
theorem val_tensorNat {a b a' b' c d c' d' : GModel.{0}} {u : a ⟶ a'} {u' : b ⟶ b'}
    {x : a ⟶ b} {x' : a' ⟶ b'} {v : c ⟶ c'} {v' : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'}
    (σ : u ≫ x' ≅ x ≫ u') (τ : v ≫ y' ≅ y ≫ v') :
    val (intSym.{0}.monoidal.tensorNat σ τ).hom = val σ.hom + val τ.hom := by
  show 0 + ((val σ.hom + val τ.hom) + 0) = _
  omega

end CategoryTheory.Bicategory.IntegerModel
