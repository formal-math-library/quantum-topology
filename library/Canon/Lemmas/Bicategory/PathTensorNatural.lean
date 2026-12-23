import Canon.CategoryTheory.Bicategory.Monoidal.DualPair

/-!
# Naturality of the distribution of `- ⊗ 1_W` and `1_W ⊗ -` over composites

The cells `pathTensorId` and `idTensorPath` of a monoidal bicategory are natural in each of the
five 1-cells of the path.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] (M : MonoidalBicategory B)

/-- The distribution of `- ⊗ 1_W` over a composite of two 1-cells. -/
def splitTensorId {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (W : B) :
    M.tensorHom (f ≫ g) (𝟙 W) ≅ M.tensorHom f (𝟙 W) ≫ M.tensorHom g (𝟙 W) :=
  M.tensorHomIso (Iso.refl _) (λ_ (𝟙 W)).symm ≪≫ (tensorator M.tensor f g (𝟙 W) (𝟙 W)).symm

/-- The distribution of `1_W ⊗ -` over a composite of two 1-cells. -/
def splitIdTensor (W : B) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    M.tensorHom (𝟙 W) (f ≫ g) ≅ M.tensorHom (𝟙 W) f ≫ M.tensorHom (𝟙 W) g :=
  M.tensorHomIso (λ_ (𝟙 W)).symm (Iso.refl _) ≪≫ (tensorator M.tensor (𝟙 W) (𝟙 W) f g).symm

/-- The distribution over two 1-cells is natural in both. -/
theorem splitTensorId_naturality {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f')
    (θ : g ⟶ g') (W : B) :
    M.tensor.map₂ ((η ▷ g ≫ f' ◁ θ) ×ₘ 𝟙 (𝟙 W)) ≫ (M.splitTensorId f' g' W).hom =
      (M.splitTensorId f g W).hom ≫ M.tensor.map₂ (η ×ₘ 𝟙 (𝟙 W)) ▷ M.tensorHom g (𝟙 W) ≫
        M.tensorHom f' (𝟙 W) ◁ M.tensor.map₂ (θ ×ₘ 𝟙 (𝟙 W)) := by
  simp [splitTensorId, tensorator, TensorAssociator.tensorHomIso]
  have key : (η ▷ g ≫ f' ◁ θ ×ₘ 𝟙 (𝟙 W)) ≫ (𝟙 (f' ≫ g') ×ₘ (ρ_ (𝟙 W)).inv) =
      (𝟙 (f ≫ g) ×ₘ (ρ_ (𝟙 W)).inv) ≫
        (η ×ₘ 𝟙 (𝟙 W) : (f ×ₘ 𝟙 W) ⟶ (f' ×ₘ 𝟙 W)) ▷ (g ×ₘ 𝟙 W) ≫
          (f' ×ₘ 𝟙 W) ◁ (θ ×ₘ 𝟙 (𝟙 W) : (g ×ₘ 𝟙 W) ⟶ (g' ×ₘ 𝟙 W)) := by
    ext <;> simp
  rw [← Category.assoc, ← M.tensor.map₂_comp, key, M.tensor.map₂_comp, M.tensor.map₂_comp,
    M.tensor.map₂_whisker_right, M.tensor.map₂_whisker_left]
  simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]

/-- The distribution over two 1-cells is natural in both. -/
theorem splitIdTensor_naturality {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f')
    (θ : g ⟶ g') (W : B) :
    M.tensor.map₂ (𝟙 (𝟙 W) ×ₘ (η ▷ g ≫ f' ◁ θ)) ≫ (M.splitIdTensor W f' g').hom =
      (M.splitIdTensor W f g).hom ≫ M.tensor.map₂ (𝟙 (𝟙 W) ×ₘ η) ▷ M.tensorHom (𝟙 W) g ≫
        M.tensorHom (𝟙 W) f' ◁ M.tensor.map₂ (𝟙 (𝟙 W) ×ₘ θ) := by
  simp [splitIdTensor, tensorator, TensorAssociator.tensorHomIso]
  have key : (𝟙 (𝟙 W) ×ₘ η ▷ g ≫ f' ◁ θ) ≫ ((ρ_ (𝟙 W)).inv ×ₘ 𝟙 (f' ≫ g')) =
      ((ρ_ (𝟙 W)).inv ×ₘ 𝟙 (f ≫ g)) ≫
        (𝟙 (𝟙 W) ×ₘ η : (𝟙 W ×ₘ f) ⟶ (𝟙 W ×ₘ f')) ▷ (𝟙 W ×ₘ g) ≫
          (𝟙 W ×ₘ f') ◁ (𝟙 (𝟙 W) ×ₘ θ : (𝟙 W ×ₘ g) ⟶ (𝟙 W ×ₘ g')) := by
    ext <;> simp
  rw [← Category.assoc, ← M.tensor.map₂_comp, key, M.tensor.map₂_comp, M.tensor.map₂_comp,
    M.tensor.map₂_whisker_right, M.tensor.map₂_whisker_left]
  simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]

/-- Adding a 1-cell in front keeps a distribution over a path natural. -/
theorem splitTensorId_step {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g')
    (W : B) {P P' : M.tensorObj b W ⟶ M.tensorObj c W} {p : M.tensorHom g (𝟙 W) ⟶ P}
    {p' : M.tensorHom g' (𝟙 W) ⟶ P'} {q : P ⟶ P'}
    (hq : M.tensor.map₂ (θ ×ₘ 𝟙 (𝟙 W)) ≫ p' = p ≫ q) :
    M.tensor.map₂ ((η ▷ g ≫ f' ◁ θ) ×ₘ 𝟙 (𝟙 W)) ≫ (M.splitTensorId f' g' W).hom ≫
        M.tensorHom f' (𝟙 W) ◁ p' =
      ((M.splitTensorId f g W).hom ≫ M.tensorHom f (𝟙 W) ◁ p) ≫
        (M.tensor.map₂ (η ×ₘ 𝟙 (𝟙 W)) ▷ P ≫ M.tensorHom f' (𝟙 W) ◁ q) := by
  rw [← Category.assoc, M.splitTensorId_naturality, Category.assoc, Category.assoc,
    ← whiskerLeft_comp, hq, whiskerLeft_comp, ← whisker_exchange_assoc]
  simp only [Category.assoc]

/-- Adding a 1-cell in front keeps a distribution over a path natural. -/
theorem splitIdTensor_step (W : B) {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f')
    (θ : g ⟶ g') {P P' : M.tensorObj W b ⟶ M.tensorObj W c} {p : M.tensorHom (𝟙 W) g ⟶ P}
    {p' : M.tensorHom (𝟙 W) g' ⟶ P'} {q : P ⟶ P'}
    (hq : M.tensor.map₂ (𝟙 (𝟙 W) ×ₘ θ) ≫ p' = p ≫ q) :
    M.tensor.map₂ (𝟙 (𝟙 W) ×ₘ (η ▷ g ≫ f' ◁ θ)) ≫ (M.splitIdTensor W f' g').hom ≫
        M.tensorHom (𝟙 W) f' ◁ p' =
      ((M.splitIdTensor W f g).hom ≫ M.tensorHom (𝟙 W) f ◁ p) ≫
        (M.tensor.map₂ (𝟙 (𝟙 W) ×ₘ η) ▷ P ≫ M.tensorHom (𝟙 W) f' ◁ q) := by
  rw [← Category.assoc, M.splitIdTensor_naturality, Category.assoc, Category.assoc,
    ← whiskerLeft_comp, hq, whiskerLeft_comp, ← whisker_exchange_assoc]
  simp only [Category.assoc]

variable {X₀ X₁ X₂ X₃ X₄ X₅ : B} {f₁ g₁ : X₀ ⟶ X₁} {f₂ g₂ : X₁ ⟶ X₂} {f₃ g₃ : X₂ ⟶ X₃}
  {f₄ g₄ : X₃ ⟶ X₄} {f₅ g₅ : X₄ ⟶ X₅} (η₁ : f₁ ⟶ g₁) (η₂ : f₂ ⟶ g₂) (η₃ : f₃ ⟶ g₃)
  (η₄ : f₄ ⟶ g₄) (η₅ : f₅ ⟶ g₅) (W : B)

/-- `pathTensorId` is natural in the five 1-cells of the path. -/
theorem pathTensorId_naturality :
    M.tensor.map₂ ((η₁ ▷ (f₂ ≫ f₃ ≫ f₄ ≫ f₅) ≫ g₁ ◁ (η₂ ▷ (f₃ ≫ f₄ ≫ f₅) ≫ g₂ ◁
        (η₃ ▷ (f₄ ≫ f₅) ≫ g₃ ◁ (η₄ ▷ f₅ ≫ g₄ ◁ η₅)))) ×ₘ 𝟙 (𝟙 W)) ≫
        (M.pathTensorId g₁ g₂ g₃ g₄ g₅ W).hom =
      (M.pathTensorId f₁ f₂ f₃ f₄ f₅ W).hom ≫
        (M.tensor.map₂ (η₁ ×ₘ 𝟙 (𝟙 W)) ▷ _ ≫ M.tensorHom g₁ (𝟙 W) ◁
          (M.tensor.map₂ (η₂ ×ₘ 𝟙 (𝟙 W)) ▷ _ ≫ M.tensorHom g₂ (𝟙 W) ◁
            (M.tensor.map₂ (η₃ ×ₘ 𝟙 (𝟙 W)) ▷ _ ≫ M.tensorHom g₃ (𝟙 W) ◁
              (M.tensor.map₂ (η₄ ×ₘ 𝟙 (𝟙 W)) ▷ _ ≫ M.tensorHom g₄ (𝟙 W) ◁
                M.tensor.map₂ (η₅ ×ₘ 𝟙 (𝟙 W)))))) :=
  M.splitTensorId_step η₁ _ W (M.splitTensorId_step η₂ _ W (M.splitTensorId_step η₃ _ W
    (M.splitTensorId_naturality η₄ η₅ W)))

/-- `idTensorPath` is natural in the five 1-cells of the path. -/
theorem idTensorPath_naturality :
    M.tensor.map₂ (𝟙 (𝟙 W) ×ₘ (η₁ ▷ (f₂ ≫ f₃ ≫ f₄ ≫ f₅) ≫ g₁ ◁ (η₂ ▷ (f₃ ≫ f₄ ≫ f₅) ≫ g₂ ◁
        (η₃ ▷ (f₄ ≫ f₅) ≫ g₃ ◁ (η₄ ▷ f₅ ≫ g₄ ◁ η₅))))) ≫
        (M.idTensorPath W g₁ g₂ g₃ g₄ g₅).hom =
      (M.idTensorPath W f₁ f₂ f₃ f₄ f₅).hom ≫
        (M.tensor.map₂ (𝟙 (𝟙 W) ×ₘ η₁) ▷ _ ≫ M.tensorHom (𝟙 W) g₁ ◁
          (M.tensor.map₂ (𝟙 (𝟙 W) ×ₘ η₂) ▷ _ ≫ M.tensorHom (𝟙 W) g₂ ◁
            (M.tensor.map₂ (𝟙 (𝟙 W) ×ₘ η₃) ▷ _ ≫ M.tensorHom (𝟙 W) g₃ ◁
              (M.tensor.map₂ (𝟙 (𝟙 W) ×ₘ η₄) ▷ _ ≫ M.tensorHom (𝟙 W) g₄ ◁
                M.tensor.map₂ (𝟙 (𝟙 W) ×ₘ η₅))))) :=
  M.splitIdTensor_step W η₁ _ (M.splitIdTensor_step W η₂ _ (M.splitIdTensor_step W η₃ _
    (M.splitIdTensor_naturality η₄ η₅ W)))

end CategoryTheory.Bicategory.MonoidalBicategory
