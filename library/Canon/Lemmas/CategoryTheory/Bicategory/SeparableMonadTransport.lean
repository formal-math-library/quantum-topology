/-
Separable monads transported along isomorphisms of 1-morphisms.
-/
import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory

/-!
# Transport of separable monads

A monad isomorphic to a 1-morphism that carries a separable multiplication, compatibly, is
separable.
-/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- A monad isomorphic to a separable algebra on a 1-morphism is separable. -/
theorem isSeparableMonad_of_iso {a : B} {p q : a ⟶ a} [MonObj p] (ψ : q ≅ p)
    (μ : q ≫ q ⟶ q) (c : q ⟶ q ≫ q) (hμ : μ ≫ ψ.hom = ψ.hom ▷ q ≫ p ◁ ψ.hom ≫ monadMul p)
    (hl : μ ≫ c = q ◁ c ≫ (α_ q q q).inv ≫ μ ▷ q)
    (hr : μ ≫ c = c ▷ q ≫ (α_ q q q).hom ≫ q ◁ μ) (hc : c ≫ μ = 𝟙 q) :
    IsSeparableMonad p := by
  have hm : monadMul p = p ◁ ψ.inv ≫ ψ.inv ▷ q ≫ μ ≫ ψ.hom := by
    rw [hμ]
    simp [← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc]
  refine ⟨ψ.inv ≫ c ≫ ψ.hom ▷ q ≫ p ◁ ψ.hom, ?_, ?_, ?_⟩
  · change monadMul p ≫ _ = _ ◁ _ ≫ _ ≫ monadMul p ▷ p
    simp only [hm, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hl, comp_whiskerRight,
      whiskerLeft_comp, whisker_assoc]
    simp only [Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc]
    rw [whisker_exchange (θ := ψ.hom) (η := ψ.inv)]
    simp only [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
      whiskerLeft_comp, Category.assoc]
    rw [← whisker_exchange_assoc, ← comp_whiskerRight (ψ.inv ▷ q ≫ μ) ψ.hom,
      associator_inv_naturality_right_assoc, whisker_exchange, comp_whiskerRight, comp_whiskerRight]
    simp only [Category.assoc, associator_inv_naturality_left_assoc]
    rw [comp_whiskerRight, Category.assoc]
  · change monadMul p ≫ _ = _ ▷ _ ≫ _ ≫ _ ◁ monadMul p
    simp only [hm, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hr, comp_whiskerRight,
      whiskerLeft_comp, whisker_assoc]
    simp only [Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc]
    rw [← whisker_exchange_assoc ψ.hom ψ.inv]
    simp only [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp]
    simp only [comp_whiskerRight, Category.assoc, whiskerLeft_comp, associator_naturality_left_assoc]
    simp only [← whiskerLeft_comp]
    rw [← whisker_exchange ψ.hom (q ◁ ψ.inv ≫ μ ≫ ψ.hom)]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [whisker_exchange ψ.hom ψ.hom, ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
      ← whisker_exchange_assoc]
  · change _ ≫ monadMul p = _
    simp only [Category.assoc, ← hμ, reassoc_of% hc, Iso.inv_hom_id]

end CategoryTheory.Bicategory
