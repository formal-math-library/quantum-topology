/-
The closed network of a 4-simplex does not change when its objects are replaced by isomorphic
ones.
-/
import Canon.Lemmas.CategoryTheory.AdjointMate
import Canon.Lemmas.CraneYetter.Network
import Canon.Lemmas.Pivotal.Ribbon

/-!
# The closed network and isomorphisms of its objects

The closed network of a 4-simplex (`CraneYetter.fifteenJ.network`) and its mirror image are
traces of composites of the five morphisms with associators and braidings.  When the ten
objects on the strands are replaced by isomorphic ones and the five morphisms are conjugated
by the isomorphisms, the composite is conjugated by an isomorphism, and the trace is the same.

* `CraneYetter.fifteenJ.network_conj`, `CraneYetter.fifteenJ.networkMirror_conj`.
-/

namespace CraneYetter

namespace fifteenJ

open CategoryTheory MonoidalCategory TensorCat

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)
  {X₀₃₄ X₀₂₃ X₀₁₂ X₀₁₃ X₁₂₃ X₀₁₄ X₁₃₄ X₁₂₄ X₂₃₄ X₀₂₄ : C}
  {Y₀₃₄ Y₀₂₃ Y₀₁₂ Y₀₁₃ Y₁₂₃ Y₀₁₄ Y₁₃₄ Y₁₂₄ Y₂₃₄ Y₀₂₄ : C}

section Conjugation

omit [BraidedCategory C] [RightRigidCategory C] in
/-- The inverse of the associator of three objects is conjugate, by isomorphisms of the three
objects, to the inverse of the associator of the isomorphic objects. -/
theorem associator_inv_conj {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂)
    (e₃ : X₃ ≅ Y₃) :
    (α_ Y₁ Y₂ Y₃).inv =
      (e₁ ⊗ᵢ (e₂ ⊗ᵢ e₃)).inv ≫ (α_ X₁ X₂ X₃).inv ≫ ((e₁ ⊗ᵢ e₂) ⊗ᵢ e₃).hom := by
  rw [Iso.eq_inv_comp]
  simp

omit [BraidedCategory C] [RightRigidCategory C] in
/-- The associator of three objects is conjugate, by isomorphisms of the three objects, to the
associator of the isomorphic objects. -/
theorem associator_hom_conj {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂)
    (e₃ : X₃ ≅ Y₃) :
    (α_ Y₁ Y₂ Y₃).hom =
      ((e₁ ⊗ᵢ e₂) ⊗ᵢ e₃).inv ≫ (α_ X₁ X₂ X₃).hom ≫ (e₁ ⊗ᵢ (e₂ ⊗ᵢ e₃)).hom := by
  rw [Iso.eq_inv_comp]
  simp

omit [BraidedCategory C] [RightRigidCategory C] in
/-- A conjugated morphism with an object on its right is the conjugate of the morphism with the
isomorphic object on its right. -/
theorem whiskerRight_conj {A A' B B' X Y : C} (a : A ≅ A') (b : B ≅ B') (e : X ≅ Y)
    (u : A ⟶ B) :
    (a.inv ≫ u ≫ b.hom) ▷ Y = (a ⊗ᵢ e).inv ≫ u ▷ X ≫ (b ⊗ᵢ e).hom := by
  simp only [tensorIso_hom, tensorIso_inv, ← tensorHom_id, tensorHom_comp_tensorHom,
    Category.id_comp, Iso.inv_hom_id]

omit [BraidedCategory C] [RightRigidCategory C] in
/-- A conjugated morphism with an object on its left is the conjugate of the morphism with the
isomorphic object on its left. -/
theorem whiskerLeft_conj {A A' B B' X Y : C} (e : X ≅ Y) (a : A ≅ A') (b : B ≅ B')
    (u : A ⟶ B) :
    Y ◁ (a.inv ≫ u ≫ b.hom) = (e ⊗ᵢ a).inv ≫ X ◁ u ≫ (e ⊗ᵢ b).hom := by
  simp only [tensorIso_hom, tensorIso_inv, ← id_tensorHom, tensorHom_comp_tensorHom,
    Category.id_comp, Iso.inv_hom_id]

omit [RightRigidCategory C] in
/-- The braiding of two objects is conjugate, by isomorphisms of the two objects, to the braiding
of the isomorphic objects. -/
theorem braiding_hom_conj {X₁ X₂ Y₁ Y₂ : C} (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂) :
    (β_ Y₁ Y₂).hom = (e₁ ⊗ᵢ e₂).inv ≫ (β_ X₁ X₂).hom ≫ (e₂ ⊗ᵢ e₁).hom := by
  rw [Iso.eq_inv_comp]
  simp

omit [RightRigidCategory C] in
/-- The inverse of the braiding of two objects is conjugate, by isomorphisms of the two objects,
to the inverse of the braiding of the isomorphic objects. -/
theorem braiding_inv_conj {X₁ X₂ Y₁ Y₂ : C} (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂) :
    (β_ Y₁ Y₂).inv = (e₂ ⊗ᵢ e₁).inv ≫ (β_ X₁ X₂).inv ≫ (e₁ ⊗ᵢ e₂).hom := by
  rw [Iso.eq_inv_comp, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  simp

end Conjugation

/-- The closed network is the same for isomorphic objects on the ten strands and the five
morphisms conjugated by the isomorphisms; the two morphisms of dual objects are the duals of
`g₃` and `g₁`. -/
theorem network_conj (e₀₃₄ : X₀₃₄ ≅ Y₀₃₄) (e₀₂₃ : X₀₂₃ ≅ Y₀₂₃) (e₀₁₂ : X₀₁₂ ≅ Y₀₁₂)
    (e₀₁₃ : X₀₁₃ ≅ Y₀₁₃) (e₁₂₃ : X₁₂₃ ≅ Y₁₂₃) (e₀₁₄ : X₀₁₄ ≅ Y₀₁₄) (e₁₃₄ : X₁₃₄ ≅ Y₁₃₄)
    (e₁₂₄ : X₁₂₄ ≅ Y₁₂₄) (e₂₃₄ : X₂₃₄ ≅ Y₂₃₄) (e₀₂₄ : X₀₂₄ ≅ Y₀₂₄)
    (u₄ : X₀₁₂ ⊗ X₀₂₃ ⟶ X₀₁₃ ⊗ X₁₂₃) (u₂ : X₀₁₃ ⊗ X₀₃₄ ⟶ X₀₁₄ ⊗ X₁₃₄)
    (u₀ : X₁₂₃ ⊗ X₁₃₄ ⟶ X₁₂₄ ⊗ X₂₃₄) (g₃ : X₀₁₄ ⊗ X₁₂₄ ⟶ X₀₁₂ ⊗ X₀₂₄)
    (g₁ : X₀₂₄ ⊗ X₂₃₄ ⟶ X₀₂₃ ⊗ X₀₃₄) :
    network θ ((e₀₁₂ ⊗ᵢ e₀₂₃).inv ≫ u₄ ≫ (e₀₁₃ ⊗ᵢ e₁₂₃).hom)
        ((e₀₁₃ ⊗ᵢ e₀₃₄).inv ≫ u₂ ≫ (e₀₁₄ ⊗ᵢ e₁₃₄).hom)
        ((e₁₂₃ ⊗ᵢ e₁₃₄).inv ≫ u₀ ≫ (e₁₂₄ ⊗ᵢ e₂₃₄).hom)
        (((e₀₁₄ ⊗ᵢ e₁₂₄).inv ≫ g₃ ≫ (e₀₁₂ ⊗ᵢ e₀₂₄).hom)ᘁ)
        (((e₀₂₄ ⊗ᵢ e₂₃₄).inv ≫ g₁ ≫ (e₀₂₃ ⊗ᵢ e₀₃₄).hom)ᘁ) =
      network θ u₄ u₂ u₀ (g₃ᘁ) (g₁ᘁ) := by
  unfold network
  simp only [leftAdjointMate_rightAdjointMate]
  rw [associator_inv_conj e₀₁₂ e₀₂₃ e₀₃₄, whiskerRight_conj _ _ e₀₃₄ u₄,
    associator_hom_conj e₀₁₃ e₁₂₃ e₀₃₄, braiding_hom_conj e₁₂₃ e₀₃₄,
    whiskerLeft_conj e₀₁₃ _ _ (β_ X₁₂₃ X₀₃₄).hom, associator_inv_conj e₀₁₃ e₀₃₄ e₁₂₃,
    whiskerRight_conj _ _ e₁₂₃ u₂, associator_hom_conj e₀₁₄ e₁₃₄ e₁₂₃,
    braiding_inv_conj e₁₂₃ e₁₃₄, whiskerLeft_conj e₀₁₄ _ _ (β_ X₁₂₃ X₁₃₄).inv,
    whiskerLeft_conj e₀₁₄ _ _ u₀, associator_inv_conj e₀₁₄ e₁₂₄ e₂₃₄,
    whiskerRight_conj _ _ e₂₃₄ g₃, associator_hom_conj e₀₁₂ e₀₂₄ e₂₃₄,
    whiskerLeft_conj e₀₁₂ _ _ g₁]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have h := ribbonTrace_conj θ (e₀₁₂ ⊗ᵢ (e₀₂₃ ⊗ᵢ e₀₃₄))
    ((α_ X₀₁₂ X₀₂₃ X₀₃₄).inv ≫ u₄ ▷ X₀₃₄ ≫ (α_ X₀₁₃ X₁₂₃ X₀₃₄).hom ≫
      X₀₁₃ ◁ (β_ X₁₂₃ X₀₃₄).hom ≫ (α_ X₀₁₃ X₀₃₄ X₁₂₃).inv ≫ u₂ ▷ X₁₂₃ ≫
      (α_ X₀₁₄ X₁₃₄ X₁₂₃).hom ≫ X₀₁₄ ◁ (β_ X₁₂₃ X₁₃₄).inv ≫ X₀₁₄ ◁ u₀ ≫
      (α_ X₀₁₄ X₁₂₄ X₂₃₄).inv ≫ g₃ ▷ X₂₃₄ ≫ (α_ X₀₁₂ X₀₂₄ X₂₃₄).hom ≫ X₀₁₂ ◁ g₁)
  simpa only [Category.assoc] using h

/-- For a ribbon structure, the mirror image of the closed network is the same for isomorphic
objects on the ten strands and the five morphisms conjugated by the isomorphisms; the three
morphisms of dual objects are the duals of `g₀`, `g₂` and `g₄`. -/
theorem networkMirror_conj (hθ : IsRibbon θ) (e₀₃₄ : X₀₃₄ ≅ Y₀₃₄) (e₀₂₃ : X₀₂₃ ≅ Y₀₂₃)
    (e₀₁₂ : X₀₁₂ ≅ Y₀₁₂) (e₀₁₃ : X₀₁₃ ≅ Y₀₁₃) (e₁₂₃ : X₁₂₃ ≅ Y₁₂₃) (e₀₁₄ : X₀₁₄ ≅ Y₀₁₄)
    (e₁₃₄ : X₁₃₄ ≅ Y₁₃₄) (e₁₂₄ : X₁₂₄ ≅ Y₁₂₄) (e₂₃₄ : X₂₃₄ ≅ Y₂₃₄) (e₀₂₄ : X₀₂₄ ≅ Y₀₂₄)
    (u₁ : X₀₂₃ ⊗ X₀₃₄ ⟶ X₀₂₄ ⊗ X₂₃₄) (u₃ : X₀₁₂ ⊗ X₀₂₄ ⟶ X₀₁₄ ⊗ X₁₂₄)
    (g₀ : X₁₂₄ ⊗ X₂₃₄ ⟶ X₁₂₃ ⊗ X₁₃₄) (g₂ : X₀₁₄ ⊗ X₁₃₄ ⟶ X₀₁₃ ⊗ X₀₃₄)
    (g₄ : X₀₁₃ ⊗ X₁₂₃ ⟶ X₀₁₂ ⊗ X₀₂₃) :
    networkMirror θ ((e₀₂₃ ⊗ᵢ e₀₃₄).inv ≫ u₁ ≫ (e₀₂₄ ⊗ᵢ e₂₃₄).hom)
        ((e₀₁₂ ⊗ᵢ e₀₂₄).inv ≫ u₃ ≫ (e₀₁₄ ⊗ᵢ e₁₂₄).hom)
        (((e₁₂₄ ⊗ᵢ e₂₃₄).inv ≫ g₀ ≫ (e₁₂₃ ⊗ᵢ e₁₃₄).hom)ᘁ)
        (((e₀₁₄ ⊗ᵢ e₁₃₄).inv ≫ g₂ ≫ (e₀₁₃ ⊗ᵢ e₀₃₄).hom)ᘁ)
        (((e₀₁₃ ⊗ᵢ e₁₂₃).inv ≫ g₄ ≫ (e₀₁₂ ⊗ᵢ e₀₂₃).hom)ᘁ) =
      networkMirror θ u₁ u₃ (g₀ᘁ) (g₂ᘁ) (g₄ᘁ) := by
  rw [networkMirror_eq θ hθ, networkMirror_eq θ hθ]
  simp only [leftAdjointMate_rightAdjointMate]
  rw [whiskerLeft_conj e₀₁₂ _ _ u₁, associator_inv_conj e₀₁₂ e₀₂₄ e₂₃₄,
    whiskerRight_conj _ _ e₂₃₄ u₃, associator_hom_conj e₀₁₄ e₁₂₄ e₂₃₄,
    whiskerLeft_conj e₀₁₄ _ _ g₀, braiding_hom_conj e₁₂₃ e₁₃₄,
    whiskerLeft_conj e₀₁₄ _ _ (β_ X₁₂₃ X₁₃₄).hom, associator_inv_conj e₀₁₄ e₁₃₄ e₁₂₃,
    whiskerRight_conj _ _ e₁₂₃ g₂, associator_hom_conj e₀₁₃ e₀₃₄ e₁₂₃,
    braiding_inv_conj e₁₂₃ e₀₃₄, whiskerLeft_conj e₀₁₃ _ _ (β_ X₁₂₃ X₀₃₄).inv,
    associator_inv_conj e₀₁₃ e₁₂₃ e₀₃₄, whiskerRight_conj _ _ e₀₃₄ g₄,
    associator_hom_conj e₀₁₂ e₀₂₃ e₀₃₄]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have h := ribbonTrace_conj θ (e₀₁₂ ⊗ᵢ (e₀₂₃ ⊗ᵢ e₀₃₄))
    (X₀₁₂ ◁ u₁ ≫ (α_ X₀₁₂ X₀₂₄ X₂₃₄).inv ≫ u₃ ▷ X₂₃₄ ≫ (α_ X₀₁₄ X₁₂₄ X₂₃₄).hom ≫
      X₀₁₄ ◁ g₀ ≫ X₀₁₄ ◁ (β_ X₁₂₃ X₁₃₄).hom ≫ (α_ X₀₁₄ X₁₃₄ X₁₂₃).inv ≫
      g₂ ▷ X₁₂₃ ≫ (α_ X₀₁₃ X₀₃₄ X₁₂₃).hom ≫ X₀₁₃ ◁ (β_ X₁₂₃ X₀₃₄).inv ≫
      (α_ X₀₁₃ X₁₂₃ X₀₃₄).inv ≫ g₄ ▷ X₀₃₄ ≫ (α_ X₀₁₂ X₀₂₃ X₀₃₄).hom)
  simpa only [Category.assoc] using h

end fifteenJ

end CraneYetter
