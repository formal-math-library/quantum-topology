/-
The fusion morphisms of the central monad given by conjugation coends are invertible.
-/
import Canon.Lemmas.CategoryTheory.CentralMonad.Free

/-!
# Fusion morphisms of the central monad

For a conjugation coend `T` of `V` and a central object `B`, the morphism `T(V ⊗ B) ⟶ T ⊗ B`
induced by the inclusion of `V` is invertible: its inverse moves `B` back through the slot of the
coend with the half-braiding. With `B` on the left the same follows through the half-braiding
`B ⊗ W ≅ W ⊗ B`. At a free `B` these morphisms are the left and right fusion operators
`(T V ◁ μ) ∘ Z₂` and `(μ ▷ T W) ∘ Z₂` of the central monad, which are therefore invertible.

* `CentralMonad.fusionLeft`, `CentralMonad.fusionRight`: the two fusion morphisms.
* `CentralMonad.isIso_fusionLeft`, `CentralMonad.isIso_fusionRight`: they are isomorphisms.
* `CentralMonad.fusionLeft_eq`, `CentralMonad.fusionRight_eq`: their expression by `freeTensor` and
  `counit`.
* `CentralMonad.isIso_comul_mu_left`, `CentralMonad.isIso_comul_mu_right`: the fusion operators
  of the central monad are invertible.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory

namespace CentralMonad

open ConjCoend

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  (K : ∀ V : C, ConjCoend V)

/-- The left fusion morphism `T(V ⊗ B) ⟶ T V ⊗ B` at a central object `B`. -/
noncomputable def fusionLeft (V : C) (B : Center C) :
    (K (V ⊗ B.1)).center ⟶ (K V).center ⊗ B :=
  (K (V ⊗ B.1)).lift _ ((K V).ι ▷ B.1)

/-- The right fusion morphism `T(B ⊗ W) ⟶ B ⊗ T W` at a central object `B`. -/
noncomputable def fusionRight (B : Center C) (W : C) :
    (K (B.1 ⊗ W)).center ⟶ B ⊗ (K W).center :=
  (K (B.1 ⊗ W)).lift _ (B.1 ◁ (K W).ι)

/-- The left fusion morphism on the universal family: the half-braiding of `B` followed by the
universal family of `V`. -/
theorem u_fusionLeft (V : C) (B : Center C) (Y : C) :
    (K (V ⊗ B.1)).u Y ≫ Y ◁ (fusionLeft K V B).f =
      (α_ V B.1 Y).hom ≫ V ◁ (B.2.β Y).hom ≫ (α_ V Y B.1).inv ≫ (K V).u Y ▷ B.1 ≫
        (α_ Y (K V).T B.1).hom := by
  refine ((K (V ⊗ B.1)).u_lift _ _ Y).trans ?_
  erw [Center.tensor_β]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom,
    halfBraiding_β_hom]
  calc
    _ = (α_ V B.1 Y).hom ≫ ((K V).ι ▷ (B.1 ⊗ Y) ≫ (K V).T ◁ (B.2.β Y).hom) ≫
          (α_ _ _ _).inv ≫ (K V).β Y ▷ B.1 ≫ (α_ _ _ _).hom := by monoidal
    _ = (α_ V B.1 Y).hom ≫ V ◁ (B.2.β Y).hom ≫ (α_ _ _ _).inv ≫
          ((K V).ι ▷ Y ≫ (K V).β Y) ▷ B.1 ≫ (α_ _ _ _).hom := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ι_β]

omit [LeftRigidCategory C] in
/-- The family that induces the inverse of the left fusion morphism is natural. -/
theorem fusionLeftInv_natural (V : C) (B : Center C) {Y Y' : C} (f : Y ⟶ Y') :
    (V ◁ f) ▷ B.1 ≫ ((α_ V Y' B.1).hom ≫ V ◁ (B.2.β Y').inv ≫ (α_ V B.1 Y').inv ≫
        (K (V ⊗ B.1)).u Y') =
      ((α_ V Y B.1).hom ≫ V ◁ (B.2.β Y).inv ≫ (α_ V B.1 Y).inv ≫ (K (V ⊗ B.1)).u Y) ≫
        f ▷ (K (V ⊗ B.1)).T := by
  have hn : f ▷ B.1 ≫ (B.2.β Y').inv = (B.2.β Y).inv ≫ B.1 ◁ f := by
    rw [Iso.comp_inv_eq, Category.assoc, HalfBraiding.naturality, Iso.inv_hom_id_assoc]
  simp only [Category.assoc]
  rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hn,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc, u_natural]

/-- The inverse of the left fusion morphism: it moves `B` back through the slot of the coend. -/
noncomputable def fusionLeftInv (V : C) (B : Center C) :
    (K V).T ⊗ B.1 ⟶ (K (V ⊗ B.1)).T :=
  (K V).desc _ (fusionLeftInv_natural K V B)

/-- The left fusion morphism followed by the candidate inverse is the identity. -/
theorem fusionLeft_inv (V : C) (B : Center C) :
    (fusionLeft K V B).f ≫ fusionLeftInv K V B = 𝟙 (K (V ⊗ B.1)).T := by
  apply hom_ext₀
  intro Y
  erw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, u_fusionLeft]
  dsimp only [fusionLeftInv]
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, (K V).u_desc]
  erw [MonoidalCategory.whiskerLeft_id, Category.comp_id]
  simp

/-- The candidate inverse followed by the left fusion morphism is the identity. -/
theorem inv_fusionLeft (V : C) (B : Center C) :
    fusionLeftInv K V B ≫ (fusionLeft K V B).f = 𝟙 ((K V).T ⊗ B.1) := by
  apply (K V).hom_ext
  intro Y
  simp only [fusionLeftInv, MonoidalCategory.whiskerLeft_comp]
  erw [u_desc_assoc, Category.assoc, Category.assoc, Category.assoc, u_fusionLeft,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]
  simp

/-- The left fusion morphism is an isomorphism. -/
theorem isIso_fusionLeft (V : C) (B : Center C) : IsIso (fusionLeft K V B).f :=
  ⟨fusionLeftInv K V B, fusionLeft_inv K V B, inv_fusionLeft K V B⟩

/-- The left fusion morphism at a free object is the left fusion operator `(T V ◁ μ) ∘ Z₂` of
the central monad. -/
theorem fusionLeft_eq (V : C) (B : Center C) :
    fusionLeft K V B = freeTensor K V B.1 ≫ (K V).center ◁ counit K B := by
  symm
  apply center_hom_ext
  simp only [Center.comp_f, Center.whiskerLeft_f]
  erw [ι_freeTensor_assoc, ι_lift]
  rw [← id_tensorHom]
  erw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, ι_counit, tensorHom_id]

/-- The right fusion morphism at a free object is the right fusion operator `(μ ▷ T W) ∘ Z₂` of
the central monad. -/
theorem fusionRight_eq (B : Center C) (W : C) :
    fusionRight K B W = freeTensor K B.1 W ≫ counit K B ▷ (K W).center := by
  symm
  apply center_hom_ext
  simp only [Center.comp_f, Center.whiskerRight_f]
  erw [ι_freeTensor_assoc, ι_lift]
  rw [← tensorHom_id]
  erw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, ι_counit, id_tensorHom]

/-- The right fusion morphism is the left one conjugated by the half-braiding of `B`. -/
theorem fusionRight_eq_conj (B : Center C) (W : C) :
    fusionRight K B W = freeMap K (B.2.β W).hom ≫ fusionLeft K W B ≫
      (β_ B (K W).center).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  apply center_hom_ext
  rw [Center.comp_f, Center.comp_f, ι_freeMap_assoc]
  erw [ι_lift_assoc, ι_lift]
  exact B.2.naturality _

/-- The right fusion morphism is an isomorphism. -/
theorem isIso_fusionRight (B : Center C) (W : C) : IsIso (fusionRight K B W).f := by
  have h := isIso_fusionLeft K W B
  have : IsIso (fusionLeft K W B) := Center.isIso_of_f_isIso _
  have : IsIso (freeMap K (B.2.β W).hom) :=
    ⟨freeMap K (B.2.β W).inv, by rw [← freeMap_comp, Iso.hom_inv_id, freeMap_id],
      by rw [← freeMap_comp, Iso.inv_hom_id, freeMap_id]⟩
  have : IsIso (fusionRight K B W) := by
    rw [fusionRight_eq_conj]
    infer_instance
  exact (Center.forget C).map_isIso (fusionRight K B W)

/-- The left fusion operator of the central monad is invertible. -/
theorem isIso_comul_mu_left (V W : C) :
    IsIso (comul K V (K W).T ≫ (K V).T ◁ mu K W) := by
  have h := isIso_fusionLeft K V (K W).center
  rw [fusionLeft_eq] at h
  rw [← counit_center_f]
  exact h

/-- The right fusion operator of the central monad is invertible. -/
theorem isIso_comul_mu_right (V W : C) :
    IsIso (comul K (K V).T W ≫ mu K V ▷ (K W).T) := by
  have h := isIso_fusionRight K (K V).center W
  rw [fusionRight_eq] at h
  rw [← counit_center_f]
  exact h

end CentralMonad

end CategoryTheory
