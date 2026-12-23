import Canon.CategoryTheory.Monoidal.AlgebraObject.CoendCrossing
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# First properties of the crossing morphisms of the coend algebra

The linked and nested braids of four strands agree with the braiding in a symmetric category, so
there both crossings are the braiding of `F ⊗ F`. The inverse of a crossing has the inverse braids
as legs, and the unit of the coend algebra passes through both crossings.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory.BraidedCategory

section Braided

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The braiding of two tensor products crosses the four strands pairwise: `b` over `c`, then
`a` over `c` and `b` over `d`, then `a` over `d`. -/
theorem braiding_tensor_tensor (a b c d : C) :
    (β_ (a ⊗ b) (c ⊗ d)).hom =
      tensorμ a b c d ≫ ((β_ a c).hom ⊗ₘ (β_ b d).hom) ≫ tensorμ c a d b := by
  simp only [braiding_tensor_right_hom, braiding_tensor_left_hom, tensorμ, tensorHom_def,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  monoidal

namespace CoendAlgebra

variable (A : CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- The linked crossing restricts along the legs to the linked braid. -/
theorem ι_linkedCrossing_hom (V W : C) [HasRightDual V] [HasRightDual W] :
    (A.ι W ⊗ₘ A.ι V) ≫ A.linkedCrossing.hom =
      (linkedBraid (Wᘁ) W (Vᘁ) V).hom ≫ (A.ι V ⊗ₘ A.ι W) :=
  A.ι_descBraid _ isNaturalBraid_linkedBraid W V

/-- The inverse of the linked crossing restricts along the legs to the inverse linked braid. -/
theorem ι_linkedCrossing_inv (V W : C) [HasRightDual V] [HasRightDual W] :
    (A.ι V ⊗ₘ A.ι W) ≫ A.linkedCrossing.inv =
      (linkedBraid (Wᘁ) W (Vᘁ) V).inv ≫ (A.ι W ⊗ₘ A.ι V) :=
  A.ι_descBraid _ isNaturalBraid_linkedBraid.inv V W

/-- An automorphism of `F ⊗ F` with the linked braids as legs is the linked crossing. -/
theorem eq_linkedCrossing (L : A.X ⊗ A.X ≅ A.X ⊗ A.X)
    (hL : ∀ (V W : C) [HasRightDual V] [HasRightDual W], (A.ι W ⊗ₘ A.ι V) ≫ L.hom =
      (linkedBraid (Wᘁ) W (Vᘁ) V).hom ≫ (A.ι V ⊗ₘ A.ι W)) : L = A.linkedCrossing :=
  Iso.ext (A.tensor_hom_ext fun V W _ _ => (hL V W).trans (A.ι_linkedCrossing_hom V W).symm)

/-- The nested crossing restricts along the legs to the nested braid. -/
theorem ι_nestedCrossing_hom (V W : C) [HasRightDual V] [HasRightDual W] :
    (A.ι W ⊗ₘ A.ι V) ≫ A.nestedCrossing.hom =
      (nestedBraid (Wᘁ) W (Vᘁ) V).hom ≫ (A.ι V ⊗ₘ A.ι W) :=
  A.ι_descBraid _ isNaturalBraid_nestedBraid W V

/-- The inverse of the nested crossing restricts along the legs to the inverse nested braid. -/
theorem ι_nestedCrossing_inv (V W : C) [HasRightDual V] [HasRightDual W] :
    (A.ι V ⊗ₘ A.ι W) ≫ A.nestedCrossing.inv =
      (nestedBraid (Wᘁ) W (Vᘁ) V).inv ≫ (A.ι W ⊗ₘ A.ι V) :=
  A.ι_descBraid _ isNaturalBraid_nestedBraid.inv V W

/-- An automorphism of `F ⊗ F` with the nested braids as legs is the nested crossing. -/
theorem eq_nestedCrossing (N : A.X ⊗ A.X ≅ A.X ⊗ A.X)
    (hN : ∀ (V W : C) [HasRightDual V] [HasRightDual W], (A.ι W ⊗ₘ A.ι V) ≫ N.hom =
      (nestedBraid (Wᘁ) W (Vᘁ) V).hom ≫ (A.ι V ⊗ₘ A.ι W)) : N = A.nestedCrossing :=
  Iso.ext (A.tensor_hom_ext fun V W _ _ => (hN V W).trans (A.ι_nestedCrossing_hom V W).symm)

/-- The unit `ι_𝟙 ∘ λ⁻¹` of the coend algebra passes the linked crossing on both sides. -/
theorem linkedCrossing_unit :
    (A.one ▷ A.X) ≫ A.linkedCrossing.hom = (λ_ A.X).hom ≫ (ρ_ A.X).inv ≫ (A.X ◁ A.one) ∧
      (A.X ◁ A.one) ≫ A.linkedCrossing.hom = (ρ_ A.X).hom ≫ (λ_ A.X).inv ≫ (A.one ▷ A.X) := by
  have eLeft : ∀ (V : C) [HasRightDual V],
      A.ι V ≫ (λ_ A.X).inv ≫ ((λ_ (𝟙_ C)).inv ≫ A.ι (𝟙_ C)) ▷ A.X =
        (λ_ _).inv ≫ ((λ_ (𝟙_ C)).inv ▷ ((Vᘁ : C) ⊗ V)) ≫ (A.ι (𝟙_ C) ⊗ₘ A.ι V) := by
    intro V _
    rw [leftUnitor_inv_naturality_assoc, comp_whiskerRight, whisker_exchange_assoc,
      whisker_exchange, MonoidalCategory.tensorHom_def]
  have eRight : ∀ (V : C) [HasRightDual V],
      A.ι V ≫ (ρ_ A.X).inv ≫ A.X ◁ ((λ_ (𝟙_ C)).inv ≫ A.ι (𝟙_ C)) =
        (ρ_ _).inv ≫ (((Vᘁ : C) ⊗ V) ◁ (λ_ (𝟙_ C)).inv) ≫ (A.ι V ⊗ₘ A.ι (𝟙_ C)) := by
    intro V _
    rw [rightUnitor_inv_naturality_assoc, whiskerLeft_comp, ← whisker_exchange_assoc,
      MonoidalCategory.tensorHom_def]
  refine ⟨?_, ?_⟩
  · rw [← cancel_epi (λ_ A.X).inv]
    refine A.hom_ext (fun V _ => ?_)
    rw [A.one_eq, reassoc_of% eLeft V, Iso.inv_hom_id_assoc, eRight V, A.ι_linkedCrossing_hom V (𝟙_ C)]
    simp only [← Category.assoc]
    congr 1
    simp only [Category.assoc]
    show (λ_ _).inv ≫ ((λ_ (𝟙_ C)).inv ▷ ((Vᘁ : C) ⊗ V)) ≫ tensorμ (𝟙_ C) (𝟙_ C) Vᘁ V ≫
        ((β_ (𝟙_ C) Vᘁ).hom ⊗ₘ (β_ (𝟙_ C) V).hom) ≫ tensorδ Vᘁ V (𝟙_ C) (𝟙_ C) =
      (ρ_ _).inv ≫ (((Vᘁ : C) ⊗ V) ◁ (λ_ (𝟙_ C)).inv)
    simp only [tensorμ, tensorδ, braiding_tensorUnit_left, braiding_inv_tensorUnit_right,
      MonoidalCategory.tensorHom_def]
    monoidal
  · rw [← cancel_epi (ρ_ A.X).inv]
    refine A.hom_ext (fun V _ => ?_)
    rw [A.one_eq, reassoc_of% eRight V, Iso.inv_hom_id_assoc, eLeft V, A.ι_linkedCrossing_hom (𝟙_ C) V]
    simp only [← Category.assoc]
    congr 1
    simp only [Category.assoc]
    show (ρ_ _).inv ≫ (((Vᘁ : C) ⊗ V) ◁ (λ_ (𝟙_ C)).inv) ≫ tensorμ Vᘁ V (𝟙_ C) (𝟙_ C) ≫
        ((β_ Vᘁ (𝟙_ C)).hom ⊗ₘ (β_ V (𝟙_ C)).hom) ≫ tensorδ (𝟙_ C) (𝟙_ C) Vᘁ V =
      (λ_ _).inv ≫ ((λ_ (𝟙_ C)).inv ▷ ((Vᘁ : C) ⊗ V))
    simp only [tensorμ, tensorδ, braiding_tensorUnit_right, braiding_inv_tensorUnit_left,
      MonoidalCategory.tensorHom_def]
    monoidal

/-- The unit `ι_𝟙 ∘ λ⁻¹` of the coend algebra passes the nested crossing on both sides. -/
theorem nestedCrossing_unit :
    (A.one ▷ A.X) ≫ A.nestedCrossing.hom = (λ_ A.X).hom ≫ (ρ_ A.X).inv ≫ (A.X ◁ A.one) ∧
      (A.X ◁ A.one) ≫ A.nestedCrossing.hom = (ρ_ A.X).hom ≫ (λ_ A.X).inv ≫ (A.one ▷ A.X) := by
  have eLeft : ∀ (V : C) [HasRightDual V],
      A.ι V ≫ (λ_ A.X).inv ≫ ((λ_ (𝟙_ C)).inv ≫ A.ι (𝟙_ C)) ▷ A.X =
        (λ_ _).inv ≫ ((λ_ (𝟙_ C)).inv ▷ ((Vᘁ : C) ⊗ V)) ≫ (A.ι (𝟙_ C) ⊗ₘ A.ι V) := by
    intro V _
    rw [leftUnitor_inv_naturality_assoc, comp_whiskerRight, whisker_exchange_assoc,
      whisker_exchange, MonoidalCategory.tensorHom_def]
  have eRight : ∀ (V : C) [HasRightDual V],
      A.ι V ≫ (ρ_ A.X).inv ≫ A.X ◁ ((λ_ (𝟙_ C)).inv ≫ A.ι (𝟙_ C)) =
        (ρ_ _).inv ≫ (((Vᘁ : C) ⊗ V) ◁ (λ_ (𝟙_ C)).inv) ≫ (A.ι V ⊗ₘ A.ι (𝟙_ C)) := by
    intro V _
    rw [rightUnitor_inv_naturality_assoc, whiskerLeft_comp, ← whisker_exchange_assoc,
      MonoidalCategory.tensorHom_def]
  refine ⟨?_, ?_⟩
  · rw [← cancel_epi (λ_ A.X).inv]
    refine A.hom_ext (fun V _ => ?_)
    rw [A.one_eq, reassoc_of% eLeft V, Iso.inv_hom_id_assoc, eRight V, A.ι_nestedCrossing_hom V (𝟙_ C)]
    simp only [← Category.assoc]
    congr 1
    simp only [Category.assoc]
    show (λ_ _).inv ≫ ((λ_ (𝟙_ C)).inv ▷ ((Vᘁ : C) ⊗ V)) ≫
        (α_ (𝟙_ C ⊗ 𝟙_ C) Vᘁ V).inv ≫ (β_ (𝟙_ C ⊗ 𝟙_ C) Vᘁ).hom ▷ V ≫
          (α_ Vᘁ (𝟙_ C ⊗ 𝟙_ C) V).hom ≫ Vᘁ ◁ (β_ V (𝟙_ C ⊗ 𝟙_ C)).inv ≫
            (α_ Vᘁ V (𝟙_ C ⊗ 𝟙_ C)).inv =
      (ρ_ _).inv ≫ (((Vᘁ : C) ⊗ V) ◁ (λ_ (𝟙_ C)).inv)
    simp only [BraidedCategory.braiding_tensor_left_hom,
      BraidedCategory.braiding_tensor_right_inv, braiding_tensorUnit_left,
      braiding_inv_tensorUnit_right, comp_whiskerRight, whiskerLeft_comp]
    monoidal
  · rw [← cancel_epi (ρ_ A.X).inv]
    refine A.hom_ext (fun V _ => ?_)
    rw [A.one_eq, reassoc_of% eRight V, Iso.inv_hom_id_assoc, eLeft V, A.ι_nestedCrossing_hom (𝟙_ C) V]
    simp only [← Category.assoc]
    congr 1
    simp only [Category.assoc]
    show (ρ_ _).inv ≫ (((Vᘁ : C) ⊗ V) ◁ (λ_ (𝟙_ C)).inv) ≫
        (α_ ((Vᘁ : C) ⊗ V) (𝟙_ C) (𝟙_ C)).inv ≫ (β_ ((Vᘁ : C) ⊗ V) (𝟙_ C)).hom ▷ 𝟙_ C ≫
          (α_ (𝟙_ C) ((Vᘁ : C) ⊗ V) (𝟙_ C)).hom ≫ 𝟙_ C ◁ (β_ (𝟙_ C) ((Vᘁ : C) ⊗ V)).inv ≫
            (α_ (𝟙_ C) (𝟙_ C) ((Vᘁ : C) ⊗ V)).inv =
      (λ_ _).inv ≫ ((λ_ (𝟙_ C)).inv ▷ ((Vᘁ : C) ⊗ V))
    simp only [braiding_tensorUnit_right, braiding_inv_tensorUnit_left, comp_whiskerRight,
      whiskerLeft_comp]
    monoidal

end CoendAlgebra

end Braided

section Symmetric

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]

/-- In a symmetric category the linked braid is the braiding of `a ⊗ b` with `c ⊗ d`. -/
theorem linkedBraid_hom_of_symmetric (a b c d : C) :
    (linkedBraid a b c d).hom = (β_ (a ⊗ b) (c ⊗ d)).hom := by
  have h : tensorδ c d a b = tensorμ c a d b := by
    simp only [tensorδ, tensorμ, ← SymmetricCategory.braiding_swap_eq_inv_braiding]
  rw [braiding_tensor_tensor, ← h]
  rfl

/-- In a symmetric category the nested braid is the braiding of `a ⊗ b` with `c ⊗ d`. -/
theorem nestedBraid_hom_of_symmetric (a b c d : C) :
    (nestedBraid a b c d).hom = (β_ (a ⊗ b) (c ⊗ d)).hom := by
  simp only [nestedBraid, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    braiding_tensor_right_hom (a ⊗ b) c d, ← SymmetricCategory.braiding_swap_eq_inv_braiding]

namespace CoendAlgebra

variable (A : CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- In a symmetric category the linked crossing is the braiding of `F ⊗ F`. -/
theorem linkedCrossing_eq_braiding : A.linkedCrossing = β_ A.X A.X :=
  (A.eq_linkedCrossing _ fun V W _ _ => by
    rw [linkedBraid_hom_of_symmetric, braiding_naturality]).symm

/-- In a symmetric category the nested crossing is the braiding of `F ⊗ F`. -/
theorem nestedCrossing_eq_braiding : A.nestedCrossing = β_ A.X A.X :=
  (A.eq_nestedCrossing _ fun V W _ _ => by
    rw [nestedBraid_hom_of_symmetric, braiding_naturality]).symm

end CoendAlgebra

end Symmetric

end CategoryTheory.BraidedCategory
