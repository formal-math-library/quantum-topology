import Canon.Lemmas.CoendAlgebra.OfUniversal

/-!
# The laws of a coend algebra follow from its product

The unit laws and the associativity of a coend algebra are fields of
`CategoryTheory.BraidedCategory.CoendAlgebra`.  Where tensoring with each object is a left adjoint,
as in the presentable categories of the source, they follow from the other fields: the product is
fixed by its values on the coend maps.

## Main results

* `Checks.CoendAlgebraLaws.laws`: the three laws.
-/

open CategoryTheory MonoidalCategory BraidedCategory

namespace Checks.CoendAlgebraLaws

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- **The laws of a coend algebra**, the two of the unit and associativity, hold for every product
with the right values on the coend maps, if tensoring with each object is a left adjoint. -/
theorem laws [∀ Y : C, (tensorLeft Y).IsLeftAdjoint] {X : C}
    (ι : ∀ (V : C) [HasRightDual V], Vᘁ ⊗ V ⟶ X)
    (huniv : ∀ (M : C) (g : ∀ (V : C) [HasRightDual V], Vᘁ ⊗ V ⟶ M),
      (∀ (V W : C) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
        rightAdjointMate f ▷ V ≫ g V = Wᘁ ◁ f ≫ g W) →
      ∃! h : X ⟶ M, ∀ (V : C) [HasRightDual V], ι V ≫ h = g V)
    (hdin : ∀ (V W : C) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
      rightAdjointMate f ▷ V ≫ ι V = Wᘁ ◁ f ≫ ι W)
    {m : X ⊗ X ⟶ X}
    (hm : ∀ (V W : C) [HasRightDual V] [HasRightDual W], (ι V ⊗ₘ ι W) ≫ m =
      coendBraid Vᘁ V Wᘁ W ≫ @ι (V ⊗ W) hasRightDualTensor)
    {u : 𝟙_ C ⟶ X} (hu : u = (λ_ (𝟙_ C)).inv ≫ ι (𝟙_ C)) :
    u ▷ X ≫ m = (λ_ X).hom ∧ X ◁ u ≫ m = (ρ_ X).hom ∧
      m ▷ X ≫ m = (α_ X X X).hom ≫ X ◁ m ≫ m := by
  obtain ⟨A⟩ := CoendAlgebra.nonempty_of_universal ι huniv hdin
  obtain ⟨a, ha, -⟩ := A.universal X (fun V _ => ι V) hdin
  obtain ⟨b, hb, -⟩ := huniv A.X (fun V _ => A.ι V) A.dinatural
  have hba : b ≫ a = 𝟙 X := (huniv X (fun V _ => ι V) hdin).unique
    (fun V _ => by rw [← Category.assoc, hb, ha]) fun V _ => Category.comp_id _
  have hm' : m = (b ⊗ₘ b) ≫ A.mul ≫ a := tensor_ext_of_universal ι huniv hdin fun V W _ _ => by
    rw [hm, tensorHom_comp_tensorHom_assoc, hb, hb, reassoc_of% (A.mul_ι V W)]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (coendBraid (Vᘁ : C) V (Wᘁ : C) W ≫ ·) (@ha (V ⊗ W) hasRightDualTensor).symm
  have hab : a ≫ b = 𝟙 A.X := (A.universal A.X (fun V _ => A.ι V) A.dinatural).unique
    (fun V _ => by rw [← Category.assoc, ha, hb]) fun V _ => Category.comp_id _
  have hub : u ≫ b = A.one := by rw [hu, Category.assoc, hb, A.one_eq]
  refine ⟨?_, ?_, ?_⟩
  · have h : u ▷ X ≫ (b ⊗ₘ b) = 𝟙_ C ◁ b ≫ A.one ▷ A.X := by
      rw [whiskerRight_comp_tensorHom, hub, tensorHom_def']
    rw [hm', reassoc_of% h, reassoc_of% A.one_mul, leftUnitor_naturality_assoc, hba,
      Category.comp_id]
  · have h : X ◁ u ≫ (b ⊗ₘ b) = b ▷ 𝟙_ C ≫ A.X ◁ A.one := by
      rw [whiskerLeft_comp_tensorHom, hub, tensorHom_def]
    rw [hm', reassoc_of% h, reassoc_of% A.mul_one, rightUnitor_naturality_assoc, hba,
      Category.comp_id]
  · have h₁ : m ▷ X ≫ (b ⊗ₘ b) = ((b ⊗ₘ b) ⊗ₘ b) ≫ A.mul ▷ A.X := by
      rw [whiskerRight_comp_tensorHom, tensorHom_comp_whiskerRight, hm', Category.assoc,
        Category.assoc, hab, Category.comp_id]
    have h₂ : X ◁ m ≫ (b ⊗ₘ b) = (b ⊗ₘ (b ⊗ₘ b)) ≫ A.X ◁ A.mul := by
      rw [whiskerLeft_comp_tensorHom, tensorHom_comp_whiskerLeft, hm', Category.assoc,
        Category.assoc, hab, Category.comp_id]
    calc m ▷ X ≫ m = (m ▷ X ≫ (b ⊗ₘ b)) ≫ A.mul ≫ a := by
          rw [Category.assoc]; exact congrArg _ hm'
      _ = ((b ⊗ₘ b) ⊗ₘ b) ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ A.mul ≫ A.mul ≫ a := by
          rw [h₁, Category.assoc, reassoc_of% A.mul_assoc]
      _ = (α_ X X X).hom ≫ (X ◁ m ≫ (b ⊗ₘ b)) ≫ A.mul ≫ a := by
          rw [h₂, associator_naturality_assoc, Category.assoc]
      _ = _ := by rw [Category.assoc]; exact congrArg (fun t => _ ≫ _ ≫ t) hm'.symm

end Checks.CoendAlgebraLaws
