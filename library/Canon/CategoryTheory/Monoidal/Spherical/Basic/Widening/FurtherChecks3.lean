import Canon.CategoryTheory.Monoidal.Spherical.Basic


noncomputable section

namespace CategoryTheory

open MonoidalCategory PivotalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C]

namespace PivotalCategory

theorem rightTrace_eq_unit_comp {A : C} (f : A ⟶ A) :
    rightTrace f = (η_ (ᘁ(ᘁA)) (ᘁA) ≫ (pivot A).inv ▷ (ᘁA)) ≫ f ▷ (ᘁA) ≫ ε_ (ᘁA) A := by
  simp only [rightTrace, MonoidalCategory.comp_whiskerRight, Category.assoc]

theorem rightTrace_eq_coevaluation_congrLeft {A : C} (f : A ⟶ A) :
    rightTrace f = (exactPairingCongrLeft (X := A) (Y := ᘁA) (pivot A)).coevaluation' ≫
      f ▷ (ᘁA) ≫ ε_ (ᘁA) A :=
  rightTrace_eq_unit_comp f

section Linear

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

omit [LeftRigidCategory C] [PivotalCategory C] in
theorem smul_eq_unit_action (c : k) {X Y : C} (f : X ⟶ Y) :
    c • f = (λ_ X).inv ≫ (c • 𝟙 (𝟙_ C)) ▷ X ≫ (λ_ X).hom ≫ f ∧
      c • f = (ρ_ X).inv ≫ X ◁ (c • 𝟙 (𝟙_ C)) ≫ (ρ_ X).hom ≫ f := by
  constructor
  · simp only [MonoidalLinear.smul_whiskerRight, MonoidalCategory.id_whiskerRight,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id_assoc]
  · simp only [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id_assoc]

end Linear

end PivotalCategory

end CategoryTheory
