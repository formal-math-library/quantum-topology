import Canon.CategoryTheory.Monoidal.Spherical.Basic


namespace CategoryTheory

open MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C]

namespace PivotalCategory

theorem rightTrace_eq_printed {A : C} (f : A ⟶ A) :
    rightTrace f =
      (η_ (ᘁ(ᘁA)) (ᘁA) ≫ (pivot A).inv ▷ ᘁA) ≫ (f ⊗ₘ 𝟙 (ᘁA)) ≫ ε_ (ᘁA) A := by
  simp only [rightTrace, tensorHom_id, comp_whiskerRight, Category.assoc]

theorem rightTrace_eq_printed_of_pivot_eq_eqToIso {A : C} (h : A = ᘁ(ᘁA))
    (hi : pivot A = eqToIso h) (f : A ⟶ A) :
    rightTrace f =
      (η_ (ᘁ(ᘁA)) (ᘁA) ≫ eqToHom (congrArg (· ⊗ ᘁA) h.symm)) ≫ (f ⊗ₘ 𝟙 (ᘁA)) ≫
        ε_ (ᘁA) A := by
  rw [rightTrace_eq_printed, hi, eqToIso.inv, eqToHom_whiskerRight]

theorem leftTrace_eq_printed {A : C} (f : A ⟶ A) :
    leftTrace f = η_ (ᘁA) A ≫ (𝟙 (ᘁA) ⊗ₘ f) ≫ ((ᘁA) ◁ (pivot A).hom ≫ ε_ (ᘁ(ᘁA)) (ᘁA)) := by
  simp only [leftTrace, id_tensorHom, whiskerLeft_comp, Category.assoc]

theorem leftTrace_eq_printed_of_pivot_eq_eqToIso {A : C} (h : A = ᘁ(ᘁA))
    (hi : pivot A = eqToIso h) (f : A ⟶ A) :
    leftTrace f =
      η_ (ᘁA) A ≫ (𝟙 (ᘁA) ⊗ₘ f) ≫
        (eqToHom (congrArg ((ᘁA) ⊗ ·) h) ≫ ε_ (ᘁ(ᘁA)) (ᘁA)) := by
  rw [leftTrace_eq_printed, hi, eqToIso.hom, whiskerLeft_eqToHom]

theorem mugerTrL_eq_rightTrace_and_mugerTrR_eq_leftTrace {A : C} (h : A = ᘁ(ᘁA))
    (hi : pivot A = eqToIso h) (s : A ⟶ A) :
    (η_ (ᘁ(ᘁA)) (ᘁA) ≫ eqToHom (congrArg (· ⊗ ᘁA) h.symm)) ≫ (s ⊗ₘ 𝟙 (ᘁA)) ≫
        ε_ (ᘁA) A = rightTrace s ∧
      η_ (ᘁA) A ≫ (𝟙 (ᘁA) ⊗ₘ s) ≫ (eqToHom (congrArg ((ᘁA) ⊗ ·) h) ≫ ε_ (ᘁ(ᘁA)) (ᘁA)) =
        leftTrace s :=
  ⟨(rightTrace_eq_printed_of_pivot_eq_eqToIso h hi s).symm,
    (leftTrace_eq_printed_of_pivot_eq_eqToIso h hi s).symm⟩

end PivotalCategory

end CategoryTheory
