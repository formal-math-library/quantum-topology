import Canon.CategoryTheory.Monoidal.Fusion.ColoredGraph
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section

open CategoryTheory MonoidalCategory

namespace WideningProbe.TwistedFunctorNotFusion

def OnePoint (_A : Type) : Type := Unit

variable (A : Type) [CommRing A]

instance : Category (OnePoint A) where
  Hom _ _ := A
  id _ := (1 : A)
  comp f g := (f * g : A)
  id_comp f := one_mul (M := A) f
  comp_id f := mul_one (M := A) f
  assoc f g h := mul_assoc (G := A) f g h

instance : MonoidalCategory (OnePoint A) where
  tensorObj _ _ := ()
  whiskerLeft := fun _ {_ _} f => f
  whiskerRight := fun {_ _} f _ => f
  tensorHom := fun {_ _ _ _} f g => (f * g : A)
  tensorUnit := ()
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := mul_one (1 : A)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    show (f₁ * f₂ : A) * (g₁ * g₂) = (f₁ * g₁) * (f₂ * g₂)
    ring
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := by
    show (f₁ * f₂ * f₃ : A) * 1 = 1 * (f₁ * (f₂ * f₃))
    ring
  leftUnitor_naturality f := by
    show (f : A) * 1 = 1 * f
    ring
  rightUnitor_naturality f := by
    show (f : A) * 1 = 1 * f
    ring
  pentagon _ _ _ _ := by
    show (1 : A) * (1 * 1) = 1 * 1
    ring
  triangle _ _ := by
    show (1 : A) * 1 = 1
    ring

instance : Preadditive (OnePoint A) where
  homGroup _ _ := inferInstanceAs (AddCommGroup A)
  add_comp _ _ _ f f' g := add_mul (R := A) f f' g
  comp_add _ _ _ f g g' := mul_add (R := A) f g g'

variable (k : Type) [Field k] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]

instance : Linear k (OnePoint A) where
  homModule _ _ := inferInstanceAs (Module k A)
  smul_comp _ _ _ r f g := smul_mul_assoc (β := A) r f g
  comp_smul _ _ _ f r g := mul_smul_comm (α := k) (β := A) r f g

def noObjects : Fin 0 → OnePoint (ℚ × ℚ) := fun i => i.elim0

theorem finrank_twistedMultiplicityFunctor :
    Module.finrank ℚ
      ((twistedMultiplicityFunctor ℚ (𝟙_ (Center (OnePoint (ℚ × ℚ)))) 0).obj noObjects) = 2 := by
  show Module.finrank ℚ (ℚ × ℚ) = 2
  rw [Module.finrank_prod, Module.finrank_self]

theorem finrank_end_unit_ne_one :
    Module.finrank ℚ (𝟙_ (OnePoint (ℚ × ℚ)) ⟶ 𝟙_ (OnePoint (ℚ × ℚ))) ≠ 1 := by
  show Module.finrank ℚ (ℚ × ℚ) ≠ 1
  rw [Module.finrank_prod, Module.finrank_self]
  norm_num

theorem finrank_end_unit_rat :
    Module.finrank ℚ (𝟙_ (OnePoint ℚ) ⟶ 𝟙_ (OnePoint ℚ)) = 1 := by
  show Module.finrank ℚ ℚ = 1
  rw [Module.finrank_self]

end WideningProbe.TwistedFunctorNotFusion
