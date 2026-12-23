import Canon.CategoryTheory.Idempotents.Condensation.Morita.Sigma
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Data.Complex.Basic


namespace CategoryTheory.SigmaWidening

open MonoidalCategory Bicategory

section SigmaCommGroup

variable (G : Type) [CommGroup G]

scoped instance singleObjMonoidal : MonoidalCategory (SingleObj G) where
  tensorObj _ _ := SingleObj.star G
  whiskerLeft _ _ _ f := (f : G)
  whiskerRight f _ := (f : G)
  tensorHom f g := ((f : G) * (g : G) : G)
  tensorUnit := SingleObj.star G
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  tensorHom_def f g := by
    change (f : G) * g = g * f
    exact mul_comm _ _
  id_tensorHom_id _ _ := one_mul (1 : G)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    change ((g₁ : G) * g₂) * ((f₁ : G) * f₂) = ((g₁ : G) * f₁) * ((g₂ : G) * f₂)
    exact mul_mul_mul_comm _ _ _ _
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := by
    change (1 : G) * ((f₁ : G) * f₂ * f₃) = ((f₁ : G) * (f₂ * f₃)) * 1
    rw [one_mul, mul_one, mul_assoc]
  leftUnitor_naturality f := by
    rw [Iso.refl_hom, Category.comp_id, Category.id_comp]
  rightUnitor_naturality f := by
    rw [Iso.refl_hom, Category.comp_id, Category.id_comp]
  pentagon _ _ _ _ := by
    simp only [Iso.refl_hom, Category.comp_id]
  triangle _ _ := by
    change (1 : G) * 1 = 1
    rw [mul_one]

scoped instance singleObjIdemComplete : IsIdempotentComplete (SingleObj G) :=
  ⟨fun X p hp => ⟨X, 𝟙 X, 𝟙 X, Category.id_comp _,
    (Category.id_comp _).trans (mul_eq_left.1 (show (p : G) * p = p from hp)).symm⟩⟩

abbrev SigmaG := MonoidalSingleObj (SingleObj G)

def unitCondensation (X : SigmaG G) : Bicategory.Condensation X X where
  f := 𝟙_ (SingleObj G)
  g := 𝟙_ (SingleObj G)
  retract := ⟨(1 : G), (1 : G), one_mul (1 : G)⟩

theorem unitCondensation_mul (X : SigmaG G) : (unitCondensation G X).mul = (1 : G) := by
  change ((1 : G) * 1 * 1 * 1 : G) = 1
  rw [one_mul, one_mul, one_mul]

theorem unitCondensation_comul (X : SigmaG G) : (unitCondensation G X).comul = (1 : G) := by
  change ((1 : G) * 1 * 1 * 1 : G) = 1
  rw [one_mul, one_mul, one_mul]

theorem comul_eq_inv {X : SigmaG G} {e : X ⟶ X} (P : CondensationMonad e) :
    (P.comul : G) = (P.mul : G)⁻¹ :=
  eq_inv_of_mul_eq_one_right P.comul_mul

scoped instance isKaroubiComplete : IsKaroubiComplete (SigmaG G) where
  factors {X} {e} P := by
    refine ⟨X, unitCondensation G X, ⟨((P.mul : G)⁻¹ : G), (P.mul : G), ?_, ?_⟩, ?_, ?_⟩
    · exact mul_inv_cancel (P.mul : G)
    · exact inv_mul_cancel (P.mul : G)
    · change ((P.mul : G)⁻¹ : G) * (unitCondensation G X).mul =
        (P.mul : G) * ((P.mul : G)⁻¹ * (P.mul : G)⁻¹)
      rw [unitCondensation_mul, mul_one, ← mul_assoc, mul_inv_cancel, one_mul]
    · change ((P.mul : G)⁻¹ * (P.mul : G)⁻¹ : G) * (unitCondensation G X).comul =
        (P.comul : G) * (P.mul : G)⁻¹
      rw [unitCondensation_comul, mul_one, comul_eq_inv]
  homIdempotentComplete _ _ := singleObjIdemComplete G

@[instance_reducible]
noncomputable def loopMonoidal :
    (MonoidalSingleObj.endMonoidalStarFunctorEquivalence (SingleObj G)).functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _ }

noncomputable def sigmaG : SigmaConstruction (SingleObj G) where
  carrier := SigmaG G
  star := MonoidalSingleObj.star (SingleObj G)
  loopEquiv := MonoidalSingleObj.endMonoidalStarFunctorEquivalence (SingleObj G)
  monoidal := loopMonoidal G
  condensate X := ⟨unitCondensation G X⟩

end SigmaCommGroup

theorem isEmpty_preadditive_singleObj_units : IsEmpty (Preadditive (SingleObj ℤˣ)) :=
  ⟨fun P => by
    let := P
    let m : SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ := (-1 : ℤˣ)
    have h : (0 : SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ) ≫ m = 0 := Limits.zero_comp
    rw [SingleObj.comp_as_mul] at h
    have h1 : ((-1 : ℤˣ) : ℤ) = ((1 : ℤˣ) : ℤ) := congrArg Units.val (mul_eq_right.1 h)
    rw [Units.val_neg, Units.val_one] at h1
    omega⟩

theorem sigmaConstruction_wider :
    Nonempty (SigmaConstruction.{0, 0, 0, 0, 0} (SingleObj ℤˣ)) ∧
      IsEmpty (Preadditive (SingleObj ℤˣ)) ∧
      ∀ _ : Preadditive (SingleObj ℤˣ), IsEmpty (Linear ℂ (SingleObj ℤˣ)) :=
  ⟨⟨sigmaG ℤˣ⟩, isEmpty_preadditive_singleObj_units,
    fun P => (isEmpty_preadditive_singleObj_units.false P).elim⟩

end CategoryTheory.SigmaWidening
