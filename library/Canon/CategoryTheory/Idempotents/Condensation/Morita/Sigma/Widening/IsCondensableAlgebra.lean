import Canon.CategoryTheory.Idempotents.Condensation.Morita.Sigma
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

namespace CategoryTheory.CondensableWidening

open MonoidalCategory

/-- The field `𝔽₂`. -/
abbrev K := ZMod 2

/-- A morphism of `SingleObj K`, read as the scalar in `K` that it is. -/
abbrev val {A B : SingleObj K} (f : A ⟶ B) : K := f

/-- Every morphism of `SingleObj K` is `0` or `1`. -/
theorem hom_cases {A B : SingleObj K} (f : A ⟶ B) : f = (0 : K) ∨ f = (1 : K) := by
  have h : ∀ x : K, x = 0 ∨ x = 1 := by decide
  exact h f

/-- `SingleObj K` is preadditive: the hom group is the additive group of `K`. -/
scoped instance preadditive : Preadditive (SingleObj K) where
  homGroup _ _ := inferInstanceAs (AddCommGroup K)
  add_comp _ _ _ f f' g := mul_add (val g) (val f) (val f')
  comp_add _ _ _ f g g' := add_mul (val g) (val g') (val f)

/-- `SingleObj K` is `K`-linear: scalars act by multiplication. -/
scoped instance linear : Linear K (SingleObj K) where
  homModule _ _ := inferInstanceAs (Module K K)
  smul_comp _ _ _ r f g := mul_left_comm (val g) r (val f)
  comp_smul _ _ _ f r g := mul_assoc r (val g) (val f)

/-- The monoidal structure on `SingleObj K`: the tensor product of morphisms is the product. -/
scoped instance monoidal : MonoidalCategory (SingleObj K) where
  tensorObj _ _ := SingleObj.star K
  whiskerLeft _ _ _ f := val f
  whiskerRight f _ := val f
  tensorHom f g := val f * val g
  tensorUnit := SingleObj.star K
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  tensorHom_def f g := by
    change val f * val g = val g * val f
    exact mul_comm _ _
  id_tensorHom_id _ _ := one_mul (1 : K)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    change (val g₁ * val g₂) * (val f₁ * val f₂) = (val g₁ * val f₁) * (val g₂ * val f₂)
    exact mul_mul_mul_comm _ _ _ _
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := by
    change (1 : K) * (val f₁ * val f₂ * val f₃) = (val f₁ * (val f₂ * val f₃)) * 1
    rw [one_mul, mul_one, mul_assoc]
  leftUnitor_naturality f := by
    rw [Iso.refl_hom, Category.comp_id, Category.id_comp]
  rightUnitor_naturality f := by
    rw [Iso.refl_hom, Category.comp_id, Category.id_comp]
  pentagon _ _ _ _ := by
    simp only [Iso.refl_hom, Category.comp_id]
  triangle _ _ := by
    change (1 : K) * 1 = 1
    rw [mul_one]

/-- `SingleObj K` is left rigid: the one object is its own left dual, with coevaluation and
evaluation `1`. -/
scoped instance leftRigid : LeftRigidCategory (SingleObj K) where
  leftDual X :=
    { leftDual := X
      exact :=
        { coevaluation' := (1 : K)
          evaluation' := (1 : K)
          coevaluation_evaluation' := rfl
          evaluation_coevaluation' := rfl } }

/-- The pivotal structure on `SingleObj K`: `pivot X = 1`. -/
scoped instance pivotal : PivotalCategory (SingleObj K) where
  pivot _ :=
    { hom := (1 : K)
      inv := (1 : K)
      hom_inv_id := rfl
      inv_hom_id := rfl }
  pivot_naturality f := by
    rcases hom_cases f with rfl | rfl <;> rfl
  pivot_tensor _ _ := rfl

/-- The one object `⋆` as a monoid object: unit and multiplication `1`. -/
scoped instance monObj : MonObj (SingleObj.star K) where
  one := (1 : K)
  mul := (1 : K)
  one_mul := rfl
  mul_one := rfl
  mul_assoc := rfl

/-- The one object `⋆` as a comonoid object: counit and comultiplication `1`. -/
scoped instance comonObj : ComonObj (SingleObj.star K) where
  counit := (1 : K)
  comul := (1 : K)
  counit_comul := rfl
  comul_counit := rfl
  comul_assoc := rfl

/-- `SingleObj K` admits no `ℂ`-linear structure: in its hom group `1 + 1 = 0`, so
`1 = 2⁻¹ • (2 • 1) = 2⁻¹ • (1 + 1) = 0` in any `ℂ`-module structure on it, while `1 ≠ 0`. -/
theorem isEmpty_linear_complex : IsEmpty (Linear ℂ (SingleObj K)) :=
  ⟨fun L => by
    let := L
    let x : SingleObj.star K ⟶ SingleObj.star K := (1 : K)
    have h2 : (2 : ℂ) • x = 0 := by
      rw [two_smul]
      rfl
    have h : x = 0 :=
      calc x = ((2 : ℂ)⁻¹ * 2) • x := by rw [inv_mul_cancel₀ two_ne_zero, one_smul]
        _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • x) := mul_smul _ _ _
        _ = 0 := by rw [h2, smul_zero]
    exact absurd h.symm (zero_ne_one (α := K))⟩

/-- The probe for `IsCondensableAlgebra`. (1) In the one-object `𝔽₂`-linear left rigid pivotal
category `SingleObj (ZMod 2)` of scalars, the object `⋆` with every structure map `1` is a
condensable algebra over `ZMod 2`. (2) At the same category the source's assumption fails: a
unitary category is `ℂ`-linear, and this one admits no `ℂ`-linear structure. Degenerate: the
algebra is the unit object with its trivial structure. -/
theorem isCondensableAlgebra_wider :
    IsCondensableAlgebra (ZMod 2) (SingleObj.star (ZMod 2)) ∧
      IsEmpty (Linear ℂ (SingleObj (ZMod 2))) :=
  ⟨{ frobenius_right := rfl
     frobenius_left := rfl
     comul_mul := rfl
     isIso_one_counit := ⟨⟨(1 : K), rfl, rfl⟩⟩
     connected := Module.finrank_self K
     symmetric := rfl },
    isEmpty_linear_complex⟩

end CategoryTheory.CondensableWidening
