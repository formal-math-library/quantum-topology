import Canon.Lemmas.CategoryTheory.Monoidal.Curl
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Curls that are scalars

If a crossing changes the minimum of a self-dual object by an invertible factor, it changes the
maximum by the same factor.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Curl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C} [ExactPairing X X]

/-- Two endomorphisms that change the minimum in the same way are equal. -/
theorem ext_coevaluation {f g : X ⟶ X} (h : η_ X X ≫ f ▷ X = η_ X X ≫ g ▷ X) : f = g := by
  have e : ∀ k : X ⟶ X, k =
      𝟙 _ ⊗≫ (η_ X X ≫ k ▷ X) ▷ X ⊗≫ X ◁ ε_ X X ⊗≫ 𝟙 _ := fun k => by
    symm
    calc _ = 𝟙 _ ⊗≫ η_ X X ▷ X ⊗≫ (k ▷ (X ⊗ X) ≫ X ◁ ε_ X X) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (η_ X X ▷ X ⊗≫ X ◁ ε_ X X) ⊗≫ k ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
          monoidal
      _ = _ := by
          rw [ExactPairing.evaluation_coevaluation'']
          monoidal
  rw [e f, e g, h]

/-- **The factor of a curl** is the same at the maximum as at the minimum. -/
theorem braiding_evaluation_eq_smul {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] {c : k} (hc : c ≠ 0)
    (h : η_ X X ≫ (β_ X X).hom = c • η_ X X) : (β_ X X).hom ≫ ε_ X X = c • ε_ X X := by
  have h' : η_ X X ≫ (β_ X X).inv = c⁻¹ • η_ X X := by
    rw [Iso.comp_inv_eq, Linear.smul_comp, h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have e : curlLeft X = c⁻¹ • 𝟙 X := ext_coevaluation (by
    rw [coevaluation_curlLeft, h', MonoidalLinear.smul_whiskerRight, id_whiskerRight,
      Linear.comp_smul, Category.comp_id])
  have h'' := curlLeft_whiskerRight_evaluation (X := X)
  rw [e, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Category.id_comp,
    Iso.eq_inv_comp, Linear.comp_smul] at h''
  exact (inv_smul_eq_iff₀ hc).1 h''

end CategoryTheory.Curl
