/-
Scalars of endomorphisms in the two parts of the library.
-/
import Canon.Bridge.Proofs.TensorCat.Pivotal
import Canon.TensorCat.Scalar

/-!
# Scalars of endomorphisms in the two parts of the library

The scalar of an endomorphism of an object with scalar endomorphisms is the same in both parts of the library.
-/

universe w v u

namespace ReshetikhinTuraev

open CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] (k : Type w) [Field k] [Linear k C]

/-- The two scalars of an endomorphism of an object with scalar endomorphisms are equal. -/
theorem endScalar_eq_other {X : C} [Canon.HasScalarEnd_o k X] (f : X ⟶ X) :
    TensorCat.endScalar k f = Canon.endScalar k f := by
  have h : ∃! a : k, a • 𝟙 X = f :=
    ⟨Canon.endScalar k f, Canon.endScalar_smul_id f,
      fun a ha => (Canon.endScalar_eq_iff.2 ha.symm).symm⟩
  rw [TensorCat.endScalar, dif_pos h]
  exact (Canon.endScalar_eq_iff.2 h.choose_spec.1.symm).symm

end ReshetikhinTuraev
