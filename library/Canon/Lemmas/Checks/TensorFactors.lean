/-
The factors of a tensor product of p-DG algebras.
-/
import Canon.Algebra.PDG.Restrict
import Canon.Algebra.PDG.Tensor
import Mathlib.RingTheory.Flat.Basic

/-!
# The factors of a tensor product of p-DG algebras

Both factors of the tensor product `PDG.Alg.tensor` are p-DG subalgebras of it, through `a ↦ a ⊗ 1`
and `b ↦ 1 ⊗ b`, and its differential is the only one for which they are: the only linear map with
the Leibniz rule that extends the differentials of both factors.
-/

open scoped TensorProduct

namespace Checks.TensorFactors

open PDG

universe u

section

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} (A B : Alg k p δ)

omit [Fact p.Prime] [CharP k p] in
/-- The differential of a p-DG algebra sends the unit to zero. -/
theorem d_one : A.d 1 = 0 := by
  simpa using A.isPDGAlgebra.leibniz 1 1

/-- The first factor of a tensor product of p-DG algebras. -/
noncomputable def includeLeft : PDG.AlgHom A (A.tensor B) where
  toNonUnitalAlgHom := show A.carrier →ₙₐ[k] A.carrier ⊗[k] B.carrier from
    ↑(Algebra.TensorProduct.includeLeft : A.carrier →ₐ[k] A.carrier ⊗[k] B.carrier)
  map_mem i a ha := by
    have := B.isPDGAlgebra.graded
    have h := Submodule.tmul_mem_tensorGrading (P := A.grading) (Q := B.grading) ha
      (SetLike.one_mem_graded B.grading)
    rwa [add_zero] at h
  map_d a := by
    change A.d a ⊗ₜ[k] (1 : B.carrier) = A.d a ⊗ₜ[k] (1 : B.carrier) + a ⊗ₜ[k] B.d 1
    rw [d_one, TensorProduct.tmul_zero, add_zero]

/-- The second factor of a tensor product of p-DG algebras. -/
noncomputable def includeRight : PDG.AlgHom B (A.tensor B) where
  toNonUnitalAlgHom := show B.carrier →ₙₐ[k] A.carrier ⊗[k] B.carrier from
    ↑(Algebra.TensorProduct.includeRight : B.carrier →ₐ[k] A.carrier ⊗[k] B.carrier)
  map_mem i b hb := by
    have := A.isPDGAlgebra.graded
    have h := Submodule.tmul_mem_tensorGrading (P := A.grading) (Q := B.grading)
      (SetLike.one_mem_graded A.grading) hb
    rwa [zero_add] at h
  map_d b := by
    change (1 : A.carrier) ⊗ₜ[k] B.d b = A.d 1 ⊗ₜ[k] b + (1 : A.carrier) ⊗ₜ[k] B.d b
    rw [d_one, TensorProduct.zero_tmul, zero_add]

variable {A B}

/-- The differential of a tensor product of p-DG algebras is the only linear map with the Leibniz
rule for which the two factors are subalgebras with their own differentials. -/
theorem eq_d {D : (A.tensor B).carrier →ₗ[k] (A.tensor B).carrier}
    (hD : ∀ x y, D (x * y) = D x * y + x * D y)
    (hA : ∀ a, D ((includeLeft A B).toNonUnitalAlgHom a) =
      (includeLeft A B).toNonUnitalAlgHom (A.d a))
    (hB : ∀ b, D ((includeRight A B).toNonUnitalAlgHom b) =
      (includeRight A B).toNonUnitalAlgHom (B.d b)) : D = (A.tensor B).d := by
  have key : ∀ a b, D ((includeLeft A B).toNonUnitalAlgHom a *
      (includeRight A B).toNonUnitalAlgHom b) = (A.tensor B).d
        ((includeLeft A B).toNonUnitalAlgHom a * (includeRight A B).toNonUnitalAlgHom b) := by
    intro a b
    rw [hD, (A.tensor B).isPDGAlgebra.leibniz, hA, hB, (includeLeft A B).map_d,
      (includeRight A B).map_d]
  have h : ∀ a b, (includeLeft A B).toNonUnitalAlgHom a * (includeRight A B).toNonUnitalAlgHom b =
      (a ⊗ₜ[k] b : A.carrier ⊗[k] B.carrier) := fun a b =>
    (Algebra.TensorProduct.tmul_mul_tmul a 1 1 b).trans (by rw [mul_one, one_mul])
  exact TensorProduct.ext' fun a b => h a b ▸ key a b

end

/-- Over a field the two factors of a tensor product of p-DG algebras that are not zero lie inside
it: the source's case. -/
theorem injective_include {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ}
    (A B : Alg k p δ) [Nontrivial A.carrier] [Nontrivial B.carrier] :
    Function.Injective (includeLeft A B).toNonUnitalAlgHom ∧
      Function.Injective (includeRight A B).toNonUnitalAlgHom :=
  ⟨Algebra.TensorProduct.includeLeft_injective (S := k) (FaithfulSMul.algebraMap_injective k _),
    Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective k _)⟩

end Checks.TensorFactors
