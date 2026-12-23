/-
Tensoring with the plane is not a product of identity functors of the vector spaces.
-/
import Canon.Lemmas.BraidedDualizability.VectIdentityProduct
import Canon.Lemmas.PrTensor.TensorHom
import Canon.PrTensor.ExternalProduct
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Finiteness.Prod

/-!
# The plane is no product of lines

* `BraidedDualizability.vect_plane_not_isProductFunctor`: on the vector spaces, tensoring with
  `k × k` is not a product of two identity functors, by the dimension at the ground field.
-/

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor

universe u

/-- Tensoring with the plane is no product of the identity functor with itself: its value at
`k ⊠ k` has dimension two. -/
theorem vect_plane_not_isProductFunctor (k : Type u) [Field k] :
    ¬ BimodCatB.IsProductFunctor (vectIdentityProduct k).toExternalProduct
      (vectIdentityProduct k).toExternalProduct (𝟙 _) (𝟙 _)
      (BimodCatB.tensorRightHom (BrTensCat.vect k) (ModuleCat.of k (k × k))) := by
  rintro ⟨e, -⟩
  let I : ModuleCat.{u} k := 𝟙_ _
  have t : (I ⊗ I) ⊗ ModuleCat.of k (k × k) ≅ I ⊗ I := e I I
  have j : ModuleCat.of k (k × k) ≅ ModuleCat.of k k :=
    (λ_ _).symm ≪≫ whiskerRightIso (λ_ I).symm _ ≪≫ t ≪≫ λ_ I
  have h₁ := j.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at h₁
  have h₂ : Module.finrank k (ModuleCat.of k k) = 1 := Module.finrank_self k
  have h₃ : Module.finrank k k = 1 := Module.finrank_self k
  omega

end BraidedDualizability
