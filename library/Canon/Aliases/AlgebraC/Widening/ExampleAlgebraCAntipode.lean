import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Data.ZMod.Basic

namespace AliasesAlgebraCAntipode

open WithConv

/-- Over a field `k`, the antipode `S` of a commutative Hopf algebra `A` is bijective: as `A` is
commutative, `S` is an algebra map, so applying `S` to `S * id = 1` (convolution) gives
`(S ∘ S) * S = 1`; with `S * id = 1` the convolution inverse of `S` is unique, so `S ∘ S = id`.
Catalogue: qt-def-antipode. -/
theorem hopfAlgebra_antipode_bijective_of_field_comm {k A : Type*} [Field k] [CommRing A]
    [HopfAlgebra k A] :
    Function.Bijective (HopfAlgebraStruct.antipode k : A →ₗ[k] A) := by
  set S : A →ₗ[k] A := HopfAlgebraStruct.antipode k with hS
  have h1 : toConv (S ∘ₗ S) * toConv S = 1 := by
    have h := LinearMap.algHom_comp_convMul_distrib (HopfAlgebra.antipodeAlgHom k A)
      (toConv S) (toConv LinearMap.id)
    rw [LinearMap.antipode_mul_id, HopfAlgebra.toLinearMap_antipodeAlgHom] at h
    apply WithConv.ofConv_injective
    rw [ofConv_toConv, LinearMap.comp_id] at h
    rw [← h]
    ext a
    simp [LinearMap.convOne_def, Algebra.algebraMap_eq_smul_one, HopfAlgebra.antipode_one]
  have h2 : toConv S * toConv LinearMap.id = 1 := LinearMap.antipode_mul_id
  have h3 : toConv (S ∘ₗ S) = toConv LinearMap.id := left_inv_eq_right_inv h1 h2
  have hinv : Function.Involutive S := fun a =>
    LinearMap.congr_fun (WithConv.toConv_injective h3) a
  exact hinv.bijective

/-- On the group algebra `ℚ[C₃]` of the cyclic group of order three (written multiplicatively),
a commutative Hopf algebra over the field `ℚ`, the antipode is bijective and sends the basis
element of the generator `g` to that of `g⁻¹ = g²`, which is another basis element: the antipode
is not the identity there.
Catalogue: qt-def-antipode. -/
theorem hopfAlgebra_antipode_bijective_value :
    Function.Bijective
        (HopfAlgebraStruct.antipode ℚ : MonoidAlgebra ℚ (Multiplicative (ZMod 3)) →ₗ[ℚ] _) ∧
      HopfAlgebraStruct.antipode ℚ
          (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 3)) (1 : ℚ)) =
        MonoidAlgebra.single (Multiplicative.ofAdd (2 : ZMod 3)) 1 ∧
      MonoidAlgebra.single (Multiplicative.ofAdd (2 : ZMod 3)) (1 : ℚ) ≠
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 3)) 1 := by
  refine ⟨hopfAlgebra_antipode_bijective_of_field_comm, ?_, ?_⟩
  · rw [MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one]
    rfl
  · rw [Ne, MonoidAlgebra.single_left_inj one_ne_zero]
    decide

end AliasesAlgebraCAntipode
