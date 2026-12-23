/-
The coquasitriangular form of a bicharacter on a monoid algebra.
-/
import Canon.RingTheory.Bialgebra.Coquasitriangular
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# The form of a bicharacter

* `HopfAlgebra.bicharacterForm χ`: the bilinear form on the algebra of a commutative monoid with the
  values `χ a b` at the elements `a` and `b` of the monoid.
* `HopfAlgebra.isCoquasitriangular_bicharacterForm`: it is coquasitriangular.
-/

open TensorProduct

namespace HopfAlgebra

variable {k G : Type*} [CommRing k] [CommMonoid G] (χ : G →* G →* kˣ)

/-- The bilinear form of a bicharacter on the monoid algebra. -/
noncomputable def bicharacterForm : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G →ₗ[k] k :=
  (Finsupp.linearCombination k fun a =>
    Finsupp.linearCombination k (fun b => (χ a b : k)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

theorem bicharacterForm_single (a b : G) (x y : k) :
    bicharacterForm χ (.single a x) (.single b y) = x * y * χ a b := by
  simp [bicharacterForm, mul_assoc]

/-- The form of a bicharacter is coquasitriangular. -/
theorem isCoquasitriangular_bicharacterForm : IsCoquasitriangular (bicharacterForm χ) := by
  refine ⟨⟨⟨_, WithConv.toConv (lift (bicharacterForm χ⁻¹)), ?_, ?_⟩, rfl⟩, fun h g l => ?_,
    fun g h l => ?_, fun h g => ?_⟩
  · ext a b
    simp [LinearMap.convMul_def, bicharacterForm_single]
  · ext a b
    simp [LinearMap.convMul_def, bicharacterForm_single]
  · induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
    | single a x =>
      induction g using MonoidAlgebra.induction_linear with
      | zero => simp
      | add u v hu hv => simp only [mul_add, map_add, map_add_left, LinearMap.add_apply, hu, hv]
      | single b y =>
        induction l using MonoidAlgebra.induction_linear with
        | zero => simp
        | add u v hu hv => simp only [add_mul, map_add, map_add_right, LinearMap.add_apply, hu, hv]
        | single c z => simp [bicharacterForm_single]; ring
  · induction l using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | single c z =>
      induction g using MonoidAlgebra.induction_linear with
      | zero => simp
      | add u v hu hv => simp only [add_mul, map_add, map_add_left, LinearMap.add_apply, hu, hv]
      | single a x =>
        induction h using MonoidAlgebra.induction_linear with
        | zero => simp
        | add u v hu hv => simp only [mul_add, map_add, map_add_right, LinearMap.add_apply, hu, hv]
        | single b y => simp [bicharacterForm_single]; ring
  · induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, add_tmul, hu, hv]
    | single a x =>
      induction g using MonoidAlgebra.induction_linear with
      | zero => simp
      | add u v hu hv => simp only [map_add, tmul_add, hu, hv]
      | single b y => simp [bicharacterForm_single, mul_comm]

end HopfAlgebra
