import Canon.CategoryTheory.Monoidal.Tensor.Classical
import Mathlib.Data.Complex.Basic

universe w v u

open CategoryTheory MonoidalCategory TensorProduct

namespace CategoryTheory.LinearSymmetricCategory

section Generic

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- Characterisation: in a tensor category the inverse of the commutativity constraint is the
commutativity constraint with the factors swapped, `ψ_{X,Y}⁻¹ = ψ_{Y,X}` (commutative, not
merely braided). -/
theorem braiding_inv_eq_braiding_hom [S : SymmetricCategory C]
    [@LinearSymmetricCategory k _ C _ _ _ _ S] (X Y : C) : (β_ X Y).inv = (β_ Y X).hom :=
  (Iso.inv_ext' (SymmetricCategory.symmetry X Y)).symm

/-- Characterisation: the tensor product of morphisms is `k`-bilinear,
`(r • f) ⊗ (s • g) = (r * s) • (f ⊗ g)`. -/
theorem smul_tensorHom_smul [SymmetricCategory C] [LinearSymmetricCategory k C] (r s : k)
    {X Y Z W : C} (f : X ⟶ Y) (g : Z ⟶ W) :
    (r • f) ⊗ₘ (s • g) = (r * s) • (f ⊗ₘ g) := by
  rw [tensorHom_def, tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]

/-- Degenerate case: the commutativity constraint on `𝟙 ⊗ 𝟙` is the identity. -/
theorem braiding_unit_unit [SymmetricCategory C] [LinearSymmetricCategory k C] :
    (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _ := by
  rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]

end Generic

/-- Test (`Vect`): the commutativity constraint `β_` of the tensor category of
finite-dimensional complex vector spaces is the flip `v ⊗ w ↦ w ⊗ v`. -/
theorem vect_braiding_tmul (X Y : FGModuleCat.{0} ℂ) (x : X) (y : Y) :
    (β_ X Y).hom.hom.hom (x ⊗ₜ[ℂ] y) = y ⊗ₜ[ℂ] x :=
  rfl

/-- Exclusion (`Vect`): `Vect` is a tensor category whose commutativity constraint on
`ℂ² ⊗ ℂ²` is not the identity (the trivial braiding is excluded). -/
theorem vect_braiding_plane_ne_id :
    LinearSymmetricCategory ℂ (FGModuleCat.{0} ℂ) ∧
      (β_ (FGModuleCat.of ℂ (Fin 2 → ℂ)) (FGModuleCat.of ℂ (Fin 2 → ℂ))).hom ≠ 𝟙 _ := by
  refine ⟨inferInstance, fun h => ?_⟩
  have h1 : ((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ)) =
      ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 1 1 : Fin 2 → ℂ)) :=
    congrArg (fun f => f.hom.hom
      ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 1 1 : Fin 2 → ℂ))) h
  have h2 := congrArg (TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂
    (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0)
    (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1))) h1
  simp only [Fin.isValue, lift.tmul, LinearMap.compl₁₂_apply, LinearMap.coe_proj,
    Function.eval, ne_eq, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne, map_zero,
    one_ne_zero, Pi.single_eq_same, LinearMap.mul_apply_apply, mul_one] at h2

end CategoryTheory.LinearSymmetricCategory
