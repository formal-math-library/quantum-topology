import Canon.CategoryTheory.Monoidal.Center.Rigid.NonPivotal
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

namespace CategoryTheory

open MonoidalCategory BraidedCategory

universe v u

namespace CenterNonPivotalSanity

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

/-- For `C` braided, the mate of the braiding `β_ Y U` is the inverse braiding of `ᘁY` and `U`. -/
theorem dualBraidingMate_ofBraided [BraidedCategory C] (Y U : C) :
    Center.dualBraidingMate (Center.ofBraidedObj Y) U = (β_ (ᘁY : C) U).inv := by
  apply (tensorLeftHomEquiv (U ⊗ (ᘁY : C)) (ᘁY : C) Y U).symm.injective
  refine ((tensorLeftHomEquiv (U ⊗ (ᘁY : C)) (ᘁY : C) Y U).left_inv ((α_ _ _ _).inv ≫
    (β_ Y U).hom ▷ _ ≫ (α_ _ _ _).hom ≫ U ◁ ε_ (ᘁY : C) Y ≫ (ρ_ U).hom)).trans ?_
  change _ = Y ◁ (β_ (ᘁY : C) U).inv ≫ (α_ _ _ _).inv ≫ ε_ (ᘁY : C) Y ▷ U ≫ (λ_ U).hom
  have h := BraidedCategory.braiding_naturality_left (ε_ (ᘁY : C) Y) U
  rw [braiding_tensor_left_hom, braiding_tensorUnit_left] at h
  symm
  calc _ = Y ◁ (β_ (ᘁY : C) U).inv ≫ (α_ _ _ _).inv ≫
        (ε_ (ᘁY : C) Y ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv) ≫ (ρ_ U).hom := by simp
    _ = _ := by rw [h]; simp

variable [RightRigidCategory C]

/-- For `C` braided, left and right rigid, the forward map of the dual half-braiding of `Y` with
its braiding, computed from its formula through the right dual `Uᘁ`, is the braiding
`β_ (ᘁY) U`. -/
theorem dualHalfBraidingOfRightRigid_ofBraided_hom [BraidedCategory C] (Y U : C) :
    ((Center.dualHalfBraidingOfRightRigid (Center.ofBraidedObj Y)).β U).hom =
      (β_ (ᘁY : C) U).hom := by
  change (λ_ ((ᘁY : C) ⊗ U)).inv ≫ η_ U (Uᘁ : C) ▷ ((ᘁY : C) ⊗ U) ≫
      (α_ U (Uᘁ : C) ((ᘁY : C) ⊗ U)).hom ≫ U ◁ ((α_ (Uᘁ : C) (ᘁY : C) U).inv ≫
      Center.dualBraidingMate (Center.ofBraidedObj Y) (Uᘁ : C) ▷ U ≫
        (α_ (ᘁY : C) (Uᘁ : C) U).hom ≫ (ᘁY : C) ◁ ε_ U (Uᘁ : C) ≫ (ρ_ (ᘁY : C)).hom) = _
  rw [dualBraidingMate_ofBraided]
  have h := BraidedCategory.braiding_naturality_right (ᘁY : C) (ε_ U (Uᘁ : C))
  rw [braiding_tensor_right_hom, braiding_tensorUnit_right] at h
  calc _ = 𝟙 _ ⊗≫ η_ U (Uᘁ : C) ▷ ((ᘁY : C) ⊗ U) ⊗≫ U ◁ (β_ (ᘁY : C) (Uᘁ : C)).inv ▷ U ⊗≫
        U ◁ ((ᘁY : C) ◁ ε_ U (Uᘁ : C) ≫ (ρ_ _).hom ≫ (λ_ _).inv) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ η_ U (Uᘁ : C) ▷ ((ᘁY : C) ⊗ U) ⊗≫
        U ◁ ((β_ (ᘁY : C) (Uᘁ : C)).inv ▷ U ≫ (β_ (ᘁY : C) (Uᘁ : C)).hom ▷ U) ⊗≫
        U ◁ (Uᘁ : C) ◁ (β_ (ᘁY : C) U).hom ⊗≫ U ◁ ε_ U (Uᘁ : C) ▷ (ᘁY : C) ⊗≫ 𝟙 _ := by
      rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ U (Uᘁ : C) ▷ ((ᘁY : C) ⊗ U) ≫ (U ⊗ (Uᘁ : C)) ◁ (β_ (ᘁY : C) U).hom) ⊗≫
        U ◁ ε_ U (Uᘁ : C) ▷ (ᘁY : C) ⊗≫ 𝟙 _ := by
      rw [inv_hom_whiskerRight]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ (ᘁY : C) U).hom ⊗≫
        (η_ U (Uᘁ : C) ▷ U ⊗≫ U ◁ ε_ U (Uᘁ : C)) ▷ (ᘁY : C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- For `C` braided, left and right rigid, the half-braiding of the left dual of `Y` (with its
braiding) in the left rigid structure `Center.leftRigidCategoryOfRightRigid` is the braiding of
`ᘁY`, compared as isomorphisms. -/
theorem leftDual_ofBraided_β [BraidedCategory C] (Y U : C) :
    letI := Center.leftRigidCategoryOfRightRigid (C := C)
    (ᘁ(Center.ofBraidedObj Y) : Center C).2.β U = β_ (ᘁY : C) U :=
  Iso.ext (dualHalfBraidingOfRightRigid_ofBraided_hom Y U)

/-- With a pivotal structure in scope as well, the dual half-braiding through right duals is the
standing one through the pivot: both are two-sided inverses of the same mate. -/
theorem dualHalfBraidingOfRightRigid_eq [PivotalCategory C] (X : Center C) :
    Center.dualHalfBraidingOfRightRigid X = Center.dualHalfBraiding X := by
  have h : ∀ U, (Center.dualHalfBraidingOfRightRigid X).β U = (Center.dualHalfBraiding X).β U :=
    fun U => Iso.ext <| (Iso.inv_eq_inv ((Center.dualHalfBraidingOfRightRigid X).β U)
      ((Center.dualHalfBraiding X).β U)).1 (by
        rw [Center.dualHalfBraidingOfRightRigid_β_inv, Center.dualHalfBraiding_β_inv])
  generalize Center.dualHalfBraidingOfRightRigid X = A at h
  generalize Center.dualHalfBraiding X = B at h
  cases A
  cases B
  congr
  funext U
  exact h U

/-- The left adjoint mate in `Center C` (for the left rigid structure through right duals) of a
morphism `f : X ⟶ Y` of the center has underlying map the left adjoint mate of `f.f` in `C`:
the evaluation and coevaluation of `exactPairingDualOfRightRigid` are read through it. -/
theorem leftAdjointMate_f {X Y : Center C} (f : X ⟶ Y) :
    letI := Center.leftRigidCategoryOfRightRigid (C := C)
    (ᘁf : (ᘁY : Center C) ⟶ ᘁX).f = (ᘁf.f : (ᘁY.1 : C) ⟶ ᘁX.1) := by
  let _ := Center.leftRigidCategoryOfRightRigid (C := C)
  simp only [leftAdjointMate, Center.comp_f]
  erw [Center.leftUnitor_inv_f, Center.whiskerRight_f, Center.whiskerRight_f,
    Center.whiskerLeft_f, Center.associator_hom_f, Center.whiskerLeft_f,
    Center.rightUnitor_hom_f]
  rfl

end General

section Vec

/-- `Vec_ℚ`, the finite-dimensional `ℚ`-vector spaces, with no pivotal structure in scope: left
duals
from its right duals and its symmetric braiding. -/
abbrev VecQ : Type 1 := FGModuleCat.{0} ℚ

/-- The rigid structure of `VecQ`: right duals, and left duals through the braiding. -/
noncomputable instance rigidVecQ : RigidCategory VecQ :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

/-- The center of `VecQ` is left rigid through right duals (no pivot is used). -/
@[instance_reducible]
noncomputable def centerLeftRigid : LeftRigidCategory (Center VecQ) :=
  Center.leftRigidCategoryOfRightRigid

/-- The plane `ℚ²` as an object of `VecQ`. -/
abbrev plane : VecQ := FGModuleCat.of ℚ (Fin 2 → ℚ)

/-- In the center of `VecQ`, the left dual of the plane with its (symmetric) braiding carries,
at the plane, the braiding of the dual plane. -/
example :
    letI := centerLeftRigid
    (ᘁ(Center.ofBraidedObj plane) : Center VecQ).2.β plane = β_ (ᘁplane : VecQ) plane :=
  leftDual_ofBraided_β plane plane

open TensorProduct in
/-- In the center of `VecQ`, the evaluation `X ⊗ ᘁX ⟶ 𝟙` of the exact pairing
`exactPairingDualOfRightRigid` at `X` = the plane with its braiding takes, at two pure tensors,
the values of the contraction: `1` at `e₀ ⊗ e₀*` and `0` at `e₁ ⊗ e₀*`. -/
theorem centerEvaluation_plane :
    letI := centerLeftRigid
    (ε_ (ᘁ(Center.ofBraidedObj plane) : Center VecQ) (Center.ofBraidedObj plane)).f.hom.hom
      ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (LinearMap.proj 0 : Module.Dual ℚ (Fin 2 → ℚ))) =
        (1 : ℚ) ∧
    (ε_ (ᘁ(Center.ofBraidedObj plane) : Center VecQ) (Center.ofBraidedObj plane)).f.hom.hom
      ((Pi.single 1 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (LinearMap.proj 0 : Module.Dual ℚ (Fin 2 → ℚ))) =
        (0 : ℚ) := by
  let _ := centerLeftRigid
  constructor
  · change (FGModuleCat.FGModuleCatEvaluation ℚ plane).hom.hom
      ((LinearMap.proj 0 : Module.Dual ℚ (Fin 2 → ℚ)) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ)) = _
    refine (FGModuleCat.FGModuleCatEvaluation_apply ℚ plane
      (LinearMap.proj 0 : Module.Dual ℚ (Fin 2 → ℚ)) (Pi.single 0 1 : Fin 2 → ℚ)).trans ?_
    simp
  · change (FGModuleCat.FGModuleCatEvaluation ℚ plane).hom.hom
      ((LinearMap.proj 0 : Module.Dual ℚ (Fin 2 → ℚ)) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ)) = _
    refine (FGModuleCat.FGModuleCatEvaluation_apply ℚ plane
      (LinearMap.proj 0 : Module.Dual ℚ (Fin 2 → ℚ)) (Pi.single 1 1 : Fin 2 → ℚ)).trans ?_
    simp

end Vec

end CenterNonPivotalSanity

end CategoryTheory
