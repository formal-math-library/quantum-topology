/-
Two monads on one 1-morphism with the same unit and different multiplications.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.AdjunctionMonad
import Canon.Lemmas.CategoryTheory.Bicategory.MonoidalSingleObjAdjoint
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Two monads with one unit

The unit of a monad does not determine its multiplication, not even on the composite `l ≫ r` of
an adjunction `l ⊣ r` and with the unit of the adjunction as unit.

The example lives in the one-object bicategory of finite-dimensional rational vector spaces.  The
plane `V = ℚ²` is left adjoint to its dual, and the monad of this adjunction is the matrix algebra
`V ⊗ V*`.  Carry its multiplication along the linear automorphism that doubles the upper right
entry of a matrix.  The identity matrix is fixed, so it is the unit of the new multiplication too;
but the new multiplication differs from the old one.

## Main results

* `CategoryTheory.Bicategory.TwoMonads.exists_monObj_ne`: the two monads.
-/

open TensorProduct

noncomputable section

namespace CategoryTheory.Bicategory.TwoMonads

/-- The one object of the bicategory of finite-dimensional rational vector spaces. -/
abbrev fvec : MonoidalSingleObj (FGModuleCat.{0} ℚ) := MonoidalSingleObj.star _

/-- The plane, as a 1-morphism. -/
abbrev plane : fvec ⟶ fvec := FGModuleCat.of ℚ (Fin 2 → ℚ)

/-- The dual of the plane, as a 1-morphism. -/
abbrev dualPlane : fvec ⟶ fvec := FGModuleCat.FGModuleCatDual ℚ (FGModuleCat.of ℚ (Fin 2 → ℚ))

/-- The plane is left adjoint to its dual. -/
def adj : Bicategory.Adjunction plane dualPlane :=
  MonoidalSingleObj.adjunctionOfExactPairing (C := FGModuleCat.{0} ℚ)
    (FGModuleCat.of ℚ (Fin 2 → ℚ)) (FGModuleCat.FGModuleCatDual ℚ (FGModuleCat.of ℚ (Fin 2 → ℚ)))

/-- The linear map that a 2-morphism is. -/
def lin {V W : FGModuleCat.{0} ℚ} (f : (V : fvec ⟶ fvec) ⟶ W) : V →ₗ[ℚ] W :=
  ModuleCat.Hom.hom (InducedCategory.Hom.hom f)

/-- The matrices of size two, as tensors `v ⊗ f` of a vector and a linear form. -/
abbrev Mat : Type := (Fin 2 → ℚ) ⊗[ℚ] Module.Dual ℚ (Fin 2 → ℚ)

/-- The monad of the adjunction multiplies matrices. -/
theorem lin_monadMulHom (v w : Fin 2 → ℚ) (f g : Module.Dual ℚ (Fin 2 → ℚ)) :
    lin adj.monadMulHom ((v ⊗ₜ[ℚ] f) ⊗ₜ[ℚ] (w ⊗ₜ[ℚ] g)) = (f w • (v ⊗ₜ[ℚ] g) : Mat) := by
  change v ⊗ₜ[ℚ] (contractLeft ℚ _ (f ⊗ₜ w) • g) = _
  rw [contractLeft_apply, tmul_smul]

/-- An entry of a matrix. -/
def entry (i j : Fin 2) : Mat →ₗ[ℚ] ℚ :=
  TensorProduct.lift ((LinearMap.lsmul ℚ ℚ).compl₁₂ (LinearMap.proj i)
    (LinearMap.applyₗ (Pi.single j 1 : Fin 2 → ℚ)))

theorem entry_tmul (i j : Fin 2) (v : Fin 2 → ℚ) (f : Module.Dual ℚ (Fin 2 → ℚ)) :
    entry i j (v ⊗ₜ f) = v i * f (Pi.single j 1) := rfl

/-- The matrix with a single entry `1`. -/
def single (i j : Fin 2) : Mat := Pi.single i 1 ⊗ₜ LinearMap.proj j

theorem entry_single (i j k l : Fin 2) :
    entry i j (single k l) = (Pi.single k 1 : Fin 2 → ℚ) i * (Pi.single j 1 : Fin 2 → ℚ) l := rfl

/-- The identity matrix has no entry off the diagonal. -/
theorem entry_coevaluation : entry 0 1 (coevaluation ℚ (Fin 2 → ℚ) 1) = 0 := by
  rw [coevaluation_apply_one, map_sum]
  simp only [entry_tmul, Module.Basis.coord_apply]
  have h := congrFun ((Module.Basis.ofVectorSpace ℚ (Fin 2 → ℚ)).sum_repr (Pi.single 1 1)) 0
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans (h.trans (by simp))

/-- Doubling of the upper right entry. -/
def double : Mat ≃ₗ[ℚ] Mat :=
  LinearEquiv.ofLinearMap (LinearMap.id + (entry 0 1).smulRight (single 0 1))
    (LinearMap.id - (2⁻¹ : ℚ) • (entry 0 1).smulRight (single 0 1))
    (LinearMap.ext fun x => by
      simp [entry_single]
      module)
    (LinearMap.ext fun x => by
      simp [entry_single]
      module)

theorem double_apply (x : Mat) : double x = x + entry 0 1 x • single 0 1 := rfl

/-- On the composite of an adjunction there are two different monads whose unit is the unit of
the adjunction. -/
theorem exists_monObj_ne :
    ∃ m₁ m₂ : MonObj (plane ≫ dualPlane), m₁.one = adj.unit ∧ m₂.one = adj.unit ∧ m₁ ≠ m₂ := by
  let m₁ : MonObj (plane ≫ dualPlane) :=
    { one := adj.unit
      mul := adj.monadMulHom
      one_mul := adj.unit_whiskerRight_monadMulHom
      mul_one := adj.whiskerLeft_unit_monadMulHom
      mul_assoc := adj.monadMulHom_assoc }
  let θ : (plane ≫ dualPlane) ≅ (plane ≫ dualPlane) := double.toFGModuleCatIso
  let m₂ : MonObj (plane ≫ dualPlane) := @MonObj.ofIso (fvec ⟶ fvec) _ _ _ _ m₁ θ
  refine ⟨m₁, m₂, rfl, ?_, fun h => ?_⟩
  · change adj.unit ≫ θ.hom = adj.unit
    refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change double (coevaluation ℚ (Fin 2 → ℚ) 1) = coevaluation ℚ (Fin 2 → ℚ) 1
    rw [double_apply, entry_coevaluation, zero_smul, add_zero]
  · obtain ⟨μ, hμ, hμ'⟩ : ∃ μ : Mat ⊗[ℚ] Mat →ₗ[ℚ] Mat,
        (∀ i j k l, μ (single i j ⊗ₜ single k l) = (Pi.single k 1 : Fin 2 → ℚ) j • single i l) ∧
          ∀ a b, μ (double a ⊗ₜ double b) = double (μ (a ⊗ₜ b)) := by
      refine ⟨lin adj.monadMulHom, fun i j k l => lin_monadMulHom _ _ _ _, fun a b => ?_⟩
      have key : lin adj.monadMulHom (double a ⊗ₜ[ℚ] double b) =
          double (lin adj.monadMulHom (double.symm (double a) ⊗ₜ[ℚ] double.symm (double b))) :=
        congrArg (fun m : MonObj (plane ≫ dualPlane) => lin m.mul (double a ⊗ₜ[ℚ] double b)) h
      rwa [double.symm_apply_apply, double.symm_apply_apply] at key
    have h₁ := congrArg (entry 0 0) (hμ' (single 0 1) (single 1 0))
    simp [double_apply, entry_single, ← two_smul ℚ, ← smul_tmul', hμ] at h₁

end CategoryTheory.Bicategory.TwoMonads
