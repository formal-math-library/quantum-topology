/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.CharacteristicSummand
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.CharacteristicActions

/-!
# Covectors of a summand on which a smaller algebra acts

Let an algebra `B` act on a module over the differential operators and a smaller algebra `A` on a
summand.  Then the covectors of the summand with values in an algebraically closed field are
covectors of the module.

## Main result

* `DerivedGeometry.CoordinateSystem.exists_isCharacteristic_of_retract`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct
open scoped ModuleCat

/-- Additive maps from a tensor product are equal if they agree on pure tensors. -/
private theorem congr_of_forall_tmul {k A D M : Type*} [CommRing k] [AddCommGroup A] [Module k A]
    [AddCommGroup D] [Module k D] [AddCommGroup M] {f g : A ⊗[k] D →+ M}
    (h : ∀ a d, f (a ⊗ₜ d) = g (a ⊗ₜ d)) (r : A ⊗[k] D) : f r = g r := by
  induction r with
  | zero => rw [map_zero, map_zero]
  | add r s hr hs => rw [map_add, map_add, hr, hs]
  | tmul a d => exact h a d

namespace DerivedGeometry.CoordinateSystem

attribute [local instance] TensorProduct.Algebra.module

variable {k R A B : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]
  [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra A B]
  [IsScalarTower k A B] [Algebra.FiniteType A B] {n : ℕ} (c : CoordinateSystem k R (Fin n))

/-- **The covectors of a summand with fewer endomorphisms.** -/
theorem exists_isCharacteristic_of_retract
    {M N : ModuleCat.{u} (differentialOperators k R)} {α : A →ₐ[k] End M} {β : B →ₐ[k] End N}
    (ι : M ⟶ N) (π : N ⟶ M) (hι : ∀ a, α a ≫ ι = ι ≫ β (algebraMap A B a))
    (hπ : ∀ a, β (algebraMap A B a) ≫ π = π ≫ α a) (ρ : B →ₗ[A] A) (hρ : ρ 1 = 1)
    (h : ∀ b, ι ≫ β b ≫ π = α (ρ b)) {K : Type*} [Field K] [IsAlgClosed K] {q : A ⊗[k] R →+* K}
    {η : Fin n → K} (hη : c.IsCharacteristic α q η) : ∃ q' : B ⊗[k] R →+* K,
      q'.comp (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A B) (AlgHom.id k R)).toRingHom =
        q ∧ c.IsCharacteristic β q' η := by
  let _ := ModuleCat.actionModule α
  have := ModuleCat.isScalarTower_actionModule α
  have := ModuleCat.smulCommClass_actionModule α
  let _ := ModuleCat.actionModule β
  have := ModuleCat.isScalarTower_actionModule β
  have := ModuleCat.smulCommClass_actionModule β
  let _ : Algebra (A ⊗[k] R) (B ⊗[k] R) :=
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A B) (AlgHom.id k R)).toRingHom.toAlgebra
  have : IsScalarTower A (A ⊗[k] R) (B ⊗[k] R) := .of_algebraMap_eq fun a => rfl
  have : Algebra.FiniteType A (B ⊗[k] R) := .trans (S := B) inferInstance inferInstance
  have : Algebra.FiniteType (A ⊗[k] R) (B ⊗[k] R) := .of_restrictScalars_finiteType A _ _
  let φ : A ⊗[k] differentialOperators k R →ₐ[k] B ⊗[k] differentialOperators k R :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A B) (AlgHom.id k _)
  let Φ := c.differentialFrame.withCoefficients c.differentialFrame_coeff_algebraMap A
  let Ψ := c.differentialFrame.withCoefficients c.differentialFrame_coeff_algebraMap B
  have hφ : ∀ r, φ (Φ.coeff r) = Ψ.coeff (algebraMap (A ⊗[k] R) (B ⊗[k] R) r) := fun r => by
    induction r with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a r => rfl
  have hA : ∀ a P (x : M), (a ⊗ₜ[k] P : A ⊗[k] differentialOperators k R) • x = (α a).hom (P • x) :=
    fun a P x => TensorProduct.Algebra.smul_def (R := k) a P x
  have hB : ∀ b P (y : N), (b ⊗ₜ[k] P : B ⊗[k] differentialOperators k R) • y = (β b).hom (P • y) :=
    fun b P y => TensorProduct.Algebra.smul_def (R := k) b P y
  let mA (x : M) : A ⊗[k] differentialOperators k R →+ M := (smulAddHom _ M).flip x
  let mB (y : N) : B ⊗[k] differentialOperators k R →+ N := (smulAddHom _ N).flip y
  have hι' : ∀ (P : A ⊗[k] differentialOperators k R) (x : M), ι.hom (P • x) = φ P • ι.hom x :=
    fun P x => congr_of_forall_tmul (f := ι.hom.toAddMonoidHom.comp (mA x))
      (g := (mB (ι.hom x)).comp φ.toAddMonoidHom) (fun a P =>
        (congrArg ι.hom (hA a P x)).trans ((ConcreteCategory.congr_hom (hι a) _).trans
          ((congrArg (β (algebraMap A B a)).hom (ι.hom.map_smul P x)).trans
            (hB _ P (ι.hom x)).symm))) P
  have hπ' : ∀ (P : A ⊗[k] differentialOperators k R) (x : N), π.hom (φ P • x) = P • π.hom x :=
    fun P x => congr_of_forall_tmul (f := (π.hom.toAddMonoidHom.comp (mB x)).comp φ.toAddMonoidHom)
      (g := mA (π.hom x)) (fun a P =>
        (congrArg π.hom (hB _ P x)).trans ((ConcreteCategory.congr_hom (hπ a) _).trans
          ((congrArg (α a).hom (π.hom.map_smul P x)).trans (hA a P (π.hom x)).symm))) P
  have hρ' : ∀ (b : B ⊗[k] R) (x : M), π.hom (Ψ.coeff b • ι.hom x) =
      Φ.coeff ((ρ.restrictScalars k).rTensor R b) • x := fun b x =>
    congr_of_forall_tmul
      (f := (π.hom.toAddMonoidHom.comp (mB (ι.hom x))).comp Ψ.coeff.toAddMonoidHom)
      (g := ((mA x).comp Φ.coeff.toAddMonoidHom).comp
        ((ρ.restrictScalars k).rTensor R).toAddMonoidHom) (fun b r =>
      (congrArg π.hom (hB b (mulOperator r) (ι.hom x))).trans
        ((congrArg (fun y => π.hom ((β b).hom y)) (ι.hom.map_smul (mulOperator r) x).symm).trans
          ((ConcreteCategory.congr_hom (h b) _).trans (hA _ (mulOperator r) x).symm))) b
  have h1 : ι ≫ π = 𝟙 M := by simpa [hρ, End.one_def] using h 1
  exact DifferentialFrame.IsCharacteristic.exists_comp_eq (Φ := Φ) (Ψ := Ψ) (M := M) (N := N)
    φ.toRingHom hφ (fun i => congrArg (· ⊗ₜ _) (map_one (algebraMap A B))) ι.hom.toAddMonoidHom hι'
    π.hom.toAddMonoidHom hπ' (fun x => ConcreteCategory.congr_hom h1 x)
    ((ρ.restrictScalars k).rTensor R) hρ' hη

end DerivedGeometry.CoordinateSystem

end
