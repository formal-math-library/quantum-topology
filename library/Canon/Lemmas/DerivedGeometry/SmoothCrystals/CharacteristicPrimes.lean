/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.CharacteristicPullback
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame
import Canon.Lemmas.ClassicalLanglands.LocalFrame.SmoothJacobian
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImage

/-!
# Characteristic varieties of inverse images along smooth maps of algebras

For smooth algebras with coordinates the fields act on the inverse image `S ⊗ M` of a module over
the operators by the chain rule. So the covectors in its characteristic variety are the pullbacks
of those of `M`, whatever the coordinates are.

## Main results

* `DerivedGeometry.SmoothCrystals.derivOperator_smul_inverseImageUnit`: the chain rule.
* `DerivedGeometry.SmoothCrystals.isCharacteristic_inverseImage_iff`: the covectors.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry

/-- **The chain rule** in coordinates. -/
theorem CoordinateSystem.deriv_algebraMap {k A B ι : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] [Fintype ι]
    (c : CoordinateSystem k A ι) (d : Derivation k B B) (r : A) :
    d (algebraMap A B r) = ∑ l, c.deriv l r • d (algebraMap A B (c.coord l)) := by
  have h := (d.compAlgebraMap A).liftKaehlerDifferential_comp_D r
  rw [← c.basis.sum_repr (KaehlerDifferential.D k A r), map_sum] at h
  simp only [map_smul, c.basis_apply, Derivation.liftKaehlerDifferential_comp_D] at h
  exact h.symm

namespace SmoothCrystals

attribute [local instance] functionsModule

variable {k R S : Type u} [Field k] [CharZero k] [CommRing R] [CommRing S] [Algebra k R]
  [Algebra k S] [Algebra R S] [IsScalarTower k R S] [Algebra.Smooth k R]

variable (S) in
/-- The elements `1 ⊗ x` of an inverse image. -/
def inverseImageUnit (M : ModuleCat.{u} (differentialOperators k R)) :
    M →+ (inverseImage k R S).obj M :=
  (TensorProduct.mk R S M 1).toAddMonoidHom

variable {n m : ℕ} (c : CoordinateSystem k R (Fin n)) (e : CoordinateSystem k S (Fin m))

omit [CharZero k] in
/-- The coordinate fields act on an inverse image through the Jacobian. -/
theorem derivOperator_smul_inverseImageUnit (M : ModuleCat.{u} (differentialOperators k R))
    (i : Fin m) (x : M) :
    e.derivOperator i • inverseImageUnit S M x =
      ∑ l, (mulOperator (e.deriv i (algebraMap R S (c.coord l))) : differentialOperators k S) •
        inverseImageUnit S M (c.derivOperator l • x) := by
  let D (l : Fin n) : operators k R R :=
    ⟨(c.deriv l : R →ₗ[k] R), (mem_operators k R R).2 (c.derivOperator l).2⟩
  have h : postcompose k R S (e.derivOperator i) ((1 : S) ⊗ₜ[R] oneOperator k R) =
      ∑ l, e.deriv i (algebraMap R S (c.coord l)) ⊗ₜ[R] D l := transfer_ext fun r => by
    rw [contract_postcompose, map_sum, LinearMap.sum_apply]
    refine Eq.trans ?_ (c.deriv_algebraMap (e.deriv i) r)
    exact congrArg (e.deriv i) (Algebra.algebraMap_eq_smul_one r).symm
  refine (inducedAction_tmul M (mulOperator_smul M) (e.derivOperator i) 1 x).trans ?_
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun l _ => Eq.trans ?_ (inducedAction_mulOperator M
    (mulOperator_smul M) _ ((1 : S) ⊗ₜ[R] (c.derivOperator l • x))).symm
  rw [smul_tmul', smul_eq_mul, mul_one]
  rfl

/-- **The characteristic variety of the inverse image along a smooth map**: its covectors are the
pullbacks of those of the module. -/
theorem isCharacteristic_inverseImage_iff [Algebra.Smooth R S]
    (M : ModuleCat.{u} (differentialOperators k R)) {K : Type*} [CommRing K] [IsDomain K]
    (q : S →+* K) (ζ : Fin m → K) :
    e.differentialFrame.IsCharacteristic ((inverseImage k R S).obj M) q ζ ↔
      ∃ η : Fin n → K,
        (∀ i, ζ i = ∑ l, q (e.deriv i (algebraMap R S (c.coord l))) * η l) ∧
          c.differentialFrame.IsCharacteristic M (q.comp (algebraMap R S)) η := by
  have : Algebra.Smooth k S := .comp k R S
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  obtain ⟨a, ha⟩ := c.exists_leftInverse_jacobian e
  let N := (inverseImage k R S).obj M
  let _ : Module R N := Module.compHom N (algebraMap R S)
  have : IsScalarTower R S N := ⟨fun r s y => by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  let ℓ : M →ₗ[R] N :=
    { inverseImageUnit S M with
      map_smul' := fun r x => Eq.trans (TensorProduct.tmul_smul r (1 : S) x) <| Eq.trans
        (algebraMap_smul S r ((1 : S) ⊗ₜ[R] x)).symm
        (inducedAction_mulOperator M (mulOperator_smul M) _ ((1 : S) ⊗ₜ[R] x)).symm }
  have hℓ : IsBaseChange S ℓ := .of_equiv (inverseImageFunctions M).symm fun x => rfl
  exact DifferentialFrame.isCharacteristic_pullback_iff (fun r x => rfl) (fun b y => rfl) hℓ
    (derivOperator_smul_inverseImageUnit c e M) ha q ζ

end SmoothCrystals

end DerivedGeometry

end
