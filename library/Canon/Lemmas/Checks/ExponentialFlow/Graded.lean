/-
Observables of any degree as a module over those of degree zero.
-/
import Canon.Lemmas.Checks.ExponentialFlow.Observables
import Canon.Lemmas.Checks.ExponentialFlow.SquareZero
import Canon.Lemmas.FieldTheory.BV.Quantum.Product.SecondOrder

/-!
# Observables of any degree

The observables of degree `d` with compact support are a module over the algebra of observables of
degree zero.  Adding them to that algebra as elements with square zero gives a commutative algebra,
on which the contraction with a propagator is an operator of second order.

## Main definitions

* `Checks.ExponentialFlow.GradedObservables E d`: the module.
* `Checks.ExponentialFlow.gradedContraction`: the contraction on it.

## Main results

* `Checks.ExponentialFlow.isSecondOrder_extended_contraction`: on the algebra it is of second order.
-/

open BVTheory
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Checks.ExponentialFlow

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M} {d : ℤ}

variable (E d) in
/-- The **observables of degree `d`** with compact support. -/
def GradedObservables : Type u :=
  ↥(observableJets E d)

instance : AddCommGroup (GradedObservables E d) :=
  inferInstanceAs (AddCommGroup ↥(observableJets E d))

instance : Module ℝ (GradedObservables E d) :=
  inferInstanceAs (Module ℝ ↥(observableJets E d))

/-- The Taylor coefficients of an observable. -/
def gradedJet : GradedObservables E d →ₗ[ℝ] Jet E :=
  (observableJets E d).subtype

/-- An observable is given by its Taylor coefficients. -/
theorem gradedJet_injective : Function.Injective (gradedJet (E := E) (d := d)) :=
  Subtype.val_injective

/-- The Taylor coefficients are those of an observable. -/
theorem gradedJet_mem (X : GradedObservables E d) : gradedJet X ∈ observableJets E d :=
  X.2

/-- The Taylor coefficients as a classical observable. -/
theorem isClassicalObservable_gradedJet (X : GradedObservables E d) :
    IsClassicalObservable Set.univ d (gradedJet X) :=
  isClassicalObservable_of_mem X.2

/-- The product with an observable of degree zero. -/
instance : SMul (Observables E) (GradedObservables E d) :=
  ⟨fun X Y => ⟨observableMul (jet X) (gradedJet Y), observableMul_mem_observableJets X.2 Y.2⟩⟩

/-- The Taylor coefficients of a product. -/
theorem gradedJet_smul (X : Observables E) (Y : GradedObservables E d) :
    gradedJet (X • Y) = observableMul (jet X) (gradedJet Y) :=
  rfl

/-- The product is additive in the second factor. -/
theorem gradedObservables_smul_add (X : Observables E) (Y Y' : GradedObservables E d) :
    X • (Y + Y') = X • Y + X • Y' :=
  gradedJet_injective (observableMul_add_right X.2 Y.2 Y'.2)

/-- The product is additive in the first factor. -/
theorem gradedObservables_add_smul (X X' : Observables E) (Y : GradedObservables E d) :
    (X + X') • Y = X • Y + X' • Y :=
  gradedJet_injective (observableMul_add_left _ _ _)

instance : Module (Observables E) (GradedObservables E d) where
  one_smul Y := gradedJet_injective (observableOne_mul (isClassicalObservable_gradedJet Y))
  mul_smul X X' Y := gradedJet_injective (observableMul_assoc (isClassicalObservable_jet X)
    (isClassicalObservable_jet X') (isClassicalObservable_gradedJet Y))
  smul_add := gradedObservables_smul_add
  add_smul := gradedObservables_add_smul
  smul_zero X := by simpa using gradedObservables_smul_add X (0 : GradedObservables E d) 0
  zero_smul Y := by simpa using gradedObservables_add_smul 0 0 Y

instance : Module (Observables E)ᵐᵒᵖ (GradedObservables E d) :=
  Module.compHom _ ((RingHom.id (Observables E)).fromOpposite mul_comm)

instance : IsCentralScalar (Observables E) (GradedObservables E d) :=
  ⟨fun _ _ => rfl⟩

instance : IsScalarTower ℝ (Observables E) (GradedObservables E d) :=
  ⟨fun c _ _ => gradedJet_injective (observableMul_smul_left c _ _)⟩

variable {P : Kernel E 2} (hP : IsContractionKernel P)

/-- The **contraction** with a propagator on observables of degree `d`. -/
def gradedContraction : GradedObservables E d →ₗ[ℝ] GradedObservables E d where
  toFun X := ⟨observableContract P (gradedJet X), observableContract_mem hP X.2⟩
  map_add' _ _ := gradedJet_injective (observableContract_add P _ _)
  map_smul' _ _ := gradedJet_injective (observableContract_smul _ _)

/-- The Taylor coefficients of the contraction. -/
theorem gradedJet_gradedContraction (X : GradedObservables E d) :
    gradedJet (gradedContraction hP X) = observableContract P (gradedJet X) :=
  rfl

/-- The failure of the contraction to be a derivation is the bracket of the propagator. -/
theorem gradedJet_moduleFailure (X : Observables E) (Y : GradedObservables E d) :
    gradedJet (moduleFailure (contraction hP) (gradedContraction hP) X Y) =
      observableCross P (jet X) (gradedJet Y) := by
  have h := observableContract_observableMul hP.isSmoothKernel hP.apply_eq_zero
    (isClassicalObservable_jet X) (isClassicalObservable_gradedJet Y)
  rw [zero_mul, zpow_zero, one_smul] at h
  rw [moduleFailure, map_sub, map_sub, gradedJet_smul, gradedJet_smul, gradedJet_gradedContraction,
    gradedJet_gradedContraction, jet_contraction, gradedJet_smul, h]
  abel

/-- **The contraction is of second order on the observables of degree zero extended by those of
degree `d`.** -/
theorem isSecondOrder_extended_contraction :
    IsSecondOrder (extended (contraction hP) (gradedContraction (d := d) hP)) := by
  refine isSecondOrder_extended (isSecondOrder_contraction hP) (fun X Y Z => ?_) fun X Y Z => ?_
  · have h := observableCross_observableMul_left hP.isSmoothKernel
      (isClassicalObservable_jet X) (isClassicalObservable_jet Y)
      (isClassicalObservable_gradedJet Z)
    rw [zero_mul, zpow_zero, one_smul] at h
    refine gradedJet_injective ?_
    rw [gradedJet_moduleFailure, jet_mul, h, map_add, gradedJet_smul, gradedJet_smul,
      gradedJet_moduleFailure, gradedJet_moduleFailure]
  · have h := observableCross_observableMul_right_signed hP.isSmoothKernel hP.apply_eq_zero
      (isClassicalObservable_jet X) (isClassicalObservable_jet Y)
      (isClassicalObservable_gradedJet Z)
    rw [zero_mul, zpow_zero, one_smul] at h
    refine gradedJet_injective ?_
    rw [gradedJet_moduleFailure, gradedJet_smul, h, map_add, gradedJet_smul, gradedJet_smul,
      jet_failure_contraction, gradedJet_moduleFailure]

end Checks.ExponentialFlow
