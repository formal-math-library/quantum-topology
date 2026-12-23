/-
The algebra of observables of degree zero and the contraction on it.
-/
import Canon.Lemmas.Checks.ExponentialFlow.SecondOrder
import Canon.Lemmas.FieldTheory.BV.Quantum.SecondOrder

/-!
# The algebra of observables of degree zero

The observables of degree zero with compact support are a commutative real algebra, and the
contraction with a propagator is an operator of second order on it: its failure to be a derivation
is the bracket of the propagator.

## Main definitions

* `Checks.ExponentialFlow.Observables E`: the algebra.
* `Checks.ExponentialFlow.contraction`: the contraction.

## Main results

* `Checks.ExponentialFlow.isSecondOrder_contraction`: it is of second order.
-/

open BVTheory
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Checks.ExponentialFlow

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M}

variable (E) in
/-- The **algebra of observables** of degree zero with compact support. -/
def Observables : Type u :=
  ↥(observableJets E 0)

instance : AddCommGroup (Observables E) :=
  inferInstanceAs (AddCommGroup ↥(observableJets E 0))

instance : Module ℝ (Observables E) :=
  inferInstanceAs (Module ℝ ↥(observableJets E 0))

/-- The Taylor coefficients of an observable. -/
def jet : Observables E →ₗ[ℝ] Jet E :=
  (observableJets E 0).subtype

/-- An observable is given by its Taylor coefficients. -/
theorem jet_injective : Function.Injective (jet (E := E)) :=
  Subtype.val_injective

/-- The Taylor coefficients are those of an observable. -/
theorem jet_mem (X : Observables E) : jet X ∈ observableJets E 0 :=
  X.2

/-- The Taylor coefficients as a classical observable. -/
theorem isClassicalObservable_jet (X : Observables E) : IsClassicalObservable Set.univ 0 (jet X) :=
  isClassicalObservable_of_mem X.2

instance : Mul (Observables E) :=
  ⟨fun X Y => ⟨observableMul (jet X) (jet Y), observableMul_mem_observableJets X.2 Y.2⟩⟩

instance : One (Observables E) :=
  ⟨⟨observableOne E, mem_observableJets.2 fun k => (observableOne_mem Set.univ).coeff k⟩⟩

/-- The Taylor coefficients of a product. -/
theorem jet_mul (X Y : Observables E) : jet (X * Y) = observableMul (jet X) (jet Y) :=
  rfl

/-- The Taylor coefficients of the unit. -/
theorem jet_one : jet (1 : Observables E) = observableOne E :=
  rfl

/-- The product is commutative. -/
theorem observables_mul_comm (X Y : Observables E) : X * Y = Y * X :=
  jet_injective (by
    rw [jet_mul, observableMul_comm (isClassicalObservable_jet X) (isClassicalObservable_jet Y),
      zero_mul, Int.negOnePow_zero, one_smul, jet_mul])

/-- The product is distributive. -/
theorem observables_add_mul (X Y Z : Observables E) : (X + Y) * Z = X * Z + Y * Z :=
  jet_injective (observableMul_add_left _ _ _)

/-- The unit is one. -/
theorem observables_one_mul (X : Observables E) : 1 * X = X :=
  jet_injective (observableOne_mul (isClassicalObservable_jet X))

instance : CommRing (Observables E) where
  __ := (inferInstance : AddCommGroup (Observables E))
  left_distrib X Y Z := by
    rw [observables_mul_comm X, observables_add_mul, observables_mul_comm Y,
      observables_mul_comm Z]
  right_distrib := observables_add_mul
  zero_mul X := by simpa using observables_add_mul 0 0 X
  mul_zero X := by
    rw [observables_mul_comm]
    simpa using observables_add_mul 0 0 X
  mul_assoc X Y Z := jet_injective (observableMul_assoc (isClassicalObservable_jet X)
    (isClassicalObservable_jet Y) (isClassicalObservable_jet Z))
  one_mul := observables_one_mul
  mul_one X := by rw [observables_mul_comm, observables_one_mul]
  mul_comm := observables_mul_comm

instance : Algebra ℝ (Observables E) :=
  Algebra.ofModule (fun c X Y => jet_injective (observableMul_smul_left c _ _)) fun c X Y => by
    rw [mul_comm, mul_comm X]
    exact jet_injective (observableMul_smul_left c _ _)

variable {P : Kernel E 2}

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- The contraction of Taylor coefficients commutes with scalars. -/
theorem observableContract_smul (c : ℝ) (X : Jet E) :
    observableContract P (c • X) = c • observableContract P X := by
  funext m w
  by_cases hw : IsSmoothKernel w
  · simp [observableContract, onSmooth_apply _ hw, contract, mul_left_comm]
  · simp [observableContract, onSmooth_of_not _ hw]

/-- The **contraction** with a propagator on observables. -/
def contraction (hP : IsContractionKernel P) : Observables E →ₗ[ℝ] Observables E where
  toFun X := ⟨observableContract P (jet X), observableContract_mem hP X.2⟩
  map_add' _ _ := jet_injective (observableContract_add P _ _)
  map_smul' _ _ := jet_injective (observableContract_smul _ _)

variable (hP : IsContractionKernel P)

/-- The Taylor coefficients of the contraction. -/
theorem jet_contraction (X : Observables E) :
    jet (contraction hP X) = observableContract P (jet X) :=
  rfl

/-- The failure of the contraction to be a derivation is the bracket of the propagator. -/
theorem jet_failure_contraction (X Y : Observables E) :
    jet (failure (contraction hP) X Y) = observableCross P (jet X) (jet Y) := by
  have h := observableContract_observableMul hP.isSmoothKernel hP.apply_eq_zero
    (isClassicalObservable_jet X) (isClassicalObservable_jet Y)
  rw [zero_mul, zpow_zero, one_smul] at h
  rw [failure, map_sub, map_sub, jet_mul, jet_mul, jet_contraction, jet_contraction,
    jet_contraction, jet_mul, h]
  abel

/-- **The contraction is an operator of second order.** -/
theorem isSecondOrder_contraction : IsSecondOrder (contraction hP) := fun X Y Z => by
  have h := observableCross_observableMul_left hP.isSmoothKernel
    (isClassicalObservable_jet X) (isClassicalObservable_jet Y) (isClassicalObservable_jet Z)
  rw [zero_mul, zpow_zero, one_smul] at h
  refine jet_injective ?_
  rw [jet_failure_contraction, jet_mul, h, map_add, jet_mul, mul_comm _ Y, jet_mul,
    jet_failure_contraction, jet_failure_contraction]

end Checks.ExponentialFlow
