/-
The contraction and the cross contraction on classical observables.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Cross
import Canon.Lemmas.FieldTheory.BV.Quantum.Kernel
import Canon.Lemmas.FieldTheory.BV.Quantum.SecondOrder.Algebra
import Mathlib.LinearAlgebra.Pi

/-!
# Contraction and cross contraction of observables

For a properly supported smooth kernel of degree `0` the contraction and the cross contraction
are additive operations on the observables with compact support; the cross terms and the right
hand sides of the flows of series of observables are sums of them.

## Main definitions and results

* `BVTheory.observableJets`, `BVTheory.observableContract`, `BVTheory.observableCross`
* `BVTheory.flowField_eq_jets`, `BVTheory.flowOperator_eq_jets`, `BVTheory.seriesCross_eq_jets`
-/

open scoped Manifold ContDiff
open Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {P : Kernel E 2} {d e : ℤ}

/-- The contraction of Taylor coefficients, zero on arrays that are not smooth. -/
def observableContract (P : Kernel E 2) (X : Jet E) : Jet E :=
  fun m => onSmooth (contract P (X (2 + m)))

/-- The cross terms of Taylor coefficients, zero on arrays that are not smooth. -/
def observableCross (P : Kernel E 2) (X Y : Jet E) : Jet E :=
  fun m => onSmooth (jetCross P X Y m)

/-- The cross terms as the sum over the degrees of the factors. -/
theorem observableCross_apply (P : Kernel E 2) (X Y : Jet E) (m : ℕ) :
    observableCross P X Y m = ∑ p : antidiagonal m, castFunctional (Finset.mem_antidiagonal.mp p.2)
      (onSmooth (crossContract P (X (1 + p.1.1)) (Y (1 + p.1.2)))) := by
  simp only [observableCross, jetCross, onSmooth_sum, castFunctional_onSmooth]

/-- The contraction is additive. -/
theorem observableContract_add (P : Kernel E 2) (X X' : Jet E) :
    observableContract P (X + X') = observableContract P X + observableContract P X' := by
  funext m w
  by_cases hw : IsSmoothKernel w
  · simp [observableContract, onSmooth_apply _ hw, contract, mul_add]
  · simp [observableContract, onSmooth_of_not _ hw]

/-- The cross terms are additive in the first factor. -/
theorem observableCross_add_left (P : Kernel E 2) (X X' Y : Jet E) :
    observableCross P (X + X') Y = observableCross P X Y + observableCross P X' Y := by
  funext m
  simp only [Pi.add_apply, observableCross_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => funext fun w => ?_
  by_cases hw : IsSmoothKernel (castKernel (Finset.mem_antidiagonal.mp p.2).symm w)
  · simp [castFunctional, onSmooth_apply _ hw, crossContract, tensor, mul_add,
      Finset.sum_add_distrib]
  · simp [castFunctional, onSmooth_of_not _ hw]

variable [IsManifold (𝓡 n) ∞ M] [T2Space M]

variable (E) in
/-- The Taylor sequences of observables of degree `d` with compact support. -/
def observableJets (d : ℤ) : Submodule ℝ (Jet E) :=
  Submodule.pi Set.univ fun k => observableTerms E k Set.univ d

/-- Membership is membership of each coefficient. -/
theorem mem_observableJets {X : Jet E} :
    X ∈ observableJets E d ↔ ∀ k, X k ∈ observableTerms E k Set.univ d := by
  simp [observableJets, Submodule.mem_pi]

/-- The members are the observables on the whole manifold. -/
theorem isClassicalObservable_of_mem {X : Jet E} (h : X ∈ observableJets E d) :
    IsClassicalObservable Set.univ d X :=
  isClassicalObservable_of_coeff (mem_observableJets.1 h)

/-- The product of observables is an observable. -/
theorem observableMul_mem_observableJets {X Y : Jet E} (hX : X ∈ observableJets E 0)
    (hY : Y ∈ observableJets E d) : observableMul X Y ∈ observableJets E d := by
  have h := observableMul_mem (isClassicalObservable_of_mem hX) (isClassicalObservable_of_mem hY)
  rw [zero_add] at h
  exact mem_observableJets.2 fun k => h.coeff k

/-- The product is additive in the second factor. -/
theorem observableMul_add_right {X Y Y' : Jet E} (hX : X ∈ observableJets E 0)
    (hY : Y ∈ observableJets E d) (hY' : Y' ∈ observableJets E d) :
    observableMul X (Y + Y') = observableMul X Y + observableMul X Y' := by
  have hm : ∀ {Z : Jet E}, Z ∈ observableJets E d → observableMul X Z = observableMul Z X :=
    fun hZ => by
      rw [observableMul_comm (isClassicalObservable_of_mem hX) (isClassicalObservable_of_mem hZ),
        zero_mul, Int.negOnePow_zero, one_smul]
  rw [hm (Submodule.add_mem _ hY hY'), hm hY, hm hY', observableMul_add_left]

variable (hP : IsContractionKernel P)
include hP

/-- The contraction of an observable is an observable. -/
theorem observableContract_mem {X : Jet E} (hX : X ∈ observableJets E d) :
    observableContract P X ∈ observableJets E d :=
  mem_observableJets.2 fun m =>
    contract_mem (mem_observableJets.1 hX (2 + m)) hP.isSmoothKernel hP.apply_eq_zero

/-- The cross terms of observables are an observable. -/
theorem observableCross_mem {X Y : Jet E} (hX : X ∈ observableJets E d)
    (hY : Y ∈ observableJets E e) : observableCross P X Y ∈ observableJets E (d + e) :=
  mem_observableJets.2 fun m => by
    rw [observableCross_apply]
    refine Submodule.sum_mem _ fun ⟨⟨a, b⟩, h⟩ _ => ?_
    obtain rfl : a + b = m := Finset.mem_antidiagonal.mp h
    obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_observableJets.1 hX (1 + a)
    exact (crossContract_mem hP.isSmoothKernel hP.isProper hP.apply_eq_zero h₁
      (hasProperSupport_of_isCompact h₂.isCompact_distSupport) h₃ h₄
      (mem_observableJets.1 hY (1 + b))).1

/-- The cross terms are additive in the second factor. -/
theorem observableCross_add_right {X Y Y' : Jet E} (hX : X ∈ observableJets E d)
    (hY : Y ∈ observableJets E e) (hY' : Y' ∈ observableJets E e) :
    observableCross P X (Y + Y') = observableCross P X Y + observableCross P X Y' := by
  funext m
  simp only [Pi.add_apply, observableCross_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => funext fun w => ?_
  by_cases hw : IsSmoothKernel (castKernel (Finset.mem_antidiagonal.mp p.2).symm w)
  · obtain ⟨hF, hFc, -, -⟩ := mem_observableJets.1 hX (1 + p.1.1)
    obtain ⟨hG, hGc, -, -⟩ := mem_observableJets.1 hY (1 + p.1.2)
    obtain ⟨hG', hGc', -, -⟩ := mem_observableJets.1 hY' (1 + p.1.2)
    have hpF := hasProperSupport_of_isCompact hFc.isCompact_distSupport
    simp only [Pi.add_apply, castFunctional, onSmooth_apply _ hw, crossContract_apply,
      ← mul_add, ← Finset.sum_add_distrib]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun π hπ => ?_)
    exact (isTensorAdmissible_crossArray hP.isSmoothKernel hP.isProper hpF
      (hasProperSupport_of_isCompact hGc.isCompact_distSupport) hπ hw
      (.inl hFc.isCompact_distSupport)).tensor_add_right
      (isTensorAdmissible_crossArray hP.isSmoothKernel hP.isProper hpF
        (hasProperSupport_of_isCompact hGc'.isCompact_distSupport) hπ hw
        (.inl hFc.isCompact_distSupport)) hF hG hG'
  · simp [castFunctional, onSmooth_of_not _ hw]

omit hP [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- The cross terms of series are sums of cross terms of coefficients. -/
theorem seriesCross_eq_jets (P : Kernel E 2) (A B : Series E) (i : ℕ) {m : ℕ} {w : Kernel E m}
    (hw : IsSmoothKernel w) :
    seriesCross P A B i m w = (∑ p ∈ antidiagonal i, observableCross P (A p.1) (B p.2)) m w := by
  simp [seriesCross, observableCross, Finset.sum_apply, onSmooth_apply _ hw]

omit hP [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- The linearised flow in terms of the operations on coefficients. -/
theorem flowOperator_eq_jets (P : Kernel E 2) (A O : Series E) (i : ℕ) :
    flowOperator P A O i = shiftSeq (observableContract P) O i +
        ∑ p ∈ antidiagonal i, observableCross P (A p.1) (O p.2) := by
  funext m w
  rcases i with _ | j <;> by_cases hw : IsSmoothKernel w <;>
    simp [flowOperator, shiftSeq, hbarShift, observableContract, observableCross, seriesCross,
      onSmooth, hw, Finset.sum_apply]

omit hP [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- The flow of interactions in terms of the operations on coefficients. -/
theorem flowField_eq_jets (P : Kernel E 2) (A : Series E) (i : ℕ) :
    flowField P A i = shiftSeq (observableContract P) A i +
        (1 / 2 : ℝ) • ∑ p ∈ antidiagonal i, observableCross P (A p.1) (A p.2) := by
  funext m w
  rcases i with _ | j <;> by_cases hw : IsSmoothKernel w <;>
    simp [flowField, shiftSeq, hbarShift, observableContract, observableCross, seriesCross,
      onSmooth, hw, Finset.sum_apply]

end BVTheory
