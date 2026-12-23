/-
The right hand sides of two flows of interactions, and the defect of the master equation.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Series

/-!
# The defect of the master equation

The right hand sides of the flows of interactions with two kernels commute as vector fields.  So the
defect `Q A + F_K A` of the master equation of an interaction with compact supports changes along
the flow by the operator of the linearised flow.

## Main definitions and results

* `BVTheory.flowOperator_flowField_comm`: the right hand sides of two flows.
* `BVTheory.masterDefect`, `BVTheory.flowOperator_masterDefect`: the defect and its change.
-/

open scoped Manifold ContDiff
open Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M} {U : Set M} {a b : ℤ}
  {P K : Kernel E 2} {Q : FieldOp E} {A : Series E}

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- The **defect** `Q A + ħ ∂_K A + ½ {A, A}_K` of the master equation for an interaction `A`. -/
def masterDefect (Q : FieldOp E) (K : Kernel E 2) (A : Series E) : Series E :=
  fun i => observableDerivation Q (A i) + flowField K A i

/-- The right hand side of the flow of an interaction with compact supports is a series of
observables. -/
theorem isClassicalObservable_flowField (hK : IsSmoothKernel K)
    (hKe : ∀ x α, E.wordDegree α ≠ b → K x α = 0) (hA : ∀ j, IsClassicalObservable U 0 (A j))
    (i : ℕ) : IsClassicalObservable U b (flowField K A i) :=
  isClassicalObservable_of_coeff fun m => by
    rw [flowField_eq_jets]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
    · rcases i with _ | j
      · exact Submodule.zero_mem _
      · simpa [shiftSeq] using ((hA j).observableContract hK hKe).coeff m
    · rw [Finset.sum_apply]
      exact Submodule.sum_mem _ fun q _ => by
        simpa using ((hA q.1).observableCross_self hK hKe (hA q.2)).coeff m

/-- The defect of the master equation for an interaction with compact supports is a series of
observables of degree one. -/
theorem isClassicalObservable_masterDefect (hQ : IsFieldOperator 1 Q) (hK : IsSmoothKernel K)
    (hKe : ∀ x α, E.wordDegree α ≠ 1 → K x α = 0) (hA : ∀ j, IsClassicalObservable U 0 (A j))
    (i : ℕ) : IsClassicalObservable U 1 (masterDefect Q K A i) :=
  isClassicalObservable_of_coeff fun m => Submodule.add_mem _
    (by simpa using ((hA i).observableDerivation hQ).coeff m)
    ((isClassicalObservable_flowField hK hKe hA i).coeff m)

/-- The expansion of the derivative of the right hand side of one flow along another. -/
theorem flowOperator_flowField_eq (hP : IsSmoothKernel P) (hK : IsSmoothKernel K)
    (hKe : ∀ x α, E.wordDegree α ≠ b → K x α = 0) (hA : ∀ j, IsClassicalObservable U 0 (A j))
    (i : ℕ) :
    flowOperator P A (flowField K A) i =
      shiftSeq (observableContract P) (shiftSeq (observableContract K) A) i +
        (1 / 2 : ℝ) • shiftSeq id (fun j => ∑ q ∈ antidiagonal j,
          (observableContract P (observableCross K (A q.1) (A q.2)) +
            observableCross P (observableContract K (A q.1)) (A q.2) +
            observableCross P (A q.1) (observableContract K (A q.2)))) i +
        (1 / 6 : ℝ) • ∑ c ∈ antidiagonal i, ∑ r ∈ antidiagonal c.1,
          (observableCross P (A r.1) (observableCross K (A r.2) (A c.2)) +
            observableCross P (A r.2) (observableCross K (A r.1) (A c.2)) +
            observableCross P (observableCross K (A r.1) (A r.2)) (A c.2)) := by
  have hKA : ∀ r s, IsClassicalObservable U b (observableCross K (A r) (A s)) := fun r s => by
    simpa using (hA r).observableCross_self hK hKe (hA s)
  have hCA : ∀ j, IsClassicalObservable U b (observableContract K (A j)) := fun j => by
    simpa using (hA j).observableContract hK hKe
  have hlow : shiftSeq (observableContract P) (flowField K A) i =
      shiftSeq (observableContract P) (shiftSeq (observableContract K) A) i +
        (1 / 2 : ℝ) • shiftSeq id (fun j => ∑ q ∈ antidiagonal j,
          observableContract P (observableCross K (A q.1) (A q.2))) i := by
    rcases i with _ | j
    · simp [shiftSeq]
    · show observableContract P (flowField K A j) = _
      rw [flowField_eq_jets, observableContract_add, observableContract_smul,
        observableContract_finsetSum]
      rfl
  have hcross : ∑ q ∈ antidiagonal i, observableCross P (A q.1) (flowField K A q.2) =
      ∑ q ∈ antidiagonal i, observableCross P (flowField K A q.1) (A q.2) := by
    rw [← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.sum_congr rfl fun q _ => observableCross_comm_of_zero hP (hA _)
      (isClassicalObservable_flowField hK hKe hA _)
  have hhalf : ∀ j, ∑ q ∈ antidiagonal j, observableCross P (A q.1) (observableContract K (A q.2)) =
      ∑ q ∈ antidiagonal j, observableCross P (observableContract K (A q.1)) (A q.2) := fun j => by
    rw [← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.sum_congr rfl fun q _ => observableCross_comm_of_zero hP (hA _) (hCA _)
  have h₁ : ∑ c ∈ antidiagonal i, ∑ r ∈ antidiagonal c.1,
        observableCross P (A r.1) (observableCross K (A r.2) (A c.2)) =
      ∑ c ∈ antidiagonal i, ∑ r ∈ antidiagonal c.1,
        observableCross P (observableCross K (A r.1) (A r.2)) (A c.2) := by
    rw [sum_antidiagonal_triple i fun x y z =>
      observableCross P (A x) (observableCross K (A y) (A z)), ← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ =>
      observableCross_comm_of_zero hP (hA _) (hKA _ _)
  have h₂ : ∑ c ∈ antidiagonal i, ∑ r ∈ antidiagonal c.1,
        observableCross P (A r.2) (observableCross K (A r.1) (A c.2)) =
      ∑ c ∈ antidiagonal i, ∑ r ∈ antidiagonal c.1,
        observableCross P (observableCross K (A r.1) (A r.2)) (A c.2) := by
    rw [← h₁]
    exact Finset.sum_congr rfl fun c _ => Finset.Nat.sum_antidiagonal_swap
      (f := fun r => observableCross P (A r.1) (observableCross K (A r.2) (A c.2)))
  rw [flowOperator_eq_jets, hlow, hcross]
  simp only [flowField_eq_jets, observableCross_add_left, observableCross_smul_left,
    observableCross_finsetSum_left, Finset.sum_add_distrib, sum_observableCross_shiftSeq_left,
    ← Finset.smul_sum, hhalf, h₁, h₂]
  rcases i with _ | j
  · simp only [shiftSeq]
    module
  · simp only [shiftSeq, id]
    module

/-- **The right hand sides of two flows commute**: the derivative of the one along the other is, up
to the sign of passing, that of the other along the one. -/
theorem flowOperator_flowField_comm (hP : IsSmoothKernel P)
    (hPe : ∀ x α, E.wordDegree α ≠ a → P x α = 0) (hK : IsSmoothKernel K)
    (hKe : ∀ x α, E.wordDegree α ≠ b → K x α = 0) (hA : ∀ j, IsClassicalObservable U 0 (A j))
    (i : ℕ) :
    flowOperator P A (flowField K A) i =
      (-1 : ℝ) ^ (a * b) • flowOperator K A (flowField P A) i := by
  rw [flowOperator_flowField_eq hP hK hKe hA, flowOperator_flowField_eq hK hP hPe hA, smul_add,
    smul_add, smul_comm _ (1 / 2 : ℝ), smul_comm _ (1 / 6 : ℝ)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (congrArg _ ?_)) (congrArg _ ?_)
  · rcases i with _ | _ | j
    · simp [shiftSeq]
    · funext m w
      simp [shiftSeq, observableContract, onSmooth, contract]
    · exact observableContract_comm hP hK hPe hKe (hA j)
  · rcases i with _ | j
    · simp [shiftSeq]
    · simp only [shiftSeq, id, Finset.smul_sum]
      exact Finset.sum_congr rfl fun q _ => by
        simpa using observableContract_observableCross_symm hP hPe hK hKe (hA q.1) (hA q.2)
  · simp only [Finset.smul_sum]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => by
      simpa using observableCross_observableCross_symm hP hPe hK hKe (hA r.1) (hA r.2) (hA c.2)

/-- **The change of the defect** of the master equation along the flow with a kernel `P` of degree
zero, when `K` moves by minus the derivative of `P`. -/
theorem flowOperator_masterDefect (hQ : IsFieldOperator 1 Q) (hP : IsSmoothKernel P)
    (hPe : ∀ x α, E.wordDegree α ≠ 0 → P x α = 0) (hK : IsSmoothKernel K)
    (hKe : ∀ x α, E.wordDegree α ≠ 1 → K x α = 0) (hA : ∀ j, IsClassicalObservable U 0 (A j))
    (i : ℕ) :
    flowOperator P A (masterDefect Q K A) i =
      observableDerivation Q (flowField P A i) + flowOperator K A (flowField P A) i -
        flowField (∑ j, applyAt 1 Q j P) A i := by
  have hQA : ∀ j, IsClassicalObservable U 1 (observableDerivation Q (A j)) := fun j => by
    simpa using (hA j).observableDerivation hQ
  have hFA := isClassicalObservable_flowField hK hKe hA
  have hadd : flowOperator P A (masterDefect Q K A) i =
      flowOperator P A (fun j => observableDerivation Q (A j)) i +
        flowOperator P A (flowField K A) i := by
    have h : ∀ q : ℕ × ℕ, observableCross P (A q.1)
        (observableDerivation Q (A q.2) + flowField K A q.2) =
          observableCross P (A q.1) (observableDerivation Q (A q.2)) +
            observableCross P (A q.1) (flowField K A q.2) := fun q => by
      have hs : IsClassicalObservable U 1 (observableDerivation Q (A q.2) + flowField K A q.2) :=
        isClassicalObservable_of_coeff fun k =>
          Submodule.add_mem _ ((hQA q.2).coeff k) ((hFA q.2).coeff k)
      rw [observableCross_comm_of_zero hP (hA _) hs, observableCross_add_left,
        observableCross_comm_of_zero hP (hA _) (hQA _),
        observableCross_comm_of_zero hP (hA _) (hFA _)]
    simp only [flowOperator_eq_jets, masterDefect, h, Finset.sum_add_distrib]
    rcases i with _ | j
    · simp only [shiftSeq]
      abel
    · simp only [shiftSeq, masterDefect, observableContract_add]
      abel
  have hflip : ∑ q ∈ antidiagonal i, observableCross P (observableDerivation Q (A q.1)) (A q.2) =
      ∑ q ∈ antidiagonal i, observableCross P (A q.1) (observableDerivation Q (A q.2)) := by
    rw [← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.sum_congr rfl fun q _ => (observableCross_comm_of_zero hP (hA _) (hQA _)).symm
  have hsum : observableDerivation Q (∑ q ∈ antidiagonal i, observableCross P (A q.1) (A q.2)) =
      ∑ q ∈ antidiagonal i, observableDerivation Q (observableCross P (A q.1) (A q.2)) :=
    map_sum (AddMonoidHom.mk' (observableDerivation Q) (observableDerivation_add Q)) _ _
  have hder : observableDerivation Q (flowField P A i) =
      flowOperator P A (fun j => observableDerivation Q (A j)) i +
        flowField (∑ j, applyAt 1 Q j P) A i := by
    rw [flowField_eq_jets, observableDerivation_add, observableDerivation_smul, hsum]
    simp only [observableDerivation_observableCross hQ hP hPe (hA _) (hA _), add_zero, zpow_zero,
      one_smul, Finset.sum_add_distrib, hflip, flowOperator_eq_jets, flowField_eq_jets]
    rcases i with _ | j
    · have h0 : observableDerivation Q (0 : Jet E) = 0 := by
        simpa using observableDerivation_smul Q 0 0
      simp only [shiftSeq, h0]
      module
    · have h := observableContract_observableDerivation hQ hP hPe (hA j)
      rw [zero_add, zpow_one, neg_one_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq] at h
      simp only [shiftSeq, ← h]
      module
  rw [hadd, flowOperator_flowField_comm hP hPe hK hKe hA, zero_mul, zpow_zero, one_smul, hder]
  abel

end BVTheory
