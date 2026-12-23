/-
The differential of the quantum observables of a free theory.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.FromScale.DefectFlow
import Canon.Lemmas.FieldTheory.BV.Quantum.OddMap.Anticommutator
import Canon.Lemmas.FieldTheory.BV.Quantum.OddMap.DegreeZero

/-!
# The differential of a free theory

At one scale the differential of the quantum observables of a free theory is the derivation of the
differential of the fields and the contraction with the kernel of the BV Laplacian.  Its commutator
with the derivation of a map of degree `-1` is the derivation of the commutator on fields and the
contraction with the image of the kernel.

## Main results

* `BVTheory.scaleDifferential_zero`: the differential.
* `BVTheory.scaleDifferential_commutator`: the commutator.
-/

open scoped Manifold ContDiff
open Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {p : ℤ} {K : Kernel E 2}
  {A Q : FieldOp E} {X : Series E}

/-- The coderivation of an operator of degree zero by minus the operator. -/
theorem IsFieldOperator.neg_sum_applyAt_neg (hQ : IsFieldOperator 0 Q) {Y : Jet E}
    (hY : IsClassicalObservable univ p Y) {m : ℕ} {w : Kernel E m} (hw : IsSmoothKernel w) :
    -∑ j, Y m (applyAt 0 (-Q) j w) = coderivation 0 (linearInsertion Q) Y m w := by
  have h (j : Fin m) : applyAt 0 (-Q) j w = (-1 : ℝ) • applyAt 0 Q j w := funext₂ fun x α => by
    simp [applyAt_eq]
  simp only [h, (hY.isDistribution m).map_smul _ _ ((isAdmissible_iff
    (hY.hasCompactSupportIn m).isCompact_distSupport).2
      (hQ.isProperFieldMap.isSmoothKernel_applyAt 0 _ hw)), neg_one_mul, sum_neg_distrib, neg_neg]
  exact (hQ.isProperFieldMap.coderivation_linearInsertion hQ.isHomogeneousFieldMap hY hw).symm

variable (hK : IsSmoothKernel K)
  (hKp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport K ∩ {x | x j ∈ C}))
  (hKe : ∀ x α, E.wordDegree α ≠ 1 → K x α = 0)
  (hX : ∀ i, IsClassicalObservable univ p (X i))
include hK hKp hKe hX

/-- **The differential along the interaction zero.** -/
theorem scaleDifferential_zero (i : ℕ) : scaleDifferential Q K 0 X i =
    observableDerivation Q (X i) + (-1 : ℝ) ^ p • shiftSeq (observableContract K) X i := by
  funext m
  rw [scaleDifferential_eq hK hKp hKe (isInteraction_zero_series E) (fun j => (hX j).coeff),
    flowOperator_eq_jets]
  simp [observableCross_zero_left, observableDerivation]

/-- **The commutator with the derivation of a map of degree `-1`.** -/
theorem scaleDifferential_commutator (hQ : IsOddFieldMap 1 Q) (hA : IsOddFieldMap (-1) A) (i m : ℕ)
    {w : Kernel E m} (hw : IsSmoothKernel w) :
    scaleDifferential Q K 0 (fun i => observableDerivation A (X i)) i m w +
        observableDerivation A (scaleDifferential Q K 0 X i) m w =
      -∑ j, X i m (applyAt 0 (fun u => Q (A u) + A (Q u)) j w) +
        shiftSeq (observableContract (∑ j, applyAt 1 A j K)) X i m w := by
  have h1 : observableDerivation Q (observableDerivation A (X i)) m w +
      observableDerivation A (observableDerivation Q (X i)) m w = _ :=
    hQ.opDerivationSmooth_anticomm hA ((hX i).isDistribution m)
      ((hX i).hasCompactSupportIn m).isCompact_distSupport hw
  have h2 : (-1 : ℝ) ^ (p + -1) = -(-1) ^ p := by
    rw [zpow_add₀ (by norm_num), zpow_neg_one, inv_neg_one, mul_neg_one]
  have h3 : (-1 : ℝ) ^ p * (-1) ^ p = 1 := by
    rw [← zpow_add₀ (by norm_num), Even.neg_one_zpow ⟨p, rfl⟩]
  have h4 : (-1 : ℝ) ^ (p + 1) = -(-1) ^ p := by
    rw [zpow_add₀ (by norm_num), zpow_one, mul_neg_one]
  rw [scaleDifferential_zero hK hKp hKe hX,
    scaleDifferential_zero hK hKp hKe fun i => hA.mem (hX i), observableDerivation_add,
    observableDerivation_smul, h2]
  have h5 : observableDerivation A (shiftSeq (observableContract K) X i) m w -
      shiftSeq (observableContract K) (fun i => observableDerivation A (X i)) i m w =
        (-1) ^ p * shiftSeq (observableContract (∑ j, applyAt 1 A j K)) X i m w := by
    rcases i with _ | i
    · simp [shiftSeq, observableDerivation]
    · simp only [shiftSeq, hA.observableContract_observableDerivation hK hKe (hX i), h4]
      simp
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination h1 + (-1) ^ p * h5 +
    shiftSeq (observableContract (∑ j, applyAt 1 A j K)) X i m w * h3

end BVTheory
