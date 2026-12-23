/-
The identities of two contractions and of the derivation with their cross contractions.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Leibniz
import Canon.Lemmas.FieldTheory.BV.Quantum.SecondOrder.Commute

/-!
# The signed identities of second order operators

For kernels `P`, `K` of degrees `a`, `b` the contractions commute up to sign and are of second
order, and the derivation of an operator is of first order.  These facts imply the first order
identity of the contractions and their cross terms, the identity of nested cross terms and the
rule by which the derivation passes a cross contraction.

## Main results

* `BVTheory.observableContract_observableCross_symm`: the first order identity.
* `BVTheory.observableCross_observableCross_symm`: the identity of nested cross terms.
* `BVTheory.IsOddFieldMap.observableDerivation_observableCross`: the derivative of cross terms.
-/

open scoped Manifold ContDiff
open Finset Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {U : Set M} {a b f g : ℤ} {P K : Kernel E 2} {Q : FieldOp E}
  {A B C X : Jet E}

/-- A sign is its own inverse. -/
theorem neg_one_zpow_sq (z : ℤ) : (-1 : ℝ) ^ z * (-1 : ℝ) ^ z = 1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]
  norm_num

/-- The contraction commutes with scalars. -/
theorem observableContract_smul (P : Kernel E 2) (r : ℝ) (X : Jet E) :
    observableContract P (r • X) = r • observableContract P X := funext fun m => funext fun w => by
  by_cases hw : IsSmoothKernel w
  · simp [observableContract, onSmooth_apply _ hw, contract, mul_left_comm]
  · simp [observableContract, onSmooth_of_not _ hw]

/-- The cross terms commute with scalars in the first factor. -/
theorem observableCross_smul_left (P : Kernel E 2) (r : ℝ) (X Y : Jet E) :
    observableCross P (r • X) Y = r • observableCross P X Y := funext fun m => funext fun w => by
  by_cases hw : IsSmoothKernel w
  · simp only [observableCross, Pi.smul_apply, smul_eq_mul, onSmooth_apply _ hw, jetCross,
      Finset.sum_apply, castFunctional, crossContract, tensor, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · simp [observableCross, onSmooth_of_not _ hw]

variable [IsManifold (𝓡 n) ∞ M] [T2Space M]

/-- Factors of degree zero pass every other. -/
theorem observableMul_comm_of_zero (hA : IsClassicalObservable U 0 A)
    (hX : IsClassicalObservable U f X) : observableMul A X = observableMul X A := by
  rw [observableMul_comm hA hX, zero_mul, Int.negOnePow_zero, one_smul]

/-- The product commutes with scalars in the second factor. -/
theorem observableMul_smul_right (hA : IsClassicalObservable U f A) (r : ℝ)
    (hX : IsClassicalObservable U g X) : observableMul A (r • X) = r • observableMul A X := by
  rw [observableMul_comm hA (show IsClassicalObservable U g (r • X) from
      isClassicalObservable_of_coeff fun k => Submodule.smul_mem _ r (hX.coeff k)),
    observableMul_comm hA hX, observableMul_smul_left, smul_comm r]

/-- The product is additive in the second factor, for summands of one degree. -/
theorem IsClassicalObservable.observableMul_add_right (hA : IsClassicalObservable U f A)
    (hX : IsClassicalObservable U g X) (hC : IsClassicalObservable U g C) :
    observableMul A (X + C) = observableMul A X + observableMul A C := by
  rw [observableMul_comm hA (show IsClassicalObservable U g (X + C) from
      isClassicalObservable_of_coeff fun k => Submodule.add_mem _ (hX.coeff k) (hC.coeff k)),
    observableMul_comm hA hX, observableMul_comm hA hC, observableMul_add_left, smul_add]

/-- The cross contraction of observables on one set is one on that set. -/
theorem IsClassicalObservable.observableCross_self (hK : IsSmoothKernel K)
    (hKe : ∀ x α, E.wordDegree α ≠ b → K x α = 0) (hA : IsClassicalObservable U f A)
    (hB : IsClassicalObservable U g B) :
    IsClassicalObservable U (f + g + b) (BVTheory.observableCross K A B) := by
  simpa using hA.observableCross hK hKe hB

/-- **The first order identity of two contractions.** -/
theorem observableContract_observableCross_symm (hP : IsSmoothKernel P)
    (hPa : ∀ x α, E.wordDegree α ≠ a → P x α = 0) (hK : IsSmoothKernel K)
    (hKb : ∀ x α, E.wordDegree α ≠ b → K x α = 0) (hA : IsClassicalObservable U f A)
    (hB : IsClassicalObservable U g B) :
    observableContract P (observableCross K A B) +
        (-1 : ℝ) ^ (b * g) • observableCross P (observableContract K A) B +
        observableCross P A (observableContract K B) =
      (-1 : ℝ) ^ (a * b) • (observableContract K (observableCross P A B) +
        (-1 : ℝ) ^ (a * g) • observableCross K (observableContract P A) B +
        observableCross K A (observableContract P B)) := by
  have hAK := hA.observableContract hK hKb
  have hBK := hB.observableContract hK hKb
  have hAP := hA.observableContract hP hPa
  have hBP := hB.observableContract hP hPa
  have e := observableContract_comm hP hK hPa hKb (observableMul_mem hA hB)
  simp only [observableContract_observableMul hK hKb hA hB,
    observableContract_observableMul hP hPa hA hB, observableContract_add,
    observableContract_smul, observableContract_observableMul hP hPa hAK hB,
    observableContract_observableMul hP hPa hA hBK,
    observableContract_observableMul hK hKb hAP hB,
    observableContract_observableMul hK hKb hA hBP] at e
  rw [observableContract_comm hP hK hPa hKb hA, observableContract_comm hP hK hPa hKb hB,
    observableMul_smul_left, observableMul_smul_right hA _ (hBP.observableContract hK hKb)] at e
  funext m w
  have ew := congrFun (congrFun e m) w
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), mul_comm b a] at ew ⊢
  linear_combination ew + ((-1 : ℝ) ^ (b * g) *
    observableMul (observableContract K A) (observableContract P B) m w) *
      neg_one_zpow_sq (a * b)

/-- **The identity of nested cross terms** of two contractions. -/
theorem observableCross_observableCross_symm (hP : IsSmoothKernel P)
    (hPa : ∀ x α, E.wordDegree α ≠ a → P x α = 0) (hK : IsSmoothKernel K)
    (hKb : ∀ x α, E.wordDegree α ≠ b → K x α = 0) (hA : IsClassicalObservable U 0 A)
    (hB : IsClassicalObservable U 0 B) (hC : IsClassicalObservable U g C) :
    observableCross P A (observableCross K B C) + observableCross P B (observableCross K A C) +
        (-1 : ℝ) ^ (b * g) • observableCross P (observableCross K A B) C =
      (-1 : ℝ) ^ (a * b) • (observableCross K A (observableCross P B C) +
        observableCross K B (observableCross P A C) +
        (-1 : ℝ) ^ (a * g) • observableCross K (observableCross P A B) C) := by
  have hAB : IsClassicalObservable U 0 (observableMul A B) := by simpa using observableMul_mem hA hB
  have hAK := hA.observableContract hK hKb
  have hBK := hB.observableContract hK hKb
  have hAP := hA.observableContract hP hPa
  have hBP := hB.observableContract hP hPa
  have hCK := hC.observableContract hK hKb
  have hCP := hC.observableContract hP hPa
  have hKBC := hB.observableCross_self hK hKb hC
  have hKAC := hA.observableCross_self hK hKb hC
  have hPBC := hB.observableCross_self hP hPa hC
  have hPAC := hA.observableCross_self hP hPa hC
  have eAB := observableContract_observableCross_symm hP hPa hK hKb hAB hC
  have eA := congrArg (observableMul · B)
    (observableContract_observableCross_symm hP hPa hK hKb hA hC)
  have eB := congrArg (observableMul · A)
    (observableContract_observableCross_symm hP hPa hK hKb hB hC)
  simp only [observableMul_add_left, observableMul_smul_left] at eA eB
  simp only [observableCross_observableMul_left hK hA hB hC,
    observableCross_observableMul_left hP hA hB hC, observableCross_observableMul_left hK hA hB hCP,
    observableCross_observableMul_left hP hA hB hCK, observableContract_add,
    observableContract_observableMul hP hPa hA hKBC,
    observableContract_observableMul hP hPa hB hKAC,
    observableContract_observableMul hK hKb hA hPBC,
    observableContract_observableMul hK hKb hB hPAC,
    observableContract_observableMul hK hKb hA hB, observableContract_observableMul hP hPa hA hB,
    mul_zero, zero_mul, zpow_zero, one_smul, observableCross_add_left,
    observableCross_observableMul_left hP hAK hB hC,
    observableCross_observableMul_left hP hA hBK hC,
    observableCross_observableMul_left hK hAP hB hC,
    observableCross_observableMul_left hK hA hBP hC,
    observableMul_comm_of_zero hA (hKBC.observableContract hP hPa),
    observableMul_comm_of_zero hB (hKAC.observableContract hP hPa),
    observableMul_comm_of_zero hA (hPBC.observableContract hK hKb),
    observableMul_comm_of_zero hB (hPAC.observableContract hK hKb),
    observableMul_comm_of_zero hA (hBK.observableCross_self hP hPa hC),
    observableMul_comm_of_zero hB (hAK.observableCross_self hP hPa hC),
    observableMul_comm_of_zero hA (hBP.observableCross_self hK hKb hC),
    observableMul_comm_of_zero hB (hAP.observableCross_self hK hKb hC),
    observableMul_comm_of_zero hA (hB.observableCross_self hP hPa hCK),
    observableMul_comm_of_zero hB (hA.observableCross_self hP hPa hCK),
    observableMul_comm_of_zero hA (hB.observableCross_self hK hKb hCP),
    observableMul_comm_of_zero hB (hA.observableCross_self hK hKb hCP)] at eAB
  funext m w
  have w₁ := congrFun (congrFun eAB m) w
  have w₂ := congrFun (congrFun eA m) w
  have w₃ := congrFun (congrFun eB m) w
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, zero_add, mul_comm b a,
    zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)] at w₁ w₂ w₃ ⊢
  linear_combination w₁ - w₂ - w₃ + ((-1 : ℝ) ^ (b * g) *
    (observableMul (observableContract K A) (observableCross P B C) m w +
      observableMul (observableContract K B) (observableCross P A C) m w)) *
      neg_one_zpow_sq (a * b)

/-- **The derivative of cross terms**: the derivation acts on both factors and on the kernel. -/
theorem IsOddFieldMap.observableDerivation_observableCross (hQ : IsOddFieldMap a Q)
    (hK : IsSmoothKernel K) (hKb : ∀ x α, E.wordDegree α ≠ b → K x α = 0)
    (hA : IsClassicalObservable univ f A) (hB : IsClassicalObservable univ g B) :
    observableDerivation Q (observableCross K A B) =
      observableCross K (observableDerivation Q A) B +
        (-1 : ℝ) ^ f • observableCross K A (observableDerivation Q B) +
        (-1 : ℝ) ^ (f + g) • observableCross (∑ j, applyAt 1 Q j K) A B := by
  have hq : IsSmoothKernel (∑ j, applyAt 1 Q j K) :=
    isSmoothKernel_sum _ fun j _ => hQ.isProperFieldMap.isSmoothKernel_applyAt 1 j hK
  have hqe := hQ.applyAt_kernel_apply hK hKb
  have hdA := hQ.mem hA
  have hdB := hQ.mem hB
  have e := hQ.observableContract_observableDerivation hK hKb (observableMul_mem hA hB)
  have eA := congrArg (observableMul · B) (hQ.observableContract_observableDerivation hK hKb hA)
  have eB := congrArg (observableMul A) (hQ.observableContract_observableDerivation hK hKb hB)
  simp only [hQ.observableDerivation_observableMul hA hB, observableContract_add,
    observableContract_smul, observableContract_observableMul hK hKb hdA hB,
    observableContract_observableMul hK hKb hA hdB,
    observableContract_observableMul hK hKb hA hB,
    observableContract_observableMul hq hqe hA hB, observableDerivation_add,
    observableDerivation_smul,
    hQ.observableDerivation_observableMul (hA.observableContract hK hKb) hB,
    hQ.observableDerivation_observableMul hA (hB.observableContract hK hKb)] at e
  have hqB : IsClassicalObservable univ (g + b + a) (observableContract (∑ j, applyAt 1 Q j K) B) :=
    by simpa [add_assoc] using hB.observableContract hq hqe
  simp only [observableMul_add_left, observableMul_smul_left] at eA
  replace eB := eB.trans (hA.observableMul_add_right
    (hQ.mem (hB.observableContract hK hKb))
    (isClassicalObservable_of_coeff fun k => Submodule.smul_mem _ _ (hqB.coeff k)))
  rw [observableMul_smul_right hA _ hqB] at eB
  funext m w
  have w₁ := congrFun (congrFun e m) w
  have w₂ := congrFun (congrFun eA m) w
  have w₃ := congrFun (congrFun eB m) w
  have hs : ∀ z, (-1 : ℝ) ^ (a * z) = (-1 : ℝ) ^ z := fun z => by
    rw [zpow_mul, hQ.odd.neg_one_zpow]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, add_mul, mul_comm b a, hs,
    zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one] at w₁ w₂ w₃ ⊢
  linear_combination -w₁ + (-1 : ℝ) ^ (b * g) * w₂ + (-1 : ℝ) ^ f * w₃ +
    ((-1 : ℝ) ^ (b * g) * (-1 : ℝ) ^ f *
      observableMul (observableContract (∑ j, applyAt 1 Q j K) A) B m w) * neg_one_zpow_sq g

/-- The derivative of cross terms under a differential operator. -/
theorem observableDerivation_observableCross (hQ : IsFieldOperator 1 Q) (hK : IsSmoothKernel K)
    (hKb : ∀ x α, E.wordDegree α ≠ b → K x α = 0) (hA : IsClassicalObservable U f A)
    (hB : IsClassicalObservable U g B) :
    observableDerivation Q (observableCross K A B) =
      observableCross K (observableDerivation Q A) B +
        (-1 : ℝ) ^ f • observableCross K A (observableDerivation Q B) +
        (-1 : ℝ) ^ (f + g) • observableCross (∑ j, applyAt 1 Q j K) A B :=
  (hQ.isOddFieldMap odd_one).observableDerivation_observableCross hK hKb
    (isClassicalObservable_of_coeff fun k => observableTerms_mono (subset_univ U) (hA.coeff k))
    (isClassicalObservable_of_coeff fun k => observableTerms_mono (subset_univ U) (hB.coeff k))

end BVTheory
