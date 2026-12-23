import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Leibniz
import Canon.Lemmas.FieldTheory.BV.Quantum.SecondOrder.Product

/-!
# The contraction has order two

On a product of formal functionals the contraction with a smooth kernel acts on each factor, and the
remaining terms are the cross contractions, in which one derivative falls on each factor.  So the
contraction is a differential operator of order two.  The derivation of an operator on the fields
has order one: it obeys the Leibniz rule.

## Main results

* `BVTheory.contract_jetMul`: the contraction of a product.
* `BVTheory.opDerivation_jetMul`: the derivation of a product.
* `BVTheory.opDerivation_apply_eq`: the derivation on functionals of a given degree.
-/

open scoped Manifold ContDiff
open Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {U V : Set M} {e f g : ℤ} {m : ℕ}
  {K : Kernel E 2} {A B : Jet E} {w : Kernel E m}

omit [T2Space M] in
/-- On smooth arrays a product sees only the values of its factors on smooth arrays. -/
theorem observableMul_apply_of_eq {A' B' : Jet E} (hA : ∀ k s, IsSmoothKernel s → A' k s = A k s)
    (hB : ∀ k s, IsSmoothKernel s → B' k s = B k s) (hB' : IsClassicalObservable V g B')
    (hw : IsSmoothKernel w) : observableMul A' B' m w = jetMul A B m w := by
  rw [observableMul, onSmooth_apply _ hw, jetMul, jetMul, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun π _ => ?_
  have hs := (hw.castKernel (Finset.mem_antidiagonal.mp p.2).symm).reindex π
  rw [tensor_apply, tensor_apply, hA _ _ (isSmoothKernel_apply_tensorSlice (hB'.isDistribution _)
    (hB'.hasCompactSupportIn _).isCompact_distSupport hs)]
  exact congrArg _ (funext fun x => funext fun α => hB _ _ (hs.tensorSlice x α))

/-- **The contraction of a product of formal functionals**: it acts on each factor, and the other
terms are the cross contractions. -/
theorem contract_jetMul (hK : IsSmoothKernel K) (hKe : ∀ x α, E.wordDegree α ≠ e → K x α = 0)
    (hA : IsClassicalObservable U f A) (hB : IsClassicalObservable V g B)
    (hw : IsSmoothKernel w) :
    contract K (jetMul A B (2 + m)) w =
      (-1 : ℝ) ^ (e * g) * jetMul (fun k => contract K (A (2 + k))) B m w +
        jetMul A (fun k => contract K (B (2 + k))) m w +
        ∑ p : antidiagonal m, castFunctional (Finset.mem_antidiagonal.mp p.2)
          (crossContract K (A (1 + p.1.1)) (B (1 + p.1.2))) w := by
  have h := congrFun (congrFun (observableContract_observableMul hK hKe hA hB) m) w
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [observableMul_apply_of_eq (A' := observableContract K A)
      (fun _ _ hs => onSmooth_apply _ hs) (fun _ _ _ => rfl) hB hw,
    observableMul_apply_of_eq (B' := observableContract K B) (fun _ _ _ => rfl)
      (fun _ _ hs => onSmooth_apply _ hs) (hB.observableContract hK hKe) hw, observableContract,
    onSmooth_apply _ hw, observableCross, onSmooth_apply _ hw, jetCross, Finset.sum_apply] at h
  refine Eq.trans ?_ h
  rw [contract, contract, observableMul, onSmooth_apply _ (hK.insertKernel hw)]

/-- **The Leibniz rule**: the derivation of a product of formal functionals by an operator of degree
one on the fields. -/
theorem opDerivation_jetMul {Q : FieldOp E} (hQ : IsFieldOperator 1 Q)
    (hA : IsClassicalObservable U f A) (hB : IsClassicalObservable U g B)
    (hw : IsSmoothKernel w) :
    opDerivation Q (jetMul A B m) w = jetMul (fun k => opDerivation Q (A k)) B m w +
      (-1 : ℝ) ^ f * jetMul A (fun k => opDerivation Q (B k)) m w := by
  have h := congrFun (congrFun (observableDerivation_observableMul hQ hA hB) m) w
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [observableMul_apply_of_eq (A' := observableDerivation Q A)
      (fun _ _ hs => opDerivationSmooth_apply _ _ hs) (fun _ _ _ => rfl) hB hw,
    observableMul_apply_of_eq (B' := observableDerivation Q B) (fun _ _ _ => rfl)
      (fun _ _ hs => opDerivationSmooth_apply _ _ hs) (hB.observableDerivation hQ) hw,
    observableDerivation, opDerivationSmooth_apply _ _ hw] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [observableMul, onSmooth_apply _ (hQ.isSmoothKernel_applyAt 1 i hw.parity)]

/-- **The differential of the graded dual**: on a functional of degree `f` the derivation of an
operator of degree one on the fields is `-(-1) ^ f` times the sum of its applications to each
argument. -/
theorem opDerivation_apply_eq {Q : FieldOp E} (hQ : IsFieldOperator 1 Q) {F : Functional E m}
    (hF : IsDistribution F) (hFf : IsOfDegree F f) (hw : IsTestKernel w) :
    opDerivation Q F w = -(-1 : ℝ) ^ f * ∑ i, F (applyAt 1 Q i w) := by
  have hp : IsTestKernel (parity w) :=
    ⟨hw.1.parity, hw.2.mono fun x hx h => hx (funext fun α => by simp [parity, congrFun h α])⟩
  have hadm (i) {s : Kernel E m} (hs : IsTestKernel s) : IsAdmissible F (applyAt 1 Q i s) :=
    have h := hQ.isTestKernel_applyAt 1 i hs
    ⟨h.1, h.2.inter_right (isClosed_distSupport F)⟩
  have h := hQ.isOfDegree_opDerivation hFf (w + (-1 : ℝ) ^ f • parity w) ?_ fun x α hα => ?_
  · have e : parity (w + (-1 : ℝ) ^ f • parity w) = parity w + (-1 : ℝ) ^ f • w := by
      funext x α
      simp only [parity, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_add, mul_left_comm, ← mul_assoc ((-1 : ℝ) ^ E.wordDegree α), ← mul_zpow]
      simp
    simp only [opDerivation, e, hQ.applyAt_add 1 _ hp.1 (hw.1.const_smul _),
      hQ.applyAt_smul 1 _ _ hw.1] at h ⊢
    rw [Finset.sum_congr rfl fun i _ => (hF.map_add _ _ (hadm i hp)
      ((hadm i hw).const_smul _)).trans (congrArg _ (hF.map_smul _ _ (hadm i hw))),
      Finset.sum_add_distrib, ← Finset.mul_sum] at h
    linarith
  · exact hw.add (hp.const_smul _)
  · have : E.wordDegree α = -(f + 1) := by omega
    simp only [parity, Pi.add_apply, Pi.smul_apply, smul_eq_mul, this]
    rw [← mul_assoc, ← zpow_add₀ (by norm_num), show f + -(f + 1) = -1 by ring]
    norm_num

end BVTheory
