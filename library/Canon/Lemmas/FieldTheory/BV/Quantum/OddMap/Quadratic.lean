/-
Cross terms with a quadratic observable.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Cross
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Identities

/-!
# Cross terms with a quadratic observable

A kernel and a quadratic observable make a linear field.  The cross terms of an observable with the
quadratic one are minus the derivative of the observable along this field.

## Main results

* `BVTheory.observableCross_quadratic`: the cross terms.
-/

open scoped Manifold ContDiff Topology
open Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {P : Kernel E 2} {B : FieldOp E}

/-- **Cross terms with a quadratic observable** are minus the derivation of its field. -/
theorem observableCross_quadratic (hP : IsContractionKernel P) (hB : IsOddFieldMap (-1) B) {f : ℤ}
    {q X : Jet E} (hq : IsClassicalObservable univ (-1) q) (hq2 : ∀ l, l ≠ 2 → q l = 0)
    (hX : IsClassicalObservable univ f X) {m : ℕ} {O : Set M} (hO : IsOpen O)
    (hXO : distSupport (X m) ⊆ univ.pi fun _ => O)
    (hqB : ∀ v : Kernel E 1, IsSmoothKernel v → ∀ z ∈ O,
      kernelField P (-1) q 1 v z = linearInsertion B 1 v z)
    {w : Kernel E m} (hw : IsSmoothKernel w) :
    observableCross P q X m w = -opDerivation B (X m) w := by
  have hV := fun k => isInsertion_kernelField hP.isSmoothKernel hP.apply_eq_zero
    hP.projectKernel_eq hP.reindex_eq hq k
  have hsign : (-1 : ℝ) ^ (f * -1) * (-1) ^ ((0 + -1) * (f + -1 + 0)) = -1 := by
    rw [← zpow_add₀ (by norm_num), show f * -1 + (0 + -1) * (f + -1 + 0) = 1 + 2 * -f by ring,
      zpow_add₀ (by norm_num), zpow_mul]
    simp
  have he : coderivation (0 + -1) (kernelField P (-1) q) X m w = opDerivation B (X m) w := by
    rw [← opDerivationSmooth_apply B (X m) hw]
    refine Eq.trans ?_ (congrFun₂ (hB.coderivation_linearInsertion hX) m w)
    rw [zero_add, coderivation_apply _ _ hw, coderivation_apply _ _ hw]
    refine Finset.sum_congr rfl fun ⟨⟨k, l⟩, hp⟩ _ => Finset.sum_congr rfl fun π _ => ?_
    obtain rfl := Finset.mem_antidiagonal.mp hp
    rcases eq_or_ne k 1 with rfl | h1
    · simp only [coderivationArray, castKernel_rfl]
      have hs := (hw.degreeTwist (-1)).reindex π
      refine (hX.isDistribution _).apply_congr (hX.hasCompactSupportIn _).isCompact_distSupport
        ((hV 1).isSmoothKernel_applyFirst hs) ?_ fun x hx => ?_
      · rw [applyFirst_eq_applyAt]
        exact hB.isProperFieldMap.isSmoothKernel_applyAt 1 _ hs
      · filter_upwards [(hO.preimage (continuous_apply (Fin.castAdd l 0))).mem_nhds
          (hXO hx _ (mem_univ _))] with y hy
        funext γ
        rw [applyFirst_eq, applyFirst_eq, hqB _ (hs.firstSlice _ _) _ hy]
    · rw [show kernelField P (-1) q k = 0 from funext₃ fun v z c => by
        simp [kernelField, hq2 (1 + k) (by omega)], linearInsertion_of_ne B h1]
  rw [observableCross_comm hP.isSmoothKernel hX hq, observableCross_eq_coderivation
    hP.isSmoothKernel hP.apply_eq_zero hP.projectKernel_eq hP.reindex_eq hX hq, smul_smul, hsign,
    Pi.smul_apply, Pi.smul_apply, he, smul_eq_mul, neg_one_mul]

end BVTheory
