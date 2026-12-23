/-
Affine combinations of parametrices.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.KernelProperties

/-!
# Affine combinations of parametrices

The conditions on a parametrix are affine, so an affine combination of finitely many parametrices,
extended from test kernels, is a parametrix supported in their supports.  The propagator is linear
along combinations, so their propagator differences are combinations of the given ones.

## Main definitions and results

* `BVTheory.Parametrix.combination`, `BVTheory.Parametrix.line`: the combinations.
* `BVTheory.Parametrix.propagator_combination`: linearity of the propagator.
* `BVTheory.Parametrix.isPropagatorDifference_combination`,
  `BVTheory.Parametrix.isPropagatorDifference_line`: the differences.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Function

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T}

omit [IsManifold (𝓡 n) ∞ M] in
/-- The functional of a combination of smooth kernels. -/
theorem kernelIntegral_sum_smul_left {E : FieldBundle n M} {μ : Measure M}
    (hμ : IsSmoothPositiveDensity n μ) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {K : ι → Kernel E 2} (hK : ∀ i ∈ s, IsSmoothKernel (K i)) {t : Kernel E 2}
    (ht : IsTestKernel t) :
    kernelIntegral μ (∑ i ∈ s, c i • K i) t = ∑ i ∈ s, c i * kernelIntegral μ (K i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using kernelIntegral_zero_left t
  | @insert a s ha ih =>
    have h := fun i (hi : i ∈ s) => hK i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      kernelIntegral_add_left hμ ((hK a (Finset.mem_insert_self a s)).const_smul _)
        (isSmoothKernel_sum s fun i hi => (h i hi).const_smul _) ht,
      kernelIntegral_smul_left, ih h]

namespace Parametrix

variable {ι : Type*} [Fintype ι] (Φ : ι → Parametrix G) (w : ι → ℝ)

omit [SecondCountableTopology M] [BorelSpace M] [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- An affine combination of parametrices is a form on test kernels. -/
theorem isTestFunctional_combination :
    IsTestFunctional (fun t => ∑ i, w i * (Φ i).1 t) := by
  have h := fun i => (Φ i).2.isDistribution.isTestFunctional
  exact
  { map_add := fun s t hs ht => by
      simp only [(h _).map_add s t hs ht, mul_add, Finset.sum_add_distrib]
    map_smul := fun c s hs => by
      simp only [(h _).map_smul c s hs, Finset.mul_sum, mul_left_comm]
    apply_projectKernel := fun s hs => by simp only [(h _).apply_projectKernel s hs]
    contDiff_family := fun m σ hσ hloc =>
      ContDiff.sum fun i _ => contDiff_const.mul ((h i).contDiff_family m σ hσ hloc) }

omit [SecondCountableTopology M] [BorelSpace M] in
/-- It is supported in the union of the supports. -/
theorem distSupport_combination_subset :
    distSupport (fun t => ∑ i, w i * (Φ i).1 t) ⊆ ⋃ i, distSupport (Φ i).1 :=
  distSupport_subset_of_eq_zero (isClosed_iUnion_of_finite fun _ => isClosed_distSupport _)
    fun t ht hd => Finset.sum_eq_zero fun i _ => by
      rw [(Φ i).2.isDistribution.isTestFunctional.apply_of_disjoint ht
        (hd.mono_right (subset_iUnion (fun i => distSupport (Φ i).1) i)), mul_zero]

variable {w}

/-- The extension of an affine combination is a parametrix. -/
theorem isParametrix_combination (hw : ∑ i, w i = 1) :
    IsParametrix G (extendTest fun t => ∑ i, w i * (Φ i).1 t) := by
  have hμ := T.isSmoothPositiveDensity
  have hQ := T.isFieldOperator_transpose
  have hH := isTestFunctional_combination Φ w
  obtain ⟨hd, hS⟩ := hH.extendTest_spec
  refine ⟨hd, fun π t ht => ?_, fun t ht h => ?_, fun j C hC => ?_, fun t ht => ?_, ?_⟩
  · have hr : IsTestKernel (reindex π t) := by
      rcases perm_two_eq π with rfl | rfl
      · rwa [reindex_one_two]
      · exact ht.reindex_two
    rw [hH.extendTest_apply_testKernel hr, hH.extendTest_apply_testKernel ht]
    simp only [(Φ _).2.isSymmetric π t ht]
  · rw [hH.extendTest_apply_testKernel ht]
    exact Finset.sum_eq_zero fun i _ => by rw [(Φ i).2.isOfDegree t ht h, mul_zero]
  · refine (isCompact_iUnion fun i => (Φ i).2.hasProperSupport j C hC).of_isClosed_subset
      ((isClosed_distSupport _).inter (hC.isClosed.preimage (continuous_apply j))) ?_
    rintro x ⟨hx, hxC⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (distSupport_combination_subset Φ w (hS ▸ hx))
    exact mem_iUnion.2 ⟨i, hi, hxC⟩
  · simp only [hH.extendTest_apply_testKernel (hQ.isTestKernel_applyAt 1 _ ht)]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, (Φ i).2.closed t ht, mul_zero]
  · choose k hk he using fun i => (Φ i).2.exists_smooth
    refine ⟨∑ i, w i • k i, isSmoothKernel_sum _ fun i _ => (hk i).const_smul _, fun t ht => ?_⟩
    obtain ⟨r, hr⟩ := T.isEllipticComplex.isFieldOperator.isDiffOp
    obtain ⟨r', hr'⟩ := G.isFieldOperator.isDiffOp
    have hD : IsTestKernel (applyAt 0 (transpose T.density G.laplacian) 0 t) := by
      have hB := hQ
      have hA := G.isFieldOperator_transpose
      have e : applyAt 0 (transpose T.density G.laplacian) 0 t =
          applyAt 1 (transpose T.density G.op) 0
              (applyAt 1 (transpose T.density T.differential) 0 t) +
            applyAt 1 (transpose T.density T.differential) 0
              (applyAt 1 (transpose T.density G.op) 0 t) := by
        rw [applyAt_one_applyAt_one hA hB 0 ht.1, applyAt_one_applyAt_one hB hA 0 ht.1]
        funext x α
        have hu := ht.1.contMDiff_slotField 0 x α
        simp only [Pi.add_apply, applyAt_eq]
        rw [show G.laplacian = fun u =>
            (fun u => T.differential (G.op u)) u + (fun u => G.op (T.differential u)) u from rfl,
          (hr.comp hr').transpose_add_apply hμ (hr'.comp hr) hu,
          hr.transpose_comp_apply hμ hr' hu, hr'.transpose_comp_apply hμ hr hu, Pi.add_apply,
          Pi.add_apply, mul_add]
      exact e ▸ (hA.isTestKernel_applyAt 1 0 (hB.isTestKernel_applyAt 1 0 ht)).add
        (hB.isTestKernel_applyAt 1 0 (hA.isTestKernel_applyAt 1 0 ht))
    rw [hH.extendTest_apply_testKernel hD,
      kernelIntegral_sum_smul_left hμ _ w (fun i _ => hk i) ht]
    simp only [← he _ t ht, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]

/-- An affine combination of parametrices. -/
def combination (hw : ∑ i, w i = 1) : Parametrix G :=
  ⟨extendTest fun t => ∑ i, w i * (Φ i).1 t, isParametrix_combination Φ hw⟩

/-- Its values on test kernels. -/
theorem combination_apply (hw : ∑ i, w i = 1) {t : Kernel T.bundle 2} (ht : IsTestKernel t) :
    (combination Φ hw).1 t = ∑ i, w i * (Φ i).1 t :=
  (isTestFunctional_combination Φ w).extendTest_apply_testKernel ht

/-- **The propagator is linear along combinations.** -/
theorem propagator_combination (hw : ∑ i, w i = 1) {t : Kernel T.bundle 2}
    (ht : IsTestKernel t) :
    propagator (combination Φ hw) t = ∑ i, w i * propagator (Φ i) t := by
  have hA := G.isFieldOperator_transpose
  simp only [propagator, combination_apply Φ hw (hA.isTestKernel_applyAt 1 _ ht),
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

/-- **Propagator differences of combinations** are combinations of the propagator differences
from any one parametrix. -/
theorem isPropagatorDifference_combination (Φ₀ : Parametrix G) {w' : ι → ℝ}
    (hw : ∑ i, w i = 1) (hw' : ∑ i, w' i = 1) {P : ι → Kernel T.bundle 2}
    (hP : ∀ i, IsPropagatorDifference Φ₀ (Φ i) (P i)) :
    IsPropagatorDifference (combination Φ hw) (combination Φ hw')
      (∑ i, (w' i - w i) • P i) := by
  refine ⟨isSmoothKernel_sum _ fun i _ => (hP i).1.const_smul _, fun t ht => ?_⟩
  rw [propagator_combination Φ hw ht, propagator_combination Φ hw' ht,
    kernelIntegral_sum_smul_left T.isSmoothPositiveDensity _ _ (fun i _ => (hP i).1) ht]
  simp only [← (hP _).2 t ht, mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, hw']
  ring

omit [Fintype ι] in
private theorem sum_line (r : ℝ) : ∑ i, ![1 - r, r] i = 1 := by
  simp [Fin.sum_univ_two]

variable (Φ₀ Φ₁ : Parametrix G)

/-- The parametrix `(1 - r) Φ₀ + r Φ₁` on the line through two parametrices. -/
def line (r : ℝ) : Parametrix G :=
  combination ![Φ₀, Φ₁] (sum_line r)

/-- Its values on test kernels. -/
theorem line_apply (r : ℝ) {t : Kernel T.bundle 2} (ht : IsTestKernel t) :
    (line Φ₀ Φ₁ r).1 t = (1 - r) * Φ₀.1 t + r * Φ₁.1 t := by
  simp [line, combination_apply _ _ ht, Fin.sum_univ_two]

/-- The line starts at the first parametrix. -/
theorem line_zero : line Φ₀ Φ₁ 0 = Φ₀ :=
  Subtype.ext <| (line Φ₀ Φ₁ 0).2.isDistribution.ext_of_testKernel Φ₀.2.isDistribution
    fun t ht => by simp [line_apply Φ₀ Φ₁ 0 ht]

/-- The line passes through the second parametrix at `1`. -/
theorem line_one : line Φ₀ Φ₁ 1 = Φ₁ :=
  Subtype.ext <| (line Φ₀ Φ₁ 1).2.isDistribution.ext_of_testKernel Φ₁.2.isDistribution
    fun t ht => by simp [line_apply Φ₀ Φ₁ 1 ht]

variable {Φ₀ Φ₁}

/-- **Propagator differences along a line.** -/
theorem isPropagatorDifference_line {P : Kernel T.bundle 2}
    (hP : IsPropagatorDifference Φ₀ Φ₁ P) (a b : ℝ) :
    IsPropagatorDifference (line Φ₀ Φ₁ a) (line Φ₀ Φ₁ b) ((b - a) • P) := by
  have h := isPropagatorDifference_combination ![Φ₀, Φ₁] Φ₀ (sum_line a) (sum_line b)
    (P := ![0, P]) fun i => by
      fin_cases i
      exacts [⟨isSmoothKernel_zero, fun t _ => by simp [kernelIntegral_zero_left]⟩, hP]
  simpa [line, Fin.sum_univ_two] using h

end Parametrix

end BVTheory
