/-
Transposes of the operators of a field theory.
-/
import Canon.Lemmas.FieldTheory.BV.DiffOp.Calculus
import Canon.Lemmas.FieldTheory.BV.DiffOp.Field
import Canon.Lemmas.FieldTheory.BV.TransposeExistence

/-!
# Transposes of operators on fields

An operator on the fields has a formal transpose for a smooth positive density.  It is an operator
on the fields of the opposite degree, and transposition reverses composites.

## Main results

* `BVTheory.IsDiffOpOfOrder.transpose_spec`: the transpose keeps the order.
* `BVTheory.IsFieldOperator.isTranspose_transpose`: the transpose.
* `BVTheory.IsFieldOperator.isFieldOperator_transpose`: its degree.
* `BVTheory.IsDiffOpOfOrder.transpose_comp_apply`, `BVTheory.IsDiffOpOfOrder.transpose_add_apply`.
-/

open scoped Manifold ContDiff
open MeasureTheory Filter Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {E : FieldBundle n M} {μ : Measure M} {d e : ℤ} {r r' : ℕ} {A B : FieldOp E}

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The projection to the fields moves to the other side of the pairing. -/
theorem FieldBundle.sum_projectField_mul (u v : M → Fin E.size → ℝ) (x : M) :
    ∑ a, E.projectField u x a * v x a = ∑ a, u x a * E.projectField v x a := by
  simp only [FieldBundle.projectField, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have e : E.proj x b a = E.proj x a b := congrFun (congrFun (E.proj_transpose x) a) b
  rw [e]
  ring

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The projection of a test map has compact support. -/
theorem FieldBundle.hasCompactSupport_projectField {u : M → Fin E.size → ℝ}
    (hu : HasCompactSupport u) : HasCompactSupport (E.projectField u) :=
  hu.mono fun x hx h0 => hx (by simp [FieldBundle.projectField, h0])

/-- Two transposes agree on smooth maps. -/
theorem IsTranspose.eq_apply (hμ : IsSmoothPositiveDensity n μ) {C : FieldOp E}
    (hB : IsTranspose μ A B) (hC : IsTranspose μ A C) {v : M → Fin E.size → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v) : B v = C v := by
  have := hμ.isLocallyFiniteMeasure
  have := hμ.isOpenPosMeasure
  obtain ⟨⟨r, hr⟩, hBe⟩ := hB
  obtain ⟨⟨r', hr'⟩, hCe⟩ := hC
  exact hr.eq_of_integral_eq (μ := μ) hr'
    (fun u w hu huc hw hwc => (hBe u w hu huc hw hwc).symm.trans (hCe u w hu huc hw hwc)) hv

/-- **The transpose of an operator of order `r` has order `r`**, and moves the operator to the
other side of the pairing of a test map with a smooth map. -/
theorem IsDiffOpOfOrder.transpose_spec (hμ : IsSmoothPositiveDensity n μ)
    (hA : IsDiffOpOfOrder (𝓡 n) r A) :
    IsTranspose μ A (BVTheory.transpose μ A) ∧ IsDiffOpOfOrder (𝓡 n) r (BVTheory.transpose μ A) ∧
      ∀ u v : M → Fin E.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
        HasCompactSupport u → ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v →
          ∫ x, ∑ a, A u x a * v x a ∂μ = ∫ x, ∑ a, u x a * BVTheory.transpose μ A v x a ∂μ := by
  obtain ⟨C, hC, hpair⟩ := hA.exists_transpose hμ
  have hT : IsTranspose μ A C := ⟨⟨r, hC⟩, fun u v hu huc hv _ => hpair u v hu huc hv⟩
  have hs : IsTranspose μ A (BVTheory.transpose μ A) := Classical.epsilon_spec ⟨C, hT⟩
  have hpair' : ∀ u v : M → Fin E.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
      HasCompactSupport u → ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ v →
        ∫ x, ∑ a, A u x a * v x a ∂μ = ∫ x, ∑ a, u x a * BVTheory.transpose μ A v x a ∂μ :=
    fun u v hu huc hv => by rw [hs.eq_apply hμ hT hv]; exact hpair u v hu huc hv
  obtain ⟨r', hr'⟩ := hs.1
  exact ⟨hs, isDiffOpOfOrder_of_forall_integral_eq hμ hA hr'.contMDiff_apply hpair', hpair'⟩

/-- The transpose of an operator on the fields is a formal transpose. -/
theorem IsFieldOperator.isTranspose_transpose (hμ : IsSmoothPositiveDensity n μ)
    (hA : IsFieldOperator d A) : IsTranspose μ A (BVTheory.transpose μ A) := by
  obtain ⟨r, hr⟩ := hA.isDiffOp
  exact (hr.transpose_spec hμ).1

/-- It is an operator on the fields of the opposite degree. -/
theorem IsFieldOperator.isFieldOperator_transpose (hμ : IsSmoothPositiveDensity n μ)
    (hA : IsFieldOperator d A) : IsFieldOperator (-d) (BVTheory.transpose μ A) := by
  obtain ⟨r, hr⟩ := hA.isDiffOp
  obtain ⟨-, hB, hpair⟩ := hr.transpose_spec hμ
  refine ⟨⟨r, hB⟩, fun v hv => ?_, fun v hv => ?_, fun v hv a x h0 => ?_⟩
  · refine eq_of_forall_test_integral_eq hμ (hB.contMDiff_apply _ (contMDiff_projectField hv))
      (hB.contMDiff_apply _ hv) fun u hu huc => ?_
    rw [← hpair u _ hu huc (contMDiff_projectField hv), ← hpair u v hu huc hv]
    simp only [← FieldBundle.sum_projectField_mul, hA.projectField_apply u hu]
  · refine eq_of_forall_test_integral_eq hμ (contMDiff_projectField (hB.contMDiff_apply _ hv))
      (hB.contMDiff_apply _ hv) fun u hu huc => ?_
    simp only [← FieldBundle.sum_projectField_mul]
    rw [← hpair _ v (contMDiff_projectField hu) (FieldBundle.hasCompactSupport_projectField huc) hv,
      ← hpair u v hu huc hv, hA.apply_projectField u hu]
  · classical
    have hBv := hB.contMDiff_apply v hv
    let m : M → Fin E.size → ℝ := fun y b => if b = a then BVTheory.transpose μ A v y b else 0
    have hm : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ m := contMDiff_pi_space.2 fun b => by
      simp only [m]
      split_ifs
      exacts [contMDiff_pi_space.1 hBv b, contMDiff_const]
    have hz : m = 0 := eq_of_forall_test_integral_eq hμ hm contMDiff_const fun u hu huc => by
      let u' : M → Fin E.size → ℝ := fun y b => if b = a then u y b else 0
      have hu' : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u' := contMDiff_pi_space.2 fun b => by
        simp only [u']
        split_ifs
        exacts [contMDiff_pi_space.1 hu b, contMDiff_const]
      have hu'c : HasCompactSupport u' :=
        huc.mono fun y hy h => hy (funext fun b => by simp [u', h])
      have e2 := hpair u' v hu' hu'c hv
      have hz2 : ∀ y b, A u' y b * v y b = 0 := fun y b => by
        by_cases hb : E.degree a + d = E.degree b
        · simp [h0 y b (by omega)]
        · rw [hA.apply_eq_zero u' hu' b y fun z c hc' => ?_, zero_mul]
          exact if_neg fun hca => hb (by rw [← hca]; exact hc')
      simp only [hz2, Finset.sum_const_zero, integral_zero] at e2
      simpa [m, u', eq_comm] using e2
    simpa [m] using congrFun (congrFun hz x) a

/-- The transpose of a composite is the composite of the transposes in the opposite order. -/
theorem IsDiffOpOfOrder.transpose_comp_apply (hμ : IsSmoothPositiveDensity n μ)
    (hA : IsDiffOpOfOrder (𝓡 n) r A) (hB : IsDiffOpOfOrder (𝓡 n) r' B)
    {u : M → Fin E.size → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) :
    BVTheory.transpose μ (fun v => A (B v)) u = BVTheory.transpose μ B (BVTheory.transpose μ A u) := by
  obtain ⟨-, hA', hApair⟩ := hA.transpose_spec hμ
  obtain ⟨-, hB', hBpair⟩ := hB.transpose_spec hμ
  have hC : IsTranspose μ (fun v => A (B v)) fun v => BVTheory.transpose μ B (BVTheory.transpose μ A v) :=
    ⟨⟨_, hB'.comp hA'⟩, fun w z hw hwc hz hzc => by
      rw [hApair _ z (hB.contMDiff_apply w hw)
          (hwc.of_isClosed_subset (isClosed_tsupport _) (hB.tsupport_apply_subset hw)) hz,
        hBpair w _ hw hwc (hA'.contMDiff_apply z hz)]⟩
  exact (((hA.comp hB).transpose_spec hμ).1.eq_apply hμ hC hu)

/-- The transpose of a sum is the sum of the transposes. -/
theorem IsDiffOpOfOrder.transpose_add_apply (hμ : IsSmoothPositiveDensity n μ)
    (hA : IsDiffOpOfOrder (𝓡 n) r A) (hB : IsDiffOpOfOrder (𝓡 n) r' B)
    {u : M → Fin E.size → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) :
    BVTheory.transpose μ (fun v => A v + B v) u = BVTheory.transpose μ A u + BVTheory.transpose μ B u := by
  have := hμ.isLocallyFiniteMeasure
  obtain ⟨-, hA', hApair⟩ := hA.transpose_spec hμ
  obtain ⟨-, hB', hBpair⟩ := hB.transpose_spec hμ
  have hC : IsTranspose μ (fun v => A v + B v) fun v => BVTheory.transpose μ A v + BVTheory.transpose μ B v := by
    refine ⟨⟨_, hA'.add hB'⟩, fun w z hw hwc hz hzc => ?_⟩
    simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
    rw [integral_add
        (integrable_sum_mul (hA.contMDiff_apply w hw).continuous
          (hwc.of_isClosed_subset (isClosed_tsupport _) (hA.tsupport_apply_subset hw))
          hz.continuous)
        (integrable_sum_mul (hB.contMDiff_apply w hw).continuous
          (hwc.of_isClosed_subset (isClosed_tsupport _) (hB.tsupport_apply_subset hw))
          hz.continuous),
      integral_add (integrable_sum_mul hw.continuous hwc (hA'.contMDiff_apply z hz).continuous)
        (integrable_sum_mul hw.continuous hwc (hB'.contMDiff_apply z hz).continuous),
      hApair w z hw hwc hz, hBpair w z hw hwc hz]
  exact ((hA.add hB).transpose_spec hμ).1.eq_apply hμ hC hu

end BVTheory
