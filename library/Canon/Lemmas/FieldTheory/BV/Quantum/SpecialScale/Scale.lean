/-
The translation invariant parametrices of a flat gauge fixing.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Preimage
import Canon.Lemmas.FieldTheory.BV.Quantum.SpecialScale.Flat
import Canon.Lemmas.FieldTheory.BV.Quantum.SpecialScale.Kernel
import Canon.Lemmas.FieldTheory.BV.SubstArray

/-!
# The scales of a flat gauge fixing

The potential over balls of radius `r`, after the coevaluation, is a map of fields whose form is a
parametrix, supported in the pairs of points at distance at most `r`.

## Main definitions and results

* `BVTheory.GaugeFixing.IsFlat.scale`: the parametrix.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Metric FurtherTheory.BVExamples

noncomputable section

namespace BVTheory

variable {n : ℕ}

/-- **The form of an integral operator** is the functional of its kernel. -/
theorem opForm_eq_kernelIntegral {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {μ : Measure M}
    (hμ : IsSmoothPositiveDensity n μ) {B : FieldBundle n M} (hB : ∀ x, B.proj x = 1)
    {A : FieldOp B} (hA : IsProperFieldMap A) {k : Kernel B 2} (hk : IsSmoothKernel k)
    (h : ∀ v, ContMDiff (𝓡 n) 𝓘(ℝ, Fin B.size → ℝ) ∞ v → HasCompactSupport v → ∀ x a,
      A v x a = ∫ y, ∑ b, k ![x, y] ![a, b] * v y b ∂μ) {t : Kernel B 2} (ht : IsTestKernel t) :
    opForm μ A t = kernelIntegral μ k t := by
  refine (isTestFunctional_opForm hμ hA).eq_of_forall_pairKernel (isTestFunctional_kernelIntegral hμ
    hk (FieldBundle.projectKernel_eq_self hB k)) (fun u v hu huc hv hvc => ?_) ht
  rw [opForm_pairKernel hA u hv, kernelIntegral_pairKernel hμ hk u hv hvc]
  exact integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun a _ => by rw [h v hv hvc])

namespace GaugeFixing.IsFlat

variable {T : ClassicalTheory n (Rn n)} {G : GaugeFixing T}

section Form

variable (h : G.IsFlat) (r : ℝ)
include h

/-- The potential of the coevaluation is its own transpose. -/
theorem isTransposePair_potential : IsTransposePair T.density
    (ballPotential r ∘ coevaluationMap T : FieldOp T.bundle)
    (ballPotential r ∘ coevaluationMap T : FieldOp T.bundle) := by
  have hp := (h.isTransposePair_ballPotential r).comp isTransposePair_coevaluationMap
  refine ⟨hp.left, hp.left, fun u v hu huc hv hvc => (hp.integral_eq u v hu huc hv hvc).trans ?_⟩
  simp only [Function.comp_apply, h.coevaluationMap_ballPotential r (contMDiff_iff_contDiff.1 hv)]

omit h in
/-- The potential of the coevaluation exchanges the degrees. -/
theorem isExchanging_potential :
    IsExchanging (ballPotential r ∘ coevaluationMap T : FieldOp T.bundle) := by
  refine isExchanging_coevaluationMap.homogeneous_comp (fun u hu a x h0 => ?_)
    isProperFieldMap_coevaluationMap
  have e := congrFun (clm_ballPotential (contMDiff_iff_contDiff.1 hu).continuous r
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T.bundle.size => ℝ) a)) x
  rw [show (fun y => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T.bundle.size => ℝ) a
    (u y)) = fun _ => 0 from funext fun y => h0 y a (add_zero _)] at e
  exact e.symm.trans (by simp [ballPotential, superpose])

/-- The form of the potential on the product of two test maps. -/
theorem opForm_potential_pairKernel {u v : Rn n → Fin T.bundle.size → ℝ} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) (hv : ContDiff ℝ ∞ v) :
    opForm T.density (ballPotential r ∘ coevaluationMap T : FieldOp T.bundle) (pairKernel u v) =
      diagonalIntegral T.density T.coevaluation (pairKernel (ballPotential r u) v) := by
  have hu' := contMDiff_iff_contDiff.2 hu
  have hv' := contMDiff_iff_contDiff.2 hv
  rw [opForm_pairKernel (h.isTransposePair_potential r).left u hv']
  refine ((h.isTransposePair_ballPotential r).exists_integral_eq huc u _ hu' subset_rfl
    (isProperFieldMap_coevaluationMap.contMDiff_apply hv')).symm.trans
      (integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun a _ => ?_))
  simp [coevaluationMap, pairKernel, Finset.mul_sum, mul_left_comm]

/-- The form of the potential with an operator of odd degree in one place. -/
theorem opForm_potential_applyAt {A : FieldOp T.bundle} {d : ℕ} (hA : IsDiffOpOfOrder (𝓡 n) d A)
    (hc : ∀ u, ContDiff ℝ ∞ u → A (ballPotential r u) = ballPotential r (A u)) (i : Fin 2)
    {u v : Rn n → Fin T.bundle.size → ℝ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hv : ContDiff ℝ ∞ v) :
    opForm T.density (ballPotential r ∘ coevaluationMap T : FieldOp T.bundle)
        (applyAt 1 A i (pairKernel u v)) =
      diagonalIntegral T.density T.coevaluation
        (applyAt 1 A i (pairKernel (ballPotential r u) v)) := by
  have hu' := contMDiff_iff_contDiff.2 hu
  have hv' := contMDiff_iff_contDiff.2 hv
  have hNu := contMDiff_iff_contDiff.2 (contDiff_ballPotential hu r)
  fin_cases i
  · refine (congrArg _ (applyAt_zero_pairKernel hA 1 hu' v)).trans ?_
    refine Eq.trans ?_ (congrArg _ (applyAt_zero_pairKernel hA 1 hNu v)).symm
    rw [hc u hu]
    exact h.opForm_potential_pairKernel r (contMDiff_iff_contDiff.1 (hA.contMDiff_apply _ hu'))
      (huc.of_isClosed_subset (isClosed_tsupport _) (hA.tsupport_apply_subset hu')) hv
  · let J : (Fin T.bundle.size → ℝ) →L[ℝ] Fin T.bundle.size → ℝ := ContinuousLinearMap.pi fun a =>
      ((-1 : ℝ) ^ T.bundle.degree a) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T.bundle.size => ℝ) a
    refine (congrArg _ (applyAt_one_pairKernel hA u hv')).trans ?_
    refine Eq.trans ?_ (congrArg _ (applyAt_one_pairKernel hA (ballPotential r u) hv')).symm
    have e := clm_ballPotential hu.continuous r J
    have h1 := h.opForm_potential_pairKernel r (J.contDiff.comp hu)
      (huc.comp_left (map_zero J)) (contMDiff_iff_contDiff.1 (hA.contMDiff_apply _ hv'))
    exact h1.trans (congrArg (fun w => diagonalIntegral T.density T.coevaluation
      (pairKernel w (A v))) e)

/-- A test map and its potential make a test kernel. -/
theorem isTestKernel_pairKernel_ballPotential {u v : Rn n → Fin T.bundle.size → ℝ}
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) (hv : ContDiff ℝ ∞ v)
    (hvc : HasCompactSupport v) :
    IsTestKernel (pairKernel (ballPotential r u) v : Kernel T.bundle 2) :=
  have hA := (h.isTransposePair_ballPotential r).left
  isTestKernel_pairKernel (contMDiff_iff_contDiff.2 (contDiff_ballPotential hu r))
    (hA.hasCompactSupport_apply (contMDiff_iff_contDiff.2 hu) huc) (contMDiff_iff_contDiff.2 hv) hvc

/-- **The form of the potential is closed.** -/
theorem sum_opForm_potential {t : Kernel T.bundle 2} (ht : IsTestKernel t) :
    ∑ i, opForm T.density (ballPotential r ∘ coevaluationMap T : FieldOp T.bundle)
      (applyAt 1 (BVTheory.transpose T.density T.differential) i t) = 0 := by
  have hμ := T.isSmoothPositiveDensity
  have hB := T.isFieldOperator_transpose
  obtain ⟨d, hd⟩ := hB.isDiffOp
  have hF := isTestFunctional_opForm hμ (h.isTransposePair_potential r).left
  refine (isTestFunctional_placeSum hB hF).eq_zero_of_forall_pairKernel
    (fun u v hu huc hv hvc => ?_) ht
  have hu' := contMDiff_iff_contDiff.1 hu
  have hv' := contMDiff_iff_contDiff.1 hv
  have hc : ∀ w, ContDiff ℝ ∞ w → BVTheory.transpose T.density T.differential (ballPotential r w) =
      ballPotential r (BVTheory.transpose T.density T.differential w) := fun w hw =>
    (T.isEllipticComplex.isFieldOperator.isTransposePair_transpose hμ).comm_right hμ
      (h.isTransposePair_ballPotential r)
      (fun u hu => h.differential_ballPotential r (contMDiff_iff_contDiff.1 hu))
      (contMDiff_iff_contDiff.2 hw)
  exact (Finset.sum_congr rfl fun i _ => h.opForm_potential_applyAt r hd hc i hu' huc hv').trans
    (T.sum_diagonalIntegral_applyAt
      (h.isTestKernel_pairKernel_ballPotential r hu' huc hv' hvc))

/-- The gauge fixing operator has the same effect on the form of the potential in both places. -/
theorem opForm_potential_op {t : Kernel T.bundle 2} (ht : IsTestKernel t) :
    opForm T.density (ballPotential r ∘ coevaluationMap T : FieldOp T.bundle)
        (applyAt 1 (BVTheory.transpose T.density G.op) 1 t) =
      opForm T.density (ballPotential r ∘ coevaluationMap T : FieldOp T.bundle)
        (applyAt 1 (BVTheory.transpose T.density G.op) 0 t) := by
  have hμ := T.isSmoothPositiveDensity
  have hB := G.isFieldOperator_transpose
  obtain ⟨d, hd⟩ := hB.isDiffOp
  have hF := isTestFunctional_opForm hμ (h.isTransposePair_potential r).left
  refine (hF.comp_applyAt hB 1 1).eq_of_forall_pairKernel (hF.comp_applyAt hB 1 0)
    (fun u v hu huc hv hvc => ?_) ht
  have hu' := contMDiff_iff_contDiff.1 hu
  have hv' := contMDiff_iff_contDiff.1 hv
  have hc : ∀ w, ContDiff ℝ ∞ w → BVTheory.transpose T.density G.op (ballPotential r w) =
      ballPotential r (BVTheory.transpose T.density G.op w) := fun w hw =>
    (G.isFieldOperator.isTransposePair_transpose hμ).comm_right hμ
      (h.isTransposePair_ballPotential r)
      (fun u hu => h.op_ballPotential r (contMDiff_iff_contDiff.1 hu))
      (contMDiff_iff_contDiff.2 hw)
  rw [h.opForm_potential_applyAt r hd hc 1 hu' huc hv',
    h.opForm_potential_applyAt r hd hc 0 hu' huc hv']
  exact G.diagonalIntegral_applyAt_one (h.isTestKernel_pairKernel_ballPotential r hu' huc hv' hvc)

omit h in
/-- The form of the potential vanishes on arrays supported off the pairs of near points. -/
theorem distSupport_opForm_potential :
    distSupport (opForm T.density (ballPotential r ∘ coevaluationMap T : FieldOp T.bundle)) ⊆
      {x | dist (x 0) (x 1) ≤ |r|} := by
  refine distSupport_subset_of_eq_zero (isClosed_le ((continuous_apply 0).dist (continuous_apply 1))
    continuous_const) fun t _ hd => ?_
  refine (integral_congr_ae (.of_forall fun x => ?_)).trans (integral_zero _ _)
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => mul_eq_zero_of_right _ ?_
  rw [applyAt_one_two]
  refine mul_eq_zero_of_right _ (congrFun (ballPotential_eq_zero fun y hy => ?_) _)
  have ht : t ![x, y] = 0 := image_eq_zero_of_notMem_tsupport fun h => disjoint_left.1 hd h hy
  funext c
  simp [coevaluationMap, ht]

/-- **The form of the mean of the coevaluation** has a smooth kernel. -/
theorem opForm_ballMean (hr : 0 < r) :
    IsSmoothKernel (fun x α => ballMeanKernel r (x 0 - x 1) * T.coevaluation 0 (α 0) (α 1) :
      Kernel T.bundle 2) ∧ ∀ {t}, IsTestKernel t →
        opForm T.density (ballMean r ∘ coevaluationMap T : FieldOp T.bundle) t =
          kernelIntegral T.density
            (fun x α => ballMeanKernel r (x 0 - x 1) * T.coevaluation 0 (α 0) (α 1)) t := by
  have hk : IsSmoothKernel (fun x α => ballMeanKernel r (x 0 - x 1) *
      T.coevaluation 0 (α 0) (α 1) : Kernel T.bundle 2) :=
    isSmoothKernel_iff_contDiff.2 (contDiff_pi.2 fun α => ((contDiff_ballMeanKernel r).comp
      ((contDiff_apply ℝ (Rn n) 0).sub (contDiff_apply ℝ (Rn n) 1))).mul contDiff_const)
  refine ⟨hk, fun ht => opForm_eq_kernelIntegral T.isSmoothPositiveDensity h.proj_eq
    ((isTransposePair_ballMean h.proj_eq r).left.comp isProperFieldMap_coevaluationMap) hk
    (fun v hv hvc x a => ?_) ht⟩
  have hC := isProperFieldMap_coevaluationMap (T := T)
  have hCv := contMDiff_iff_contDiff.1 (hC.contMDiff_apply hv)
  have hi : Integrable (fun y => ballMeanKernel r (x - y) • coevaluationMap T v y) volume :=
    (((contDiff_ballMeanKernel r).continuous.comp (continuous_const.sub continuous_id)).smul
      hCv.continuous).integrable_of_hasCompactSupport (hC.hasCompactSupport_apply hv hvc).smul_left
  rw [Function.comp_apply, ballMean_eq_integral hr, eval_integral fun a => hi.eval a,
    h.density_eq]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp [coevaluationMap, h.coevaluation_eq y, Finset.mul_sum, mul_assoc]

/-- **The Laplacian of the form of the potential** is the kernel of the identity up to the means. -/
theorem opForm_potential_laplacian {t : Kernel T.bundle 2} (ht : IsTestKernel t) :
    opForm T.density (ballPotential r ∘ coevaluationMap T : FieldOp T.bundle)
        (applyAt 0 (BVTheory.transpose T.density G.laplacian) 0 t) =
      diagonalIntegral T.density T.coevaluation t -
        opForm T.density (ballMean r ∘ coevaluationMap T : FieldOp T.bundle) t := by
  have hμ := T.isSmoothPositiveDensity
  have hN := (h.isTransposePair_potential r).left
  have hD := G.isFieldOperator_laplacian.1.isTransposePair_transpose hμ
  have hC := isProperFieldMap_coevaluationMap (T := T)
  have hM := (isTransposePair_ballMean h.proj_eq r).left.comp hC
  rw [opForm_applyAt_zero hμ hN hD.symm ht, diagonalIntegral_eq_opForm ht, sub_eq_add_neg,
    ← neg_one_mul, ← opForm_smul hμ hM _ ht, ← opForm_add hμ hC (hM.const_smul _) ht]
  refine opForm_congr hμ (hD.left.comp hN) (hC.add (hM.const_smul _)) (fun u hu => ?_) ht
  have hCu := contMDiff_iff_contDiff.1 (hC.contMDiff_apply hu)
  simp [h.laplacian_ballPotential r hCu, sub_eq_add_neg]

end Form

/-- **The scale of radius `r`** of a flat gauge fixing: the parametrix with the form of the
potential over balls of radius `r`. -/
def scale (h : G.IsFlat) {r : ℝ} (hr : 0 < r) : Parametrix G :=
  ⟨extendTest (opForm T.density (ballPotential r ∘ coevaluationMap T : FieldOp T.bundle)), by
    have hμ := T.isSmoothPositiveDensity
    have hN := h.isTransposePair_potential r
    have hF := isTestFunctional_opForm hμ hN.left
    have hQ := T.isFieldOperator_transpose
    have hD := G.isFieldOperator_laplacian
    obtain ⟨hd, hS⟩ := hF.extendTest_spec
    refine ⟨hd, fun π t ht => ?_, fun t ht h0 => ?_, fun j C hC => ?_, fun t ht => ?_, ?_⟩
    · rcases perm_two_eq π with rfl | rfl
      · rw [reindex_one_two]
      · exact opForm_reindex hμ hN (fun t ht => hF.extendTest_apply_testKernel ht)
          (isExchanging_potential r) ht
    · rw [hF.extendTest_apply_testKernel ht]
      exact opForm_eq_zero_of_degree (isExchanging_potential r) ht fun x α hα => h0 x α (by omega)
    · refine (isCompact_univ_pi fun _ : Fin 2 => hC.cthickening (r := |r|)).of_isClosed_subset
        ((isClosed_distSupport _).inter (hC.isClosed.preimage (continuous_apply j)))
          fun x hx i _ => ?_
      have hx' := distSupport_opForm_potential r (hS ▸ hx.1)
      refine mem_cthickening_of_dist_le (x i) (x j) _ C hx.2 ?_
      fin_cases i <;> fin_cases j
      · simp
      · exact hx'
      · exact (dist_comm _ _).trans_le hx'
      · simp
    · refine (Finset.sum_congr rfl fun i _ =>
        hF.extendTest_apply_testKernel (hQ.isTestKernel_applyAt 1 i ht)).trans ?_
      exact h.sum_opForm_potential r ht
    · obtain ⟨hk, hkt⟩ := h.opForm_ballMean r hr
      refine ⟨(-1 : ℝ) • _, hk.const_smul _, fun t ht => ?_⟩
      rw [hF.extendTest_apply_testKernel (hD.2.isTestKernel_applyAt 0 0 ht),
        h.opForm_potential_laplacian r ht, hkt ht, kernelIntegral_smul_left]
      ring⟩

end GaugeFixing.IsFlat

end BVTheory
