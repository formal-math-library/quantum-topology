/-
Rigid solutions of composite data between irreducible critical points have no positive value.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeData
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeExist
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingGradient
import Canon.InstantonFloer.Closed.Proofs.Grading.Inputs
import Canon.InstantonFloer.Closed.Proofs.Grading.TwoGradientValue
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyNoBreaking

/-!
# The value along composite data

For lengths at least one the gradients of the composite of interpolating data and reversed data are
those of two moving perturbations, which are `π` and zero outside the window, and its frames rest
at the first there.  So a solution of the composite between irreducible critical points that has no
kernel has no positive value.

## Main results

* `FarTopology.InstantonClosed.concatGradient_eq_twoGradient`: the two perturbations.
* `FarTopology.InstantonClosed.composite_coefficients`: they rest outside the window.
* `FarTopology.InstantonClosed.exists_twoGradient_composite`: their rest facts.
* `FarTopology.InstantonClosed.eventually_pathValue_nonpos_composite`: no positive value.
-/

open Set Module Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')
  (K : Homotopy P' π' P π)

omit [CompactSpace M] in
/-- The extra coefficients vanish outside the unit interval. -/
theorem coeffElement_eq_zero_of_notMem_Ioo {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) :
    coeffElement H t = 0 :=
  Subtype.ext (coeff_eq_zero_of_notMem_Ioo H ht)

omit [CompactSpace M] in
/-- **The gradient of the composite as that of two perturbations**, for lengths at least one. -/
theorem concatGradient_eq_twoGradient {T : ℝ} (hT : 1 ≤ T) (t : ℝ) {B : Form M}
    (hB : IsConnection B) :
    concatGradient H K T t B =
      P.gradient ((1 - Real.smoothTransition (t + T) + Real.smoothTransition (t - T)) • π +
        coeffElement H (t + T)) B +
      matForm (cofactorField e' e)
        (P'.gradient ((Real.smoothTransition (t + T) - Real.smoothTransition (t - T)) • π' +
          coeffElement K (t - T)) (matForm (e.transition e') B)) := by
  have hB' := isConnection_matForm e e' hB
  rw [concatGradient]
  split
  · rename_i ht
    rw [baseGradient_eq H _ hB, coeffElement_eq_zero_of_notMem_Ioo K (t := t - T)
      fun h => (show t - T ≤ 0 by linarith).not_gt h.1,
      Real.smoothTransition.zero_of_nonpos (show t - T ≤ 0 by linarith), add_zero, sub_zero,
      add_zero]
  · rename_i ht
    rw [coeffElement_eq_zero_of_notMem_Ioo H (t := t + T)
      fun h => (show 1 ≤ t + T by linarith).not_gt h.2,
      Real.smoothTransition.one_of_one_le (show 1 ≤ t + T by linarith),
      ← cofactorField_eq_inv_det_smul, baseGradient_eq K _ hB', matForm_transition_symm,
      matForm_add, matForm_cofactorField_symm, sub_self, zero_add, add_zero, add_comm]

omit [CompactSpace M] in
/-- **The coefficients of the composite** are bounded smooth paths which are `π` and zero outside
the window, for lengths at least one. -/
theorem composite_coefficients {T : ℝ} (hT : 1 ≤ T) :
    (∀ j, IsBddSmooth j fun t =>
      (1 - Real.smoothTransition (t + T) + Real.smoothTransition (t - T)) • π +
        coeffElement H (t + T)) ∧
    (∀ j, IsBddSmooth j fun t =>
      (Real.smoothTransition (t + T) - Real.smoothTransition (t - T)) • π' +
        coeffElement K (t - T)) ∧
    (∀ t, T + 1 < |t| → (1 - Real.smoothTransition (t + T) + Real.smoothTransition (t - T)) • π +
      coeffElement H (t + T) = π) ∧
    ∀ t, T + 1 < |t| → (Real.smoothTransition (t + T) - Real.smoothTransition (t - T)) • π' +
      coeffElement K (t - T) = 0 := by
  have hs : ∀ (c : ℝ) j, IsBddSmooth j fun t => Real.smoothTransition (t + c) := fun c j => by
    simpa using (isBddSmooth_of_eventually_const Real.smoothTransition.contDiff
      (fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith : t ≤ 0))
      (fun t ht => Real.smoothTransition.one_of_one_le (le_of_lt ht)) j).comp_sub_const (-c)
  refine ⟨fun j => ?_, fun j => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have h := ((((isBddSmooth_const (1 : ℝ) j).sub (hs T j)).add (hs (-T) j)).map
      ((ContinuousLinearMap.id ℝ ℝ).smulRight π)).add
        ((isBddSmooth_coeffElement H j).comp_sub_const (-T))
    simpa [sub_eq_add_neg] using h
  · have h := (((hs T j).sub (hs (-T) j)).map
      ((ContinuousLinearMap.id ℝ ℝ).smulRight π')).add
        ((isBddSmooth_coeffElement K j).comp_sub_const T)
    simpa [sub_eq_add_neg] using h
  · rcases lt_or_ge t 0 with h | h
    · rw [abs_of_neg h] at ht
      simp [coeffElement_eq_zero_of_notMem_Ioo H (t := t + T) fun h => h.1.not_ge (by linarith),
        Real.smoothTransition.zero_of_nonpos (show t + T ≤ 0 by linarith),
        Real.smoothTransition.zero_of_nonpos (show t - T ≤ 0 by linarith)]
    · rw [abs_of_nonneg h] at ht
      simp [coeffElement_eq_zero_of_notMem_Ioo H (t := t + T) fun h => h.2.not_ge (by linarith),
        Real.smoothTransition.one_of_one_le (show 1 ≤ t + T by linarith),
        Real.smoothTransition.one_of_one_le (show 1 ≤ t - T by linarith)]
  · rcases lt_or_ge t 0 with h | h
    · rw [abs_of_neg h] at ht
      simp [coeffElement_eq_zero_of_notMem_Ioo K (t := t - T) fun h => h.1.not_ge (by linarith),
        Real.smoothTransition.zero_of_nonpos (show t + T ≤ 0 by linarith),
        Real.smoothTransition.zero_of_nonpos (show t - T ≤ 0 by linarith)]
    · rw [abs_of_nonneg h] at ht
      simp [coeffElement_eq_zero_of_notMem_Ioo K (t := t - T) fun h => h.2.not_ge (by linarith),
        Real.smoothTransition.one_of_one_le (show 1 ≤ t + T by linarith),
        Real.smoothTransition.one_of_one_le (show 1 ≤ t - T by linarith)]

omit [CompactSpace M] in
/-- **The two perturbations of the composite**, bounded smooth and at rest outside the window. -/
theorem exists_twoGradient_composite {T : ℝ} (hT : 1 ≤ T) :
    ∃ (η : ℝ → P.Element) (η' : ℝ → P'.Element),
      (∀ t B, IsConnection B → concatGradient H K T t B =
        P.gradient (η t) B + matForm (cofactorField e' e)
          (P'.gradient (η' t) (matForm (e.transition e') B))) ∧
      (∀ j, IsBddSmooth j η) ∧ (∀ j, IsBddSmooth j η') ∧
      (∀ t, T + 1 < |t| → η t = π) ∧ ∀ t, T + 1 < |t| → η' t = 0 :=
  ⟨_, _, fun t _ hB => concatGradient_eq_twoGradient H K hT t hB, composite_coefficients H K hT⟩

variable [T2Space M] [ConnectedSpace M]

/-- **Rigid solutions of long composites have no positive value.** -/
theorem eventually_pathValue_nonpos_composite (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsSmall P π) {δ : ℝ} (hδ : IsShift P π δ) {f : Form M → ℝ}
    (hadd : ∀ A A' C (n : ℤ), IsPath A A' C →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
        (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
    (d : OrientationData P π) (a z : IrreducibleCriticalClass P π) :
    ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o,
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
        ∀ g ∈ gaugeGroup M, ∀ u,
          IsPathSolution e F (concatGradient H K T) (d.rep a) (gaugeTransform e g (d.rep z)) u →
          (∀ v ∈ sections e, pathLinearization e F (concatGradient H K T) u v = 0 → v = 0) →
            pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) ≤ 0 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT F hl hr g hg u hu hker
  have hrep : ∀ b, d.rep b ∈ criticalSet P π ∧ IsIrreducible e (d.rep b) := fun b => by
    obtain ⟨B, hB, -⟩ := (d.representative b).2
    rw [OrientationData.rep, ← hB]
    exact B.2
  obtain ⟨η, η', hG, hη, hη', hηπ, hη0⟩ := exists_twoGradient_composite H K hT
  exact twoGradient_value_nonpos_of_kernel_eq_zero hG (isSmoothFamily_compositeFrame H K hl hr hT)
    (a := T + 1) (by linarith) (fun t ht => compositeFrame_eq H K hl hr ht) hη hη' hηπ hη0 hδ
    (hrep a) ⟨gaugeTransform_mem_criticalSet P π hg (hrep z).1,
      isIrreducible_gaugeTransform (hrep z).2 hg⟩ hu hM hπ hadd hker

end FarTopology.InstantonClosed

end
