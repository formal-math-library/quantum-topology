/-
A quantisation of an interaction whose order grows towards infinity.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.GrowingOrder
import Canon.Lemmas.FieldTheory.BV.ProperSupport
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.OrderZero
import Canon.Lemmas.FieldTheory.BV.Quantum.FromScale.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.SpecialScale.Propagator

/-!
# A quantisation of an interaction of growing order

The interaction of growing order on the line sees one of two scalar fields.  Between the
translation invariant scales of the gauge fixing the propagators join each field to the other one.
So the interaction does not flow between these scales, and this gives a quantisation.

## Main results

* `BVTheory.exists_quantisationOf_not_isLocalFunctional`: quantisations of such interactions exist.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter FurtherTheory.BVExamples

noncomputable section

namespace BVTheory

/-- The support of a functional that is local over every compact set lies on the diagonal. -/
theorem IsLocalOnCompacts.eq_of_mem_distSupport {n k : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] {μ : Measure M} {E : FieldBundle n M} {F : Functional E k}
    (h : IsLocalOnCompacts μ F) (hF : IsDistribution F) {x : Fin k → M} (hx : x ∈ distSupport F)
    (i j : Fin k) : x i = x j := by
  by_contra hij
  obtain ⟨s, hs, hsub, hne⟩ := hx {y | y i ≠ y j}
    (isOpen_ne_fun (continuous_apply i) (continuous_apply j)) hij
  exact hne ((h.apply_eq_of_forall_diag hs isTestKernel_zero fun y =>
    notMem_tsupport_iff_eventuallyEq.1 fun hy => hsub hy rfl).trans hF.map_zero)

namespace SymplecticLine

/-- The gauge fixing of the free theory. -/
def gaugeFixing : GaugeFixing theory where
  op := gauge
  isFieldOperator := isFieldOperator_gauge
  op_op _ hu := gauge_gauge hu.contDiff
  pairing_op p _ _ hu huc hv _ := pairingIntegral_gauge p hu.contDiff huc hv.contDiff
  isGeneralisedLaplacian := isGeneralisedLaplacian_laplacian

/-- The operators of the theory have constant coefficients. -/
theorem derivOp_eq_firstOrder (c : Matrix (Fin 4) (Fin 4) ℝ) :
    derivOp c = firstOrder (fun _ => c.mulVecLin.toContinuousLinearMap) (.id ℝ _) := by
  funext u x
  simp [derivOp, firstOrder, partialDeriv, unit]

/-- The gauge fixing is flat. -/
theorem isFlat_gaugeFixing : gaugeFixing.IsFlat where
  density_eq := rfl
  proj_eq _ := rfl
  coevaluation_eq _ := rfl
  exists_differential_eq := ⟨_, fun u _ => congrFun (derivOp_eq_firstOrder _) u⟩
  exists_op_eq := ⟨_, fun u _ => congrFun (derivOp_eq_firstOrder _) u⟩
  laplacian_eq u hu := by
    have e : derivOp 1 u = partialDeriv 0 u := funext fun y => by simp [derivOp, partialDeriv, unit]
    refine (laplacian_eq hu).trans (funext fun x => ?_)
    simp [derivOp, e, partialDeriv, unit, Matrix.neg_mulVec]

/-- The interaction as a series without higher terms. -/
def growingSeries : Series fields := Pi.single 0 growingJet

/-- It vanishes on arrays without a component of the first scalar field. -/
theorem growingSeries_eq_zero {i k : ℕ} {s : Kernel fields k}
    (h : ∀ y, s y (fun _ => (0 : Fin 4)) = 0) : growingSeries i k s = 0 := by
  rcases i with _ | i
  · exact growingJet_eq_zero h
  · rfl

/-- It does not flow along kernels that do not join the first scalar field to itself. -/
theorem flow_growingSeries {P : Kernel fields 2} (hP : ∀ x, P x (fun _ => (0 : Fin 4)) = 0)
    (i m : ℕ) (w : Kernel fields m) : hbarShift (fun _ => contract P) growingSeries i m w +
      (1 / 2 : ℝ) * seriesCross P growingSeries growingSeries i m w = 0 := by
  have h1 : hbarShift (fun _ => contract P) growingSeries i m w = 0 := by
    rcases i with _ | i
    · rfl
    · exact mul_eq_zero_of_right _ (growingSeries_eq_zero fun y => mul_eq_zero_of_left (hP _) _)
  rw [h1, seriesCross_apply_eq_zero fun i₁ i₂ k l _ hkl => ?_, mul_zero, add_zero]
  have e : Fin.append (fun _ : Fin (1 + k) => (0 : Fin 4)) (fun _ : Fin (1 + l) => 0) =
      fun _ => 0 := funext fun c => c.addCases (by simp) (by simp)
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun π _ => growingSeries_eq_zero fun x =>
    growingSeries_eq_zero fun y => mul_eq_zero_of_right _ ?_)
  rw [e]
  exact mul_eq_zero_of_right _ (mul_eq_zero_of_left (hP _) _)

/-- The propagators between the scales do not join the first scalar field to itself. -/
theorem propagator_scale_apply {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {P : Kernel fields 2}
    (hP : IsPropagatorDifference (isFlat_gaugeFixing.scale hr) (isFlat_gaugeFixing.scale hs) P)
    (x : Fin 2 → Line) : P x (fun _ => (0 : Fin 4)) = 0 := by
  rw [hP.eq (isFlat_gaugeFixing.isPropagatorDifference_scale
    (fun u _ => congrFun (derivOp_eq_firstOrder _) u) hr hs)]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- **The interaction has a quantisation.** -/
theorem exists_quantisationOf_growingJet : Nonempty (QuantisationOf gaugeFixing growingJet) := by
  have hS := isClassicalInteraction_growingJet
  have hr : ∀ j : ℕ, (0 : ℝ) < 1 / (j + 1) := fun j => by positivity
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hdiag : ∀ i k, ∀ x ∈ distSupport (growingSeries i k), ∀ a b, x a = x b := fun i k x hx => by
    rcases i with _ | i
    · exact (hS.isLocalOnCompacts k).eq_of_mem_distSupport (hS.isDistribution k) hx
    · exact (distSupport_zero.subset hx).elim
  have hint : IsInteraction growingSeries := isInteraction_single hS.isDistribution hS.isSymmetric
    hS.isOfDegree (fun k => hasProperSupport_of_forall_eq (hdiag 0 k)) hS.eq_zero
  refine (QuantisationOf.exists_interaction_eq (J := fun _ => growingSeries)
    (isFlat_gaugeFixing.tendsToZero_scale hr h0)
    (isFlat_gaugeFixing.propagatorsTendToZero_scale hr h0) hint (fun i k => ?_)
    (fun j P hP => ⟨fun _ => growingSeries, rfl, rfl, fun _ => hint, fun i m _ w _ t => ?_⟩)
    (fun K hK i m hm w hw => ?_) (fun i k W K hW _ => .of_forall fun j x hx p _ a b => ?_)
    fun k w _ => tendsto_const_nhds).nonempty
  · rcases i with _ | i
    · exact (hS.isLocalOnCompacts _).exists_isFirstDerivative theory.isSmoothPositiveDensity
        (hS.isDistribution _)
    · exact ⟨0, IsFirstDerivative.zero _ k⟩
  · rw [flow_growingSeries (propagator_scale_apply _ _ hP)]
    exact hasDerivAt_const t _
  · have h : opDerivation theory.differential (growingSeries i m) w = 0 :=
      Finset.sum_eq_zero fun l _ => growingSeries_eq_zero fun y => by
        simp [applyAt, differential, derivOp]
    rw [masterDefect_apply _ _ _ _ _ hw.1, flowField, onSmooth_apply _ hw.1, h, zero_add]
    exact flow_growingSeries (fun x => hK.apply_of_wordDegree_ne x (by
      simp [FieldBundle.wordDegree])) i m w
  · refine .inl ?_
    rw [hdiag i k x hx a b]
    convert hW.2 (x b) using 1
    funext c
    fin_cases c <;> rfl

end SymplecticLine

/-- **Interactions of growing order have quantisations**: on the line there are a free theory with a
gauge fixing and an interaction for its fields that is not a local functional but has a
quantisation. -/
theorem exists_quantisationOf_not_isLocalFunctional :
    ∃ (T : ClassicalTheory 1 (EuclideanSpace ℝ (Fin 1))) (S : Jet T.bundle) (G : GaugeFixing T),
      T.IsClassicalInteraction S ∧ ¬IsLocalFunctional T.density (S 3) ∧
        Nonempty (QuantisationOf G S) :=
  ⟨SymplecticLine.theory, SymplecticLine.growingJet, SymplecticLine.gaugeFixing,
    SymplecticLine.isClassicalInteraction_growingJet,
    SymplecticLine.not_isLocalFunctional_growingJet,
    SymplecticLine.exists_quantisationOf_growingJet⟩

end BVTheory
