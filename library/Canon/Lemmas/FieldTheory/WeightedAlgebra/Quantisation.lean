/-
A quantisation without loops.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalFlow.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalFlow.Translation
import Canon.Lemmas.FieldTheory.BV.Quantum.SpecialScale.Invariant
import Canon.Lemmas.FieldTheory.BV.Quantum.SpecialScale.Propagator
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Balanced
import Canon.Lemmas.FieldTheory.WeightedAlgebra.FlatGaugeFixing
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Homotopy

/-!
# A quantisation without loops

Let `B` be a weighted algebra with one element `θ` of degree one more than there are coordinates,
and take a gauge fixing of the theory without the last coordinate by contractions that anticommute
with `θ`.  This theory has no loops (`WeightedAlgebra.Balanced`), so the flow of its interaction is
a quantisation.

## Main results

* `BVTheory.WeightedAlgebra.exists_quantisation`: the quantisation; at the scales of the gauge
  fixing its interactions have order zero in `ħ`, are balanced and do not change under translations.
-/

open scoped Manifold ContDiff Topology
open Filter FurtherTheory.BVExamples FurtherNotions.ClassicalObservables

noncomputable section

namespace BVTheory.WeightedAlgebra

variable {n : ℕ} {B : WeightedAlgebra (n + 2)} (K : B.forgetLast.Contractions) {r s : ℝ}

/-- The propagators between the scales are balanced. -/
theorem applyAt_of_isPropagatorDifference
    (hK : ∀ i, B.genMatrix (Fin.last _) * K.matrix i + K.matrix i * B.genMatrix (Fin.last _) = 0)
    (hr : 0 < r) (hs : 0 < s) {P : Kernel B.forgetLast.fields 2} (hP : IsPropagatorDifference
      (K.isFlat_gaugeFixing.scale hr) (K.isFlat_gaugeFixing.scale hs) P) :
    applyAt 1 B.lastOp 0 P = applyAt 1 B.lastOp 1 P := by
  have e (i : Fin (n + 1)) : -K.toCLM i = (-K.matrix i).mulVecLin.toContinuousLinearMap := by
    ext1 v
    exact (Matrix.neg_mulVec v (K.matrix i)).symm
  rw [hP.eq (K.isFlat_gaugeFixing.isPropagatorDifference_scale (fun u _ => congrArg
    (fun L => firstOrder L (.id ℝ _) u) (funext e)) hr hs)]
  exact B.applyAt_propagator (κ := fun i => -K.matrix i)
    (fun i x => partialDeriv i (ballPotentialKernel r s) (x 0 - x 1))
    (fun i a b h => K.degree_matrix i a b (neg_ne_zero.1 h))
    (fun i => by rw [mul_neg, neg_mul, ← neg_add, hK, neg_zero]) 0

/-- The kernels of the Laplacians of the scales are balanced. -/
theorem applyAt_of_isRegularisedKernel (hr : 0 < r) {P : Kernel B.forgetLast.fields 2}
    (hP : IsRegularisedKernel (K.isFlat_gaugeFixing.scale hr) P) :
    applyAt 1 B.lastOp 0 P = applyAt 1 B.lastOp 1 P := by
  rw [hP.unique (K.isFlat_gaugeFixing.isRegularisedKernel_scale hr)]
  exact B.applyAt_coevaluation (fun x => ballMeanKernel r (x 0 - x 1)) 0

/-- **A quantisation without loops.** -/
theorem exists_quantisation (G : B.TranslationGhosts)
    (hK : ∀ i, B.genMatrix (Fin.last _) * K.matrix i + K.matrix i * B.genMatrix (Fin.last _) = 0) :
    ∃ I : Quantisation K.gaugeFixing, ∀ r (hr : 0 < r), ∃ J : Jet B.forgetLast.fields,
      I.interaction (K.isFlat_gaugeFixing.scale hr) = Pi.single 0 J ∧
        (∀ k, IsBalanced (B.genMatrix (Fin.last _)) (J k)) ∧
          ∀ x k, translateFunctional x (J k) = J k := by
  have h := K.isFlat_gaugeFixing
  have hG := h.isTranslationInvariant
  have hθ := B.isFieldOperator_lastOp
  have hδ := G.isFieldOperator_derMatrix (Fin.last _)
  have hθδ := (G.genMatrix_mul_derMatrix (Fin.last _)).trans (if_pos rfl)
  have hr (j : ℕ) : (0 : ℝ) < 1 / (j + 1) := Nat.one_div_pos_of_nat
  have hT := h.tendsToZero_scale hr tendsto_one_div_add_atTop_nhds_zero_nat
  have hp := h.propagatorsTendToZero_scale hr tendsto_one_div_add_atTop_nhds_zero_nat
  have hI (x k) : translateFunctional x (interaction B.forgetLast.theory k) =
      interaction B.forgetLast.theory k :=
    have : B.forgetLast.theory.density.IsAddRightInvariant := hG.isAddRightInvariant
    B.forgetLast.isTranslationInvariant_theory.translateFunctional_interaction (fun _ _ => rfl) x k
  obtain ⟨C, J, hJ⟩ := exists_isScaleLimit hT hp
  have hC (i : ℕ) : ∀ k, IsBalanced (B.genMatrix (Fin.last _)) (C i 0 0 k) := by
    obtain ⟨P, hP⟩ := exists_isPropagatorDifference (h.scale (hr i)) (h.scale (hr 0))
    exact (IsRGFlow.eq_single_of_isBalanced hθ hδ hθδ hP.isContractionKernel
      (applyAt_of_isPropagatorDifference K hK _ _ hP) B.isBalanced_interaction
      (hJ.isRGFlow_pair i 0 P hP)).2
  have hJb : ∀ k, IsBalanced (B.genMatrix (Fin.last _)) (J 0 0 k) := fun k =>
    isBalanced_of_tendsto hθ (.of_forall fun i => hC i k) fun w hw => hJ.tendsto 0 k w hw
  have hJt (x j) : translateSeries x (J j) = J j :=
    hJ.translateSeries_eq hG (fun j => h.translate_scale (hr j) x) (hI x) j
  have hflow {A : Series B.forgetLast.fields} {r : ℝ} (hr' : 0 < r)
      {P : Kernel B.forgetLast.fields 2}
      (hP : IsPropagatorDifference (h.scale (hr 0)) (h.scale hr') P) (hA : IsRGFlow P (J 0) A) :
      A = Pi.single 0 (A 0) ∧ ∀ k, IsBalanced (B.genMatrix (Fin.last _)) (A 0 k) :=
    IsRGFlow.eq_single_of_isBalanced hθ hδ hθδ hP.isContractionKernel
      (applyAt_of_isPropagatorDifference K hK _ _ hP) hJb (hJ.eq_single ▸ hA)
  obtain ⟨P₀, hP₀⟩ := exists_isPropagatorDifference (h.scale (hr 0)) (h.scale (hr 0))
  have hint : IsInteraction (J 0) :=
    have ⟨γ, h0, _, hγ, _⟩ := hJ.isRGFlow 0 P₀ hP₀
    h0 ▸ hγ 0
  obtain ⟨I, hIJ⟩ := hJ.exists_quantisation hT hp
    (fun k => exists_isFirstDerivative_of_forall_translateFunctional (hint.isDistribution 0 _)
      fun x => congrFun (congrFun (hJt x 0) 0) _)
    (fun P hP m hm w hw => neg_eq_zero.2 <| mul_eq_zero_of_right _ <|
      (hJb _).apply_insertKernel hθ hδ hθδ (hint.isDistribution 0 _) (hint.hasProperSupport 0 _)
        hP.1 (applyAt_of_isRegularisedKernel K (hr 0) hP) hm hw.parity)
    fun i j => by
      obtain ⟨P, hP⟩ := exists_isPropagatorDifference (h.scale (hr 0)) (h.scale (hr j))
      rw [(hflow (hr j) hP (hJ.isRGFlow j P hP)).1, Pi.single_eq_of_ne i.succ_ne_zero]
  refine ⟨I, fun r hr' => ?_⟩
  obtain ⟨P, hP⟩ := exists_isPropagatorDifference (h.scale (hr 0)) (h.scale hr')
  have hA := hIJ 0 ▸ I.isRGFlow _ _ P hP
  exact ⟨_, (hflow hr' hP hA).1, (hflow hr' hP hA).2, fun x k =>
    congrFun (congrFun (hA.translateSeries_eq hG.proj_eq
      (hP.shiftKernel_eq hG (h.translate_scale (hr 0) x) (h.translate_scale hr' x)) (hJt x 0)) 0) k⟩

end BVTheory.WeightedAlgebra
