/-
Translations of quantum observables.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.EveryScale
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Glue
import Canon.Lemmas.FieldTheory.BV.Quantum.Translation.Parametrix

/-!
# Translations of quantum observables

A quantisation on `ℝⁿ` that does not change under translations has translates of its observables:
at a parametrix the translate is that of the value at the parametrix moved back.  Translations keep
the differential and the products.

## Main definitions

* `BVTheory.Quantisation.IsTranslationInvariant`: such quantisations.
* `BVTheory.QuantumSeries.translate`: the translation of series.

## Main results

* `BVTheory.Quantisation.isTranslationInvariant_of_scale`: it is enough to look at one parametrix.
* `BVTheory.Quantisation.IsTranslationInvariant.isObservable_translate`
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set

noncomputable section

namespace BVTheory

variable {n : ℕ} {T : ClassicalTheory n (EuclideanSpace ℝ (Fin n))} {G : GaugeFixing T}

/-- The interactions of the quantisation at translated parametrices are the translates. -/
def Quantisation.IsTranslationInvariant (I : Quantisation G) (hG : G.IsTranslationInvariant) :
    Prop :=
  ∀ x Φ, I.interaction (hG.translate x Φ) = translateSeries x (I.interaction Φ)

/-- **Invariance at one parametrix is enough**, on test kernels. -/
theorem Quantisation.isTranslationInvariant_of_scale (I : Quantisation G)
    (hG : G.IsTranslationInvariant) {Φ₁ : Parametrix G} (hΦ : ∀ x, hG.translate x Φ₁ = Φ₁)
    (hI : ∀ x i k (w : Kernel T.bundle k), IsTestKernel w →
      I.interaction Φ₁ i k (shiftKernel x w) = I.interaction Φ₁ i k w) :
    I.IsTranslationInvariant hG := fun x Φ => by
  have hI' : translateSeries x (I.interaction Φ₁) = I.interaction Φ₁ := funext fun i =>
    funext fun k => (((I.isInteraction Φ₁).isDistribution i k).translateFunctional hG.proj_eq
      x).ext_of_testKernel ((I.isInteraction Φ₁).isDistribution i k) (hI x i k)
  obtain ⟨P, hP⟩ := exists_isPropagatorDifference Φ₁ Φ
  rw [← shiftKernel_self_neg x P] at hP
  have hP' := hG.isPropagatorDifference_translate hP
  have h := (I.isRGFlow _ _ _ hP).translateSeries hG.proj_eq
  rw [hΦ] at hP'
  rw [hI'] at h
  exact (existsUnique_isRGFlow_of_isInteraction hP'.isContractionKernel
    (I.isInteraction Φ₁)).unique (I.isRGFlow _ _ _ hP') h

/-- The translation of series: at a parametrix that of the value at the parametrix moved back. -/
def QuantumSeries.translate (hG : G.IsTranslationInvariant) (x : EuclideanSpace ℝ (Fin n)) :
    QuantumSeries G →ₗ[PowerSeries ℝ] QuantumSeries G where
  toFun O := fun a Φ => translateFunctional x (O a (hG.translate (-x) Φ))
  map_add' _ _ := rfl
  map_smul' c O := by
    funext a Φ s
    exact (QuantumSeries.smul_apply c O a _ _).trans (QuantumSeries.smul_apply c
      (fun a Φ => translateFunctional x (O a (hG.translate (-x) Φ))) a Φ s).symm

theorem QuantumSeries.translate_zero (hG : G.IsTranslationInvariant) (O : QuantumSeries G) :
    QuantumSeries.translate hG 0 O = O := by
  funext a Φ
  refine (translateFunctional_zero _).trans ?_
  rw [neg_zero, hG.translate_zero]

theorem QuantumSeries.translate_translate (hG : G.IsTranslationInvariant)
    (x y : EuclideanSpace ℝ (Fin n)) (O : QuantumSeries G) :
    QuantumSeries.translate hG x (QuantumSeries.translate hG y O) =
      QuantumSeries.translate hG (x + y) O := by
  funext a Φ
  refine (translateFunctional_translateFunctional _ _ _).trans ?_
  rw [hG.translate_translate, ← neg_add_rev]
  rfl

namespace Quantisation.IsTranslationInvariant

variable {I : Quantisation G} {hG : G.IsTranslationInvariant} (hI : I.IsTranslationInvariant hG)
  {U : Set (EuclideanSpace ℝ (Fin n))} {d : ℤ} {O O' O'' : QuantumSeries G}
  (x : EuclideanSpace ℝ (Fin n))
include hI

theorem interaction_eq (Φ : Parametrix G) :
    I.interaction Φ = translateSeries x (I.interaction (hG.translate (-x) Φ)) := by
  rw [← hI, hG.translate_self_neg]

/-- **Translates of quantum observables are quantum observables.** -/
theorem isObservable_translate (hO : I.IsObservable U d O.family) :
    I.IsObservable ((fun y => y - x) ⁻¹' U) d (QuantumSeries.translate hG x O).family where
  isOpen := hO.isOpen.preimage (continuous_id.sub continuous_const)
  isDistribution Φ i k := (hO.isDistribution _ i k).translateFunctional hG.proj_eq x
  isSymmetric Φ i k := (hO.isSymmetric _ i k).translateFunctional x
  isOfDegree Φ i k := (hO.isOfDegree _ i k).translateFunctional x
  hasCompactSupportIn Φ i k := (hO.hasCompactSupportIn _ i k).translateFunctional x
  isObservableFlow Φ Ψ P hP := by
    rw [hI.interaction_eq x Φ]
    refine IsObservableFlow.translateSeries hG.proj_eq (hO.isObservableFlow _ _ _ ?_)
    refine hG.isPropagatorDifference_translate ?_
    rwa [shiftKernel_neg_self]
  support i k := by
    obtain ⟨C, hCU, hC, W, hW, h⟩ := hO.support i k
    refine ⟨(fun y => y - x) ⁻¹' C, preimage_mono hCU,
      (Homeomorph.subRight x).isCompact_preimage.2 hC, (fun y j => y j + -x) ⁻¹' W,
      ⟨hW.1.preimage (by fun_prop), fun y => hW.2 (y + -x)⟩, fun Φ hΦ => ?_⟩
    refine (distSupport_translateFunctional x _).subset.trans fun y hy j _ => ?_
    exact h (hG.translate (-x) Φ) (hG.isWithin_translate.2 hΦ) hy j trivial

/-- **Translations keep the differential.** -/
theorem isObservableDifferential_translate (h : I.IsObservableDifferential O.family O'.family) :
    I.IsObservableDifferential (QuantumSeries.translate hG x O).family
      (QuantumSeries.translate hG x O').family := fun Φ K hK i m w hw => by
  have hK' : IsRegularisedKernel (hG.translate (-x) Φ) (shiftKernel x K) :=
    hG.isRegularisedKernel_translate (by rwa [shiftKernel_neg_self])
  refine (h _ _ hK' i m _ (hw.shiftKernel x)).trans ?_
  rw [hI.interaction_eq x Φ]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact (opDerivation_translateFunctional hG.differential x _ hw.1).symm
  · refine congrArg Neg.neg ?_
    exact (congrFun (seriesCross_translateSeries x K _ _ i) (parity w)).symm
  · exact (congrFun (hbarShift_bvLaplacian_translateSeries x K _ i) w).symm

/-- **Translations keep the products.** -/
theorem isObservableProduct_translate (h : I.IsObservableProduct O.family O'.family O''.family) :
    I.IsObservableProduct (QuantumSeries.translate hG x O).family
      (QuantumSeries.translate hG x O').family (QuantumSeries.translate hG x O'').family := by
  intro Φ i m
  obtain ⟨W, hW, ⟨Ψ₀, hΨ₀⟩, h⟩ := h (hG.translate (-x) Φ) i m
  refine ⟨(fun y j => y j + -x) ⁻¹' W, ⟨hW.1.preimage (by fun_prop), fun y => hW.2 (y + -x)⟩,
    ⟨hG.translate x Ψ₀, ?_⟩, fun Ψ hΨ => ?_⟩
  · refine hG.isWithin_translate.2 (hΨ₀.trans fun y hy => ?_)
    simpa using hy
  have hmul : seriesMul ((QuantumSeries.translate hG x O).family Ψ)
      ((QuantumSeries.translate hG x O').family Ψ) = translateSeries x
        (seriesMul (O.family (hG.translate (-x) Ψ)) (O'.family (hG.translate (-x) Ψ))) :=
    seriesMul_translateSeries x _ _
  obtain ⟨⟨P, R, hP, hR⟩, h⟩ := h (hG.translate (-x) Ψ) (hG.isWithin_translate.2 hΨ)
  rw [hmul, hI.interaction_eq x Ψ]
  refine ⟨⟨shiftKernel (-x) P, translateSeries x R, ?_, ?_⟩, fun P' hP' R' hR' w hw => ?_⟩
  · have := hG.isPropagatorDifference_translate (x := x) (P := shiftKernel (-x) P)
      (by rwa [shiftKernel_self_neg])
    rwa [hG.translate_self_neg, hG.translate_self_neg] at this
  · exact IsObservableFlow.translateSeries hG.proj_eq (by rwa [shiftKernel_self_neg])
  · have h1 := h (shiftKernel x P') (hG.isPropagatorDifference_translate
      (by rwa [shiftKernel_neg_self])) (translateSeries (-x) R') ?_ _ (hw.shiftKernel x)
    · refine Eq.trans ?_ h1
      exact congrArg (R' i m) (shiftKernel_neg_self x w).symm
    · have h2 := IsObservableFlow.translateSeries hG.proj_eq (P := shiftKernel x P') (x := -x)
        (by rwa [shiftKernel_neg_self])
      rwa [translateSeries_translateSeries, translateSeries_translateSeries, neg_add_cancel,
        translateSeries_zero, translateSeries_zero] at h2

end Quantisation.IsTranslationInvariant

end BVTheory
