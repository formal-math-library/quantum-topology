/-
Translations of the renormalisation group flow.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Translation.Functional

/-!
# Translations of flows

The renormalisation group flow of interactions and its linearisation commute with translations, and
so does the derivation of functionals by an operator that commutes with translations.

## Main definitions

* `BVTheory.IsTranslationInvariantOp`: operators that commute with translations.

## Main results

* `BVTheory.IsRGFlow.translateSeries`, `BVTheory.IsObservableFlow.translateSeries`
* `BVTheory.opDerivation_translateFunctional`
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace BVTheory

variable {n k m : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {A B O R : Series E}
  {P : Kernel E 2} {x : EuclideanSpace ℝ (Fin n)}

theorem IsInteraction.translateSeries (hE : ∀ x y, E.proj x = E.proj y) (hA : IsInteraction A)
    (x : EuclideanSpace ℝ (Fin n)) : IsInteraction (translateSeries x A) where
  isDistribution i k := (hA.isDistribution i k).translateFunctional hE x
  isSymmetric i k := (hA.isSymmetric i k).translateFunctional x
  isOfDegree i k := (hA.isOfDegree i k).translateFunctional x
  hasProperSupport i k := (hA.hasProperSupport i k).translateFunctional x
  apply_zero i := funext fun s => congrFun (hA.apply_zero i) (shiftKernel x s)
  apply_of_lt k hk := funext fun s => congrFun (hA.apply_of_lt k hk) (shiftKernel x s)

/-- A path of interactions with the derivative of the flow, translated. -/
theorem hasDerivAt_translateSeries {γ : ℝ → Series E}
    (h : ∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ t i m w)
        (hbarShift (fun _ => contract (shiftKernel x P)) (γ t) i m w +
          (1 / 2 : ℝ) * seriesCross (shiftKernel x P) (γ t) (γ t) i m w) t) (i m : ℕ) (hm : 0 < m)
    (w : Kernel E m) (hw : IsTestKernel w) (t : ℝ) :
    HasDerivAt (fun t => translateSeries x (γ t) i m w)
      (hbarShift (fun _ => contract P) (translateSeries x (γ t)) i m w +
        (1 / 2 : ℝ) * seriesCross P (translateSeries x (γ t)) (translateSeries x (γ t)) i m w)
      t := by
  rw [hbarShift_contract_translateSeries, seriesCross_translateSeries]
  exact h i m hm _ (hw.shiftKernel x) t

/-- **The renormalisation group flow commutes with translations.** -/
theorem IsRGFlow.translateSeries (hE : ∀ x y, E.proj x = E.proj y)
    (h : IsRGFlow (shiftKernel x P) A B) :
    IsRGFlow P (translateSeries x A) (translateSeries x B) := by
  obtain ⟨γ, h0, h1, hγ, hd⟩ := h
  exact ⟨fun t => BVTheory.translateSeries x (γ t), congrArg _ h0, congrArg _ h1,
    fun t => (hγ t).translateSeries hE x, hasDerivAt_translateSeries hd⟩

/-- **The linearised flow commutes with translations.** -/
theorem IsObservableFlow.translateSeries (hE : ∀ x y, E.proj x = E.proj y)
    (h : IsObservableFlow (shiftKernel x P) A O R) :
    IsObservableFlow P (translateSeries x A) (translateSeries x O) (translateSeries x R) := by
  obtain ⟨γ, η, h0, hγ, hη0, hη1, hη, hdγ, hdη⟩ := h
  refine ⟨fun t => BVTheory.translateSeries x (γ t), fun t => BVTheory.translateSeries x (η t),
    congrArg _ h0, fun t => (hγ t).translateSeries hE x,
    fun i m w hw => hη0 i m _ (hw.shiftKernel x), congrArg _ hη1, fun t i k =>
      ⟨(hη t i k).1.translateFunctional hE x, (hη t i k).2.1.translateFunctional x,
        (hη t i k).2.2.translateFunctional x⟩, hasDerivAt_translateSeries hdγ,
    fun i m w hw t => ?_⟩
  rw [hbarShift_contract_translateSeries, seriesCross_translateSeries]
  exact hdη i m _ (hw.shiftKernel x) t

/-- The operator on the fields commutes with translations of smooth maps. -/
def IsTranslationInvariantOp (A : FieldOp E) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n) → Fin E.size → ℝ),
    ContDiff ℝ ∞ u → ∀ y, A (fun y => u (y + x)) y = A u (y + x)

/-- An invariant operator in one place of an array commutes with translations. -/
theorem IsTranslationInvariantOp.applyAt_shiftKernel {Q : FieldOp E}
    (hQ : IsTranslationInvariantOp Q) (d : ℤ) (i : Fin k) (x : EuclideanSpace ℝ (Fin n))
    {s : Kernel E k} (hs : IsSmoothKernel s) :
    applyAt d Q i (shiftKernel x s) = shiftKernel x (applyAt d Q i s) := by
  funext y α
  refine congrArg ((-1 : ℝ) ^ (d * ∑ j ∈ Finset.univ.filter (· < i), E.degree (α j)) * ·) ?_
  have hu : ContDiff ℝ ∞ fun z c => s (Function.update (fun j => y j + x) i z)
      (Function.update α i c) := contDiff_pi.2 fun c =>
    (contDiff_pi.1 (isSmoothKernel_iff_contDiff.1 hs) _).comp (contDiff_update ∞ _ i)
  refine Eq.trans ?_ (congrFun (hQ x _ hu (y i)) (α i))
  refine congrFun (congrFun (congrArg Q (funext fun z => funext fun c => ?_)) _) _
  refine congrFun (congrArg s (funext fun j => ?_)) _
  obtain rfl | hj := eq_or_ne j i
  · simp
  · simp [hj]

/-- **The derivation of an invariant operator commutes with translations.** -/
theorem opDerivation_translateFunctional {Q : FieldOp E} (hQ : IsTranslationInvariantOp Q)
    (x : EuclideanSpace ℝ (Fin n)) (F : Functional E k) {w : Kernel E k} (hw : IsSmoothKernel w) :
    opDerivation Q (translateFunctional x F) w = translateFunctional x (opDerivation Q F) w :=
  Finset.sum_congr rfl fun i _ =>
    congrArg F (hQ.applyAt_shiftKernel 1 i x hw.parity).symm

end BVTheory
