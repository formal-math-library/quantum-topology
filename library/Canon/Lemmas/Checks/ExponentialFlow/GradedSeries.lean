/-
Series of observables of any degree and the velocity of the linearised flow.
-/
import Canon.Lemmas.Checks.ExponentialFlow.Graded
import Canon.Lemmas.Checks.ExponentialFlow.Velocity

/-!
# Series of observables of any degree

With `ħ = z²` and the fields multiplied by `z` a series in `ħ` of observables is a power series in
`z` whose coefficients have finitely many Taylor coefficients.  The velocity of the linearised flow
along an interaction becomes `∂_P g + {f, g}`, where `f` and `g` are the power series of the
interaction and of the observable.

## Main definitions

* `Checks.ExponentialFlow.rescaledObservable`: the coefficients of the power series.

## Main results

* `Checks.ExponentialFlow.rescaledObservable_flowOperator`: the velocity of the linearised flow.
-/

open BVTheory Finset PowerSeries
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Checks.ExponentialFlow

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M} {d : ℤ}

/-- The part of polynomial degree `m` of an observable. -/
def gradedPart (m : ℕ) (X : GradedObservables E d) : GradedObservables E d :=
  ⟨fun k => if k = m then gradedJet X k else 0, mem_observableJets.2 fun k => by
    split_ifs
    exacts [mem_observableJets.1 X.2 k, Submodule.zero_mem _]⟩

/-- The Taylor coefficients of a part. -/
theorem gradedJet_gradedPart (m k : ℕ) (X : GradedObservables E d) :
    gradedJet (gradedPart m X) k = if k = m then gradedJet X k else 0 :=
  rfl

/-- The coefficient of `z ^ r` of a series `O` of observables in `ħ = z²`, with the fields
multiplied by `z`: the sum of the parts of degree `m` of the coefficients of `ħ ^ i` with
`2 i + m = r`. -/
def rescaledObservable (O : ℕ → GradedObservables E d) (r : ℕ) : GradedObservables E d :=
  ∑ i ∈ range (r / 2 + 1), gradedPart (r - 2 * i) (O i)

/-- The Taylor coefficients of the coefficients. -/
theorem gradedJet_rescaledObservable (O : ℕ → GradedObservables E d) {r i m : ℕ}
    (h : 2 * i + m = r) : gradedJet (rescaledObservable O r) m = gradedJet (O i) m := by
  rw [rescaledObservable, map_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · rw [gradedJet_gradedPart, if_pos (by omega)]
  · intro j hj hji
    rw [Finset.mem_range] at hj
    rw [gradedJet_gradedPart, if_neg (by omega)]
  · intro hi
    rw [Finset.mem_range] at hi
    omega

/-- Other Taylor coefficients of the coefficients are zero. -/
theorem gradedJet_rescaledObservable_of_ne (O : ℕ → GradedObservables E d) {r m : ℕ}
    (h : ∀ i, 2 * i + m ≠ r) : gradedJet (rescaledObservable O r) m = 0 := by
  rw [rescaledObservable, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range] at hi
  have := h i
  rw [gradedJet_gradedPart, if_neg (by omega)]

/-- A series of observables is determined by its power series. -/
theorem eq_of_rescaledObservable_eq {O O' : ℕ → GradedObservables E d}
    (h : ∀ r, rescaledObservable O r = rescaledObservable O' r) : O = O' := by
  funext i
  refine gradedJet_injective (funext fun m => ?_)
  rw [← gradedJet_rescaledObservable O rfl, ← gradedJet_rescaledObservable O' rfl, h]

/-- Observables with equal values on smooth arrays are equal. -/
theorem gradedObservables_ext {X Y : GradedObservables E d}
    (h : ∀ m (w : Kernel E m), IsSmoothKernel w → gradedJet X m w = gradedJet Y m w) : X = Y := by
  refine gradedJet_injective (funext fun m => funext fun w => ?_)
  by_cases hw : IsSmoothKernel w
  · exact h m w hw
  · rw [(mem_observableJets.1 (gradedJet_mem X) m).1.apply_of_not_isAdmissible w fun h => hw h.1,
      (mem_observableJets.1 (gradedJet_mem Y) m).1.apply_of_not_isAdmissible w fun h => hw h.1]

variable {P : Kernel E 2} (hP : IsContractionKernel P) {A : Series E} (hA : IsInteraction A)
  (hAc : ∀ i k, HasCompactSupportIn (A i k) Set.univ) (O : ℕ → GradedObservables E d) {r i m : ℕ}

include hA in
/-- The brackets of the power series are those of the series. -/
theorem gradedJet_sum_moduleFailure (h : 2 * i + m = r) {w : Kernel E m} (hw : IsSmoothKernel w) :
    gradedJet (∑ p ∈ antidiagonal r, moduleFailure (contraction hP) (gradedContraction hP)
      (coeff p.1 (rescaled (coefficients hA hAc))) (rescaledObservable O p.2)) m w =
      seriesCross P A (fun i => gradedJet (O i)) i m w := by
  rw [seriesCross_eq_jets P A _ i hw, map_sum]
  simp only [Finset.sum_apply, gradedJet_moduleFailure, observableCross_apply]
  rw [Finset.sum_comm, Finset.sum_comm (s := antidiagonal i)]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp := Finset.mem_antidiagonal.mp p.2
  have hdist (X : Observables E) (k : ℕ) : IsDistribution (jet X k) :=
    (mem_observableJets.1 (jet_mem X) k).1
  have hweight {q : ℕ × ℕ} (hne : castFunctional hp (onSmooth (crossContract P (A q.1 (1 + p.1.1))
      (gradedJet (O q.2) (1 + p.1.2)))) w ≠ 0) : 2 ≤ 2 * q.1 + p.1.1 := by
    have h₁ := ne_zero_of_crossContract (hA.isDistribution _ _) hp hne
    have h₂ := (hA.eq_zero_or_weight q.1 (1 + p.1.1)).resolve_left h₁.1
    omega
  symm
  refine Finset.sum_bij_ne_zero (fun q _ _ => (2 * q.1 + p.1.1 - 1, 2 * q.2 + p.1.2 + 1))
    ?_ ?_ ?_ ?_
  · intro q hq hne
    have h₁ := hweight hne
    rw [Finset.mem_antidiagonal] at hq ⊢
    dsimp only
    omega
  · intro q hq hne q' hq' hne' e
    have h₁ := hweight hne
    have h₂ := hweight hne'
    rw [Prod.mk.injEq] at e
    exact Prod.ext (by omega) (by omega)
  · intro c hc hne
    have h₁ := ne_zero_of_crossContract (hdist _ _) hp hne
    obtain ⟨j, hj⟩ : ∃ j, 2 * j + (1 + p.1.1) = c.1 + 2 := by
      by_contra hno
      exact h₁.1 (jet_coeff_rescaled_of_ne _ fun j hj => hno ⟨j, hj⟩)
    obtain ⟨j', hj'⟩ : ∃ j, 2 * j + (1 + p.1.2) = c.2 := by
      by_contra hno
      exact h₁.2 (gradedJet_rescaledObservable_of_ne _ fun j hj => hno ⟨j, hj⟩)
    rw [Finset.mem_antidiagonal] at hc
    refine ⟨(j, j'), Finset.mem_antidiagonal.mpr (by omega), ?_, Prod.ext (by simp only; omega)
      (by simp only; omega)⟩
    rw [jet_coeff_rescaled _ hj, gradedJet_rescaledObservable _ hj'] at hne
    exact hne
  · intro q hq hne
    have h₁ := hweight hne
    rw [jet_coeff_rescaled (i := q.1) _ (by omega),
      gradedJet_rescaledObservable (i := q.2) _ (by omega)]
    rfl

/-- The other Taylor coefficients of the brackets are zero. -/
theorem gradedJet_sum_moduleFailure_of_ne (h : ∀ i, 2 * i + m ≠ r) :
    gradedJet (∑ p ∈ antidiagonal r, moduleFailure (contraction hP) (gradedContraction hP)
      (coeff p.1 (rescaled (coefficients hA hAc))) (rescaledObservable O p.2)) m = 0 := by
  funext w
  rw [map_sum]
  simp only [Finset.sum_apply, gradedJet_moduleFailure, observableCross_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun p _ => ?_
  have hp := Finset.mem_antidiagonal.mp p.2
  by_contra hne
  have h₁ := ne_zero_of_crossContract
    (mem_observableJets.1 (jet_mem (coeff c.1 (rescaled (coefficients hA hAc)))) _).1 hp hne
  obtain ⟨j, hj⟩ : ∃ j, 2 * j + (1 + p.1.1) = c.1 + 2 := by
    by_contra hno
    exact h₁.1 (jet_coeff_rescaled_of_ne _ fun j hj => hno ⟨j, hj⟩)
  obtain ⟨j', hj'⟩ : ∃ j, 2 * j + (1 + p.1.2) = c.2 := by
    by_contra hno
    exact h₁.2 (gradedJet_rescaledObservable_of_ne _ fun j hj => hno ⟨j, hj⟩)
  rw [Finset.mem_antidiagonal] at hc
  exact h (j + j') (by omega)

/-- **The velocity of the linearised flow as a power series.** -/
theorem rescaledObservable_flowOperator {V : ℕ → GradedObservables E d}
    (hV : ∀ i, gradedJet (V i) = flowOperator P A (fun i => gradedJet (O i)) i) (r : ℕ) :
    gradedContraction hP (rescaledObservable O r) + ∑ p ∈ antidiagonal r,
      moduleFailure (contraction hP) (gradedContraction hP)
        (coeff p.1 (rescaled (coefficients hA hAc))) (rescaledObservable O p.2) =
      rescaledObservable V r := by
  refine gradedObservables_ext fun m w hw => ?_
  rw [map_add, Pi.add_apply, Pi.add_apply, gradedJet_gradedContraction, observableContract,
    onSmooth_apply _ hw]
  by_cases h : ∃ i, 2 * i + m = r
  · obtain ⟨i, hi⟩ := h
    rw [gradedJet_sum_moduleFailure hP hA hAc O hi hw, gradedJet_rescaledObservable _ hi, hV,
      flowOperator, onSmooth_apply _ hw, Pi.add_apply]
    congr 1
    rcases i with _ | i
    · rw [gradedJet_rescaledObservable_of_ne _ fun j hj => by omega]
      simp [contract, hbarShift]
    · rw [gradedJet_rescaledObservable (i := i) _ (by omega)]
      rfl
  · have h0 := fun i hi => h ⟨i, hi⟩
    rw [gradedJet_sum_moduleFailure_of_ne hP hA hAc O h0, gradedJet_rescaledObservable_of_ne _ h0,
      gradedJet_rescaledObservable_of_ne _ fun j hj => h0 (j + 1) (by omega)]
    simp [contract]

end Checks.ExponentialFlow
