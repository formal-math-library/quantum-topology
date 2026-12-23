/-
The flow of the observables of a free theory.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Compare
import Canon.Lemmas.FieldTheory.BV.Quantum.Free.Quantisation

/-!
# The flow of the observables of a free theory

Along the interaction zero the linearised flow with the propagator `P` is the exponential of
`ħ ∂_P`, in each order a finite sum.

## Main definitions

* `BVTheory.expContract`: the exponential.

## Main results

* `BVTheory.isObservableFlow_zero_iff`: the flow.
* `BVTheory.GaugeFixing.family_eq_expContract`: the values of an observable at two scales.
-/

open scoped Manifold ContDiff Nat
open Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {P : Kernel E 2} {d : ℤ} {X Y : Series E}

/-- The exponential of `ħ ∂_P`. -/
def expContract (P : Kernel E 2) (X : Series E) : Series E := fun i =>
  ∑ p ∈ antidiagonal i, (p.1 ! : ℝ)⁻¹ • (observableContract P)^[p.1] (X p.2)

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] (hP : IsContractionKernel P)
include hP

/-- Iterated contractions of an observable are observables. -/
theorem IsClassicalObservable.iterate_observableContract {A : Jet E}
    (hA : IsClassicalObservable univ d A) (j : ℕ) :
    IsClassicalObservable univ d ((BVTheory.observableContract P)^[j] A) := by
  induction j with
  | zero => exact hA
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    simpa using ih.observableContract hP.isSmoothKernel hP.apply_eq_zero

/-- **The exponential is the flow along zero.** -/
theorem isObservableFlow_expContract (hX : ∀ i, IsClassicalObservable univ d (X i)) :
    IsObservableFlow P 0 X (expContract P X) := by
  let η : ℝ → Series E := fun t i => ∑ p ∈ antidiagonal i,
    (t ^ p.1 * (p.1 ! : ℝ)⁻¹) • (observableContract P)^[p.1] (X p.2)
  have happ : ∀ t i m (w : Kernel E m), η t i m w = ∑ p ∈ antidiagonal i,
      (t ^ p.1 * (p.1 ! : ℝ)⁻¹) * (observableContract P)^[p.1] (X p.2) m w := fun t i m w => by
    simp [η, Finset.sum_apply]
  have hη : ∀ t i k, η t i k ∈ observableTerms E k univ d := fun t i k => by
    simp only [η, Finset.sum_apply]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _
      (((hX p.2).iterate_observableContract hP p.1).coeff k)
  refine ⟨fun _ => 0, η, rfl, fun _ => isInteraction_zero_series E, fun i m w _ => ?_, ?_,
    fun t i k => ⟨(hη t i k).1, (hη t i k).2.2.1, (hη t i k).2.1⟩, fun i m _ w _ t => ?_,
    fun i m w hw t => ?_⟩
  · rw [happ, Finset.sum_eq_single (0, i)]
    · simp
    · rintro ⟨a, b⟩ h h'
      have ha : a ≠ 0 := by
        rintro rfl
        exact h' (by simpa using h)
      simp [ha]
    · simp
  · funext i
    simp [η, expContract]
  · rcases i with _ | i <;> simpa [hbarShift, contract, seriesCross_zero_series_left] using
      hasDerivAt_const t (0 : ℝ)
  · simp only [happ, seriesCross_zero_series_left, add_zero]
    rcases i with _ | i
    · simpa [hbarShift] using hasDerivAt_const t _
    have h1 : hbarShift (fun _ => contract P) (η t) (i + 1) m w = ∑ p ∈ antidiagonal i,
        (t ^ p.1 * (p.1 ! : ℝ)⁻¹) * (observableContract P)^[p.1 + 1] (X p.2) m w := by
      show (1 / 2 : ℝ) * η t i (2 + m) (insertKernel P w) = _
      rw [happ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Function.iterate_succ_apply', observableContract, onSmooth_apply _ hw.1, contract]
      ring
    have h2 : ∀ p ∈ antidiagonal i, HasDerivAt
        (fun t => t ^ (p.1 + 1) * ((p.1 + 1)! : ℝ)⁻¹ *
          (observableContract P)^[p.1 + 1] (X p.2) m w)
        (t ^ p.1 * (p.1 ! : ℝ)⁻¹ * (observableContract P)^[p.1 + 1] (X p.2) m w) t := fun p _ => by
      refine (((hasDerivAt_pow (p.1 + 1) t).mul_const _).mul_const _).congr_deriv ?_
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    simp only [h1, Finset.Nat.sum_antidiagonal_succ, pow_zero]
    exact (HasDerivAt.fun_sum h2).const_add _

/-- **The flow of observables along zero** is the exponential. -/
theorem isObservableFlow_zero_iff (hX : ∀ i, IsClassicalObservable univ d (X i)) :
    IsObservableFlow P 0 X Y ↔ Y = expContract P X :=
  ⟨fun h => h.unique (isObservableFlow_expContract hP hX),
    fun h => h ▸ isObservableFlow_expContract hP hX⟩

omit hP in
/-- **The values of an observable of a free theory** at two scales. -/
theorem GaugeFixing.family_eq_expContract [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] {T : ClassicalTheory n M} (G : GaugeFixing T)
    (h : T.interaction = 0) {O : (G.freeQuantisation h).Family}
    (hO : (G.freeQuantisation h).IsObservable univ d O) {Φ Ψ : Parametrix G} {P : Kernel T.bundle 2}
    (hP : IsPropagatorDifference Φ Ψ P) : O Ψ = expContract P (O Φ) :=
  (isObservableFlow_zero_iff hP.isContractionKernel fun i => ⟨hO.isDistribution Φ i,
    hO.isSymmetric Φ i, hO.isOfDegree Φ i, hO.hasCompactSupportIn Φ i⟩).1
      (hO.isObservableFlow Φ Ψ P hP)

end BVTheory
