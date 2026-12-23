/-
The velocity of the flow in terms of power series of observables.
-/
import Canon.Lemmas.Checks.ExponentialFlow.Rescaled
import Canon.Lemmas.FieldTheory.BV.Quantum.Rank

/-!
# The velocity of the flow as a power series

Let `f` be the power series of an interaction `A` with compact supports, with `ħ = z²` and the
fields multiplied by `z`.  The Taylor coefficients of positive degree of `∂_P f + ½ {f, f}` are
those of the velocity `ħ ∂_P A + ½ {A, A}_P` of the flow.

## Main results

* `Checks.ExponentialFlow.jet_velocity`, `Checks.ExponentialFlow.jet_velocity_of_ne`.
-/

open BVTheory Finset PowerSeries
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Checks.ExponentialFlow

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M} {P : Kernel E 2}

/-- The velocity `∂_P f + ½ {f, f}` of the second order flow at a power series of observables. -/
def velocity (hP : IsContractionKernel P) (f : (Observables E)⟦X⟧) : (Observables E)⟦X⟧ :=
  onCoeff (contraction hP) f + (1 / 2 : ℝ) • failure (onCoeff (contraction hP)) f f

variable (hP : IsContractionKernel P) {A : Series E} (hA : IsInteraction A)
  (hAc : ∀ i k, HasCompactSupportIn (A i k) Set.univ) {r i m : ℕ}

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- A cross contraction that is not zero has non-zero factors. -/
theorem ne_zero_of_crossContract {k l : ℕ} {F : Functional E (1 + k)} {G : Functional E (1 + l)}
    (hF : IsDistribution F) (h : k + l = m) {w : Kernel E m}
    (hne : castFunctional h (onSmooth (crossContract P F G)) w ≠ 0) : F ≠ 0 ∧ G ≠ 0 := by
  have h0 : castFunctional h (onSmooth (0 : Functional E (k + l))) w = 0 := by
    simp [castFunctional, onSmooth]
  refine ⟨fun hF0 => hne ?_, fun hG0 => hne ?_⟩
  · rw [hF0, crossContract_zero_left, h0]
  · rw [hG0, crossContract_zero_right P hF, h0]

variable (P) in
/-- The cross contractions of the power series of an interaction with a kernel of any degree are
those of the interaction. -/
theorem sum_observableCross_rescaled (h : 2 * i + m = r + 2) {w : Kernel E m}
    (hw : IsSmoothKernel w) :
    (∑ p ∈ antidiagonal r, observableCross P (jet (coeff p.1 (rescaled (coefficients hA hAc))))
      (jet (coeff p.2 (rescaled (coefficients hA hAc))))) m w = seriesCross P A A i m w := by
  rw [seriesCross_eq_jets P A A i hw]
  simp only [Finset.sum_apply, observableCross_apply]
  rw [Finset.sum_comm, Finset.sum_comm (s := antidiagonal i)]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp := Finset.mem_antidiagonal.mp p.2
  have hdist (X : Observables E) (k : ℕ) : IsDistribution (jet X k) :=
    (mem_observableJets.1 (jet_mem X) k).1
  have hweight {q : ℕ × ℕ} (hne : castFunctional hp (onSmooth (crossContract P (A q.1 (1 + p.1.1))
      (A q.2 (1 + p.1.2)))) w ≠ 0) : 2 ≤ 2 * q.1 + p.1.1 ∧ 2 ≤ 2 * q.2 + p.1.2 := by
    have h₁ := ne_zero_of_crossContract (hA.isDistribution _ _) hp hne
    have h₂ := (hA.eq_zero_or_weight q.1 (1 + p.1.1)).resolve_left h₁.1
    have h₃ := (hA.eq_zero_or_weight q.2 (1 + p.1.2)).resolve_left h₁.2
    omega
  have hindex {X : ℕ} {k : ℕ} (hX : jet (coeff X (rescaled (coefficients hA hAc))) k ≠ 0) :
      ∃ j, 2 * j + k = X + 2 := by
    by_contra hno
    exact hX (jet_coeff_rescaled_of_ne _ fun j hj => hno ⟨j, hj⟩)
  symm
  refine Finset.sum_bij_ne_zero (fun q _ _ => (2 * q.1 + p.1.1 - 1, 2 * q.2 + p.1.2 - 1))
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
    obtain ⟨j, hj⟩ := hindex h₁.1
    obtain ⟨j', hj'⟩ := hindex h₁.2
    rw [Finset.mem_antidiagonal] at hc
    refine ⟨(j, j'), Finset.mem_antidiagonal.mpr (by omega), ?_, Prod.ext (by simp only; omega)
      (by simp only; omega)⟩
    rw [jet_coeff_rescaled _ hj, jet_coeff_rescaled _ hj'] at hne
    exact hne
  · intro q hq hne
    have h₁ := hweight hne
    rw [jet_coeff_rescaled (i := q.1) _ (by omega), jet_coeff_rescaled (i := q.2) _ (by omega)]
    rfl

/-- The brackets of the power series of an interaction are those of the interaction. -/
theorem jet_coeff_failure (h : 2 * i + m = r + 2) {w : Kernel E m} (hw : IsSmoothKernel w) :
    jet (coeff r (failure (onCoeff (contraction hP)) (rescaled (coefficients hA hAc))
      (rescaled (coefficients hA hAc)))) m w = seriesCross P A A i m w := by
  rw [coeff_failure, map_sum]
  simp only [jet_failure_contraction]
  exact sum_observableCross_rescaled P hA hAc h hw

variable (P) in
/-- The other Taylor coefficients of the cross contractions are zero. -/
theorem sum_observableCross_rescaled_of_ne (h : ∀ i, 2 * i + m ≠ r + 2) :
    (∑ p ∈ antidiagonal r, observableCross P (jet (coeff p.1 (rescaled (coefficients hA hAc))))
      (jet (coeff p.2 (rescaled (coefficients hA hAc))))) m = 0 := by
  funext w
  simp only [Finset.sum_apply, observableCross_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun p _ => ?_
  have hp := Finset.mem_antidiagonal.mp p.2
  by_contra hne
  have h₁ := ne_zero_of_crossContract
    (mem_observableJets.1 (jet_mem (coeff c.1 (rescaled (coefficients hA hAc)))) _).1 hp hne
  have hindex {X k : ℕ} (hX : jet (coeff X (rescaled (coefficients hA hAc))) k ≠ 0) :
      ∃ j, 2 * j + k = X + 2 := by
    by_contra hno
    exact hX (jet_coeff_rescaled_of_ne _ fun j hj => hno ⟨j, hj⟩)
  obtain ⟨j, hj⟩ := hindex h₁.1
  obtain ⟨j', hj'⟩ := hindex h₁.2
  rw [Finset.mem_antidiagonal] at hc
  exact h (j + j') (by omega)

/-- The other Taylor coefficients of the brackets are zero. -/
theorem jet_coeff_failure_of_ne (h : ∀ i, 2 * i + m ≠ r + 2) :
    jet (coeff r (failure (onCoeff (contraction hP)) (rescaled (coefficients hA hAc))
      (rescaled (coefficients hA hAc)))) m = 0 := by
  rw [coeff_failure, map_sum]
  simp only [jet_failure_contraction]
  exact sum_observableCross_rescaled_of_ne P hA hAc h

/-- **The velocity of the power series is that of the flow.** -/
theorem jet_velocity (h : 2 * i + m = r + 2) {w : Kernel E m} (hw : IsSmoothKernel w) :
    jet (coeff r (velocity hP (rescaled (coefficients hA hAc)))) m w =
      hbarShift (fun _ => contract P) A i m w + (1 / 2 : ℝ) * seriesCross P A A i m w := by
  rw [velocity, map_add, map_add, Pi.add_apply, Pi.add_apply, coeff_onCoeff, coeff_smul, map_smul,
    Pi.smul_apply, Pi.smul_apply, jet_coeff_failure hP hA hAc h hw, jet_contraction, smul_eq_mul]
  congr 1
  rw [observableContract, onSmooth_apply _ hw]
  rcases i with _ | i
  · rw [jet_coeff_rescaled_of_ne _ fun j hj => by omega]
    simp [contract, hbarShift]
  · rw [jet_coeff_rescaled (i := i) _ (by omega)]
    rfl

/-- The other Taylor coefficients of the velocity are zero. -/
theorem jet_velocity_of_ne (h : ∀ i, 2 * i + m ≠ r + 2) :
    jet (coeff r (velocity hP (rescaled (coefficients hA hAc)))) m = 0 := by
  funext w
  rw [velocity, map_add, map_add, Pi.add_apply, Pi.add_apply, coeff_onCoeff, coeff_smul, map_smul,
    Pi.smul_apply, Pi.smul_apply, jet_coeff_failure_of_ne hP hA hAc h, jet_contraction,
    observableContract, jet_coeff_rescaled_of_ne _ fun j hj => h (j + 1) (by omega)]
  simp [contract, onSmooth]

end Checks.ExponentialFlow
