/-
Interactions as power series of observables.
-/
import Canon.FieldTheory.BV.Quantisation
import Canon.Lemmas.Checks.ExponentialFlow.Observables

/-!
# Interactions as power series of observables

Let `A` be an interaction with compact supports.  With `ħ = z²` and the fields multiplied by `z`,
the series `A / ħ` is a power series in `z` without constant term, whose coefficients are
observables with finitely many Taylor coefficients: an interaction is at least cubic modulo `ħ` and
has no constants.

## Main definitions

* `Checks.ExponentialFlow.coefficients`: the coefficients of an interaction as observables.
* `Checks.ExponentialFlow.rescaled`: the power series.

## Main results

* `Checks.ExponentialFlow.jet_coeff_rescaled`: its coefficients.
* `Checks.ExponentialFlow.constantCoeff_rescaled`: the constant term is zero.
-/

open BVTheory Finset PowerSeries
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Checks.ExponentialFlow

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M}

/-- The part of polynomial degree `m` of an observable. -/
def part (m : ℕ) (X : Observables E) : Observables E :=
  ⟨fun k => if k = m then jet X k else 0, mem_observableJets.2 fun k => by
    split_ifs
    exacts [mem_observableJets.1 (jet_mem X) k, Submodule.zero_mem _]⟩

/-- The Taylor coefficients of a part. -/
theorem jet_part (m k : ℕ) (X : Observables E) : jet (part m X) k = if k = m then jet X k else 0 :=
  rfl

/-- The series `A / ħ` with `ħ = z²` and the fields multiplied by `z`, a power series in `z`: the
coefficient of `z ^ r` is the sum of the parts of degree `m` of the coefficients of `ħ ^ i` with
`2 i + m = r + 2`. -/
def rescaled (A : ℕ → Observables E) : (Observables E)⟦X⟧ :=
  PowerSeries.mk fun r => ∑ i ∈ range (r / 2 + 2), part (r + 2 - 2 * i) (A i)

/-- The Taylor coefficients of the coefficients. -/
theorem jet_coeff_rescaled (A : ℕ → Observables E) {r i m : ℕ} (h : 2 * i + m = r + 2) :
    jet (coeff r (rescaled A)) m = jet (A i) m := by
  rw [rescaled, coeff_mk, map_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · rw [jet_part, if_pos (by omega)]
  · intro j hj hji
    rw [Finset.mem_range] at hj
    rw [jet_part, if_neg (by omega)]
  · intro hi
    rw [Finset.mem_range] at hi
    omega

/-- Other Taylor coefficients of the coefficients are zero. -/
theorem jet_coeff_rescaled_of_ne (A : ℕ → Observables E) {r m : ℕ}
    (h : ∀ i, 2 * i + m ≠ r + 2) : jet (coeff r (rescaled A)) m = 0 := by
  rw [rescaled, coeff_mk, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range] at hi
  have := h i
  rw [jet_part, if_neg (by omega)]

variable {A : Series E} (hA : IsInteraction A)
  (hAc : ∀ i k, HasCompactSupportIn (A i k) Set.univ)

/-- The **coefficients of an interaction** with compact supports, as observables. -/
def coefficients (i : ℕ) : Observables E :=
  ⟨A i, mem_observableJets.2 fun k =>
    ⟨hA.isDistribution i k, hAc i k, hA.isSymmetric i k, hA.isOfDegree i k⟩⟩

/-- Their Taylor coefficients. -/
theorem jet_coefficients (i : ℕ) : jet (coefficients hA hAc i) = A i :=
  rfl

/-- The power series of an interaction has no constant term. -/
theorem constantCoeff_rescaled : constantCoeff (rescaled (coefficients hA hAc)) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  refine jet_injective (funext fun m => ?_)
  rw [map_zero, Pi.zero_apply]
  by_cases h : ∃ i, 2 * i + m = 0 + 2
  · obtain ⟨i, hi⟩ := h
    rw [jet_coeff_rescaled _ hi, jet_coefficients]
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = 0 ∧ m = 2 ∨ i = 1 ∧ m = 0 := by omega
    exacts [hA.apply_of_lt 2 (by norm_num), hA.apply_zero 1]
  · exact jet_coeff_rescaled_of_ne _ fun i hi => h ⟨i, hi⟩

end Checks.ExponentialFlow
