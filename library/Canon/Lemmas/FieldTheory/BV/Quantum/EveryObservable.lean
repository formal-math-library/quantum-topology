/-
The differential, the classical limit and the bounded sets of quantum observables.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Reduction
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.SmoothFamilies
import Canon.Lemmas.FieldTheory.BV.Quantum.Differential.Observables

/-!
# The observables of every quantisation

Regularised kernels, propagator differences and parametrices near the diagonal exist for every
gauge fixing, so what rests on them holds for every quantisation.

## Main results

* `BVTheory.Quantisation.existsUnique_observableDifferential`: every observable has exactly one
  differential.
* `BVTheory.Quantisation.existsUnique_isClassicalLimit`: every observable has exactly one classical
  limit.
* `BVTheory.Quantisation.isBoundedObservables_iff_observablesDual`: the bounded sets of observables
  are those on which every bounded linear form is bounded.
-/

open scoped Manifold ContDiff

universe u

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} (I : Quantisation G) {U : Set M}
  {p : ℤ} {O : QuantumSeries G}

/-- **Every observable has exactly one differential**, an observable on the same open set. -/
theorem existsUnique_observableDifferential (hU : IsOpen U) (hO : I.IsObservable U p O.family) :
    ∃! R : QuantumSeries G,
      I.IsObservable U (p + 1) R.family ∧ I.IsObservableDifferential O.family R.family := by
  obtain ⟨R, hR⟩ := I.exists_observableDifferential hU hO
  exact ⟨R, hR, fun R' hR' =>
    I.differential_unique exists_isRegularisedKernel hR'.1 hR.1 hR'.2 hR.2⟩

/-- **Every observable has exactly one classical limit**, a classical observable on the same open
set. -/
theorem existsUnique_isClassicalLimit (hU : IsOpen U) (hO : I.IsObservable U p O.family) :
    ∃! o : Jet T.bundle, IsClassicalObservable U p o ∧ I.IsClassicalLimit O.family o := by
  obtain ⟨o, ho⟩ := I.exists_isClassicalLimit (fun _ => G.exists_isWithin) hU hO
  exact ⟨o, ho, fun o' ho' => (I.limitOf_eq ho'.1 ho'.2).symm.trans (I.limitOf_eq ho.1 ho.2)⟩

/-- **The bounded sets of observables** are those on which every bounded linear form is bounded. -/
theorem isBoundedObservables_iff_observablesDual (hU : IsOpen U) {B : Set (QuantumSeries G)}
    (hB : B ⊆ {O | I.IsObservable U p O.family}) :
    IsBoundedObservables U B ↔ ∀ φ ∈ I.observablesDual U p, ∃ C : ℝ, ∀ O ∈ B, |φ O| ≤ C :=
  (I.isScalarlyBounded_observablesDual_iff_isBoundedObservables exists_isPropagatorDifference
    (fun _ => G.exists_isWithin) hU hB).symm.trans Subtype.forall

end BVTheory.Quantisation
