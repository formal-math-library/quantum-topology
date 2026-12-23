/-
The differentiable modules of quantum observables.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Closure
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.Complete
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.FlowLimit
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.Maps
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.ContractionKernel
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Common

/-!
# Quantum observables as convenient vector spaces

Given that propagator differences exist and that parametrices lie in every neighbourhood of the
diagonal, the quantum observables of one degree on an open form a
convenient vector space, in which bounded sets stay bounded under multiples by bounded sets of
series in `ħ`.

## Main results

* `BVTheory.QuantisationOf.isConvenientOn_eval`: the convenient vector space.
* `BVTheory.QuantisationOf.isScalarlyBounded_smul_observables`: multiples of bounded sets.
* `BVTheory.QuantisationOf.isScalarlyBounded_iff_observables`: bounded sets.
-/

open scoped Manifold ContDiff
open MeasureTheory Set TopologicalSpace

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T}

/-- Existing propagator differences lie in the supports of the parametrices. -/
theorem exists_difference_supported (hP : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P)
    (Φ Ψ : Parametrix G) : ∃ P, IsPropagatorDifference Φ Ψ P ∧
      tsupport P ⊆ distSupport Φ.1 ∪ distSupport Ψ.1 :=
  (hP Φ Ψ).imp fun _ h => ⟨h, h.tsupport_subset⟩

namespace QuantisationOf

variable {S₀ : Jet T.bundle} (I : QuantisationOf G S₀) {U : Set M} {p : ℤ}
  (hP : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P)
  (hwithin : ∀ W : Set (Fin 2 → M), IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
include hP hwithin

/-- **Bounded sets of observables** are those with supports over compacts in common whose
coefficients are bounded on each test kernel. -/
theorem isScalarlyBounded_iff_observables (hU : IsOpen U) {B : Set (QuantumSeries G)}
    (hB : B ⊆ {O | I.IsObservable U p O.family}) :
    IsScalarlyBounded (ObservableProbe.eval (G := G) (U := U)) B ↔
      HasSupportsOverCompacts U B ∧ ∀ (a : ℕ × ℕ) (Φ : Parametrix G) (w : Kernel T.bundle a.2),
        IsTestKernel w → ∃ c : ℝ, ∀ O ∈ B, |O a Φ w| ≤ c :=
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  isScalarlyBounded_eval_iff hU (fun _ hO a Φ => (hB hO).isDistribution Φ a.1 a.2)
    fun _ hO => I.hasSupportsOverCompacts_singleton (exists_difference_supported hP) hwithin hU
      (hB hO)

/-- Multiples of a bounded set of observables by a bounded set of series in `ħ` are bounded. -/
theorem isScalarlyBounded_smul_observables (hU : IsOpen U) {A : Set (PowerSeries ℝ)}
    {B : Set (QuantumSeries G)} (hB : B ⊆ {O | I.IsObservable U p O.family})
    (hA : IsScalarlyBounded (fun i c => PowerSeries.coeff i c) A)
    (hbd : IsScalarlyBounded (ObservableProbe.eval (G := G) (U := U)) B) :
    IsScalarlyBounded (ObservableProbe.eval (G := G) (U := U)) (Set.image2 (· • ·) A B) :=
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  isScalarlyBounded_eval_image2_smul (fun _ hO a Φ => (hB hO).isDistribution Φ a.1 a.2)
    (fun _ hO => I.hasSupportsOverCompacts_singleton (exists_difference_supported hP) hwithin hU
      (hB hO)) hA hbd

/-- **The observables of one degree on an open form a convenient vector space.** -/
theorem isConvenientOn_eval (hU : IsOpen U) :
    IsConvenientOn (ObservableProbe.eval (G := G) (U := U)) {O | I.IsObservable U p O.family} :=
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have hkernel : ∀ (Φ Ψ : Parametrix G) (P : Kernel T.bundle 2),
      IsPropagatorDifference Φ Ψ P → IsContractionKernel P := fun _ _ _ h => h.isContractionKernel
  I.isConvenientOn_observables hU (I.isObservable_zero hkernel hU)
    (fun _ hO _ hO' => I.isObservable_add hkernel hO hO')
    (fun r _ hO => I.isObservable_smul hkernel r hO)
    (fun _ hO => I.hasSupportsOverCompacts_singleton (exists_difference_supported hP) hwithin hU hO)
    (fun _ hB h a Φ => I.exists_common_compact (exists_difference_supported hP) hwithin hB h a Φ)
    fun _ _ hx hsupp hO hlim _ _ _ hd =>
      I.isObservableFlow_of_tendsto hkernel (fun _ _ _ h t => h.exists_smul t) hx hsupp hO hlim hd

end BVTheory.QuantisationOf

/-! ### The quantisations of a theory -/

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {T : ClassicalTheory n M} {G : GaugeFixing T} (I : Quantisation G) {U : Set M} {p : ℤ}
  (hP : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P)
  (hwithin : ∀ W : Set (Fin 2 → M), IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
include hP hwithin

/-- Multiples of a bounded set of observables by a bounded set of series in `ħ` are bounded. -/
theorem isScalarlyBounded_smul_observables (hU : IsOpen U) {A : Set (PowerSeries ℝ)}
    {B : Set (QuantumSeries G)} (hB : B ⊆ {O | I.IsObservable U p O.family})
    (hA : IsScalarlyBounded (fun i c => PowerSeries.coeff i c) A)
    (hbd : IsScalarlyBounded (ObservableProbe.eval (G := G) (U := U)) B) :
    IsScalarlyBounded (ObservableProbe.eval (G := G) (U := U)) (Set.image2 (· • ·) A B) := by
  rw [I.isObservable_eq] at *
  exact I.toQuantisationOf.isScalarlyBounded_smul_observables hP hwithin hU hB hA hbd

/-- **The observables of one degree on an open form a convenient vector space.** -/
theorem isConvenientOn_eval (hU : IsOpen U) :
    IsConvenientOn (ObservableProbe.eval (G := G) (U := U)) {O | I.IsObservable U p O.family} := by
  rw [I.isObservable_eq] at *
  exact I.toQuantisationOf.isConvenientOn_eval hP hwithin hU

end BVTheory.Quantisation
