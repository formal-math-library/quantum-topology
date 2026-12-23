/-
Elements of the algebra of quantum observables: equality at one scale and bounded sets.
-/
import Canon.Lemmas.FieldTheory.AlgebraOfElementsDerivation
import Canon.Lemmas.FieldTheory.BV.Quantum.Assembly.Operations
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.Dual
import Canon.Lemmas.FieldTheory.BV.Quantum.EveryScale
import Canon.Lemmas.FieldTheory.BV.Translation.Forms

/-!
# Elements of the algebra of quantum observables

The elements of the algebra of quantum observables are determined by their values at any one
parametrix, and their bounded sets are the bounded sets of observables.

## Main results

* `BVTheory.Quantisation.IsObservablesAlgebra.ext_of_family_eq`: equality at one parametrix.
* `BVTheory.Quantisation.IsObservablesAlgebra.isScalarlyBounded_iff`: bounded sets.
-/

open scoped Manifold ContDiff
open TopologicalSpace Set

noncomputable section

universe u

namespace BVTheory.Quantisation.IsObservablesAlgebra

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [SecondCountableTopology M] [MeasurableSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T}
  {I : Quantisation G} {F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M}
  {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
  {mul : QuantumSeries G → QuantumSeries G → QuantumSeries G}
  {d : QuantumSeries G → QuantumSeries G} (hF : I.IsObservablesAlgebra F e mul d)
include hF

/-- **Elements with the same value at one parametrix are equal.** -/
theorem ext_of_family_eq {U : Opens M} {p : ℤ} {a b : (F.obj U).X p} (Ψ : Parametrix G)
    (h : (e U p a).family Ψ = (e U p b).family Ψ) : a = b :=
  have huniv : ∀ c : (F.obj U).X p, I.IsObservable univ p (e U p c).family := fun c =>
    (hF.apply_mem U p c).mono isOpen_univ (subset_univ _)
  hF.injective U p ((I.bijOn_family Ψ).injOn (huniv a) (huniv b) h)

/-- **The bounded sets of elements are the bounded sets of observables.** -/
theorem isScalarlyBounded_iff (U : Opens M) (p : ℤ) (A : Set ((F.obj U).X p)) :
    IsScalarlyBounded (fun φ : {φ : (F.obj U).X p → ℝ |
      ∃ ψ ∈ I.observablesDual (U : Set M) p, φ = fun a => ψ (e U p a)} => φ.1) A ↔
        IsBoundedObservables (U : Set M) (e U p '' A) := by
  have := T.isManifold
  have := T.t2Space
  have := T.borelSpace
  rw [← I.isScalarlyBounded_observablesDual_iff_isBoundedObservables (p := p)
    exists_isPropagatorDifference (fun _ => G.exists_isWithin) U.isOpen (by
      rintro _ ⟨a, -, rfl⟩
      exact hF.apply_mem U p a)]
  refine isScalarlyBounded_forms_iff (φ := fun φ : I.observablesDual (U : Set _) p => φ.1)
    (e := e U p) (Set.ext fun φ => ⟨?_, ?_⟩)
  · rintro ⟨ψ, hψ, rfl⟩
    exact ⟨⟨ψ, hψ⟩, rfl⟩
  · rintro ⟨ψ, rfl⟩
    exact ⟨ψ.1, ψ.2, rfl⟩

end BVTheory.Quantisation.IsObservablesAlgebra
