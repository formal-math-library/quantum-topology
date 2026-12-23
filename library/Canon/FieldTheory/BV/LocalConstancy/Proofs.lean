/-
Proof that observables of topological perturbative theories are locally constant.
-/
import Canon.FieldTheory.BV.LocalConstancy.Statements
import Canon.FieldTheory.BV.Observables.Proofs
import Canon.Lemmas.FieldTheory.BV.LocalOrder.LocalConstancy
import Canon.Lemmas.FieldTheory.LocalConstancy.Translations

/-!
# Topological perturbative theories have locally constant observables: proof

The dilations act trivially on cohomology, by the integral of their homotopy, so that inclusions of
concentric balls are invertible there.  Without dilations the linear functionals carry a trivialised
action of the translations; on the line ellipticity is enough.  The algebras of observables exist by
the theorems that construct them.
-/

open scoped Manifold ContDiff
open MeasureTheory TopologicalSpace

noncomputable section

-- The statement is elaborated without Mathlib's sheaf instance; its type is the same here.
attribute [local instance 2000] chartedSpaceSelf

namespace BVTheory

/-- **Topological perturbative theories on `ℝⁿ` have locally constant observables.**

Route: the page reads local constancy off the values of a bordism functor on discs. Departure: here
a theory is given by its observables alone, so nothing of this is used. A smooth family joins the
dilation by `s` to the identity, and the integral of the homotopy along it is a homotopy between the
two (`PrefactorizationAlgebra.DilationAction.exists_d_eq_dilate_sub`). So the inclusion of a ball in
a concentric one is inverse to a dilation on cohomology, and the inclusions of other balls lie
between such ones (`PrefactorizationAlgebra.DilationAction.isLocallyConstantOnBalls`). Without
dilations the linear functionals carry a trivialised action of the translations if `n ≥ 2`, and are
constant on balls by ellipticity if `n = 1`; as observables are power series in them, this is enough
(`BVTheory.IsHamiltonianDifferential.isLocallyConstantOnBalls`). The algebras exist by the
theorems that construct them
(`BVTheory.LInfinityTheory.observables_isP0FactorizationAlgebra_proved`,
`StatementNotions.QuantumObservables.exists_observablesAlgebra`). -/
theorem observables_isLocallyConstantOnBalls_proved (n : ℕ) :
    (∀ (T : LInfinityTheory n (EuclideanSpace ℝ (Fin n))),
      (∃ (F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n)))
        (e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle),
        T.IsObservablesAlgebra F e) ∧
      ∀ (F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n)))
      (e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle)
      (_ : T.IsObservablesAlgebra F e)
      (τ : F.TranslationAction fun U p =>
        {φ | ∃ s, φ = fun a => observableValue (U : Set (EuclideanSpace ℝ (Fin n))) s (e U p a)})
      (H : τ.TrivialisingHomotopy)
      (_ : 2 ≤ n →
        (∀ i U p q (h : p + -1 = q) a, e U p a 0 = 0 → e U q ((H.η i).app U h a) 0 = 0) ∨
        ∃ δ : F.DilationAction fun U p =>
          {φ | ∃ s, φ = fun a => observableValue (U : Set (EuclideanSpace ℝ (Fin n))) s (e U p a)},
          Nonempty δ.TrivialisingHomotopy),
      F.IsLocallyConstantOnBalls) ∧
    ∀ (T : ClassicalTheory n (EuclideanSpace ℝ (Fin n))) (G : GaugeFixing T)
      (I : Quantisation G),
      (∃ (F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) (EuclideanSpace ℝ (Fin n)))
        (e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G)
        (mul : QuantumSeries G → QuantumSeries G → QuantumSeries G)
        (d : QuantumSeries G → QuantumSeries G), I.IsObservablesAlgebra F e mul d) ∧
      ∀ (F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) (EuclideanSpace ℝ (Fin n)))
      (e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G)
      (mul : QuantumSeries G → QuantumSeries G → QuantumSeries G)
      (d : QuantumSeries G → QuantumSeries G)
      (_ : I.IsObservablesAlgebra F e mul d)
      (τ : F.TranslationAction fun U p =>
        {φ | ∃ ψ ∈ I.observablesDual (U : Set (EuclideanSpace ℝ (Fin n))) p,
          φ = fun a => ψ (e U p a)})
      (H : τ.TrivialisingHomotopy)
      (_ : 2 ≤ n →
        (∀ i U p q (h : p + -1 = q) a, e U p a (0, 0) = 0 →
          e U q ((H.η i).app U h a) (0, 0) = 0) ∨
        ∃ δ : F.DilationAction fun U p =>
          {φ | ∃ ψ ∈ I.observablesDual (U : Set (EuclideanSpace ℝ (Fin n))) p,
            φ = fun a => ψ (e U p a)},
          Nonempty δ.TrivialisingHomotopy),
      F.IsLocallyConstantOnBalls := by
  refine ⟨fun T => ⟨?_, fun F e hF τ H hη => ?_⟩, fun T G I => ?_⟩
  · obtain ⟨F, e, hF, -⟩ := T.observables_isP0FactorizationAlgebra_proved.1.2
    exact ⟨F, e, hF⟩
  · exact T.isHamiltonianDifferential.isLocallyConstantOnBalls hF T.ceDifferential_add τ H hη
  · have h := T.isClassicalInteraction.observables_isLocallyConstantOnBalls I.toQuantisationOf
    rw [← I.observablesDual_eq] at h
    simp only [← I.isObservablesAlgebra_iff] at h
    exact h

end BVTheory
