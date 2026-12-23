/-
Local constancy of the observables of interactions whose order is bounded near each point.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.QuantumObservables
import Canon.Lemmas.FieldTheory.LocalConstancy.ClassicalReduction
import Canon.Lemmas.FieldTheory.LocalConstancy.Translations

/-!
# Topological perturbative theories without a bound on the order

On `ℝⁿ` trivial actions of the translations and of the dilations make the observables locally
constant, whatever the interaction; on the line ellipticity is enough.  The order of the interaction
of a theory is bounded on the whole space; here it is bounded near each point only.

## Main results

In the namespace `BVTheory.ClassicalTheory.IsClassicalInteraction`:

* `classicalObservables_isLocallyConstantOnBalls`: for the classical observables the maps of
  inclusions of balls are quasi-isomorphisms.
* `observables_isLocallyConstantOnBalls`: the same for the quantum observables.
-/

open MeasureTheory TopologicalSpace

noncomputable section

-- The statement is elaborated without Mathlib's sheaf instance; its type is the same here.
attribute [local instance 2000] chartedSpaceSelf

namespace BVTheory

/-- Quantum observables of degree other than zero vanish at the zero field modulo `ħ`. -/
theorem QuantisationOf.IsObservable.apply_zero {n : ℕ}
    {T : ClassicalTheory n (EuclideanSpace ℝ (Fin n))} {G : GaugeFixing T} {S : Jet T.bundle}
    {I : QuantisationOf G S} {U : Set (EuclideanSpace ℝ (Fin n))} {p : ℤ} {O : QuantumSeries G}
    (hO : I.IsObservable U p O.family) (hp : p ≠ 0) : O (0, 0) = 0 :=
  funext fun Φ => (hO.isOfDegree Φ 0 0).eq_zero (hO.isDistribution Φ 0 0)
    (hO.hasCompactSupportIn Φ 0 0).isCompact_distSupport
    fun α => by simpa [FieldBundle.wordDegree] using hp

namespace ClassicalTheory.IsClassicalInteraction

variable {n : ℕ} {T : ClassicalTheory n (EuclideanSpace ℝ (Fin n))} {S : Jet T.bundle}
  (hS : T.IsClassicalInteraction S)
include hS

/-- **Topological perturbative theories have locally constant classical observables**, also if the
order of the interaction `S` is bounded near each point only.  This is the classical half of
`BVTheory.observables_isLocallyConstantOnBalls` with the differential `Q + {S, -}`: the classical
observables form a prefactorization algebra, and if the translations of `ℝⁿ` act smoothly on it,
trivially up to homotopy, then the maps of inclusions of open balls are quasi-isomorphisms, for
`n ≥ 2` if the homotopies keep the observables that vanish at the zero field, or if the dilations
act smoothly and trivially up to homotopy too. -/
theorem classicalObservables_isLocallyConstantOnBalls :
    (∃ (F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n)))
      (e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle),
      F.IsAlgebraOfElements e (fun (U : Opens (EuclideanSpace ℝ (Fin n))) p =>
        {O | IsClassicalObservable (U : Set (EuclideanSpace ℝ (Fin n))) p O})
        (observableOne T.bundle) observableMul (T.differentialWith S)) ∧
    ∀ (F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n)))
      (e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle)
      (_ : F.IsAlgebraOfElements e (fun (U : Opens (EuclideanSpace ℝ (Fin n))) p =>
        {O | IsClassicalObservable (U : Set (EuclideanSpace ℝ (Fin n))) p O})
        (observableOne T.bundle) observableMul (T.differentialWith S))
      (τ : F.TranslationAction fun U p =>
        {φ | ∃ s, φ = fun a => observableValue (U : Set (EuclideanSpace ℝ (Fin n))) s (e U p a)})
      (H : τ.TrivialisingHomotopy)
      (_ : 2 ≤ n →
        (∀ i U p q (h : p + -1 = q) a, e U p a 0 = 0 → e U q ((H.η i).app U h a) 0 = 0) ∨
        ∃ δ : F.DilationAction fun U p =>
          {φ | ∃ s, φ = fun a => observableValue (U : Set (EuclideanSpace ℝ (Fin n))) s (e U p a)},
          Nonempty δ.TrivialisingHomotopy),
      F.IsLocallyConstantOnBalls :=
  ⟨let ⟨F, e, hF, _⟩ := hS.exists_isAlgebraOfElements; ⟨F, e, hF⟩, fun _ _ hF τ H =>
    hS.isHamiltonianDifferential.isLocallyConstantOnBalls hF (T.differentialWith_add S) τ H⟩

/-- **Topological perturbative theories have locally constant quantum observables**, also if the
order of the interaction `S` is bounded near each point only.  This is the quantum half of
`BVTheory.observables_isLocallyConstantOnBalls` for the quantisations of `S`: their observables form
a prefactorization algebra, and if the translations of `ℝⁿ` act smoothly on it, trivially up to
homotopy, then the maps of inclusions of open balls are quasi-isomorphisms, for `n ≥ 2` if the
homotopies keep the observables that vanish at the zero field modulo `ħ`, or if the dilations act
smoothly and trivially up to homotopy too. -/
theorem observables_isLocallyConstantOnBalls {G : GaugeFixing T} (I : QuantisationOf G S) :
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
  have ⟨F, e, _, hF, _⟩ := StatementNotions.QuantumObservables.exists_observablesAlgebra hS I
  refine ⟨⟨F, e, _, _, hF⟩, fun F e mul d hF τ H hη => ?_⟩
  have hd := hS.isHamiltonianDifferential
  have hlin (hA : IsConstantOnBalls T.differential) : F.IsLocallyConstantOnBalls := by
    obtain ⟨F', e', hF', -⟩ := hS.exists_isAlgebraOfElements
    refine (hF.isLocallyConstantOnBalls_iff hS hF' fun U p O hO k w hw =>
      T.differentialWith_apply S O hw.1).2 ?_
    exact hA.isLocallyConstantOnBalls T.isEllipticComplex (T.differentialWith_add S)
      (fun U _ _ hO => hd.mem U.isOpen hO) (fun _ _ _ _ hO hO' _ => hd.congr_le hO hO')
      (fun _ _ _ hO _ => hd.leading hO) hF'
  by_cases h2 : 2 ≤ n
  · obtain hη | ⟨δ, ⟨K⟩⟩ := hη h2
    · obtain ⟨π, hπ, h0⟩ := hF.exists_isReduction hS
      have hO := fun U p a => (hF.range_eq U p).subset ⟨a, rfl⟩
      obtain ⟨A, η, hA⟩ := hπ.exists_isTrivialisedAction T.isEllipticComplex (by omega)
        hF.toIsAlgebraOfElements τ H fun i U p q h a => h0 U q _ 0 <| by
          obtain rfl | hp := eq_or_ne p 0
          · exact (hO U q _).apply_zero (by omega)
          · exact hη i U p q h a ((hO U p a).apply_zero hp)
      exact hlin (hA.isConstantOnBalls T.isEllipticComplex.apply_apply)
    · exact δ.isLocallyConstantOnBalls K τ
  obtain h | rfl : n = 0 ∨ n = 1 := by omega
  · exact F.isLocallyConstantOnBalls_of_eq_zero h
  · exact hlin T.isEllipticComplex.isConstantOnBalls

end ClassicalTheory.IsClassicalInteraction

end BVTheory
