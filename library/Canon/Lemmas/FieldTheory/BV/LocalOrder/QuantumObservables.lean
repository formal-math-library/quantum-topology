/-
The factorization algebras of observables of interactions whose order is bounded near each point.
-/
import Canon.FieldTheory.BV.QuantumObservables.DifferentiableDescent
import Canon.FieldTheory.BV.QuantumObservables.Statements.ScalarExtension
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Operators
import Canon.Lemmas.FurtherNotions.CompletedDescent.DifferentiableValues
import Canon.Lemmas.FurtherNotions.CompletedDescent.SmoothDescent
import Canon.Lemmas.FurtherNotions.QuantumObservables.ScalarExtensionIso
import Canon.Lemmas.StatementNotions.QuantumObservables.Existence

/-!
# The algebras of observables without a bound on the order

The coefficients of the interaction of a classical theory are local functionals, integrals of
differential operators of one order on the whole manifold.  The observables do not need this: it is
enough that the order is bounded near each point.

## Main results

* `BVTheory.ClassicalTheory.observables_isFlatDeformation_of_locallyFiniteOrder`: the classical and
  the quantum observables are factorization algebras, and the second deforms the first flatly.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory TopologicalSpace FurtherNotions.PrefactorizationAlgebra

noncomputable section

universe u

namespace BVTheory.ClassicalTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M]

/-- **The observables do not need one order of the interaction on the whole manifold.**  Let `S`
have the properties of the interaction of a classical theory, but let the order of the differential
operators whose integrals are its coefficients be bounded near each point only.  Over each compact
set these are still local functionals.  The classical observables for `S` form a factorization
algebra, and those of each quantisation of `S` form another one, which deforms the first flatly. -/
theorem observables_isFlatDeformation_of_locallyFiniteOrder {T : ClassicalTheory n M}
    {S : Jet T.bundle} (h3 : ∀ k, k < 3 → S k = 0) (hdist : ∀ k, IsDistribution (S k))
    (hsymm : ∀ k, IsSymmetric (S k)) (hdeg : ∀ k, IsOfDegree (S k) 0)
    (hloc : ∀ k, ∃ D : Kernel T.bundle k → (Fin k → M) → ℝ,
      (∀ x : M, ∃ (r : ℕ) (D' : Kernel T.bundle k → (Fin k → M) → ℝ),
        IsDiffOpOfOrder (powModel n k) r D' ∧
          ∀ᶠ z in 𝓝 fun _ => x, ∀ s, IsSmoothKernel s → D s z = D' s z) ∧
      ∀ s, IsTestKernel s → S k s = ∫ x, D s (fun _ => x) ∂T.density)
    (hmaster : ∀ (m : ℕ) (w : Kernel T.bundle m), IsTestKernel w →
      opDerivation T.differential (S m) w +
        (1 / 2 : ℝ) * bracketId T.density T.coevaluation S S m w = 0) :
    (∀ (k : ℕ) (φ : (Fin k → M) → ℝ), ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ φ →
      IsCompact (tsupport φ) → IsLocalFunctional T.density (mulFunctional φ (S k))) ∧
    ∃ (Fcl : PrefactorizationAlgebra.{u} ℝ M)
      (ecl : ∀ U p, (Fcl.obj U).X p →ₗ[ℝ] Jet T.bundle),
      -- the factorization algebra of classical observables
      (Fcl.IsAlgebraOfElements ecl
          (fun (U : Opens M) p => {O | IsClassicalObservable (U : Set M) p O})
          (observableOne T.bundle) observableMul (T.differentialWith S) ∧
        SatisfiesCompletedWeissDescent Fcl fun k U p => {a | ∀ j < k, ecl U p a j = 0}) ∧
      (∀ U : Opens M,
        IsCommDGAlgebraOn ℝ (fun p => {O : Jet T.bundle | IsClassicalObservable (U : Set M) p O})
          (observableOne T.bundle) observableMul (T.differentialWith S)) ∧
      ∀ (G : GaugeFixing T) (I : QuantisationOf G S),
        ∃ (F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M)
          (e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G)
          (mul : QuantumSeries G → QuantumSeries G → QuantumSeries G)
          (d : QuantumSeries G → QuantumSeries G)
          (π : ∀ U p, (F.obj U).X p →+ Jet T.bundle),
          -- the factorization algebra of quantum observables
          (I.IsObservablesAlgebra F e mul d ∧
            SatisfiesCompletedWeissDescent F fun k U p =>
              {x | ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < k → e U p x a = 0}) ∧
          -- in differentiable cochain complexes over `ℝ[[ħ]]`, descent included
          ((IsDifferentiable F fun U p =>
              {φ | ∃ ψ ∈ I.observablesDual (U : Set M) p, φ = fun a => ψ (e U p a)}) ∧
            SatisfiesDifferentiableWeissDescent F
              (fun k U p => {x | ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < k → e U p x a = 0})
              fun U p => {φ | ∃ ψ ∈ I.observablesDual (U : Set M) p, φ = fun a => ψ (e U p a)}) ∧
          -- a flat deformation of the classical observables
          (I.IsFlatDeformation F e π ∧
            ∀ U p a, π U (p + 1) ((F.obj U).d p (p + 1) a) = T.differentialWith S (π U p a)) ∧
          ∃ φ : Iso (scalarExtension PowerSeries.constantCoeff F) Fcl,
            ∀ U p a, ecl U p ((φ.app U).hom.f p (toScalarExtension _ F U p a)) = π U p a := by
  have hS : T.IsClassicalInteraction S := ⟨h3, hdist, hsymm, hdeg,
    fun k => let ⟨_, hD, h⟩ := hloc k; isLocalOnCompacts_of_operator hD h, hmaster⟩
  obtain ⟨Fcl, ecl, hcl, hdesc⟩ := hS.exists_isAlgebraOfElements
  refine ⟨hS.isLocalOnCompacts, Fcl, ecl, ⟨hcl, hdesc⟩, hS.isCommDGAlgebraOn, fun G I => ?_⟩
  obtain ⟨F, e, π, hF, hdiff, hflat, hπ⟩ :=
    StatementNotions.QuantumObservables.exists_observablesAlgebra hS I
  obtain ⟨hd, hmul⟩ := hF.isObservableOperations
  have hred := hflat.isReductionModHbar
  exact ⟨F, e, I.productOf, I.differentialOf, π,
    ⟨hF, satisfiesCompletedWeissDescent_quantumObservables hF.toIsAlgebraOfElements hd hS hmul⟩,
    ⟨hdiff, satisfiesDifferentiableWeissDescent_quantumObservables hF.toIsAlgebraOfElements hd hS
      hmul (hasDifferentiableValues_of_mul (fun U p =>
        @IsDifferentiableSeriesModule.toIsConvenientOn _ _ _ (_) (_) _ _
          (hdiff.isDifferentiableSeriesModule U p)) hdiff.isScalarlyBoundedMap_d
        hdiff.isScalarlyBounded_mul)⟩,
    ⟨hflat, hπ⟩,
    FurtherNotions.QuantumObservables.exists_iso (fun r => ⟨.C r, PowerSeries.constantCoeff_C r⟩)
      hcl hred.range_eq hred.map_smul
      (fun U p a ha => let ⟨b, hb⟩ := (hred.eq_zero_iff U p a).1 ha
        ⟨.X, b, PowerSeries.constantCoeff_X, hb⟩) hπ hred.map_mul hred.map_one⟩

end BVTheory.ClassicalTheory
