/-
Quantum observables of a BV quantisation form a factorization algebra.
-/
import Canon.FieldTheory.BV.QuantumObservables
import Canon.FieldTheory.BV.QuantumObservables.DifferentiableDescent
import Canon.FieldTheory.BV.QuantumObservables.Statements.ScalarExtension
import Canon.FieldTheory.P0Algebra
import Canon.FieldTheory.WeissDescent.Completed
import Canon.StatementNotions.ClassicalObservablesAlgebra

/-!
# The factorization algebra of quantum observables

The statement that the observables of a BV quantisation form a factorization algebra over
`ℝ[[ħ]]` that is a flat deformation of the factorization algebra of classical observables.
-/

open scoped Manifold ContDiff
open MeasureTheory TopologicalSpace FurtherNotions.PrefactorizationAlgebra

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M]

/-- **Quantum observables form a factorization algebra.**  For every perturbative classical field
theory: (1) the classical observables, with differential `Q + {I, -}`, the Chevalley–Eilenberg
differential (`FurtherNotions.ClassicalObservables.isObservableDifferential_iff`), form a factorization
algebra whose values are commutative differential graded algebras; (2) every gauge fixing has what
the definitions of a quantisation and of its observables quantify over: parametrices within every
neighbourhood of the diagonal, and the kernels of `P(Ψ) - P(Φ)` and `K_Φ`.  For every BV
quantisation: (3) the quantum observables form a factorization algebra over `ℝ[[ħ]]`, in
differentiable cochain complexes; (4) its values are flat and `ħ`-adically complete; (5) its
reduction modulo `ħ`, the extension of scalars along `ℝ[[ħ]] → ℝ`, is isomorphic to the
factorization algebra of classical observables, by the classical limit, which is onto, has the
multiples of `ħ` as kernel, is bounded and has bounded lifts.  Descent for Weiss covers is that of
complete filtered complexes, for the filtration by the order of the terms: their polynomial degree,
where `ħ` counts twice.  For the quantum observables it holds in differentiable complexes, that is,
on the smooth maps from every manifold.

Catalogue: qt-thm-w-costellogwilliam-quantum-observables-of-a-bv-qua
First proved or stated (we believe): Costello, Gwilliam (2021), Factorization Algebras in Quantum Field Theory, Vol. 2. -/
theorem GaugeFixing.observables_isFlatDeformation (T : ClassicalTheory n M) :
    ∃ (Fcl : PrefactorizationAlgebra.{u} ℝ M)
      (ecl : ∀ U p, (Fcl.obj U).X p →ₗ[ℝ] Jet T.bundle) (dcl : Jet T.bundle → Jet T.bundle),
      -- the factorization algebra of classical observables: `ecl` identifies its values with them
      (StatementNotions.IsClassicalObservablesAlgebra T Fcl ecl dcl ∧
        (∀ (U : Opens M) p, Function.Injective (ecl U p) ∧
          Set.range (ecl U p) = {O | IsClassicalObservable (U : Set M) p O}) ∧
        SatisfiesCompletedWeissDescent Fcl fun k U p => {a | ∀ j < k, ecl U p a j = 0}) ∧
      -- on each open set the differential is `Q + {I, -}`, and they are a commutative differential
      -- graded algebra
      (∀ U : Opens M,
        (∀ p O, IsClassicalObservable (U : Set M) p O → T.IsObservableDifferential O (dcl O)) ∧
        IsCommDGAlgebraOn ℝ (fun p => {O : Jet T.bundle | IsClassicalObservable (U : Set M) p O})
          (observableOne T.bundle) observableMul dcl) ∧
      ∀ G : GaugeFixing T,
        -- what the definitions quantify over exists
        ((∀ W, IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W) ∧
          ∀ Φ Ψ : Parametrix G,
            (∃ P, IsPropagatorDifference Φ Ψ P) ∧ ∃ K, IsRegularisedKernel Φ K) ∧
        ∀ I : Quantisation G,
          ∃ (F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M)
            (e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G)
            (mul : QuantumSeries G → QuantumSeries G → QuantumSeries G)
            (d : QuantumSeries G → QuantumSeries G)
            (π : ∀ U p, (F.obj U).X p →+ Jet T.bundle),
            -- the factorization algebra of quantum observables: `e` identifies its values with them
            (I.IsObservablesAlgebra F e mul d ∧
              (∀ (U : Opens M) p, Function.Injective (e U p) ∧
                Set.range (e U p) = {O | I.IsObservable (U : Set M) p O.family}) ∧
              SatisfiesCompletedWeissDescent F fun k U p =>
                {x | ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < k → e U p x a = 0}) ∧
            -- in differentiable cochain complexes over `ℝ[[ħ]]`, descent included
            ((IsDifferentiable F fun U p =>
                {φ | ∃ ψ ∈ I.observablesDual (U : Set M) p, φ = fun a => ψ (e U p a)}) ∧
              SatisfiesDifferentiableWeissDescent F
                (fun k U p => {x | ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < k → e U p x a = 0})
                fun U p => {φ | ∃ ψ ∈ I.observablesDual (U : Set M) p, φ = fun a => ψ (e U p a)}) ∧
            -- its values are flat and complete
            (∀ U p, Module.Flat (PowerSeries ℝ) ((F.obj U).X p) ∧
              IsAdicComplete (Ideal.span {(PowerSeries.X : PowerSeries ℝ)}) ((F.obj U).X p)) ∧
            -- its reduction modulo `ħ` is the classical limit, which is onto the classical
            -- observables and has the multiples of `ħ` as kernel
            (I.IsReductionModHbar F e π ∧ ∀ (U : Opens M) p,
              (∀ a, I.IsClassicalLimit (e U p a).family (π U p a)) ∧
              Set.range (π U p) = {O | IsClassicalObservable (U : Set M) p O} ∧
              (∀ a, π U p a = 0 ↔ ∃ b, a = (PowerSeries.X : PowerSeries ℝ) • b) ∧
              ∀ a, π U (p + 1) ((F.obj U).d p (p + 1) a) = dcl (π U p a)) ∧
            -- it gives an isomorphism with the classical one, bounded in both directions
            (∃ φ : Iso (scalarExtension PowerSeries.constantCoeff F) Fcl,
              ∀ U p a, ecl U p ((φ.app U).hom.f p (toScalarExtension _ F U p a)) = π U p a) ∧
            ∀ (U : Opens M) p,
              (∀ A, IsBoundedObservables (U : Set M) (e U p '' A) →
                IsScalarlyBounded (observableValue (U : Set M)) (π U p '' A)) ∧
              ∀ B ⊆ {O | IsClassicalObservable (U : Set M) p O},
                IsScalarlyBounded (observableValue (U : Set M)) B →
                  ∃ A, IsBoundedObservables (U : Set M) (e U p '' A) ∧ π U p '' A = B := by
  sorry

end BVTheory
