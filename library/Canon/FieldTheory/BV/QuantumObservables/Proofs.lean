/-
Proof that the quantum observables of a BV quantisation form a factorization algebra.
-/
import Canon.FieldTheory.BV.QuantumObservables.Statements
import Canon.Lemmas.FieldTheory.BV.LocalOrder.QuantumObservables

/-!
# The factorization algebra of quantum observables: proof

The differential, products and classical limit of observables are assembled into a
prefactorization algebra over `ℝ[[ħ]]` that satisfies descent and is a flat and complete
deformation of the algebra of classical observables.
-/

open scoped Manifold ContDiff
open MeasureTheory TopologicalSpace StatementNotions.QuantumObservables
  FurtherNotions.PrefactorizationAlgebra

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M]

/-- **Quantum observables form a factorization algebra**, proved.

Route: Costello–Gwilliam's argument, written for every interaction whose order is bounded near each
point (`BVTheory.ClassicalTheory.observables_isFlatDeformation_of_locallyFiniteOrder`), of which
this is a case.  An observable is fixed by its coefficients at the scales where their supports are
small; the differential is `Q + {I[Φ], -}_Φ + ħΔ_Φ` at each scale
(`BVTheory.QuantisationOf.exists_observableDifferential`), commutes with the flow
(`BVTheory.QuantisationOf.isObservableFlow_scaleDifferential`) and squares to zero by the master
equation (`BVTheory.scaleDifferential_scaleDifferential`), and the product is the one at small
scales (`BVTheory.QuantisationOf.exists_product_observables`).  The classical limit exists because
the order zero parts converge along parametrices that tend to zero
(`BVTheory.QuantisationOf.exists_isClassicalLimit`); it is onto with bounded lifts built by flowing
prescribed leading coefficients (`BVTheory.QuantisationOf.exists_bounded_lift`) and has kernel `ħ`.
Descent comes from that of the classical observables
(`FurtherNotions.PrefactorizationAlgebra.satisfiesSeriesDescent_classicalObservables`) by the filtration
in powers of `ħ`, which is complete together with the polynomial degree
(`FurtherNotions.PrefactorizationAlgebra.satisfiesCompletedWeissDescent_quantumObservables`); it holds
on smooth maps from manifolds because those of classical observables with compact support lift, by
bounded linear maps, and partitions of unity give the others
(`FurtherNotions.PrefactorizationAlgebra.satisfiesDifferentiableWeissDescent_quantumObservables`).  All
but descent is assembled in `StatementNotions.QuantumObservables.exists_observablesAlgebra`, and the
classical algebra is
`BVTheory.ClassicalTheory.IsClassicalInteraction.exists_isAlgebraOfElements`; the classical limit is
then the extension of scalars to `ℝ` (`FurtherNotions.QuantumObservables.exists_iso`).  Departures: that
filtration is used by hand, with lifts that are finite index by index, in place of spectral
sequences; flows are solved rank by rank, being polynomial in the time; parametrices near the
diagonal, and those that tend to zero, come from cut off preimages of a global inverse of the
Laplacian (`BVTheory.GaugeFixing.exists_isWithin`, `BVTheory.exists_tendsToZero_parametrices`). -/
theorem GaugeFixing.observables_isFlatDeformation_proved (T : ClassicalTheory n M) :
    ∃ (Fcl : PrefactorizationAlgebra.{u} ℝ M)
      (ecl : ∀ U p, (Fcl.obj U).X p →ₗ[ℝ] Jet T.bundle) (dcl : Jet T.bundle → Jet T.bundle),
      (StatementNotions.IsClassicalObservablesAlgebra T Fcl ecl dcl ∧
        (∀ (U : Opens M) p, Function.Injective (ecl U p) ∧
          Set.range (ecl U p) = {O | IsClassicalObservable (U : Set M) p O}) ∧
        SatisfiesCompletedWeissDescent Fcl fun k U p => {a | ∀ j < k, ecl U p a j = 0}) ∧
      (∀ U : Opens M,
        (∀ p O, IsClassicalObservable (U : Set M) p O → T.IsObservableDifferential O (dcl O)) ∧
        IsCommDGAlgebraOn ℝ (fun p => {O : Jet T.bundle | IsClassicalObservable (U : Set M) p O})
          (observableOne T.bundle) observableMul dcl) ∧
      ∀ G : GaugeFixing T,
        ((∀ W, IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W) ∧
          ∀ Φ Ψ : Parametrix G,
            (∃ P, IsPropagatorDifference Φ Ψ P) ∧ ∃ K, IsRegularisedKernel Φ K) ∧
        ∀ I : Quantisation G,
          ∃ (F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M)
            (e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G)
            (mul : QuantumSeries G → QuantumSeries G → QuantumSeries G)
            (d : QuantumSeries G → QuantumSeries G)
            (π : ∀ U p, (F.obj U).X p →+ Jet T.bundle),
            (I.IsObservablesAlgebra F e mul d ∧
              (∀ (U : Opens M) p, Function.Injective (e U p) ∧
                Set.range (e U p) = {O | I.IsObservable (U : Set M) p O.family}) ∧
              SatisfiesCompletedWeissDescent F fun k U p =>
                {x | ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < k → e U p x a = 0}) ∧
            ((IsDifferentiable F fun U p =>
                {φ | ∃ ψ ∈ I.observablesDual (U : Set M) p, φ = fun a => ψ (e U p a)}) ∧
              SatisfiesDifferentiableWeissDescent F
                (fun k U p => {x | ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < k → e U p x a = 0})
                fun U p => {φ | ∃ ψ ∈ I.observablesDual (U : Set M) p, φ = fun a => ψ (e U p a)}) ∧
            (∀ U p, Module.Flat (PowerSeries ℝ) ((F.obj U).X p) ∧
              IsAdicComplete (Ideal.span {(PowerSeries.X : PowerSeries ℝ)}) ((F.obj U).X p)) ∧
            (I.IsReductionModHbar F e π ∧ ∀ (U : Opens M) p,
              (∀ a, I.IsClassicalLimit (e U p a).family (π U p a)) ∧
              Set.range (π U p) = {O | IsClassicalObservable (U : Set M) p O} ∧
              (∀ a, π U p a = 0 ↔ ∃ b, a = (PowerSeries.X : PowerSeries ℝ) • b) ∧
              ∀ a, π U (p + 1) ((F.obj U).d p (p + 1) a) = dcl (π U p a)) ∧
            (∃ φ : Iso (scalarExtension PowerSeries.constantCoeff F) Fcl,
              ∀ U p a, ecl U p ((φ.app U).hom.f p (toScalarExtension _ F U p a)) = π U p a) ∧
            ∀ (U : Opens M) p,
              (∀ A, IsBoundedObservables (U : Set M) (e U p '' A) →
                IsScalarlyBounded (observableValue (U : Set M)) (π U p '' A)) ∧
              ∀ B ⊆ {O | IsClassicalObservable (U : Set M) p O},
                IsScalarlyBounded (observableValue (U : Set M)) B →
                  ∃ A, IsBoundedObservables (U : Set M) (e U p '' A) ∧ π U p '' A = B := by
  obtain ⟨-, Fcl, ecl, ⟨hcl, hdesc⟩, hU, h⟩ :=
    ClassicalTheory.observables_isFlatDeformation_of_locallyFiniteOrder T.interaction_eq_zero
      T.isDistribution_interaction T.isSymmetric_interaction T.isOfDegree_interaction
      (fun k => let ⟨D, ⟨r, hD⟩, h⟩ := T.isLocalFunctional_interaction k
        ⟨D, fun _ => ⟨r, D, hD, .of_forall fun _ _ _ => rfl⟩, h⟩) T.master_equation
  have hdcl := T.isObservableDifferential_observableDifferential
  refine ⟨Fcl, ecl, T.observableDifferential,
    ⟨{ hcl with isObservableDifferential := fun _ _ O _ => hdcl O },
      fun U p => ⟨hcl.injective U p, hcl.range_eq U p⟩, hdesc⟩,
    fun U => ⟨fun _ O _ => hdcl O, hU U⟩, fun G => ⟨(exists_parametrices G).2, fun I => ?_⟩⟩
  obtain ⟨F, e, mul, d, π, ⟨hF, hFdesc⟩, hdiff, ⟨hflat, hπ⟩, hφ⟩ := h G I.toQuantisationOf
  rw [← I.isObservablesAlgebra_iff] at hF
  rw [← I.observablesDual_eq] at hdiff
  rw [← I.isFlatDeformation_iff] at hflat
  have hred := hflat.isReductionModHbar
  exact ⟨F, e, mul, d, π, ⟨hF, fun U p => ⟨hF.injective U p, hF.range_eq U p⟩, hFdesc⟩, hdiff,
    fun U p => ⟨hflat.flat U p, hflat.isAdicComplete U p⟩, ⟨hred, fun U p =>
      ⟨hred.isClassicalLimit U p, hred.range_eq U p, hred.eq_zero_iff U p, hπ U p⟩⟩, hφ,
    fun U p => ⟨hred.isScalarlyBounded_image U p, fun B hB =>
      hred.exists_bounded_lift U p B (hB.trans (hred.range_eq U p).ge)⟩⟩

/-- The classical and the quantum observables of a quantisation form factorization algebras, and
the quantum one deforms the classical one flatly.

Route: this is the part of `BVTheory.GaugeFixing.observables_isFlatDeformation_proved` about one
quantisation. -/
theorem Quantisation.observables_isFlatDeformation_proved {T : ClassicalTheory n M}
    {G : GaugeFixing T} (I : Quantisation G) :
    ∃ (Fcl : PrefactorizationAlgebra.{u} ℝ M)
      (ecl : ∀ U p, (Fcl.obj U).X p →ₗ[ℝ] Jet T.bundle) (dcl : Jet T.bundle → Jet T.bundle)
      (F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M)
      (e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G)
      (mul : QuantumSeries G → QuantumSeries G → QuantumSeries G)
      (d : QuantumSeries G → QuantumSeries G)
      (π : ∀ U p, (F.obj U).X p →+ Jet T.bundle),
      StatementNotions.IsClassicalObservablesAlgebra T Fcl ecl dcl ∧
      (I.IsObservablesAlgebra F e mul d ∧
        SatisfiesCompletedWeissDescent F fun k U p =>
          {x | ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < k → e U p x a = 0}) ∧
      I.IsFlatDeformation F e π := by
  obtain ⟨Fcl, ecl, dcl, hcl, -, h⟩ := GaugeFixing.observables_isFlatDeformation_proved T
  obtain ⟨F, e, mul, d, π, hF, -, hflat, hπ, -⟩ := (h G).2 I
  exact ⟨Fcl, ecl, dcl, F, e, mul, d, π, hcl.1, ⟨hF.1, hF.2.2⟩,
    ⟨fun U p => (hflat U p).1, fun U p => (hflat U p).2, hπ.1⟩⟩

end BVTheory
