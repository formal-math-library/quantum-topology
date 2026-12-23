/-
Classical observables form a P₀ factorization algebra.
-/
import Canon.FieldTheory.BV.ObservablesAlgebra
import Canon.FieldTheory.ConvenientSpace
import Canon.FieldTheory.P0Algebra
import Canon.FieldTheory.WeissDescent.Completed

/-!
# The factorization algebra of classical observables

The statement, for a classical field theory given as a local L∞ algebra with invariant pairing,
that its observables form a commutative factorization algebra of convenient vector spaces and
that those with smooth first derivative form a quasi-isomorphic P₀ factorization algebra in it.
-/

open scoped Manifold ContDiff
open MeasureTheory TopologicalSpace FurtherNotions.PrefactorizationAlgebra

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M]

/-- **Classical observables form a P₀ factorization algebra.**  For a perturbative classical
field theory on a manifold `M`: (1) the observables on each open form a commutative dg algebra
of convenient vector spaces with bounded operations; with inclusions as extension maps and
products of extensions as structure maps they form a prefactorization algebra, which satisfies
descent for Weiss covers.  (2) The observables with smooth first derivative are a dg subalgebra
on each open and form a sub-factorization algebra; the inclusion is a quasi-isomorphism on every
open; the pairing of first derivatives makes them P₀ algebras, the bracket is preserved by
extension and that of observables on disjoint opens vanishes.  Descent is that of complete filtered
complexes, for the filtration by polynomial degree.

Catalogue: qt-thm-w-classical-bv-observables-form-a-p-0-factorizatio
First proved or stated (we believe): Costello, Gwilliam (2021), Factorization Algebras in Quantum Field Theory, Vol. 2. -/
theorem LInfinityTheory.observables_isP0FactorizationAlgebra (T : LInfinityTheory n M) :
    ((∀ U : Opens M,
        IsCommDGAlgebraOn ℝ
            (fun p => {O : Jet T.bundle | IsClassicalObservable (U : Set M) p O})
            (observableOne T.bundle) observableMul T.ceDifferential ∧
          (∀ p, IsConvenientOn (observableValue (U : Set M))
              {O : Jet T.bundle | IsClassicalObservable (U : Set M) p O} ∧
            IsScalarlyBoundedMap (observableValue (U : Set M)) (observableValue (U : Set M))
              {O : Jet T.bundle | IsClassicalObservable (U : Set M) p O} T.ceDifferential ∧
            ∀ V : Opens M, U ≤ V → IsScalarlyBoundedMap (observableValue (U : Set M))
              (observableValue (V : Set M))
              {O : Jet T.bundle | IsClassicalObservable (U : Set M) p O} id) ∧
          ∀ p q, ∀ B ⊆ {O : Jet T.bundle | IsClassicalObservable (U : Set M) p O},
            ∀ B' ⊆ {O : Jet T.bundle | IsClassicalObservable (U : Set M) q O},
            IsScalarlyBounded (observableValue (U : Set M)) B →
              IsScalarlyBounded (observableValue (U : Set M)) B' →
                IsScalarlyBounded (observableValue (U : Set M)) (Set.image2 observableMul B B')) ∧
      (∃ (F : PrefactorizationAlgebra.{u} ℝ M)
          (e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle),
        T.IsObservablesAlgebra F e ∧
          (SatisfiesCompletedWeissDescent F fun k U p => {a | ∀ j < k, e U p a j = 0}) ∧
          ∀ (k : ℕ) (U : Fin k → Opens M) (W : Opens M) (hU : ∀ i, U i ≤ W)
            (h : Pairwise fun i j => Disjoint (U i) (U j)) (p : Fin k → ℤ) (r : ℤ)
            (hr : ∑ i, p i = r) (a : ∀ i, (F.obj (U i)).X (p i)),
            e W r (F.prod U hU h hr a) =
              (List.ofFn fun i => e (U i) (p i) (a i)).foldr observableMul
                (observableOne T.bundle))) ∧
    ((∀ U : Opens M,
        IsP0AlgebraOn ℝ (T.smoothObservables U) (observableOne T.bundle) observableMul
            T.ceDifferential T.poissonBracket ∧
          IsQuasiIsoOn (T.smoothObservables U) (fun _ => T.ceDifferential)
            (fun p => {O : Jet T.bundle | IsClassicalObservable (U : Set M) p O})
            (fun _ => T.ceDifferential) id) ∧
      (∃ (F : PrefactorizationAlgebra.{u} ℝ M)
          (e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle),
        F.IsAlgebraOfElements e T.smoothObservables (observableOne T.bundle) observableMul
            T.ceDifferential ∧
          (SatisfiesCompletedWeissDescent F fun k U p => {a | ∀ j < k, e U p a j = 0}) ∧
          ∀ {U V : Opens M} (h : U ≤ V) (p q : ℤ) (a : (F.obj U).X p) (b : (F.obj U).X q)
            (c : (F.obj U).X (p + q + 1)),
            e U (p + q + 1) c = T.poissonBracket (e U p a) (e U q b) →
              e V (p + q + 1) ((F.extend h).f _ c) =
                T.poissonBracket (e V p ((F.extend h).f p a)) (e V q ((F.extend h).f q b))) ∧
      ∀ U₁ U₂ : Opens M, Disjoint U₁ U₂ → ∀ p q, ∀ A ∈ T.smoothObservables U₁ p,
        ∀ B ∈ T.smoothObservables U₂ q, T.poissonBracket A B = 0) := by
  sorry

end BVTheory
