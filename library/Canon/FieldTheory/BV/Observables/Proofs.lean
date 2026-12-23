import Canon.FieldTheory.BV.Observables.Statements
import Canon.Lemmas.FieldTheory.BV.HamiltonianDifferential.Factorization

/-!
# The factorization algebra of classical observables: proof

The observables are completed symmetric powers of compactly supported distributions.  Descent is
proved degree by degree with partitions of unity on the powers of the manifold.  The observables
with smooth first derivative are handled in the same way, and their inclusion is a
quasi-isomorphism because local parametrices of the elliptic complex smooth a functional in each
place up to the differential.
-/

open scoped Manifold ContDiff
open MeasureTheory TopologicalSpace FurtherNotions.PrefactorizationAlgebra

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M]

/-- Classical observables form a P₀ factorization algebra, proved.

Route: Costello–Gwilliam's argument, for every differential that is over each compact set the
bracket with an action (`BVTheory.IsHamiltonianDifferential.observables_isP0FactorizationAlgebra`),
as that of the brackets is (`BVTheory.LInfinityTheory.isHamiltonianDifferential`).  The observables
are dg algebras (`BVTheory.IsHamiltonianDifferential.isCommDGAlgebraOn`) of convenient spaces
(`BVTheory.isConvenientOn_observableValue`).  Weiss descent comes degree by degree from partitions
of unity on the powers of `M`, as the Čech complex of each symmetric power is exact
(`BVTheory.IsStablePiece.cech_exact`,
`FurtherNotions.PrefactorizationAlgebra.satisfiesCompletedWeissDescent_classicalObservables`,
`FurtherNotions.PrefactorizationAlgebra.satisfiesCompletedWeissDescent_smoothObservables`).  The bracket
of the smooth first derivatives has the P₀ laws
(`BVTheory.IsHamiltonianDifferential.isP0AlgebraOn`).
The quasi-isomorphism is the lemma of Atiyah and Bott, applied to the leading part of the
differential in each polynomial degree
(`BVTheory.IsHamiltonianDifferential.isQuasiIsoOn_of_isLocalParametrix`).
Departures: that lemma is proved here with local parametrices built from Fourier series on a cube
(`BVTheory.IsEllipticComplex.exists_isLocalParametrix`), not with pseudo-differential operators, and
induction on the polynomial degree replaces the spectral sequences. -/
theorem LInfinityTheory.observables_isP0FactorizationAlgebra_proved (T : LInfinityTheory n M) :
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
        ∀ B ∈ T.smoothObservables U₂ q, T.poissonBracket A B = 0) :=
  T.isHamiltonianDifferential.observables_isP0FactorizationAlgebra

end BVTheory
