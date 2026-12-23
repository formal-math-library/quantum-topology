/-
The factorization algebras of classical observables.
-/
import Canon.Lemmas.FieldTheory.BV.Convenient.Complete
import Canon.Lemmas.FieldTheory.BV.Convenient.Mul
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.QuasiIso
import Canon.Lemmas.FieldTheory.BV.PoissonBracket.Algebra
import Canon.FieldTheory.P0Algebra

/-!
# The factorization algebras of classical observables

The convenient commutative dg algebras of classical observables with their descent.

## Main results

* `BVTheory.LInfinityTheory.observables_convenientFactorization`
-/

open scoped Manifold ContDiff
open MeasureTheory TopologicalSpace

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]

namespace LInfinityTheory

variable (T : LInfinityTheory n M)

/-- **The observables are a factorization algebra of convenient commutative dg algebras.** -/
theorem observables_convenientFactorization :
    (∀ U : Opens M,
        IsCommDGAlgebraOn ℝ (T.observables U) (observableOne T.bundle) observableMul
            T.ceDifferential ∧
          (∀ p, IsConvenientOn (observableValue (U : Set M)) (T.observables U p) ∧
            IsScalarlyBoundedMap (observableValue (U : Set M)) (observableValue (U : Set M))
              (T.observables U p) T.ceDifferential ∧
            ∀ V : Opens M, U ≤ V → IsScalarlyBoundedMap (observableValue (U : Set M))
              (observableValue (V : Set M)) (T.observables U p) id) ∧
          ∀ p q, ∀ B ⊆ T.observables U p, ∀ B' ⊆ T.observables U q,
            IsScalarlyBounded (observableValue (U : Set M)) B →
              IsScalarlyBounded (observableValue (U : Set M)) B' →
                IsScalarlyBounded (observableValue (U : Set M)) (Set.image2 observableMul B B')) ∧
      (∃ (F : PrefactorizationAlgebra.{u} ℝ M)
          (e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle),
        F.IsAlgebraOfElements e T.observables (observableOne T.bundle) observableMul
            T.ceDifferential ∧
          ∀ (k : ℕ) (U : Fin k → Opens M) (W : Opens M) (hU : ∀ i, U i ≤ W)
            (h : Pairwise fun i j => Disjoint (U i) (U j)) (p : Fin k → ℤ) (r : ℤ)
            (hr : ∑ i, p i = r) (a : ∀ i, (F.obj (U i)).X (p i)),
            e W r (F.prod U hU h hr a) =
              (List.ofFn fun i => e (U i) (p i) (a i)).foldr observableMul
                (observableOne T.bundle)) ∧
      SatisfiesWeissDescent T.observables T.ceDifferential :=
  ⟨fun U => ⟨T.observables_isCommDGAlgebraOn U, fun p =>
      ⟨isConvenientOn_observableValue U.isOpen p, T.isScalarlyBoundedMap_ceDifferential U.isOpen,
        fun V hUV => isScalarlyBoundedMap_id U.isOpen V.isOpen hUV⟩,
      fun _ _ _ hB _ hB' hb hb' => isScalarlyBounded_image2_observableMul U.isOpen hB hB' hb hb'⟩,
    T.exists_isAlgebraOfElements_observables, T.observables_satisfiesWeissDescent⟩

end LInfinityTheory

end BVTheory
