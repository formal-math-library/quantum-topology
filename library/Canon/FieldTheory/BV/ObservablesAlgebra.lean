/-
The prefactorization algebra of classical observables of a local L∞ algebra.
-/
import Canon.FieldTheory.BV.Observables
import Canon.FieldTheory.WeissDescent

/-!
# The algebra of observables of a local L∞ algebra

The classical observables of a local L∞ algebra on the open sets of a manifold form a
prefactorization algebra: observables extend to larger open sets, and those on disjoint open sets
are multiplied.

## Main definitions

* `BVTheory.LInfinityTheory.IsObservablesAlgebra`: the algebra of classical observables.
-/

open TopologicalSpace

noncomputable section

universe u

namespace BVTheory.LInfinityTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M]

/-- `e` identifies `F` with the **prefactorization algebra of classical observables** of the theory
`T`, the functions on its solutions: the elements of `F` over an open set are the classical
observables on it, in each degree, with the Chevalley–Eilenberg differential of the brackets; an
observable extends to a larger open set as it is, those on disjoint open sets are multiplied as
functions, and the unit is the constant `1`.

See more: costello-gwilliam-factorization-algebra p.11
See more: costello-gwilliam-factorization-algebra p.12
Convention: the functions on the derived space of solutions near a fixed one are power series in the fields with the Chevalley–Eilenberg differential; F is given up to isomorphism, e being the identification. -/
def IsObservablesAlgebra (T : LInfinityTheory n M) (F : PrefactorizationAlgebra.{u} ℝ M)
    (e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle) : Prop :=
  F.IsAlgebraOfElements e (fun (U : Opens M) p => {O | IsClassicalObservable (U : Set M) p O})
    (observableOne T.bundle) observableMul T.ceDifferential

end BVTheory.LInfinityTheory
