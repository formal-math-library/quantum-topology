/-
The vector field of the renormalisation group flow and its linearisation.
-/
import Canon.Lemmas.FieldTheory.BV.ObservableMul
import Canon.Lemmas.FieldTheory.BV.Quantum.Rank

/-!
# The flow operators of a propagator

The kernels of propagator differences are smooth, symmetric, of degree `0` and properly supported.
For such a kernel `P` the flow of interactions is driven by `ħ ∂_P A + ½ {A, A}_P` and that of
observables along `A` by `ħ ∂_P + {A, -}_P`.

## Main definitions

* `BVTheory.IsContractionKernel`: the kernels.
* `BVTheory.flowField`, `BVTheory.flowOperator`: the two right hand sides.
-/

open scoped Manifold ContDiff

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M}

/-- A smooth, properly supported, symmetric kernel of degree `0` with values in the fields. -/
structure IsContractionKernel (P : Kernel E 2) : Prop where
  /-- It is smooth. -/
  isSmoothKernel : IsSmoothKernel P
  /-- Its support is proper. -/
  isProper : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C})
  /-- It is symmetric. -/
  reindex_eq : ∀ π : Equiv.Perm (Fin 2), reindex π P = P
  /-- It has degree `0`. -/
  apply_eq_zero : ∀ x α, E.wordDegree α ≠ 0 → P x α = 0
  /-- Its values are fields. -/
  projectKernel_eq : E.projectKernel P = P

/-- The right hand side `ħ ∂_P A + ½ {A, A}_P` of the flow of interactions. -/
def flowField (P : Kernel E 2) (A : Series E) : Series E :=
  fun i m => onSmooth (hbarShift (fun _ => contract P) A i m + (1 / 2 : ℝ) • seriesCross P A A i m)

/-- The right hand side `ħ ∂_P O + {A, O}_P` of the flow of observables along `A`. -/
def flowOperator (P : Kernel E 2) (A O : Series E) : Series E :=
  fun i m => onSmooth (hbarShift (fun _ => contract P) O i m + seriesCross P A O i m)

/-- The right hand side at a coefficient sees only coefficients of lower rank. -/
theorem flowOperator_congr {P : Kernel E 2} {A O O' : Series E} (hA : IsInteraction A) {i m : ℕ}
    (h : ∀ j l, seriesRank (j, l) < seriesRank (i, m) → O j l = O' j l) :
    flowOperator P A O i m = flowOperator P A O' i m := by
  rw [flowOperator, flowOperator, hbarShift_congr h,
    seriesCross_congr hA (B' := O') fun j l hj => h j l (seriesRank_lt_of_weight_lt hj)]

end BVTheory
