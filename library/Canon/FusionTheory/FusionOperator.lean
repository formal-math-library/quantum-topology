/-
Splitting and fusion operators of a fusion theory.
-/
import Canon.FusionTheory.SplittingSpace
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Splitting and fusion operators

A vector `ψ` of the splitting space `V_c^{ab}` of a fusion theory is a way of splitting a
particle of charge `c` into particles of charges `a` and `b`. Read as an operator, it carries
the states of the one particle `c`, which form the line `ℂ`, to the states of the pair. Its
adjoint `ψ†` goes the other way and fuses the pair back into `c`.

## Main definitions

* `FusionTheory.splittingOperator T ψ`: the operator `ℂ → V_c^{ab}` of the vector `ψ`.
* `FusionTheory.fusionOperator T ψ`: its adjoint `ψ† : V_c^{ab} → ℂ`, the fusion operator.
-/

noncomputable section

namespace FusionTheory

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- The splitting operator of a vector `ψ` of the splitting space `V_c^{ab}`: the linear map
from the states of one particle of charge `c`, the line `ℂ`, to the states of the pair `a b`,
that sends `1` to `ψ`. -/
def splittingOperator (T : FusionTheory M) {a b c : M} (ψ : T.SplittingSpace a b c) :
    ℂ →ₗ[ℂ] T.SplittingSpace a b c :=
  LinearMap.toSpanSingleton ℂ _ ψ

/-- The fusion operator `ψ†` of a vector `ψ` of the splitting space `V_c^{ab}` of a fusion
theory: the adjoint, for the Hermitian inner products, of the splitting operator of `ψ`. It is a
linear map from the states of the pair `a b` of total charge `c` to the states `ℂ` of one
particle of charge `c`, so a vector of the fusion space `V_{ab}^c`, the dual of the splitting
space.

See more: kitaev-anyons p.67
See more: kitaev-anyons p.68
Convention: the states of one particle of charge `c` are the line `ℂ` with its standard inner product, so the identity of `c` is the identity of `ℂ`; the fusion space is the space of linear maps from the splitting space to `ℂ`. -/
def fusionOperator (T : FusionTheory M) {a b c : M} (ψ : T.SplittingSpace a b c) :
    T.SplittingSpace a b c →ₗ[ℂ] ℂ :=
  LinearMap.adjoint (T.splittingOperator ψ)

end FusionTheory
