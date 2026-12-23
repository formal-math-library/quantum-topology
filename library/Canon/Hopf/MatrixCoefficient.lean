/-
Matrix coefficients of the submodules of the tensor powers of a representation.
-/
import Canon.Lemmas.Hopf.FRT.DualPairing
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Matrix coefficients of the submodules of tensor powers

For a representation `π` of a bialgebra `U` by matrices, the span of the functionals
`x ↦ φ (x • w)`, where `w` is a vector of a `U`-stable subspace `W` of a tensor power of `π` and
`φ` a linear form on `W`.
-/

noncomputable section

open Bialgebra.FRT

universe u v

namespace Bialgebra

variable {k : Type u} [Field k] {U : Type v} [Ring U] [Bialgebra k U]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The span of the matrix coefficients of all subrepresentations of the tensor powers
`π ⊗ ⋯ ⊗ π` of a matrix representation `π`, the empty power being the trivial representation:
the functionals `x ↦ φ (π^{⊗m} x w)` with `w` in a stable subspace `W` of the `m`-th power and
`φ` a linear form on `W`.

Original citation: Klimyk, Schmüdgen, Quantum Groups and Their Representations.
See more: standard notion (Baseilhac and Roche, Unrestricted quantum moduli algebras, II, arXiv:2106.04136, §2:
the coefficient algebra of a family of representations)
Convention: the tensor powers are formed with the comultiplication of U, the left factor first; only subrepresentations are named, and a quotient has its coefficients among those of the power. -/
def tensorPowerCoefficientSpan (π : U →ₐ[k] Matrix ι ι k) : Submodule k (Module.Dual k U) :=
  Submodule.span k {f | ∃ (m : ℕ) (W : Submodule k ((Fin m → ι) → k))
    (hW : ∀ x, ∀ w ∈ W, (wordRep π m x).mulVec w ∈ W) (w : W) (φ : Module.Dual k W),
    ∀ x, f x = φ ⟨(wordRep π m x).mulVec w, hW x w w.2⟩}

end Bialgebra
