/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Groups of unitary matrices

The matrices of a group of unitary matrices, and the multiplicative set that they form.
-/

namespace KTheory

variable {n : Type*} [Fintype n] [DecidableEq n] (G : Subgroup (Matrix.unitaryGroup n ℂ))

/-- A group of unitary matrices as a multiplicative set of matrices. -/
def matrixSubmonoid : Submonoid (Matrix n n ℂ) :=
  G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype

/-- The matrix of an element of a group of unitary matrices. -/
def toMatrix (g : G) : Matrix n n ℂ :=
  ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)

end KTheory
