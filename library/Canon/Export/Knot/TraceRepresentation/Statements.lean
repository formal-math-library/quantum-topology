import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Algebra.Basic

/-!
# Representations with a given trace of degree two
-/

namespace Export

/-- A linear trace `t` of degree two on an algebra `A` over an algebraically closed field `k`
(`t 1 = 2`, symmetric, with the Cayley–Hamilton identity of a `2 × 2` matrix) is the trace of an
algebra homomorphism to the `2 × 2` matrices, in particular a multiplicative monoid homomorphism,
that has determinant one wherever `x² = t x • x - 1`.

Catalogue: qt-thm-w-export-exists-monoidhom
Convention: a trace is a linear form, and `2` is invertible in `k`, without which the one half in the degree-two identity has no meaning; no non-degeneracy of the trace form is assumed. -/
theorem exists_monoidHom_trace_eq {k : Type*} [Field k] [IsAlgClosed k] [NeZero (2 : k)]
    {A : Type*} [Ring A] [Algebra k A] (t : A →ₗ[k] k) (h1 : t 1 = 2)
    (hcomm : ∀ x y, t (x * y) = t (y * x))
    (hch : ∀ x, x * x - t x • x + ((t x ^ 2 - t (x * x)) / 2) • (1 : A) = 0) :
    ∃ ρ : A →ₐ[k] Matrix (Fin 2) (Fin 2) k, (∀ x, (ρ x).trace = t x) ∧
      ∀ x, x * x = t x • x - 1 → (ρ x).det = 1 := sorry

end Export
