import Canon.Algebra.Module.Elementary.Submodule
import Mathlib.LinearAlgebra.Matrix.Notation

namespace FiniteWidening

/-- Mathlib's `Module.Finite` at the instance: the ring of `2 × 2` rational matrices is a finitely
generated
module over itself.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §13.2, pdf p. 379.
Catalogue: nt-def-finitely-generated-module. -/
theorem finite_matrix_self : Module.Finite (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ) :=
  Module.Finite.self _

/-- The same at the level of submodules: the whole ring of `2 × 2` rational matrices, as a
submodule of itself, is finitely generated; the proof takes the finite set `{1}`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §13.2, pdf p. 379.
Catalogue: nt-def-finitely-generated-module. -/
theorem fg_top_matrix :
    (⊤ : Submodule (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ)).FG :=
  ⟨{1}, by
    rw [Finset.coe_singleton, eq_top_iff]
    intro x _
    exact Submodule.mem_span_singleton.mpr ⟨x, by rw [smul_eq_mul, mul_one]⟩⟩

/-- The source's assumption fails: two `2 × 2` rational matrices whose products in the two orders
differ, so the matrix ring is not commutative.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §13.2, pdf p. 378,
where the ring of scalars is assumed commutative.
Catalogue: nt-def-finitely-generated-module. -/
theorem matrix_not_commutative :
    (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) * !![0, 1; 0, 0] ≠
      !![0, 1; 0, 0] * !![1, 0; 0, 0] := by
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp at h01

end FiniteWidening
