import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Submodules presented by matrices

A point of the Grassmannian over `A` is a submodule of `A^ι` that is, locally on `Spec A`, the
kernel of a `d × ι` matrix with an invertible maximal minor.  The algebra of these matrices is in
`Canon.Lemmas.AlgebraicGeometry.Grassmannian.Point`.
-/

universe u w

namespace Grassmannian

/-- The `d × ι` matrix `M` presents the submodule `N` of `A^ι`: some `d` columns of `M` form an
invertible matrix, and `N` is the kernel of `M`.

See more: standard textbooks -/
structure Presents {A : Type u} [CommRing A] {ι : Type w} {d : ℕ} [Fintype ι]
    (M : Matrix (Fin d) ι A) (N : Submodule A (ι → A)) : Prop where
  /-- Some maximal minor is invertible. -/
  exists_isUnit_minor : ∃ J : Fin d → ι, IsUnit (M.submatrix id J).det
  /-- The submodule is the kernel. -/
  eq_ker : N = LinearMap.ker M.mulVecLin

end Grassmannian
