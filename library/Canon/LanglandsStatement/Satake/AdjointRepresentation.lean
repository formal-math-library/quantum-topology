import Canon.ClassicalLanglands.AdjointComodule
import Canon.LanglandsStatement.Satake.Realisation

/-!
# The adjoint representation in a matrix realisation

The determinant line used in geometric Satake is that of the lattices in `g((t))`, so the lattice
model of the affine Grassmannian is taken with the adjoint representation of `G` among its
representations.

## Main definitions

* `MatrixRealisation.IsAdjointRepresentation`: a representation of the family is isomorphic to
  `Ad` on `Lie G`.

## Main results

* `MatrixRealisation.finiteType`: a group with a realisation is of finite type.
-/

noncomputable section

universe u

namespace LanglandsStatement.MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

include ρ in
/-- A group with a realisation is of finite type: finitely many functions generate its ring. -/
theorem finiteType : Algebra.FiniteType k H :=
  ⟨Subalgebra.fg_def.2 ⟨_, Set.finite_iUnion fun _ => Set.finite_iUnion fun _ =>
    Set.finite_iUnion fun _ => Set.toFinite _, ρ.generates⟩⟩

/-- The `j`-th representation of the realisation is the adjoint representation of `G`: the
comodule of its matrix of coefficients is isomorphic to the adjoint comodule on `Lie G`.

See more: zhu-intro-affine-grassmannians p.71 -/
def IsAdjointRepresentation (j : Fin ρ.count) : Prop :=
  haveI := ρ.finiteType
  Nonempty (HopfAlgebra.adjointComodule k H ≅ FDComod.ofMatrix (ρ.coeff j) (ρ.isComatrix j))

end LanglandsStatement.MatrixRealisation

end
