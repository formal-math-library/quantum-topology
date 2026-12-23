/-
The special linear groups as complex algebraic groups and the trace form on their Lie algebras.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Basic
import Canon.RingTheory.HopfAlgebra.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The complex special linear groups

## Main definitions

* `ComplexAlgebraicGroup.specialLinear n`: the group `SL_n` over `ℂ`.
* `ComplexAlgebraicGroup.traceDual M`: the form `ξ ↦ tr (M ξ)` on its Lie algebra.
-/

noncomputable section

open HopfAlgebra

namespace ComplexAlgebraicGroup

/-- The complex algebraic group `SL_n`, with coordinate ring the polynomials in the entries
modulo `det - 1`.  Its points over a `ℂ`-algebra `R` are the matrices over `R` of determinant one,
as groups and naturally in `R`: `ComplexAlgebraicGroup.exists_mulEquiv_specialLinear`.

See more: standard textbooks -/
def specialLinear (n : ℕ) : ComplexAlgebraicGroup where
  functions := SpecialLinearFunctions ℂ n

/-- The linear form `ξ ↦ tr (M ξ)` on the Lie algebra of `SL_n`, a point derivation `ξ` being
read as the matrix of its values at the entries: the identification by the trace form of a
traceless matrix `M` with an element of the dual of the Lie algebra. Each linear form on the Lie
algebra is `traceDual M` for exactly one traceless `M`, and the coadjoint action is conjugation of
`M`: `GarsideBaxter.MooreTachikawa.existsUnique_eq_traceDual`,
`GarsideBaxter.MooreTachikawa.traceDual_comp_adjoint`.

See more: moore-tachikawa-2d-tqfts-whose p.7 -/
def traceDual {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Module.Dual ℂ (PointDerivation ℂ (specialLinear n).functions) where
  toFun ξ := (M * Matrix.of fun i j ↦
    PointDerivation.toForm ℂ (specialLinear n).functions ξ (SpecialLinearFunctions.entry ℂ n i j)).trace
  map_add' ξ η := by
    rw [← Matrix.trace_add, ← Matrix.mul_add]
    congr 2
  map_smul' c ξ := by
    rw [RingHom.id_apply, ← Matrix.trace_smul, ← Matrix.mul_smul]
    congr 2

end ComplexAlgebraicGroup
