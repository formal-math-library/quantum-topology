import Canon.Lemmas.ComplementaryLemmas.AffineHecke.SpecialLinearBorel
import Canon.Lemmas.ComplementaryLemmas.AffineHecke.SpecialLinearPlane

/-!
# The tangent vectors of the special linear group

A tangent vector of `SL₂` at the unit matrix is a matrix `1 + ε X` with entries in the dual numbers.

* `lieAlgebraToEnd_plane`: on the plane the tangent vector acts by the matrix `X`.
* `mem_range_differential_borel`: it is tangent to the upper triangular matrices if and only if `X`
  is upper triangular.
* `tangentMatrix_bracket`: the matrix of a bracket is the commutator of the matrices.
-/

universe u

open CategoryTheory AlgebraicGeometry.AffineGroupScheme TensorProduct
  AlgebraicGeometry.AffineGroupScheme.LieBracket

noncomputable section

namespace ComplementaryLemmas.SpecialLinearPlane

variable {K : Type u} [Field K]

/-- The matrix `X` of a tangent vector `1 + ε X` of `SL₂`. -/
def tangentMatrix (x : lieAlgebra (AlgebraicGroup.SL2.functor K)) : Matrix (Fin 2) (Fin 2) K :=
  x.1.1.map TrivSqZeroExt.snd

/-- The coordinates of the `ε`-part of a vector. -/
theorem sndPart_apply (w : DualNumber K ⊗[K] (Fin 2 → K)) (i : Fin 2) :
    sndPart w i = ((planeBasis K (DualNumber K)).repr w i).snd := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    rw [planeBasis_repr_tmul]
    simp [sndPart, mul_comm]
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, Finsupp.add_apply, hx, hy, TrivSqZeroExt.snd_add]

/-- A tangent vector acts on the plane by its matrix. -/
theorem lieAlgebraToEnd_plane (x : lieAlgebra (AlgebraicGroup.SL2.functor K)) (v : Fin 2 → K) :
    (plane K).lieAlgebraToEnd x v = (tangentMatrix x).mulVec v := by
  funext i
  refine (sndPart_apply _ i).trans ?_
  have h := congrFun (repr_planeHom (K := K) (R := DualNumber K) x.1 (1 ⊗ₜ v)) i
  refine (congrArg TrivSqZeroExt.snd h).trans ?_
  simp only [Matrix.mulVec, dotProduct, planeBasis_repr_tmul, Fin.sum_univ_two, tangentMatrix]
  simp [mul_comm]

/-- The matrix of the action of a tangent vector on the plane. -/
theorem toMatrix'_lieAlgebraToEnd (x : lieAlgebra (AlgebraicGroup.SL2.functor K)) :
    LinearMap.toMatrix' ((plane K).lieAlgebraToEnd x) = tangentMatrix x := by
  rw [← LinearMap.toMatrix'_toLin' (tangentMatrix x)]
  exact congrArg _ (LinearMap.ext (lieAlgebraToEnd_plane x))

/-- The entries of a tangent vector of `SL₂` at `ε = 0` are those of the unit matrix. -/
theorem fst_apply (x : lieAlgebra (AlgebraicGroup.SL2.functor K)) (i j : Fin 2) :
    (x.1.1 i j).fst = (1 : Matrix (Fin 2) (Fin 2) K) i j :=
  congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) K ↦ g.1 i j) (MonoidHom.mem_ker.1 x.2)

/-- The tangent vectors of the upper triangular matrices are the upper triangular ones. -/
theorem mem_range_differential_borel {x : lieAlgebra (AlgebraicGroup.SL2.functor K)} :
    x ∈ (differential (SpecialLinearBorel.borel K).ι).range ↔ tangentMatrix x 1 0 = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact congrArg TrivSqZeroExt.snd y.1.2
  · intro hx
    have h : x.1.1 1 0 = 0 := TrivSqZeroExt.ext (fst_apply x 1 0) hx
    exact ⟨⟨⟨x.1, h⟩, MonoidHom.mem_ker.2 (Subtype.ext (MonoidHom.mem_ker.1 x.2))⟩, rfl⟩

/-- The tangent vectors of the upper triangular matrices are the upper triangular ones. -/
theorem mem_range_differentialLinear_borel {x : LieVec (AlgebraicGroup.SL2.functor K)} :
    x ∈ LinearMap.range (differentialLinear (SpecialLinearBorel.borel K).ι) ↔
      tangentMatrix (ofVec x) 1 0 = 0 := by
  rw [← mem_range_differential_borel]
  rfl

/-- The matrix of the bracket of two tangent vectors is the commutator of their matrices. -/
theorem tangentMatrix_bracket (x y : lieAlgebra (AlgebraicGroup.SL2.functor K)) :
    tangentMatrix (bracket (AlgebraicGroup.SL2.functor K) x y) =
      tangentMatrix x * tangentMatrix y - tangentMatrix y * tangentMatrix x := by
  simp only [← toMatrix'_lieAlgebraToEnd, ← LinearMap.toMatrix'_mul, ← map_sub]
  exact congrArg _ ((adHocAgrees _ _ (plane K) _ (isFaithful_plane K)
    (isCommutatorBracket_bracket _)).2 x y)

end ComplementaryLemmas.SpecialLinearPlane
