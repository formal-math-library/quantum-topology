import Canon.AlgebraicGeometry.Group.Affine.Basic

universe u v

namespace AlgebraicGeometry.AffineGroupScheme

open CategoryTheory TensorProduct AlgebraicGeometry.FunctorOfPoints

/-- Smoothness in the source's ad hoc sense, compared with the printed form for an arbitrary
algebraic closure: `IsSmooth G` holds iff `G` is an algebraic group and `O(G) ⊗_K L` is reduced,
for any algebraic closure `L` of `K` (of any universe). The source phrases the condition as the
base change to an algebraic closure having ⸢no nilpotent elements⸣; this is read as the ring
being reduced, which is Mathlib's `IsReduced`.
See more: getz-hahn, Theorem 2.16. -/
theorem isSmooth_iff_isReduced_tensor_isAlgClosure {K : Type u} [Field K]
    (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable]
    (L : Type v) [Field L] [Algebra K L] [IsAlgClosure K L] :
    IsSmooth G ↔ IsAlgebraicGroup G ∧
      IsReduced (ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat) ⊗[K] L) := by
  unfold IsSmooth
  refine and_congr_right fun _ => ?_
  rw [Algebra.isGeometricallyReduced_field_iff]
  let A := ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat)
  let e : A ⊗[K] L ≃ₐ[K] AlgebraicClosure K ⊗[K] A :=
    (Algebra.TensorProduct.congr AlgEquiv.refl (IsAlgClosure.equiv K L (AlgebraicClosure K))).trans
      (Algebra.TensorProduct.comm K A (AlgebraicClosure K))
  constructor
  · intro h
    exact isReduced_of_injective e e.injective
  · intro h
    exact isReduced_of_injective e.symm e.symm.injective

/-- Smoothness in the source's ad hoc sense, compared with the printed form over Mathlib's chosen
algebraic closure: `IsSmooth G` holds iff `G` is an algebraic group and
`O(G) ⊗_K AlgebraicClosure K` is reduced. The source states the criterion for an algebraic
closure of `K`.
This is the case `L = AlgebraicClosure K` of `isSmooth_iff_isReduced_tensor_isAlgClosure`.
See more: getz-hahn, Theorem 2.16. -/
theorem isSmooth_iff_isReduced_tensor_algebraicClosure {K : Type u} [Field K]
    (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable] :
    IsSmooth G ↔ IsAlgebraicGroup G ∧
      IsReduced (ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat) ⊗[K]
        AlgebraicClosure K) :=
  isSmooth_iff_isReduced_tensor_isAlgClosure G (AlgebraicClosure K)

end AlgebraicGeometry.AffineGroupScheme
