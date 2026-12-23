import Canon.AlgebraicTopology.OrthogonalSpace.Clifford
import Canon.AlgebraicTopology.OrthogonalSpace.Clifford.Widening.Agreement

noncomputable section

namespace CliffordFurtherChecks

open CliffordAlgebra OrthogonalSpace InnerProductSpace MonoidValuedOrthogonalSpace CliffordPrinted
open scoped TensorProduct

local notation "ℂCl(" V ")" => ℂ ⊗[ℝ] CliffordAlgebra (InnerProductSpace.negNormSq V)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The skeleton morphism `coordEmbedding b c φ : ℝⁿ → ℝᵐ` is the linear isometric embedding
`c ∘ φ ∘ b⁻¹`.
See more: Schwede, Global homotopy theory, p. 140, prose (within Example 2.3.10).
Catalogue: ht-def-spin-c-group. -/
theorem coordEmbedding_toLinearIsometry {n m : ℕ} (b : OrthonormalBasis (Fin n) ℝ V)
    (c : OrthonormalBasis (Fin m) ℝ W) (φ : V →ₗᵢ[ℝ] W) :
    (coordEmbedding b c φ).toLinearIsometry =
      c.repr.toLinearIsometry.comp (φ.comp b.repr.symm.toLinearIsometry) :=
  toLinearIsometry_ofLinearIsometry _

/-- The skeleton morphism `coordEmbedding b c φ` sends the coordinates `u` to `c (φ (b⁻¹ u))`.
See more: Schwede, Global homotopy theory, p. 140, prose (within Example 2.3.10).
Catalogue: ht-def-spin-c-group. -/
theorem coordEmbedding_apply {n m : ℕ} (b : OrthonormalBasis (Fin n) ℝ V)
    (c : OrthonormalBasis (Fin m) ℝ W) (φ : V →ₗᵢ[ℝ] W) (u : EuclideanSpace ℝ (Fin n)) :
    (coordEmbedding b c φ).toLinearIsometry u = c.repr (φ (b.repr.symm u)) := by
  rw [coordEmbedding_toLinearIsometry]
  rfl

/-- The same in `ℂ ⊗ Cl(ℝⁿ ⊕ ℝᵐ)`: for `x ∈ Spin^c(ℝⁿ)` and `y ∈ Spin^c(ℝᵐ)`, the elements
`Cl(i_V)(x)` and `Cl(i_W)(y)` commute.
See more: Schwede, Global homotopy theory, p. 140, prose (within Example 2.3.10).
Catalogue: ht-def-spin-c-group. -/
theorem spincMap_inl_mul_spincMap_inr (n m : ℕ) (x : spinc (EuclideanSpace ℝ (Fin n)))
    (y : spinc (EuclideanSpace ℝ (Fin m))) :
    ((spincMap _ (IsometricEmbedding.inl n m).toLinearIsometry x :
        (ℂCl(EuclideanSpace ℝ (Fin (n + m))))ˣ) : ℂCl(EuclideanSpace ℝ (Fin (n + m)))) *
      ((spincMap _ (IsometricEmbedding.inr n m).toLinearIsometry y :
        (ℂCl(EuclideanSpace ℝ (Fin (n + m))))ˣ) : ℂCl(EuclideanSpace ℝ (Fin (n + m)))) =
      ((spincMap _ (IsometricEmbedding.inr n m).toLinearIsometry y :
        (ℂCl(EuclideanSpace ℝ (Fin (n + m))))ˣ) : ℂCl(EuclideanSpace ℝ (Fin (n + m)))) *
      ((spincMap _ (IsometricEmbedding.inl n m).toLinearIsometry x :
        (ℂCl(EuclideanSpace ℝ (Fin (n + m))))ˣ) : ℂCl(EuclideanSpace ℝ (Fin (n + m)))) :=
  (commute_spincMap _ _ (inner_inl_inr n m) x y).eq

end CliffordFurtherChecks
