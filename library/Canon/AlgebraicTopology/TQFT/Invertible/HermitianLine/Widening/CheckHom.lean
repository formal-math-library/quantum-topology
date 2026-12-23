import Canon.AlgebraicTopology.TQFT.Invertible.HermitianLine
import Mathlib.Analysis.InnerProductSpace.LinearMap

universe u

namespace HermitianSpace

open scoped InnerProductSpace

/-- A linear isomorphism `e : X ≃ₗ[ℂ] Y` between objects of `fVect_ℂ^pos` preserves the inner
product if and only if it is the underlying linear isomorphism of a morphism `f : Hom X Y`.
Catalogue: qt-def-category-of-finite-dimensional-hilbert-spaces-hermitian-inne. -/
theorem inner_map_map_iff_exists_hom (X Y : HermitianSpace.{u}) (e : X ≃ₗ[ℂ] Y) :
    (∀ x y : X, ⟪e x, e y⟫_ℂ = ⟪x, y⟫_ℂ) ↔ ∃ f : Hom X Y, f.unitary.toLinearEquiv = e := by
  constructor
  · intro h
    exact ⟨⟨e.isometryOfInner h⟩, e.isometryOfInner_toLinearEquiv h⟩
  · rintro ⟨f, rfl⟩
    exact f.unitary.inner_map_map

end HermitianSpace
