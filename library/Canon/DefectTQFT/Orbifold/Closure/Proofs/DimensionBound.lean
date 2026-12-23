/-
Dimensions of the images of the cylinders of a state sum.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.StateSum

/-!
# Dimensions of the images of cylinders

The images of the cylinders of a consistent state sum at all triangulations of a surface have the
dimension of the space of that surface.

## Main results

* `FieldTheoryResults.Orbifold.IsStateSum.finrank_range_cylinder`: the images have this dimension.
-/

open CategoryTheory MonoidalCategory DGGPR DefectTQFT

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {D : SpecialOrbifoldDatum k θ}
  {Z : RTTheory k θ r} {V : StateValues D Z} (hV : IsStateSum D Z V)

/-- The space of a surface is the image of the cylinder at any triangulation. -/
def IsStateSum.rangeEquiv (S : BordismB.ExtendedSurface) (τ : OrderedTriangulation S.surface) :
    hV.imageSpace S ≃ₗ[k] LinearMap.range (V (trivialCylinder S) τ τ).hom :=
  (LinearEquiv.ofInjective _ (hV.injective_triangulationIncl S τ)).trans
    (LinearEquiv.ofEq _ _ (hV.range_triangulationIncl S τ))

/-- **The images of cylinders have the dimension of the space of the surface.** -/
theorem IsStateSum.finrank_range_cylinder (S : BordismB.ExtendedSurface)
    (τ : OrderedTriangulation S.surface) :
    Module.finrank k (LinearMap.range (V (trivialCylinder S) τ τ).hom) =
      Module.finrank k (hV.imageSpace S) :=
  (hV.rangeEquiv S τ).finrank_eq.symm

end FieldTheoryResults.Orbifold

end
