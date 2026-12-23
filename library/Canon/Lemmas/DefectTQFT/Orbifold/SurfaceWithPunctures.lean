/-
A surface with the points dual to a triangulation in arbitrary colours.
-/
import Canon.DefectTQFT.Orbifold.DualGraph.Ribbonisation

/-!
# The points dual to a triangulation in arbitrary colours

`DefectTQFT.surfaceWithDualPoints` gives all points dual to the triangles of a surface one colour.
Here they have arbitrary colours.

## Main definitions

* `Supplements.surfaceWithPunctures S τ m`: the surface `S` with the points dual to the triangles
  of `τ`, in the colours `m`.
-/

open BordismB CategoryTheory DefectTQFT MonoidalCategory

noncomputable section

universe w v u

namespace Supplements

/-- The extended surface `S` with the points dual to the triangles of `τ` as punctures of the
colours `m`. -/
def surfaceWithPunctures {C : Type u} (S : ExtendedSurface) (τ : OrderedTriangulation S.surface)
    (m : τ.toTriangulation.Simplex 2 → C) : DGGPR.DecoratedSurface C where
  toExtendedSurface := S
  marks := Set.range fun s => dualPuncture τ s (m s)
  finite_marks := Set.finite_range _
  injOn_pt := by
    rintro _ ⟨s, rfl⟩ _ ⟨s', rfl⟩ h
    rw [triangleLine_zero_injective h]

/-- With the label `T` for all of them it is the surface of the foams of an orbifold datum. -/
theorem surfaceWithPunctures_const {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
    {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ) (S : ExtendedSurface)
    (τ : OrderedTriangulation S.surface) :
    surfaceWithPunctures S τ (fun _ => D.T) = surfaceWithDualPoints D S τ :=
  rfl

end Supplements

end
