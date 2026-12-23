import Canon.DefectTQFT.Orbifold.Decoration
import Canon.DefectTQFT.TrivialRT.DefectData
import Canon.DefectTQFT.TrivialRT.SphericalPoint
import Canon.TensorCat.SemisimpleSpherical
import Canon.TensorCat.SphericalFusion

/-!
# The orbifold datum of a spherical fusion category for the theory by state sums

The labels of `DefectTQFT.IsSphericalOrbifoldDatum`, with multimodule maps in place of the states of
the two points.

## Main definitions

* `IsSphericalOrbifoldDatum S hS A`: the labels `A` are those of the simple objects `S`.
-/

universe u v₁ u₁

open CategoryTheory MonoidalCategory

noncomputable section

namespace DefectTQFT

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {N : ℕ} (S : Fin N → C)
  (hS : ∀ i, IsSimpleObject k (S i))

/-- The labels `A` of the theory by state sums are those of the orbifold datum of the spherical
fusion category `C` with the representatives `S` of its classes of simple objects:
`DefectTQFT.IsSphericalOrbifoldDatum`, with multimodule maps in place of the states of the
points. -/
def _root_.IsSphericalOrbifoldDatum (A : OrbifoldLabels (trivialRTData k)) : Prop :=
  TensorCat.IsSphericalFusion k C ∧ (∀ i j, Nonempty (S i ≅ S j) → i = j) ∧
  (∀ X : C, IsSimpleObject k X → ∃ i, Nonempty (X ≅ S i)) ∧
  ∃ (ψ : Fin N → kˣ) (φ : kˣ),
    (∀ i, PivotalCategoryB.dim (S i) = ((ψ i : k) ^ 2) • 𝟙 (𝟙_ C)) ∧
    (φ : k) ^ 2 * IsAdditiveSpherical.categoryDim k C = 1 ∧
    (A.label 2 : trivialRTLabel k 3) = ULift.up φ ∧
    (A.label 1 : trivialRTLabel k 2) = sphericalSurface ψ φ ∧
    (A.label 0 : trivialRTLabel k 1) = sphericalLine S ψ φ ∧
    IsSphericalPointLabel S hS ψ φ 1 A.pos ∧ IsSphericalPointLabel S hS ψ φ (-1) A.neg

end DefectTQFT
