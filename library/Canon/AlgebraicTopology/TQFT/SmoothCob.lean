import Canon.AlgebraicTopology.TQFT.LinearRepresentation
import Canon.Geometry.Manifold.Bordism.SmoothCob.Symmetric


open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe u v

namespace SmoothCob

abbrev TQFT (K : Type v) [Field K] (n : ℕ) : Type _ :=
  CategoryTheory.LinearRepresentation K (SmoothCob.{u} n)

abbrev TwoDimTQFT (K : Type v) [Field K] : Type _ := TQFT.{u, v} K 1

abbrev ThreeDimTQFT (K : Type v) [Field K] : Type _ := TQFT.{u, v} K 2

theorem TQFT.map_braiding {K : Type v} [Field K] {n : ℕ} (Z : TQFT.{u, v} K n)
    (Y Y' : SmoothCob.{u} n) (x : Z.obj Y) (y : Z.obj Y') :
    (μ Z.toFunctor Y Y' ≫ Z.toFunctor.map (β_ Y Y').hom).hom (x ⊗ₜ[K] y) =
      (μ Z.toFunctor Y' Y).hom (y ⊗ₜ[K] x) := by
  rw [Functor.LaxBraided.braided]
  rfl

theorem TQFT.map_twist {K : Type v} [Field K] {n : ℕ} (Z : TQFT.{u, v} K n)
    (Y Y' : SmoothCob.{u} n)
    (W : ClosedOrientedManifold.Cobordism (Y ⊗ Y').toManifold (Y' ⊗ Y).toManifold)
    (φ : (Y ⊗ Y').toManifold → (Y' ⊗ Y).toManifold) (hW : W.IsMappingCylinderFun φ)
    (hφ : ∀ x, φ x = Sum.swap x) (x : Z.obj Y) (y : Z.obj Y') :
    (μ Z.toFunctor Y Y' ≫ Z.toFunctor.map (W.toClass : Y ⊗ Y' ⟶ Y' ⊗ Y)).hom (x ⊗ₜ[K] y) =
      (μ Z.toFunctor Y' Y).hom (y ⊗ₜ[K] x) := by
  rw [← braiding_hom_eq_toClass_of_isMappingCylinderFun Y Y' W φ hW hφ]
  exact TQFT.map_braiding Z Y Y' x y

end SmoothCob
