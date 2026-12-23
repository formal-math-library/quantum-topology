/-
The images under a two-dimensional topological quantum field theory of two surfaces with two
incoming circles and one outgoing circle other than the pair of pants.
-/
import Canon.Bordism.TwoDim.CircleAlgebra

/-!
# Surfaces with two incoming circles and one outgoing circle, other than the pair of pants

A two-dimensional theory `Z` sends the pair of pants to the product on `Z(S¹)`.  Two other
surfaces from two circles to one circle are the pair of pants with a handle and a cylinder beside
a reversed disc; their images are computed here from the four structure maps of `Z`.

## Main results

* `BordismB.TQFT.hom_μ_comp_map_pants_copants_pants`: the pair of pants with a handle goes to
  the product followed by the coproduct and the product.
* `BordismB.TQFT.hom_μ_comp_map_whiskerLeft_cap`: a cylinder beside a reversed disc goes to
  `x ⊗ y ↦ ε y • x`.
-/

open scoped TensorProduct
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

namespace BordismB

namespace TQFT

variable {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))

/-- The pair of pants with a handle, that is the pair of pants followed by a reversed pair of
pants and a pair of pants, goes to the product followed by the coproduct and the product. -/
theorem hom_μ_comp_map_pants_copants_pants :
    (μ Z.toFunctor circle circle ≫
      Z.map (Hom.mk pants ≫ Hom.mk copants ≫ Hom.mk pants)).hom =
      Z.circleMul ∘ₗ Z.circleComul ∘ₗ Z.circleMul := by
  have h : Z.map (Hom.mk copants) ≫ Z.map (Hom.mk pants) =
      (Z.map (Hom.mk copants) ≫ δ Z.toFunctor circle circle) ≫
        μ Z.toFunctor circle circle ≫ Z.map (Hom.mk pants) := by
    rw [Category.assoc, Functor.Monoidal.δ_μ_assoc]
  rw [Functor.map_comp, Functor.map_comp, h]
  rfl

/-- A cylinder on the first circle beside a reversed disc on the second goes to the map
`x ⊗ y ↦ ε y • x`, where `ε` is the image of the reversed disc. -/
theorem hom_μ_comp_map_whiskerLeft_cap :
    (μ Z.toFunctor circle circle ≫
      Z.map ((circle ◁ Hom.mk cap) ≫ (ρ_ circle).hom)).hom =
      (TensorProduct.rid k (Z.obj circle)).toLinearMap ∘ₗ
        Z.circleCounit.lTensor (Z.obj circle) := by
  have h1 : μ Z.toFunctor circle circle ≫ Z.map (circle ◁ Hom.mk cap) =
      Z.obj circle ◁ Z.map (Hom.mk cap) ≫ μ Z.toFunctor circle (𝟙_ _) :=
    (μ_natural_right Z.toFunctor circle (Hom.mk cap)).symm
  have h2 : μ Z.toFunctor circle (𝟙_ _) ≫ Z.map (ρ_ circle).hom =
      Z.obj circle ◁ η Z.toFunctor ≫ (ρ_ (Z.obj circle)).hom := by
    rw [Functor.LaxMonoidal.right_unitality Z.toFunctor circle, ← whiskerLeft_comp_assoc,
      Functor.Monoidal.η_ε, whiskerLeft_id, Category.id_comp]
  have h3 : μ Z.toFunctor circle circle ≫ Z.map ((circle ◁ Hom.mk cap) ≫ (ρ_ circle).hom) =
      Z.obj circle ◁ (Z.map (Hom.mk cap) ≫ η Z.toFunctor) ≫ (ρ_ (Z.obj circle)).hom := by
    rw [Functor.map_comp, ← Category.assoc, h1, Category.assoc, h2, whiskerLeft_comp,
      Category.assoc]
  rw [h3]
  rfl

end TQFT

end BordismB
