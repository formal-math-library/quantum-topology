import Canon.Lemmas.Algebra.Homology.DerivedCategory.TensorTriangle
import Canon.Lemmas.EtaleDuality.DualConstant
import Canon.Lemmas.EtaleDuality.Tensor.Derived

/-!
# Tensor products of bounded below complexes of étale sheaves

Let `κ` be a field. The bounded below complexes of étale sheaves of `κ`-modules on a scheme form a
symmetric monoidal category. Its unit is the constant sheaf `κ`. Inverse images commute with tensor
products, and tensor products take distinguished triangles to distinguished triangles.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Pretriangulated
open DerivedCategory ComparisonTheorems.GeometricCanonicalBasis

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace EtaleDuality.EtaleComplex

attribute [local instance] hasDerivedCategory Sheaf.monoidalCategory Sheaf.symmetricCategory
  derivedMonoidal

variable {κ : Type u} [Field κ] {X Y : Scheme.{u}}

/-- The inverse image of a tensor product. -/
def pullTensorIso (f : Y ⟶ X) (K L : EtaleComplex κ X) :
    (pull κ f).obj (K ⊗ L) ≅ (pull κ f).obj K ⊗ (pull κ f).obj L :=
  ObjectProperty.isoMk _ (Functor.Monoidal.μIso (EtaleSheaf.pull κ f).mapDerivedCategory
    K.obj L.obj).symm

/-- The inverse image of the unit. -/
def pullUnitIso (f : Y ⟶ X) : (pull κ f).obj (𝟙_ (EtaleComplex κ X)) ≅ 𝟙_ (EtaleComplex κ Y) :=
  ObjectProperty.isoMk _ (Functor.Monoidal.εIso (EtaleSheaf.pull κ f).mapDerivedCategory).symm

/-- The constant sheaf `κ` is the unit of the tensor product. -/
theorem nonempty_single_iso_unit (κ : Type u) [Field κ] (X : Scheme.{u}) :
    Nonempty ((Plus.singleFunctor _ 0).obj (unitConstant κ X) ≅ 𝟙_ (EtaleComplex κ X)) := by
  obtain ⟨e⟩ := EtaleDuality.nonempty_single_iso_unit κ X
  exact ⟨ObjectProperty.isoMk _ e⟩

/-- The constant sheaf `κ` is constructible if `κ` is finite. -/
theorem isConstructible_unit (κ : Type u) [Field κ] [Finite κ] (X : Scheme.{u}) [IsNoetherian X] :
    IsConstructible (𝟙_ (EtaleComplex κ X)) :=
  ObjectProperty.prop_of_iso _ (nonempty_single_iso_unit κ X).some
    (isConstructible_single (isNoetherianObject.prop_of_is (unitConstant κ X)) 0)

/-- Tensor products with a fixed complex are exact functors. -/
instance (N : EtaleComplex κ X) : (tensorRight N).IsTriangleExact :=
  have := DerivedTensor.isTriangleExact_tensorRight N.obj
  have : (tensorRight N ⋙ Plus.ι).IsTriangleExact :=
    inferInstanceAs (Plus.ι ⋙ tensorRight N.obj).IsTriangleExact
  (tensorRight N).isTriangleExact_of_comp Plus.ι

end EtaleDuality.EtaleComplex
