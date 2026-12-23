import Canon.Lemmas.ClassicalLanglands.Picard.FieldChange.InverseImage

/-!
# Inverse images of tensor products of line bundles

The inverse image of a tensor product of line bundles is the tensor product of the inverse images,
naturally in pairs of isomorphisms of line bundles over maps of schemes.

## Main definitions

* `AlgebraicGeometry.LineBundleTensor.changeFiberTensor σ x y`: the comparison of the two.

## Main results

* `AlgebraicGeometry.LineBundleTensor.changeFiberTensor_natural`: it is natural.
-/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.Bicategory

noncomputable section

namespace AlgebraicGeometry.LineBundleTensor

open AlgebraicGeometry.Scheme.Modules (tensorPullback tensorPullback_squarePullback)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C C' D D' : Type (u + 1)} [Category.{u} C] [Category.{u} C'] [Category.{u} D]
  [Category.{u} D'] {F : C ⥤ Scheme.{u}} {H : D ⥤ Cᵒᵖ} {F' : C' ⥤ Scheme.{u}} {H' : D' ⥤ C'ᵒᵖ}
  {ρ : D ⥤ D'} (σ : ∀ R : D, F'.obj (H'.obj (ρ.obj R)).unop ⟶ F.obj (H.obj R).unop)
  (hσ : ∀ (R S : D) (f : R ⟶ S),
    σ S ≫ baseMap (F := F) (H := H) f = baseMap (F := F') (H := H') (ρ.map f) ≫ σ R)

/-- The inverse image of a tensor product is the tensor product of the inverse images. -/
def changeFiberTensor {R : D} (x y : (points F H).obj ⟨R⟩) :
    changeFiber (F' := F') (H' := H') σ (tensorFiber x y) ⟶
      tensorFiber (changeFiber σ x) (changeFiber σ y) :=
  have := (Scheme.Modules.IsInvertible.isVectorBundle x.of.property).isIso_tensorPullback (σ R)
    (Scheme.Modules.IsInvertible.isVectorBundle y.of.property)
  ⟨ObjectProperty.isoMk _ (asIso (tensorPullback (σ R) x.of.obj y.of.obj))⟩

theorem moduleHom_changeFiberTensor {R : D} (x y : (points F H).obj ⟨R⟩) :
    moduleHom (changeFiberTensor (F' := F') (H' := H') σ x y) =
      tensorPullback (σ R) x.of.obj y.of.obj :=
  rfl

/-- **Inverse images of tensor products** are natural in isomorphisms over maps of schemes. -/
theorem changeFiberTensor_natural {R S : D} (f : R ⟶ S) {x y : (points F H).obj ⟨R⟩}
    {x' y' : (points F H).obj ⟨S⟩} (u : ((points F H).map f.toLoc).toFunctor.obj x ⟶ x')
    (v : ((points F H).map f.toLoc).toFunctor.obj y ⟶ y') :
    ((points F' H').map (ρ.map f).toLoc).toFunctor.map (changeFiberTensor σ x y) ≫
        tensorFiberHom (ρ.map f) (changeFiberHom σ hσ f u) (changeFiberHom σ hσ f v) =
      changeFiberHom σ hσ f (tensorFiberHom f u v) ≫ changeFiberTensor σ x' y' := by
  refine hom_ext_moduleHom ?_
  rw [moduleHom_comp, moduleHom_map, moduleHom_tensorFiberHom, moduleHom_comp,
    moduleHom_changeFiberHom, moduleHom_changeFiberHom, moduleHom_changeFiberHom,
    moduleHom_tensorFiberHom, moduleHom_changeFiberTensor, moduleHom_changeFiberTensor]
  exact tensorPullback_squarePullback (hσ _ _ f) (moduleHom u) (moduleHom v)

end AlgebraicGeometry.LineBundleTensor

end
