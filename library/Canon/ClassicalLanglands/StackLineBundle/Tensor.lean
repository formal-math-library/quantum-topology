import Canon.ClassicalLanglands.StackLineBundle
import Canon.ClassicalLanglands.VectorBundle
import Canon.Lemmas.ClassicalLanglands.StackLineBundle.TensorComparison

/-!
# Tensor products of modules on a stack

The tensor product of two modules on a stack `π : Y ⥤ Over B` is taken point by point. A module has
an inverse image along every map of stacks over `B`.

## Main definitions

* `AlgebraicGeometry.StackModule.tensor`: the tensor product.
* `AlgebraicGeometry.StackModule.pullbackAlong`: the inverse image along a map of stacks over `B`.
-/

noncomputable section

universe u v v' w w'

open CategoryTheory

namespace AlgebraicGeometry.StackModule

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B}

/-- The comparison maps of the tensor product of two modules compose. -/
theorem tensor_map_comp (L M : StackModule π) {a b c : Y} (f : a ⟶ b) (g : b ⟶ c) :
    (Scheme.Modules.pullback (π.map f).left).map
          (Scheme.Modules.tensorPullback (π.map g).left (L.obj c) (M.obj c) ≫
            Scheme.Modules.tensorMap (L.map g) (M.map g)) ≫
        Scheme.Modules.tensorPullback (π.map f).left (L.obj b) (M.obj b) ≫
          Scheme.Modules.tensorMap (L.map f) (M.map f) =
      (Scheme.Modules.pullbackComp (π.map f).left (π.map g).left).hom.app
          (Scheme.Modules.tensorObj (L.obj c) (M.obj c)) ≫
        (Scheme.Modules.pullbackCongr (show (π.map f).left ≫ (π.map g).left =
            (π.map (f ≫ g)).left by simp)).hom.app
            (Scheme.Modules.tensorObj (L.obj c) (M.obj c)) ≫
          Scheme.Modules.tensorPullback (π.map (f ≫ g)).left (L.obj c) (M.obj c) ≫
            Scheme.Modules.tensorMap (L.map (f ≫ g)) (M.map (f ≫ g)) :=
  FurtherNotions.TensorComparison.map_tensorPullback_tensorMap _ (L.map_comp f g) (M.map_comp f g)

/-- The tensor product of two modules on a stack: at a point the tensor product of the modules,
with the comparison maps `φ^*(L ⊗ M) → φ^*L ⊗ φ^*M → L ⊗ M`.

See more: standard textbooks -/
def tensor (L M : StackModule π) : StackModule π where
  obj y := Scheme.Modules.tensorObj (L.obj y) (M.obj y)
  map {_ b} f :=
    Scheme.Modules.tensorPullback (π.map f).left (L.obj b) (M.obj b) ≫
      Scheme.Modules.tensorMap (L.map f) (M.map f)
  isIso_map _ := FurtherNotions.TensorComparison.isIso_tensorPullback_tensorMap _ _ _
  map_comp := @tensor_map_comp _ _ _ _ L M

variable {Z : Type w'} [Category.{v'} Z] {π' : Z ⥤ Over B}

/-- The inverse image of a module along a map of stacks over `B`: a functor `F : Z ⥤ Y` whose
composite with the projection of `Y` is the projection `π'` of `Z`.

See more: standard textbooks -/
def pullbackAlong (L : StackModule π) (F : Z ⥤ Y) (h : F ⋙ π = π') : StackModule π' :=
  h ▸ L.pullback F

theorem pullbackAlong_rfl (L : StackModule π) (F : Z ⥤ Y) :
    L.pullbackAlong F (π' := F ⋙ π) rfl = L.pullback F :=
  rfl

end AlgebraicGeometry.StackModule

end
