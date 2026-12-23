/-
The projection formula for families over functors to sets.
-/
import Canon.Lemmas.ComplementaryLemmas.FunctorSheaves.Basic
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# The projection formula for sheaves on functors to sets

With values in a monoidal category, sheaves have a tensor product, pointwise, and the inverse image
is monoidal.  For `f : X ⟶ Y` there is the map `f_! (M ⊗ f^* N) → f_! M ⊗ N`, which is invertible
when the tensor product preserves direct sums in the first variable.

## Main definitions

* `ComplementaryLemmas.FunctorSheaves.projection`: the projection map.

## Main results

* `ComplementaryLemmas.FunctorSheaves.isIso_projection`: the projection formula.
-/

universe w v₁ u₁ v u

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace ComplementaryLemmas.FunctorSheaves

variable {J : Type u₁} [Category.{v₁} J] {V : Type u} [Category.{v} V] [MonoidalCategory V]
  [HasCoproducts.{w} V] {X Y : J ⥤ Type w}

/-- The projection map on the summand of a point of the fibre. -/
def projectionMap (f : X ⟶ Y) (M : X.Elements ⥤ V) (N : Y.Elements ⥤ V) (y : Y.Elements)
    (x : Fiber f y) : onFiber f (M ⊗ CategoryOfElements.map f ⋙ N) y x ⟶
      (pushObj f M ⊗ N).obj y :=
  incl f M y x ⊗ₘ N.map (toBase f x)

/-- **The projection map** `f_! (M ⊗ f^* N) → f_! M ⊗ N`. -/
def projection (f : X ⟶ Y) (M : X.Elements ⥤ V) (N : Y.Elements ⥤ V) :
    pushObj f (M ⊗ CategoryOfElements.map f ⋙ N) ⟶ pushObj f M ⊗ N where
  app y := desc (projectionMap f M N y)
  naturality y y' φ := hom_ext fun x => by
    refine (incl_pushObj_map_assoc f _ φ x _).trans
      ((congrArg _ (incl_desc (projectionMap f M N y') (x.map f φ))).trans ?_)
    refine Eq.trans ?_ (incl_desc_assoc (projectionMap f M N y) x _).symm
    exact (tensorHom_comp_tensorHom _ _ _ _).trans ((congrArg₂ (· ⊗ₘ ·)
      (incl_pushObj_map f M φ x).symm ((N.map_comp _ _).symm.trans
        ((congrArg N.map (map_toBase f φ x)).trans (N.map_comp _ _)))).trans
      (tensorHom_comp_tensorHom _ _ _ _).symm)

/-- The projection map on each summand. -/
theorem incl_projection (f : X ⟶ Y) (M : X.Elements ⥤ V) (N : Y.Elements ⥤ V) (y : Y.Elements)
    (x : Fiber f y) :
    incl f (M ⊗ CategoryOfElements.map f ⋙ N) y x ≫ (projection f M N).app y =
      projectionMap f M N y x :=
  incl_desc _ _

/-- The point of the fibre over `y` has the image `y`. -/
def toBaseIso (f : X ⟶ Y) {y : Y.Elements} (x : Fiber f y) :
    (CategoryOfElements.map f).obj (X.elementsMk y.1 x.1) ≅ y :=
  CategoryOfElements.isoMk _ _ (Iso.refl y.1) (toBase f x).2

/-- **The projection formula**: the projection map is invertible when the tensor product preserves
direct sums in the first variable. -/
theorem isIso_projection
    [∀ (W : V) (I : Type w), PreservesColimitsOfShape (Discrete I) (tensorRight W)] (f : X ⟶ Y)
    (M : X.Elements ⥤ V) (N : Y.Elements ⥤ V) : IsIso (projection f M N) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun y => ?_
  let p (x : Fiber f y) : onFiber f (M ⊗ CategoryOfElements.map f ⋙ N) y x ≅
      (tensorRight (N.obj y)).obj (onFiber f M y x) :=
    whiskerLeftIso (onFiber f M y x) (N.mapIso (toBaseIso f x))
  let e := Sigma.mapIso p ≪≫ asIso (sigmaComparison (tensorRight (N.obj y)) (onFiber f M y))
  have he : (projection f M N).app y = e.hom := by
    refine hom_ext fun x => (incl_projection f M N y x).trans ((tensorHom_def' _ _).trans ?_)
    exact ((Sigma.ι_mapIso_hom_assoc p x _).trans
      (congrArg _ (ι_comp_sigmaComparison (tensorRight (N.obj y)) (onFiber f M y) x))).symm
  rw [he]
  exact e.isIso_hom

end ComplementaryLemmas.FunctorSheaves
