/-
Modules on a category of points over schemes.
-/
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Modules on stacks

A stack over a scheme `B` is given by its category `Y` of points and the functor
`π : Y ⥤ Over B` to schemes over `B`. A module on it assigns to every point a quasi-coherent module
on its base and to every arrow an isomorphism from the inverse image of the module at the target to
the module at the source, and these isomorphisms compose.

## Main definitions

* `AlgebraicGeometry.StackModule π`.
* `AlgebraicGeometry.StackModule.pullback`: inverse image along a map of stacks.
-/

noncomputable section

universe u v v' w w'

open CategoryTheory

namespace AlgebraicGeometry

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] (π : Y ⥤ Over B)

/-- A cartesian module on the stack given by `π : Y ⥤ Over B`: a quasi-coherent module `obj y` on
the base of each point `y`, and for each arrow `f : a ⟶ b` over `φ` an isomorphism
`φ^* (obj b) ⟶ obj a`, such that the isomorphisms of two composable arrows compose to that of their
composite.

See more: goerss-quasi-coherent-sheaves p.17; goerss-quasi-coherent-sheaves p.18 -/
structure StackModule where
  /-- The module on the base of a point. -/
  obj (y : Y) : (π.obj y).left.Modules
  /-- The comparison map along an arrow. -/
  map {a b : Y} (f : a ⟶ b) : (Scheme.Modules.pullback (π.map f).left).obj (obj b) ⟶ obj a
  /-- The comparison maps are isomorphisms. -/
  isIso_map {a b : Y} (f : a ⟶ b) : IsIso (map f)
  /-- The comparison maps of two composable arrows compose to that of the composite. -/
  map_comp {a b c : Y} (f : a ⟶ b) (g : b ⟶ c) :
    (Scheme.Modules.pullback (π.map f).left).map (map g) ≫ map f =
      (Scheme.Modules.pullbackComp (π.map f).left (π.map g).left).hom.app (obj c) ≫
        (Scheme.Modules.pullbackCongr (show (π.map f).left ≫ (π.map g).left =
            (π.map (f ≫ g)).left by simp)).hom.app (obj c) ≫
          map (f ≫ g)
  /-- The modules are quasi-coherent. -/
  isQuasicoherent (y : Y) : (obj y).IsQuasicoherent := by infer_instance

namespace StackModule

variable {π} {Z : Type w'} [Category.{v'} Z]

instance (L : StackModule π) (y : Y) : (L.obj y).IsQuasicoherent :=
  L.isQuasicoherent y

instance (L : StackModule π) {a b : Y} (f : a ⟶ b) : IsIso (L.map f) :=
  L.isIso_map f

/-- The inverse image of a module along a map of stacks `F : Z ⥤ Y`: the module `z ↦ L (F z)`.

See more: standard textbooks -/
def pullback (L : StackModule π) (F : Z ⥤ Y) : StackModule (F ⋙ π) where
  obj z := L.obj (F.obj z)
  map f := L.map (F.map f)
  isIso_map f := L.isIso_map (F.map f)
  map_comp {a b c} f g := by
    have key : ∀ (h : F.obj a ⟶ F.obj c) (e : F.map f ≫ F.map g = h),
        (Scheme.Modules.pullback (π.map (F.map f)).left).map (L.map (F.map g)) ≫ L.map (F.map f) =
          (Scheme.Modules.pullbackComp _ _).hom.app _ ≫
            (Scheme.Modules.pullbackCongr (show (π.map (F.map f)).left ≫ (π.map (F.map g)).left =
              (π.map h).left by simp [← e])).hom.app _ ≫ L.map h := by
      rintro _ rfl
      exact L.map_comp _ _
    exact key _ (F.map_comp f g).symm

end StackModule

end AlgebraicGeometry

end
