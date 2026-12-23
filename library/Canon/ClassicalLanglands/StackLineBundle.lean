/-
Line bundles on a stack over a scheme.
-/
import Canon.AlgebraicGeometry.Modules.TensorTwist
import Canon.ClassicalLanglands.StackLineBundle.Module
import Canon.Lemmas.FurtherNotions.PullbackCoherence
import Canon.Lemmas.FurtherNotions.QuasicoherentModules
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Line bundles on stacks

A stack over a scheme `B` is given by its category `Y` of points and the functor
`π : Y ⥤ Over B` to schemes over `B`. A module on it assigns to every point a quasi-coherent module
on its base, compatibly with inverse images. It is a line bundle if these modules are invertible.

## Main definitions

* the category of modules on the stack, and their inverse image as a functor.
* `AlgebraicGeometry.StackModule.const`: the constant module of a module on `B`.
* `AlgebraicGeometry.StackModule.IsLineBundle`.
-/

noncomputable section

universe u v v' w w'

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] (π : Y ⥤ Over B)

namespace StackModule

variable {π}

/-- A morphism of modules on a stack: a map at each point, compatible with the comparison
maps. -/
@[ext]
structure Hom (L M : StackModule π) where
  /-- The map at a point. -/
  app (y : Y) : L.obj y ⟶ M.obj y
  /-- Compatibility with the comparison maps. -/
  naturality {a b : Y} (f : a ⟶ b) :
    (Scheme.Modules.pullback (π.map f).left).map (app b) ≫ M.map f = L.map f ≫ app a := by
      cat_disch

attribute [reassoc] Hom.naturality

instance : Category (StackModule π) where
  Hom := Hom
  id L := { app := fun _ => 𝟙 _ }
  comp φ ψ :=
    { app := fun y => φ.app y ≫ ψ.app y
      naturality := fun f => by
        rw [Functor.map_comp, Category.assoc, ψ.naturality, φ.naturality_assoc] }
  id_comp φ := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id φ := Hom.ext (funext fun _ => Category.comp_id _)
  assoc φ ψ χ := Hom.ext (funext fun _ => Category.assoc _ _ _)

@[simp]
theorem id_app (L : StackModule π) (y : Y) : (𝟙 L : L ⟶ L).app y = 𝟙 (L.obj y) :=
  rfl

@[simp]
theorem comp_app {L M N : StackModule π} (φ : L ⟶ M) (ψ : M ⟶ N) (y : Y) :
    (φ ≫ ψ).app y = φ.app y ≫ ψ.app y :=
  rfl

@[ext]
theorem hom_ext {L M : StackModule π} {φ ψ : L ⟶ M} (h : ∀ y, φ.app y = ψ.app y) : φ = ψ :=
  Hom.ext (funext h)

/-- An isomorphism of modules at each point, compatible with the comparison maps, is an
isomorphism of modules on the stack. -/
@[simps]
def isoMk {L M : StackModule π} (e : ∀ y, L.obj y ≅ M.obj y)
    (h : ∀ {a b : Y} (f : a ⟶ b),
      (Scheme.Modules.pullback (π.map f).left).map (e b).hom ≫ M.map f = L.map f ≫ (e a).hom) :
    L ≅ M where
  hom := ⟨fun y => (e y).hom, h⟩
  inv :=
    ⟨fun y => (e y).inv, fun f => by
      rw [← cancel_mono (e _).hom, Category.assoc, Category.assoc, ← h f, Iso.inv_hom_id,
        Category.comp_id, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
        Category.id_comp]⟩
  hom_inv_id := hom_ext fun y => (e y).hom_inv_id
  inv_hom_id := hom_ext fun y => (e y).inv_hom_id

variable {Z : Type w'} [Category.{v'} Z]

/-- The inverse image, as a functor. -/
def pullbackFunctor (F : Z ⥤ Y) : StackModule π ⥤ StackModule (F ⋙ π) where
  obj L := L.pullback F
  map φ := { app := fun z => φ.app (F.obj z), naturality := fun f => φ.naturality (F.map f) }

variable (π)

/-- The maps of bases that arrows give are maps over `B`. -/
theorem map_left_hom {a b : Y} (f : a ⟶ b) : (π.map f).left ≫ (π.obj b).hom = (π.obj a).hom :=
  Over.w (π.map f)

/-- The comparison maps of a constant module compose. -/
theorem const_map_comp (M : B.Modules) {a b c : Y} (f : a ⟶ b) (g : b ⟶ c) :
    (Scheme.Modules.pullback (π.map f).left).map
          ((Scheme.Modules.pullbackComp (π.map g).left (π.obj c).hom).hom.app M ≫
            (Scheme.Modules.pullbackCongr (map_left_hom π g)).hom.app M) ≫
        (Scheme.Modules.pullbackComp (π.map f).left (π.obj b).hom).hom.app M ≫
          (Scheme.Modules.pullbackCongr (map_left_hom π f)).hom.app M =
      (Scheme.Modules.pullbackComp (π.map f).left (π.map g).left).hom.app
          ((Scheme.Modules.pullback (π.obj c).hom).obj M) ≫
        (Scheme.Modules.pullbackCongr (show (π.map f).left ≫ (π.map g).left =
            (π.map (f ≫ g)).left by simp)).hom.app ((Scheme.Modules.pullback (π.obj c).hom).obj M) ≫
          (Scheme.Modules.pullbackComp (π.map (f ≫ g)).left (π.obj c).hom).hom.app M ≫
            (Scheme.Modules.pullbackCongr (map_left_hom π (f ≫ g))).hom.app M :=
  FurtherNotions.PullbackCoherence.map_comparison_comp M (map_left_hom π f) (map_left_hom π g) _
    (map_left_hom π (f ≫ g))

/-- The constant module with value the quasi-coherent `O_B`-module `M`: at a point it is the inverse
image of `M` along the structure map of the base of the point.

See more: standard textbooks -/
def const (M : B.Modules) [M.IsQuasicoherent] : StackModule π where
  obj y := (Scheme.Modules.pullback (π.obj y).hom).obj M
  map {_ b} f :=
    (Scheme.Modules.pullbackComp (π.map f).left (π.obj b).hom).hom.app M ≫
      (Scheme.Modules.pullbackCongr (map_left_hom π f)).hom.app M
  isIso_map _ := inferInstance
  map_comp := @const_map_comp _ _ _ π M

variable {π}

/-- A module on a stack is a line bundle if it is invertible at each point.

See more: standard textbooks
Convention: invertible means locally free of rank one. -/
structure IsLineBundle (L : StackModule π) : Prop where
  /-- Each of the modules is invertible. -/
  isLocallyFree (y : Y) : Scheme.Modules.IsLocallyFreeOfRank 1 (L.obj y)

end StackModule

end AlgebraicGeometry

end
