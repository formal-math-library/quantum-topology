import Canon.Lemmas.ComplementaryLemmas.CircleCoefficients
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# The group structure of the product of the pseudo-circle with the circle

Maps from a space over the pseudo-circle to its product with the circle are functions to the circle.
So the product is a commutative group over the pseudo-circle.

## Main definitions

* `ComplementaryLemmas.PseudoCircle.circleMapsEquiv`: maps to the product are functions to the circle.
* `ComplementaryLemmas.PseudoCircle.circleGroup`: the product as a commutative group.
-/

open CategoryTheory Opposite MonoidalCategory
open scoped DeltaGenerated.modelCategoryQuillen

noncomputable section

namespace ComplementaryLemmas.PseudoCircle

open KTheory

variable {J : Type} [SmallCategory J]
  {D D' : FibrationsOver ((Functor.const J).obj (DeltaGenerated.of PseudoCircle))}

variable (D) in
/-- The natural functions from a diagram of spaces over the pseudo-circle to the circle. -/
def circleMaps : Subgroup (∀ j, C(D.obj.left.obj j, Circle)) where
  carrier u := ∀ j j' (f : j ⟶ j') d, u j' ((D.obj.left.map f).hom.hom d) = u j d
  mul_mem' hu hv j j' f d := congrArg₂ (· * ·) (hu j j' f d) (hv j j' f d)
  one_mem' _ _ _ _ := rfl
  inv_mem' hu j j' f d := congrArg (·⁻¹) (hu j j' f d)

theorem mem_circleMaps {u : ∀ j, C(D.obj.left.obj j, Circle)} : u ∈ circleMaps D ↔
    ∀ j j' (f : j ⟶ j') d, u j' ((D.obj.left.map f).hom.hom d) = u j d :=
  .rfl

/-- Maps over the pseudo-circle to its product with the circle are functions to the circle. -/
def circleMapsEquiv : (D ⟶ circleBundle J) ≃ circleMaps D where
  toFun s := ⟨fun j => .comp .snd (s.hom.left.app j).hom.hom,
    mem_circleMaps.2 fun _ _ f d =>
      congrArg (fun g => (g.hom.hom d).2) (s.hom.left.naturality f)⟩
  invFun u := ObjectProperty.homMk (Over.homMk
    { app j := ObjectProperty.homMk (TopCat.ofHom (.prodMk (D.obj.hom.app j).hom.hom (u.1 j)))
      naturality j j' f := by
        ext d
        exact Prod.ext (congrArg (fun g => g.hom.hom d) (D.obj.hom.naturality f))
          (mem_circleMaps.1 u.2 j j' f d) })
  left_inv s := by
    ext j d
    exact Prod.ext (congrArg (fun g => (g.app j).hom.hom d) (Over.w s.hom)).symm rfl
  right_inv _ := rfl

/-- Composition of functions to the circle with a map over the pseudo-circle. -/
def circleMapsComp (g : D ⟶ D') : circleMaps D' →* circleMaps D where
  toFun u := ⟨fun j => (u.1 j).comp (g.hom.left.app j).hom.hom, mem_circleMaps.2 fun j j' f d =>
    (congrArg (fun g => u.1 j' (g.hom.hom d)) (g.hom.left.naturality f)).trans
      (mem_circleMaps.1 u.2 j j' f _)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable (J) in
/-- The commutative groups of functions to the circle. -/
def circleMapsFunctor :
    (FibrationsOver ((Functor.const J).obj (DeltaGenerated.of PseudoCircle)))ᵒᵖ ⥤ CommGrpCat where
  obj D := .of (circleMaps D.unop)
  map g := CommGrpCat.ofHom (circleMapsComp g.unop)

attribute [local instance] Over.cartesianMonoidalCategory

local instance :
    BraidedCategory (FibrationsOver ((Functor.const J).obj (DeltaGenerated.of PseudoCircle))) :=
  .ofCartesianMonoidalCategory

variable (J) in
/-- The product with the circle as a commutative group over the pseudo-circle. -/
def circleGroup :
    CommGrp (FibrationsOver ((Functor.const J).obj (DeltaGenerated.of PseudoCircle))) :=
  letI := CommGrpObj.ofRepresentableBy (circleBundle J) (circleMapsFunctor J)
    { homEquiv := circleMapsEquiv
      homEquiv_comp _ _ := rfl }
  { X := circleBundle J }

end ComplementaryLemmas.PseudoCircle
