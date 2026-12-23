import Canon.Lemmas.ClassicalLanglands.WeilPairing.Family
import Canon.Lemmas.ClassicalLanglands.WeilPairing.SquareMap

/-!
# Families of points of a curve over a stack

A stack is given by the category `Y` of its points with the functor `π` to the bases of the points.
A map from the stack to the curve `X` is a family of sections of the projections `X × S → S`, one
for each point `S → Y`. The inverse images of a family of vector bundles on `X × S` along the
sections form a module on the stack.

## Main definitions

* `AlgebraicGeometry.DetCohomology.StackSection f π`: families of sections.
* `AlgebraicGeometry.DetCohomology.StackSection.fibre`: the inverse image of a family of vector
  bundles along the sections.
-/

noncomputable section

universe u v w

open CategoryTheory Limits

namespace AlgebraicGeometry.DetCohomology

open Scheme.Modules hiding pullback

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  {Y : Type w} [Category.{v} Y] (π : Y ⥤ Over (Spec (.of k)))

/-- Sections of the projections from `X × S`, natural in the points of the stack: a family of
points of `X`. -/
structure StackSection where
  /-- The section at a point. -/
  obj (y : Y) : (π.obj y).left ⟶ Total f (π.obj y)
  comp_snd (y : Y) : obj y ≫ pullback.snd f (π.obj y).hom = 𝟙 _
  comp_totalMap {a b : Y} (g : a ⟶ b) :
    obj a ≫ totalMap f (π.map g) = (π.map g).left ≫ obj b

namespace StackSection

variable {f π} (s : StackSection f π) (E : BundleFamily f π)

/-- The inverse image of a family along sections. -/
def fibre : StackModule π :=
  StackModule.ofIsPullbackComp (fun y => (Scheme.Modules.pullback (s.obj y)).obj (E.obj y))
    (fun g => squareMap (s.comp_totalMap g).symm (E.map g).hom)
    (fun _ => isIso_squareMap _ _)
    (fun g h e => isPullbackComp_squareMap (s.comp_totalMap h).symm (E.map h).hom
      (s.comp_totalMap g).symm (s.comp_totalMap (g ≫ h)).symm e (E.isPullbackComp_map g h))
    fun y => ((E.prop y).pullback (s.obj y)).isQuasicoherent

end StackSection

end AlgebraicGeometry.DetCohomology
