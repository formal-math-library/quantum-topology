/-
The category of principal bundles with chosen points over the marked points of the base.
-/
import Canon.FiniteGauge.PrincipalBundle

/-!
# Based bundles

Let `X` be a space with a family of marked points `y i`, such as a surface whose boundary
components are parametrised by the circle, each of them marked by the image of the base point of
the circle.  A based `Γ`-bundle over `X` is a principal `Γ`-bundle with a chosen point in the
fibre over every marked point, and a morphism of based bundles is a map of bundles over `X` which
carries chosen points to chosen points.

## Main definitions

* `FiniteGauge.BasedBundle Γ y`: the based `Γ`-bundles over the space with marked points `y`.
* `FiniteGauge.BasedBundle.Hom`: the morphisms of based bundles.
* `FiniteGauge.BasedBundle.category`: the category `C'` that they form.
-/

universe u v w

namespace FiniteGauge

open CategoryTheory

/-- A based `Γ`-bundle over the space `X` with marked points `y i`: a principal `Γ`-bundle over
`X` with a chosen point of its total space in the fibre over each marked point.

See more: freed-quinn-finite-gauge-group p.14
Convention: the base is any space with any family of marked points, where the source has a compact oriented surface, marked by the images of the base point of the circle under the parametrisations of its boundary components. -/
structure BasedBundle (Γ : Type v) [Group Γ] {X : Type u} [TopologicalSpace X] {ι : Type w}
    (y : ι → X) where
  /-- The principal bundle. -/
  bundle : PrincipalBundleB Γ X
  /-- The chosen point of the total space for each marked point. -/
  point : ι → bundle.TotalSpace
  /-- The chosen point lies in the fibre over the marked point. -/
  proj_point : ∀ i, bundle.proj (point i) = y i

namespace BasedBundle

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] {ι : Type w} {y : ι → X}

/-- A morphism of based bundles: a map of bundles over the base which carries the chosen points
of the first bundle to the chosen points of the second.

See more: freed-quinn-finite-gauge-group p.14 -/
@[ext]
structure Hom (Q Q' : BasedBundle Γ y) where
  /-- The map of bundles over the base. -/
  hom : Q.bundle ⟶ Q'.bundle
  /-- The map carries chosen points to chosen points. -/
  map_point : ∀ i, PrincipalBundleB.Hom.toFun hom (Q.point i) = Q'.point i

/-- The category `C'` of based `Γ`-bundles over a space `X` with marked points `y i`.  An object
is a principal `Γ`-bundle over `X` together with a chosen point of its total space in the fibre
over each marked point.  A morphism is a map of bundles over `X` which carries the chosen points
of the first bundle to the chosen points of the second.  Composition and identities are those of
maps of bundles.

See more: freed-quinn-finite-gauge-group p.14
Convention: the base is any space with any family of marked points, where the source has a compact oriented surface, marked by the images of the base point of the circle under the parametrisations of its boundary components; bundles and their maps are topological, as in `FiniteGauge.PrincipalBundleB` and `FiniteGauge.PrincipalBundleB.Hom`, and the structure group is any group with the discrete topology. -/
instance category : Category (BasedBundle Γ y) where
  Hom := Hom
  id Q := ⟨𝟙 Q.bundle, fun _ => rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, fun i =>
    (congrArg (PrincipalBundleB.Hom.toFun g.hom) (f.map_point i)).trans (g.map_point i)⟩

end BasedBundle

end FiniteGauge
