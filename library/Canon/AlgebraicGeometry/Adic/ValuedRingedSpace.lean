import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Geometry.RingedSpace.SheafedSpace
import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
import Mathlib.Topology.Category.TopCommRingCat

/-!
# The category `(V)` of valued topologically ringed spaces

Adic spaces of arbitrary Huber pairs live in a category of topologically ringed spaces whose
stalks carry valuations, with no base field and no condition on the stalks beyond the valuation.

## Main definitions

* `AlgebraicGeometry.ValuedRingedSpace`: the objects, with their category structure.
* `AlgebraicGeometry.ValuedRingedSpace.Hom`: the morphisms.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- An object of `(V)`: a space `X` with a sheaf `𝒪_X` of topological rings and, for each `x`, an
equivalence class of valuations `|·(x)|` on the stalk `𝒪_{X,x}`, continuous in that for
`x ∈ U` and `b ∈ 𝒪_X(U)` the set `{a ∈ 𝒪_X(U) | |a(x)| < |b(x)|}` is open.

See more: scholze-weinstein-berkeley p.30
Convention: a class of valuations is the relation `|a| ≤ |b|` it induces; it is continuous when, for every open `U ∋ x` and `b ∈ 𝒪_X(U)`, the set of sections `a` over `U` with `|a(x)| < |b(x)|` is open. -/
structure ValuedRingedSpace extends SheafedSpace.{u + 1, u, u} TopCommRingCat.{u} where
  /-- The valuation `|·(x)|` on the stalk `𝒪_{X,x}`. -/
  valuation (x : carrier) :
    ValuativeRel
      (TopCat.Presheaf.stalk (C := CommRingCat) (presheaf ⋙ forget₂ TopCommRingCat CommRingCat) x)
  /-- `{a ∈ 𝒪_X(U) | |a(x)| < |b(x)|}` is open. -/
  isOpen_vlt (x : carrier) (U : Opens carrier) (hx : x ∈ U) (b : presheaf.obj (op U)) :
    IsOpen {a : presheaf.obj (op U) | ¬ (valuation x).vle
      (TopCat.Presheaf.germ (presheaf ⋙ forget₂ TopCommRingCat CommRingCat) U x hx b)
      (TopCat.Presheaf.germ (presheaf ⋙ forget₂ TopCommRingCat CommRingCat) U x hx a)}

namespace ValuedRingedSpace

/-- A morphism of `(V)`: a map of topologically ringed spaces `f : X → Y` (continuous on sections)
such that `|f^♯a(x)| ≤ |f^♯b(x)| ↔ |a(f x)| ≤ |b(f x)|` for all germs `a, b` at `f x`.

See more: scholze-weinstein-berkeley p.30
Convention: the square of value groups commutes up to equivalence exactly when the valuation at `x` pulled back along the stalk map induces the relation of the valuation at `f x`; this is required on germs of sections, which make up the stalk. -/
@[ext]
structure Hom (X Y : ValuedRingedSpace.{u}) where
  /-- The underlying map of topologically ringed spaces. -/
  hom : X.toPresheafedSpace ⟶ Y.toPresheafedSpace
  /-- The valuations match on germs. -/
  vle_germ_iff (x : X.carrier) (V : Opens Y.carrier) (hx : hom.base x ∈ V)
    (a b : Y.presheaf.obj (op V)) :
    (X.valuation x).vle
      (TopCat.Presheaf.germ (X.presheaf ⋙ forget₂ _ CommRingCat) _ x hx (hom.c.app (op V) a))
      (TopCat.Presheaf.germ (X.presheaf ⋙ forget₂ _ CommRingCat) _ x hx (hom.c.app (op V) b)) ↔
    (Y.valuation (hom.base x)).vle
      (TopCat.Presheaf.germ (Y.presheaf ⋙ forget₂ _ CommRingCat) V _ hx a)
      (TopCat.Presheaf.germ (Y.presheaf ⋙ forget₂ _ CommRingCat) V _ hx b)

instance : Category ValuedRingedSpace.{u} where
  Hom := Hom
  id X := ⟨𝟙 X.toPresheafedSpace, fun _ _ _ _ _ => Iff.rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, fun x V hx a b =>
    (f.vle_germ_iff x ((Opens.map g.hom.base).obj V) hx _ _).trans (g.vle_germ_iff _ V hx a b)⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

end ValuedRingedSpace

end AlgebraicGeometry
