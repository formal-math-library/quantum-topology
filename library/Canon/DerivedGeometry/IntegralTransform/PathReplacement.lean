import Canon.DerivedGeometry.PrestackFibreProduct

/-!
# Path replacements of maps of prestacks

A map `g : U ⟶ V` of prestacks factors through its path replacement, whose points are the points
of `U` with a path into `V` that ends at their image: the constant paths include `U`, and the
start of the path projects to `V`.

## Main definitions

* `DerivedGeometry.Prestack.pathReplacement g`, with `pathReplacement.proj` to `V` and
  `pathReplacement.incl` from `U`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {U V : Prestack k}

/-- The *path replacement* of a map `g : U ⟶ V`: a point is a point of `V`, a point of `U` and a
path from the first to the image of the second. It factors `g` as an equivalence
(`ComplementaryLemmas.DerivedArtin.isEquivalence_incl`) followed by a left fibration
(`DerivedGeometry.Prestack.pathReplacement.leftFibrations_points`), and the composite is `g`
(`DerivedGeometry.Prestack.pathReplacement.incl_proj`).

See more: standard notion (Lurie, Higher Topos Theory, A.2.4; factorisation through a path object) -/
noncomputable abbrev pathReplacement (g : U ⟶ V) : Prestack k :=
  fibreProduct (𝟙 V) g

/-- The map of the path replacement to `V`, which takes the start of the path. It is a left
fibration on points (`DerivedGeometry.Prestack.pathReplacement.leftFibrations_points`). A left
fibration to `V` is equivalent to it over `V` exactly when `g` is an equivalence followed by that
fibration (`DerivedGeometry.Prestack.pathReplacement.exists_isEquivalence_iff`).

See more: standard notion (Lurie, Higher Topos Theory, A.2.4; factorisation through a path object) -/
noncomputable def pathReplacement.proj (g : U ⟶ V) : pathReplacement g ⟶ V :=
  fibreProduct.fst _ _

/-- The map of `U` into the path replacement of `g` by constant paths. It is an equivalence on
points (`ComplementaryLemmas.DerivedArtin.isEquivalence_incl`), and followed by the projection to `V` it is
`g` (`DerivedGeometry.Prestack.pathReplacement.incl_proj`).

See more: standard notion (Lurie, Higher Topos Theory, A.2.4; factorisation through a path object) -/
noncomputable def pathReplacement.incl (g : U ⟶ V) : U ⟶ pathReplacement g :=
  ObjectProperty.homMk (InfinityCat.pathFibreProduct.lift g.hom (𝟙 U.obj)
    ((Category.comp_id g.hom).trans (Category.id_comp g.hom).symm))

end DerivedGeometry.Prestack
