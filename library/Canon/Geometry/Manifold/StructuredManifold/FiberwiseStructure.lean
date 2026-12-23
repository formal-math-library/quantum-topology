import Canon.Geometry.Manifold.StructuredManifold.FamilySite
import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal

/-!
# Fiberwise geometric structures

The category `Struct_d` of simplicial presheaves on the site `FEmb_d` of a site of structured
manifolds, with the three classes of maps of the left Bousfield localization of its injective
model structure at the augmented Čech nerves of the covering families.

## Main definitions

* `Manifold.StructuredSite.FiberwiseStructure`: the simplicial presheaves on `FEmb_d`
* `Manifold.StructuredSite.fiberwiseModelStructure`: the cofibrations, the weak equivalences and
  the fibrations of `Struct_d`
-/

open CategoryTheory

noncomputable section

namespace Manifold

namespace StructuredSite

variable (S : StructuredSite) (d : ℕ)

/-- A fiberwise `d`-dimensional geometric structure: a contravariant functor from the site
`FEmb_d` to simplicial sets. These are the objects of `Struct_d`, whose morphisms are the natural
transformations. -/
abbrev FiberwiseStructure : Type 1 :=
  (S.FEmb d)ᵒᵖ ⥤ SSet.{0}

/-- The augmentations from the Čech nerve of a covering family of `FEmb_d` to the presheaf
represented by the covered object. -/
def cechMaps : MorphismProperty (S.FiberwiseStructure d) :=
  MorphismProperty.ofHoms fun c : Σ X : S.FEmb d, {R // R ∈ (FEmb.precoverage S d).coverings X} =>
    Presheaf.cechNerveAugmentation fun i : c.2.1.uncurry => i.1.2

/-- The model structure of `Struct_d`, as the triple of its cofibrations, its weak equivalences
and its fibrations: the localization of the injective one at the Čech nerves of all covering
families. The cofibrations are the objectwise monomorphisms; the weak equivalences are the maps
inverted by mapping into every injectively fibrant structure that is local for the Čech nerves;
the fibrations lift against the cofibrations that are weak equivalences.

See more: grady-pavlov-extended-field-theories-local p.22
See more: grady-pavlov-geometric-cobordism-hypothesis p.14

Convention: the structure is given by the three classes, which determine it; that they satisfy
the axioms of a model category is the existence theorem for localizations and is not part of the
definition. Mapping spaces are the simplicial homs. -/
def fiberwiseModelStructure :
    MorphismProperty (S.FiberwiseStructure d) × MorphismProperty (S.FiberwiseStructure d) ×
      MorphismProperty (S.FiberwiseStructure d) :=
  (SimplicialPresheaf.injectiveCofibrations _,
    SimplicialPresheaf.localWeakEquivalences (S.cechMaps d),
    SimplicialPresheaf.localFibrations (S.cechMaps d))

end StructuredSite

end Manifold

end
