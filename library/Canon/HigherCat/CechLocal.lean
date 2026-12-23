import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.Geometry.Manifold.StructuredManifold.Site
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Čech-local weak equivalences of presheaves with an action on cartesian spaces

The Čech-local model structure on simplicial presheaves on cartesian spaces is the left Bousfield
localisation of the injective one at the augmentations of the Čech nerves of good open covers.
For presheaves with values in simplicial sets with an action of a simplicial monoid, the weak
equivalences are detected on the underlying simplicial presheaves.

## Main definitions

* `CartesianSpace.cechWeakEquivalences G`: these weak equivalences.
-/

open CategoryTheory MonoidalCategory Opposite

noncomputable section

namespace CartesianSpace

/-- The Čech-local weak equivalences of presheaves on cartesian spaces with values in simplicial
sets with an action of a simplicial monoid `G`: the maps whose underlying maps of simplicial
presheaves induce weak equivalences of the mapping spaces into every injectively fibrant
presheaf that sees the augmentation of the Čech nerve of every good open cover as a weak
equivalence.

See more: standard textbooks
Convention: the Čech-local structure is the left Bousfield localisation of the injective one at the augmentations of the Čech nerves of the good open covers; its weak equivalences are detected by forgetting the action. -/
def cechWeakEquivalences (G : SSet.{0}) [MonObj G] :
    MorphismProperty (CartesianSpaceᵒᵖ ⥤ Mod SSet.{0} G) :=
  (SimplicialPresheaf.localWeakEquivalences (MorphismProperty.ofHoms
    fun p : Σ V : CartesianSpace, {S // S ∈ goodOpenCover.coverings V} =>
      Presheaf.cechNerveAugmentation fun i : p.2.1.uncurry => i.1.2)).inverseImage
    ((Functor.whiskeringRight CartesianSpaceᵒᵖ (Mod SSet.{0} G) SSet.{0}).obj (Mod.forget G))

end CartesianSpace
