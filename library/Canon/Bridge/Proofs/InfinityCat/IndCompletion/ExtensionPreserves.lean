import Canon.Bridge.Proofs.InfinityCat.IndCompletion.CompactArrows
import Canon.Bridge.Proofs.InfinityCat.Presheaves.ExtendedColimits
import Canon.InfinityCat.FilteredColimits
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Pointwise extensions from compact values preserve filtered colimits

Let `f : C ⟶ S` be fully faithful with compact values and let `K` be a map out of its collage
given by colimit cocones at the vertices of `S`.  The restriction of `K` to `S` preserves small
filtered colimits: the arrows from a compact object into a filtered diagram are those into its
colimit cocone, and pointwise left extensions preserve such cocones.

See more: Lurie, *Higher topos theory*, Lemma 5.3.5.8.

## Main result

* `InfinityCat.preservesFilteredColimits_inclBase_comp`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Cardinal SSet
open SSet.mapCollage (IsSource inclBase)
open InfinityCat.KanExtensions (IsExtendedAt)

universe w u

noncomputable section

namespace InfinityCat

variable {C S D : SSet.{u}} [SSet.Quasicategory C] [SSet.Quasicategory S] [SSet.Quasicategory D]

/-- The restriction to the base of a map out of the collage of a fully faithful map with compact
values, given by colimit cocones at the vertices of the base, preserves small filtered colimits. -/
theorem preservesFilteredColimits_inclBase_comp {f : C ⟶ S} (hf : IsFullyFaithful f)
    (hc : ∀ x, SSet.IsCardinalCompact.{w} ℵ₀ (f.app _ x)) (K : SSet.mapCollage f ⟶ D)
    (hK : ∀ d, IsExtendedAt (IsSource f) K ((inclBase f).app _ d)) :
    PreservesFilteredColimits.{w} (inclBase f ≫ K) := by
  intro L hL p c hL' hcol
  refine (mapsToColimit_iff_isColimitCocone _ c).2 (isColimitCocone_iff_isColimitCylinder.2 ?_)
  refine SSet.isColimitCylinder_comp_of_pointwise f (inclBase f ≫ K) (ι₁_coconeCylinder c)
    (KanExtensions.isColimitCylinder_cyl_comp_inclBase hf K hK _)
    (fun v ↦ KanExtensions.isColimitCylinder_cyl_comp_inclBase hf K hK _) (fun s ↦ ?_)
  refine isWeakEquivalence_vertexFibreMap_of_isCardinalCompact f hL hL'
    (x := coconeApex c) (isColimitCocone_of_sset hcol) s ?_
  exact hc _

end InfinityCat
