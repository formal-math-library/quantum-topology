import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FullyFaithfulTransport
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Restriction
import Canon.InfinityCat.FilteredColimits
import Canon.Lemmas.SSet.UliftUniverse

/-!
# Restriction to the generators of a lifted full part

Let `j : C ⟶ S` be a map from a small infinity-category to a full part of `P`, dense in `P` at the
vertices of `S`, fully faithful and with filtered slices there.  Lifted to any larger universe it
keeps these properties, so restriction along it from the maps preserving small filtered colimits
to all maps into an infinity-category with small filtered colimits is an equivalence as soon as
pointwise extensions preserve them.  For the Ind-category in the presheaves this is the universal
property.

See more: Lurie, *Higher topos theory*, Proposition 5.3.5.10.

## Main result

* `InfinityCat.isEquivalence_restriction_lifted`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite MonoidalClosed Cardinal
open SSet.mapCollage (IsSource inclBase proj)
open InfinityCat.KanExtensions (IsExtendedAt comma)

universe w v u

noncomputable section

namespace InfinityCat

variable {C S P : SSet.{u}} [SSet.Quasicategory C] [SSet.Quasicategory S] [SSet.Quasicategory P]

/-- **Restriction to the generators.**  Along the lift of a fully faithful dense map to a full
part with filtered slices, restriction from the maps preserving small filtered colimits is an
equivalence, as soon as pointwise extensions preserve these colimits. -/
theorem isEquivalence_restriction_lifted [∀ n, Small.{w} (C.obj n)]
    (hP : HasSmallSimplices.{w} P) (j : C ⟶ S) {i : S ⟶ P} (hi : SSet.IsFullInclusion i)
    (hff : IsFullyFaithful (j ≫ i))
    (hdense : ∀ x : S _⦋0⦌,
      IsExtendedAt (IsSource (j ≫ i)) (proj (j ≫ i)) ((inclBase (j ≫ i)).app _ (i.app _ x)))
    (hfil : ∀ x : S _⦋0⦌, SSet.IsCardinalFiltered.{w} ℵ₀ (comma (j ≫ i) (i.app _ x)))
    {D : SSet.{max u v}} [SSet.Quasicategory D] (hD : HasFilteredColimits.{w} D)
    (hext : ∀ K : SSet.mapCollage (SSet.uliftFunctor.{v, u}.map j) ⟶ D,
      (∀ d, IsExtendedAt (IsSource (SSet.uliftFunctor.{v, u}.map j)) K
        ((inclBase (SSet.uliftFunctor.{v, u}.map j)).app _ d)) →
        PreservesFilteredColimits.{w} (inclBase (SSet.uliftFunctor.{v, u}.map j) ≫ K)) :
    IsEquivalence ((filteredColimitFunctors.{w} (SSet.uliftFunctor.{v, u}.obj S) D).ι ≫
      (pre (SSet.uliftFunctor.{v, u}.map j)).app D) := by
  have : ∀ n, Small.{w} ((SSet.uliftFunctor.{v, u}.obj C).obj n) := fun n ↦
    (SSet.Ulift.small_obj_iff C n).2 inferInstance
  refine isEquivalence_restriction_preservesFilteredColimits _
    ((hP.of_fullInclusion hi).ulift) (isFullyFaithful_ulift
      (isFullyFaithful_of_fullInclusion hi hff)) (fun ⟨x⟩ ↦ ?_) (fun ⟨x⟩ ↦ ?_) hD hext
  · exact (isCardinalFiltered_ulift_iff (uliftCommaIso.{v} j x) ℵ₀).2
      ((hfil x).of_iso (@asIso _ _ _ _ _ (isIso_commaMapTarget j hi x)).symm)
  · exact isExtendedAt_proj_ulift j (isExtendedAt_proj_of_fullInclusion j hi (hdense x))

end InfinityCat
