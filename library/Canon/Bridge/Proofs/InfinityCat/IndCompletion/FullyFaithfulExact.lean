import Canon.Bridge.Proofs.InfinityCat.IndCompletion.MapSpaceColimit
import Canon.InfinityCat.FilteredColimits
import Canon.InfinityCat.FilteredExtension
import Canon.Lemmas.InfinityCat.ComparisonMap
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.FullyFaithfulMapSpaces
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.Stable.UniversalOfHomotopyBijective
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Full faithfulness of exact functors from the homotopy categories

Let `G` be a functor of stable infinity-categories that preserves small colimits.  If, in the
homotopy categories, it is bijective on the morphisms out of an object to every object, it is a
homotopy equivalence on the mapping spaces out of that object.  So `G` is fully faithful as soon
as it is bijective in this sense out of objects that generate its source under small filtered
colimits; no compactness of their images is needed.

See more: Lurie, *Higher topos theory*, Proposition 5.3.5.11; Lurie, *Higher algebra*,
Section 1.4.

## Main results

* `InfinityCat.isHomotopyEquivalence_mapSpaceMap_of_bijective_map`: one source.
* `InfinityCat.isFullyFaithful_of_bijective_map_of_generates`: the criterion.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet hiding Homotopy
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] (hD : IsStableCategory D)
  (hC : IsStableCategory C) {G : D ⟶ C} (hG : SSet.PreservesSmallColimits.{w} G)
  (hsmall : ∀ n, Small.{w} ((Λ[2, 0] : SSet.{u}).obj n))

include hD hC hG hsmall in
/-- **Mapping spaces from the homotopy category**: an exact functor that is bijective on the
homotopy classes of maps from `x` to every object is a homotopy equivalence on the mapping spaces
out of `x`. -/
theorem isHomotopyEquivalence_mapSpaceMap_of_bijective_map {x : D _⦋0⦌}
    (h : ∀ y : D _⦋0⦌, Function.Bijective ((mapHomotopyCategory ((truncation 2).map G)).map :
      (HomotopyCategory.mk (V := (truncation 2).obj D) x ⟶ HomotopyCategory.mk y) → _))
    (y : D _⦋0⦌) : InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap G x y) := by
  refine IsUniversalArrow.isHomotopyEquivalence ?_ (isComparisonMap_id_mapSpaceMap G x y)
  refine underObjects.isUniversalArrow_of_isStronglyInitial
    (isStronglyInitial_underObjects_of_homMk hD hC G
      (fun z hz => isZeroVertex_app_of_preservesSmallColimits hG hC.exists_zero hz)
      (fun w hw => isPushoutSquare_comp_of_preserves
        ((preservesSmallColimits_iff _).1 hG _ hsmall) hw)
      (Edge.id _) (fun z δ => ?_) (fun f hf => ?_) (underObjects.base_ofEdge _) ?_)
  · obtain ⟨m, hm⟩ := (h z).2 (HomotopyCategory.homMk δ.toTruncated)
    obtain ⟨f, rfl⟩ := TwoCells.exists_homMk_eq m
    exact ⟨f, ((congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans
      (Category.id_comp _)).trans ((Truncated.mapHomotopyCategory_homMk _ _).symm.trans hm)⟩
  · have h₁ : HomotopyCategory.homMk f.toTruncated = 𝟙 _ := (h x).1 <|
      (Truncated.mapHomotopyCategory_homMk _ _).trans
        ((((congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans
          (Category.id_comp _)).symm.trans hf).trans
            ((HomotopyCategory.homMk_id _).trans ((mapHomotopyCategory ((truncation 2).map G)).map_id (HomotopyCategory.mk x)).symm))
    rw [h₁]
    infer_instance
  · rw [SSet.yonedaEquiv_symm_zero, underObjects.homotopy_const_ofEdge, lift_snd_assoc,
      Category.id_comp]

include hD hC hG hsmall in
/-- **An exact functor is fully faithful as soon as it is bijective on the homotopy classes of
maps out of generators** under small filtered colimits. -/
theorem isFullyFaithful_of_bijective_map_of_generates {S : Set (D _⦋0⦌)}
    (hS : GeneratesUnderFilteredColimits.{w} S)
    (h : ∀ s ∈ S, ∀ y : D _⦋0⦌,
      Function.Bijective ((mapHomotopyCategory ((truncation 2).map G)).map :
        (HomotopyCategory.mk (V := (truncation 2).obj D) s ⟶ HomotopyCategory.mk y) → _)) :
    IsFullyFaithful G := isFullyFaithful_iff.2 fun x y =>
  hS (fun x => InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap G x y))
    (fun s hs => isHomotopyEquivalence_mapSpaceMap_of_bijective_map hD hC hG hsmall (h s hs) y)
    (fun K hKs p c _ hc hk => isHomotopyEquivalence_mapSpaceMap_coconeApex G hc
      (hG K hKs p c hc) y hk) x

end InfinityCat
