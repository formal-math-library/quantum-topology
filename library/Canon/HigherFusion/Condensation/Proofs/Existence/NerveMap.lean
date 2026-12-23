import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.HigherFusion.Condensation.Envelope
import Canon.HigherFusion.Condensation.Proofs.Presheaves.NerveHom
import Canon.Lemmas.HigherFusion.Condensation.EnrichedNerveMap

/-!
# Fully faithful maps of nerves

The map of nerves of an enriched functor sends arrows as the functor sends morphisms.  So it is
fully faithful when the functor is a levelwise weak equivalence on the objects of morphisms.

## Main results

* `HigherFusion.Condensation.homToHomSpace_enrichedNerveMap`
* `HigherFusion.Condensation.isFullyFaithful_enrichedNerveMap`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

/-- The comparison maps of commuting squares of diagrams are natural in maps of squares. -/
theorem lift_map_of_square {J : Type*} [Category J]
    {W W' X Y Z X' Y' Z' : J ⥤ SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'}
    {g' : Y' ⟶ Z'} {a : W ⟶ X} {b : W ⟶ Y} {a' : W' ⟶ X'} {b' : W' ⟶ Y'}
    (w : a ≫ f = b ≫ g) (w' : a' ≫ f' = b' ≫ g') (φ : W ⟶ W') (α : X ⟶ X') (β : Y ⟶ Y')
    (γ : Z ⟶ Z') (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') (hα : a ≫ α = φ ≫ a')
    (hβ : b ≫ β = φ ≫ b') :
    hoPullbackFunctor.lift w ≫ hoPullbackFunctor.map α β γ hf hg =
      φ ≫ hoPullbackFunctor.lift w' :=
  NatTrans.ext (funext fun j => (comp_hoPullback_lift_map (NatTrans.congr_app w j)
    (NatTrans.congr_app w' j) (φ.app j) (α.app j) (β.app j) (γ.app j) (NatTrans.congr_app hf j)
    (NatTrans.congr_app hg j) (NatTrans.congr_app hα j).symm (NatTrans.congr_app hβ j).symm).symm)

variable {n : ℕ} {C D : Type u} [EnrichedCategory (NUpleSimplicialSpace.{u} n) C]
  [EnrichedCategory (NUpleSimplicialSpace.{u} n) D]
  (F : EnrichedFunctor (NUpleSimplicialSpace.{u} n) C D)

/-- The map of nerves sends an object of the category to its image. -/
theorem objMap_enrichedNerveMap (x : C) :
    objMap (enrichedNerveMap F) (enrichedNerveObj x) = enrichedNerveObj (F.obj x) :=
  ComposableArrows.ext₀ rfl

/-- The map of nerves sends morphisms, as arrows, to their images. -/
theorem homToHomSpace_enrichedNerveMap (x y : C) :
    homToHomSpace x y ≫ homSpaceMapOfEq (enrichedNerveMap F) (objMap_enrichedNerveMap F x)
        (objMap_enrichedNerveMap F y) =
      F.map x y ≫ homToHomSpace (F.obj x) (F.obj y) := by
  refine lift_map_of_square _ _ _ _ _ _ _ _ ?_ ?_
  · refine NatTrans.ext (funext fun k => SSet.hom_ext fun l =>
      ConcreteCategory.hom_ext _ _ fun f => ?_)
    exact mk₁_comp (levelFunctor F k l) (x := (x : LevelCat C k l)) (y := y) f
  · exact NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- **A functor which is an equivalence on morphisms gives a fully faithful map of nerves.** -/
theorem isFullyFaithful_enrichedNerveMap
    (hC : ∀ (x y : C) k, SSet.KanComplex ((enrichedHom (n := n) x y).obj k))
    (hD : ∀ (x y : D) k, SSet.KanComplex ((enrichedHom (n := n) x y).obj k))
    (hF : ∀ (x y : C) k, IsWeakEquivalence ((F.map x y).app k)) :
    IsFullyFaithful (enrichedNerveMap F) := by
  intro p q
  obtain ⟨x, rfl⟩ := exists_enrichedNerveObj_eq p
  obtain ⟨y, rfl⟩ := exists_enrichedNerveObj_eq q
  refine isDwyerKanEquivalence_of_forall_isWeakEquivalence _
    (kanComplex_homSpace_obj (kanComplex_enrichedNerve_obj hC) _ _)
    (kanComplex_homSpace_obj (kanComplex_enrichedNerve_obj hD) _ _) fun k => ?_
  have h : IsWeakEquivalence ((homSpaceMapOfEq (enrichedNerveMap F) (objMap_enrichedNerveMap F x)
      (objMap_enrichedNerveMap F y)).app k) := by
    refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_homToHomSpace x y k) ?_
    have e := congrArg (fun t => t.app k) (homToHomSpace_enrichedNerveMap F x y)
    exact (congrArg IsWeakEquivalence e).mpr
      ((hF x y k).comp (isWeakEquivalence_homToHomSpace _ _ k))
  have key : ∀ {a b : (enrichedNerve (n := n) D).Obj}
      (ha : objMap (enrichedNerveMap F) (enrichedNerveObj x) = a)
      (hb : objMap (enrichedNerveMap F) (enrichedNerveObj y) = b),
      IsWeakEquivalence ((homSpaceMapOfEq (enrichedNerveMap F) ha hb).app k) →
        IsWeakEquivalence ((homSpaceMap (enrichedNerveMap F) (enrichedNerveObj x)
          (enrichedNerveObj y)).app k) := by
    rintro _ _ rfl rfl h
    rwa [homSpaceMapOfEq_rfl] at h
  exact key _ _ h

end HigherFusion.Condensation
