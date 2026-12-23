import Canon.HigherFusion.Condensation.Proofs.Presheaves.EnrichmentLocality
import Canon.HigherFusion.Condensation.Proofs.Restriction.MorphismMaps

/-!
# Composition before, tested by inner diagrams

The identification of maps into the morphisms over a base with maps over the base into powers is
natural in the source of the morphisms: it turns composition before with a morphism over the base
into restriction along it.

## Main results

* `HigherFusion.Condensation.mapsAlongPowerIso_precompSource`
* `HigherFusion.Condensation.isWeakEquivalence_postcomp_precomp_iff`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits

attribute [local instance] Functor.functorCategoryMonoidalClosed

universe u

namespace HigherFusion.Condensation

open Canon Canon.MultiSimplicialSpace

/-- Exchanging the sources turns restriction of exponentials into restriction. -/
theorem swapExp_pre {J : Type} [SmallCategory J] {X X' Y Z : J ⥤ SSet.{u}} (η : X ⟶ X') :
    mapSpace.postcomp Y ((MonoidalClosed.pre η).app Z) ≫ (swapExp X Y Z).hom =
      (swapExp X' Y Z).hom ≫ mapSpace.precomp η (diagramExp Y Z) := by
  have h : mapSpace.precomp (η ▷ Y) Z ≫ mapSpace.precomp (β_ Y X).hom Z =
      mapSpace.precomp (β_ Y X').hom Z ≫ mapSpace.precomp (Y ◁ η) Z := by
    rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp,
      BraidedCategory.braiding_naturality_right]
  simp only [swapExp, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, mapSpace.diagramExpIso_postcomp, Category.assoc, reassoc_of% h]
  have e : (mapSpace.diagramExpIso Y X' Z).inv ≫ mapSpace.precomp η (diagramExp Y Z) =
      mapSpace.precomp (Y ◁ η) Z ≫ (mapSpace.diagramExpIso Y X Z).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, mapSpace.diagramExpIso_precomp]
  simp only [Category.assoc, e]

variable {n : ℕ}

/-- The identification of maps into rows with maps into powers is natural in the source. -/
theorem rowMapSpaceIso_pre (A : MultiSimplicialSpace.{u} n)
    {W W' : MultiSimplicialSpace.{u} (n + 1)} (η : W ⟶ W')
    (Z : MultiSimplicialSpace.{u} (n + 1)) :
    mapSpace.postcomp A ((rowSlice n).map ((MonoidalClosed.pre η).app Z)) ≫
        (rowMapSpaceIso W A Z).hom =
      (rowMapSpaceIso W' A Z).hom ≫
        mapSpace.precomp η (diagramExp ((innerConst n).obj A) Z) := by
  simp only [rowMapSpaceIso, Iso.trans_hom]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (mapSpace.postcomp_adjointIso (rowAdjunction n) A ((MonoidalClosed.pre η).app Z))).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (swapExp_pre η)).trans
    (Category.assoc _ _ _).symm)

variable {B : MultiSimplicialSpace.{u} (n + 1)} {x x' : Over B} (η : x ⟶ x') (y : Over B)
  (A : MultiSimplicialSpace.{u} n)

/-- The rows are natural in the source. -/
theorem precomp_mapsAlongToRow :
    mapsAlongLevels.precomp η y ≫ mapsAlongToRow x y =
      mapsAlongToRow x' y ≫ (rowSlice n).map ((MonoidalClosed.pre η.left).app y.left) := by
  refine NatTrans.ext (funext fun k => ?_)
  let j := op ((zeroFirst n).obj k.unop)
  have h : (mapsAlongLevels.precomp η y).app k ≫ mapsAlongForget x y k =
      mapsAlongForget x' y k ≫ mapSpace.precomp (η.left ▷ mapSpace.uliftCorep j) y.left := by
    refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun f => ?_
    refine NatTrans.ext (funext fun i => SSet.hom_ext fun m => ?_)
    ext z
    rfl
  have h' : mapSpace.precomp (η.left ▷ mapSpace.uliftCorep j) y.left ≫
      (rowIso x.left y.left k).hom =
      (rowIso x'.left y.left k).hom ≫ ((MonoidalClosed.pre η.left).app y.left).app j := by
    simp only [rowIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [← mapSpace.postcomp_evalUliftCorep,
      ← cancel_epi (mapSpace.diagramExpIso x'.left _ y.left).hom, Iso.hom_inv_id_assoc,
      ← reassoc_of% mapSpace.diagramExpIso_postcomp, Iso.hom_inv_id_assoc]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans (Category.assoc _ _ _).symm)))

/-- The identification turns composition before with a morphism over the base into restriction
along it. -/
theorem mapsAlongPowerIso_precompSource :
    mapSpace.postcomp A (mapsAlongLevels.precomp η y) ≫ (mapsAlongPowerIso x y A).hom =
      (mapsAlongPowerIso x' y A).hom ≫
        restrictOver (powerProj y.hom A) η.left (Over.w η) := by
  refine (isPullback_mapsOver_power x y A).hom_ext ?_
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h : ∀ z : Over B, (mapsAlongPowerIso z y A).hom ≫
      mapsOver.forget (powerProj y.hom A) z.hom ≫ mapSpace.postcomp z.left (pullback.fst _ _) =
      mapsAlongToPower z y A := fun z =>
    (isPullback_mapsAlongToPower z y A).isoIsPullback_hom_fst _ _
      (isPullback_mapsOver_power z y A)
  rw [Category.assoc, Category.assoc, h x, restrictOver_forget_assoc]
  erw [← postcomp_precomp]
  rw [← Category.assoc (mapsOver.forget _ _), ← Category.assoc, h x', mapsAlongToPower,
    mapsAlongToPower]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((mapSpace.postcomp_comp _ _ _).symm.trans ((congrArg (mapSpace.postcomp A)
      (precomp_mapsAlongToRow η y)).trans (mapSpace.postcomp_comp _ _ _)))).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (rowMapSpaceIso_pre A η.left y.left)).trans (Category.assoc _ _ _).symm)

/-- Composition before with a morphism over the base is a weak equivalence on the maps out of an
inner diagram exactly when restriction into the power by it is one. -/
theorem isWeakEquivalence_postcomp_precomp_iff :
    IsWeakEquivalence (mapSpace.postcomp A (mapsAlongLevels.precomp η y)) ↔
      IsWeakEquivalence (restrictOver (powerProj y.hom A) η.left (Over.w η)) := by
  rw [← IsWeakEquivalence.comp_iff_left
    (IsWeakEquivalence.of_isIso (mapsAlongPowerIso x y A).hom),
    mapsAlongPowerIso_precompSource, IsWeakEquivalence.comp_iff_right
      (IsWeakEquivalence.of_isIso _)]

end HigherFusion.Condensation
