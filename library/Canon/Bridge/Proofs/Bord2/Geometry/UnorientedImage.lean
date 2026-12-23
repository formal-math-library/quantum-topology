/-
The images of the structure of the Moore model are canonical in the unoriented bordism bicategory.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.OrientedImage
import Canon.Bridge.Proofs.Bord2.Geometry.UnorientedCanonical
import Canon.Lemmas.Bordism.Unoriented.SymMonCompanions

/-!
# Structure 1-morphisms of points as unoriented companions

For signs of any kind the unoriented slab functor carries structure 1-morphisms of disjoint union
to slabs marked by companions, and the comparisons and structure cells to canonical cells.

## Main definitions

* `Bridge.Bord2.Unsigned.imageMarking`: the markings of the images.

## Main results

* `Bridge.Bord2.Unsigned.isCanonicalImage`: the markings are compatible.
* `Bridge.Bord2.Unsigned.imageTight_eq_endTight`: their tight morphisms are the maps of ends.
-/

open CategoryTheory Bicategory

noncomputable section

namespace Bridge.Bord2.Unsigned

open Canon Canon.Bridge Unoriented Unoriented.BordismB Unoriented.CobBicat MooreBordism
open SymmetricMonoidalBicategoryData

variable {ε : Type} [InvolutiveNeg ε] {a b : BordismPoints ε}

/-- The slab of a structure 1-morphism is marked by the companion of the map of its ends. -/
instance imageMarking : ImageMarking (tensorCompanions 0) (unorientedSlabFunctor (ε := ε)) where
  marked {a b} f _ := @markedSlab ε _ a b f (structuralMarking f)

/-- The tight morphism of the image of a structure 1-morphism is the map of ends of any
marking. -/
theorem imageTight_eq_endTight (f : a ⟶ b) [IsStructural f] [μ : Marking f] :
    imageTight unorientedSlabFunctor (tensorCompanions 0) f = endTight f :=
  unorientedRepTight_congr (Marking.endMap_eqOn (structuralMarking f) μ rfl)

/-- The slab functor carries a graph cell between structure 1-morphisms to a canonical cell. -/
theorem isCanonical_map₂_isGraphCell {f g : a ⟶ b} [IsStructural f] [IsStructural g] (η : f ⟶ g)
    [TwoCell.IsGraphCell η] :
    (tensorCompanions 0).toCompanions.IsCanonical (unorientedSlabFunctor.map₂ η) := by
  let := structuralMarking f
  let := structuralMarking g
  change @Companions.IsCanonical _ _ (companions 0) _ _ (unorientedSlabHom f) (unorientedSlabHom g)
    (markedSlab f)
    (markedSlab g) (squareClass η)
  exact isCanonical_isGraphCell η

/-- The slab functor carries the comparisons and the structure cells of disjoint union to
canonical cells. -/
instance isCanonicalImage :
    IsCanonicalImage (tensorCompanions 0) (unorientedSlabFunctor (ε := ε)) where
  mapId a := by
    let := structuralMarking (𝟙 a)
    change @Companions.IsCanonical _ _ (companions 0) _ _ (unorientedSlabHom (𝟙 a))
      (𝟙 (unorientedPoints a)) (markedSlab (𝟙 a))
      (Companions.markedId (companions 0) (unorientedPoints a))
      (mapCyl (f := unorientedSlabHom (𝟙 a)) (g := 𝟙 (unorientedPoints a))
        (unorientedIdDiffeo a)).hom
    exact @isCanonical_of_isDiffeoCell _ _ _ _ (markedSlab (𝟙 a)) (Companions.markedId _ _)
      (isDiffeoCell_markedSlab _) (isDiffeoCell_iso_id _) _ (isDiffeoCell_mapCyl _)
  mapComp f g _ _ := by
    let := structuralMarking (f ≫ g)
    let := structuralMarking f
    let := structuralMarking g
    change @Companions.IsCanonical _ _ (companions 0) _ _ (unorientedSlabHom (f ≫ g))
      (unorientedSlabHom f ≫ unorientedSlabHom g) (markedSlab (f ≫ g))
      (Companions.markedComp (companions 0) (unorientedSlabHom f) (unorientedSlabHom g))
      (mapCyl (f := unorientedSlabHom (f ≫ g)) (g := unorientedSlabHom f ≫ unorientedSlabHom g)
        (unorientedCompDiffeo f g)).hom
    exact @isCanonical_of_isDiffeoCell _ _ _ _ (markedSlab (f ≫ g)) (Companions.markedComp _ _ _)
      (isDiffeoCell_markedSlab _) (isDiffeoCell_iso_comp _ _) _ (isDiffeoCell_mapCyl _)
  associatorUnit a b c := isCanonical_map₂_isGraphCell _
  pentagonator a b c d := isCanonical_map₂_isGraphCell _
  middleUnit a b := isCanonical_map₂_isGraphCell _
  hexagonatorForward a b c := isCanonical_map₂_isGraphCell _
  hexagonatorReverse a b c := isCanonical_map₂_isGraphCell _
  syllepsis a b := isCanonical_map₂_isGraphCell _

end Bridge.Bord2.Unsigned
