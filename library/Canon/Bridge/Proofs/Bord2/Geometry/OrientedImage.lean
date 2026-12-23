/-
The images of the structure of the Moore model are canonical in the bordism bicategory.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.Canonical
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Companions.Comparison
import Canon.Lemmas.Bordism.Oriented.SymmetricCompanions
import Canon.Other.Proofs.TQFT.Extended.SymmetricMonoidal

/-!
# Structure 1-morphisms of signed points as companions

The structure 1-morphisms of disjoint union of signed points are marked Moore bordisms, so their
slabs are marked by companions, and the slab functor carries the comparisons and the structure
cells, which are graph cells, to canonical cells.

## Main definitions

* `Bridge.Bord2.orientedImageMarking`: the markings of the images.

## Main results

* `Bridge.Bord2.orientedIsCanonicalImage`: the markings are compatible.
* `Bridge.Bord2.imageTight_eq_endTight`: their tight morphisms are the maps of ends.
-/

open CategoryTheory Bicategory

noncomputable section

namespace Bridge.Bord2

open Canon Canon.Bridge BordismB Oriented Oriented.CobBicat MooreBordism
open SymmetricMonoidalBicategoryData

section Marking

variable {ε : Type} [InvolutiveNeg ε] {a b : BordismPoints ε}

/-- A structure 1-morphism of disjoint union is a marked Moore bordism. -/
theorem nonempty_marking_of_isStructural (f : a ⟶ b) [h : IsStructural f] :
    Nonempty (Marking f) := by
  induction h with
  | id a => exact ⟨markingId a⟩
  | comp f g _ _ ihf ihg =>
    obtain ⟨μ⟩ := ihf
    obtain ⟨ν⟩ := ihg
    exact ⟨markingComp f g⟩
  | tensor f g _ _ ihf ihg =>
    obtain ⟨μ⟩ := ihf
    obtain ⟨ν⟩ := ihg
    exact ⟨markingDisjUnion f g⟩
  | assoc a b c => exact ⟨BordismPoints.markingAssociator a b c⟩
  | assocInv a b c => exact ⟨BordismPoints.markingAssociatorInv a b c⟩
  | left a => exact ⟨BordismPoints.markingLeftUnitor a⟩
  | right a => exact ⟨BordismPoints.markingRightUnitor a⟩
  | braid a b => exact ⟨BordismPoints.markingBraiding a b⟩

/-- A marking of a structure 1-morphism. -/
@[instance_reducible]
def structuralMarking (f : a ⟶ b) [IsStructural f] : Marking f :=
  (nonempty_marking_of_isStructural f).some

end Marking

variable {a b : BordismPoints ℤˣ}

/-- The slab of a structure 1-morphism is marked by the companion of the map of its ends. -/
instance orientedImageMarking : ImageMarking (tensorCompanions 0) orientedSlabFunctor where
  marked f _ := @markedSlab _ _ f (structuralMarking f)

/-- The tight morphism of the image of a structure 1-morphism is the map of ends of any
marking. -/
theorem imageTight_eq_endTight (f : a ⟶ b) [IsStructural f] [μ : Marking f] :
    imageTight orientedSlabFunctor (tensorCompanions 0) f = endTight f :=
  repTight_congr (Marking.endMap_eqOn (structuralMarking f) μ rfl)

/-- The slab functor carries a graph cell between structure 1-morphisms to a canonical cell. -/
theorem isCanonical_map₂_isGraphCell {f g : a ⟶ b} [IsStructural f] [IsStructural g] (η : f ⟶ g)
    [TwoCell.IsGraphCell η] :
    (tensorCompanions 0).toCompanions.IsCanonical (orientedSlabFunctor.map₂ η) := by
  let := structuralMarking f
  let := structuralMarking g
  change @Companions.IsCanonical _ _ (companions 0) _ _ (slabHom f) (slabHom g) (markedSlab f)
    (markedSlab g) (orientedSquareClass η)
  exact isCanonical_isGraphCell η

/-- The slab functor carries the comparisons and the structure cells of disjoint union to
canonical cells. -/
instance orientedIsCanonicalImage : IsCanonicalImage (tensorCompanions 0) orientedSlabFunctor where
  mapId a := by
    let := structuralMarking (𝟙 a)
    change @Companions.IsCanonical _ _ (companions 0) _ _ (slabHom (𝟙 a))
      (𝟙 (CobBicat.of (orientedPoints a))) (markedSlab (𝟙 a))
      (Companions.markedId (companions 0) (CobBicat.of (orientedPoints a)))
      (mapCyl (f := slabHom (𝟙 a)) (g := 𝟙 (CobBicat.of (orientedPoints a))) (slabIdDiffeo a)).hom
    exact @isCanonical_of_isDiffeoCell _ _ _ _ (markedSlab (𝟙 a)) (Companions.markedId _ _)
      (isDiffeoCell_markedSlab _) (isDiffeoCell_iso_id _) _ (isDiffeoCell_mapCyl _)
  mapComp f g _ _ := by
    let := structuralMarking (f ≫ g)
    let := structuralMarking f
    let := structuralMarking g
    change @Companions.IsCanonical _ _ (companions 0) _ _ (slabHom (f ≫ g))
      (slabHom f ≫ slabHom g) (markedSlab (f ≫ g))
      (Companions.markedComp (companions 0) (slabHom f) (slabHom g))
      (mapCyl (f := slabHom (f ≫ g)) (g := slabHom f ≫ slabHom g) (slabCompDiffeo f g)).hom
    exact @isCanonical_of_isDiffeoCell _ _ _ _ (markedSlab (f ≫ g)) (Companions.markedComp _ _ _)
      (isDiffeoCell_markedSlab _) (isDiffeoCell_iso_comp _ _) _ (isDiffeoCell_mapCyl _)
  associatorUnit a b c := isCanonical_map₂_isGraphCell _
  pentagonator a b c d := isCanonical_map₂_isGraphCell _
  middleUnit a b := isCanonical_map₂_isGraphCell _
  hexagonatorForward a b c := isCanonical_map₂_isGraphCell _
  hexagonatorReverse a b c := isCanonical_map₂_isGraphCell _
  syllepsis a b := isCanonical_map₂_isGraphCell _

end Bridge.Bord2
