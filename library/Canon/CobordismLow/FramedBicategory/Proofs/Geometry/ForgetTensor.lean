import Canon.CobordismLow.Framed.TensorFunctor
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetBicategory

/-!
# Disjoint union under the forgetful map

The cell which commutes disjoint union with composition, made by lengthening the summands, lies
over the cell made in the same way for the oriented bordisms.

## Main results

* `CobordismLow.FramedTwoCell.Underlies.compDisjUnionIso`: the interchange of disjoint union and
  composition lies over that of the oriented bordisms.
-/

open CategoryTheory Bicategory

noncomputable section

namespace CobordismLow

variable {X Y Z X₂ Y₂ Z₂ : FramedPoints} {X' Y' Z' X₂' Y₂' Z₂' : Canon.BordismPoints ℤˣ}

namespace FramedTwoCell.Underlies

/-- The interchange of disjoint union and composition at lengthened bordisms lies over the same
cell. -/
theorem lengthenedIso {f f₁ : X ⟶ Y} {g g₁ : Y ⟶ Z} {f' f₁' : X₂ ⟶ Y₂} {g' g₁' : Y₂ ⟶ Z₂}
    {F F₁ : X' ⟶ Y'} {G G₁ : Y' ⟶ Z'} {F' F₁' : X₂' ⟶ Y₂'} {G' G₁' : Y₂' ⟶ Z₂'}
    {p : f ≅ f₁} {p' : f' ≅ f₁'} {q : g ≅ g₁} {q' : g' ≅ g₁'}
    {P : F ≅ F₁} {P' : F' ≅ F₁'} {Q : G ≅ G₁} {Q' : G' ≅ G₁'}
    (h : FramedBordism.length f₁ = FramedBordism.length f₁')
    (H : Canon.MooreBordism.length F₁ = Canon.MooreBordism.length F₁')
    (hp : Underlies p.hom P.hom) (hp' : Underlies p'.hom P'.hom) (hq : Underlies q.hom Q.hom)
    (hq' : Underlies q'.hom Q'.hom) :
    Underlies (FramedPoints.lengthenedIso p p' q q' h).hom
      (Canon.BordismPoints.lengthenedIso P P' Q Q' H).hom := by
  have hsum : Underlies (FramedPoints.horizIso (FramedPoints.sumIso p p')
      (FramedPoints.sumIso q q')).hom
      (whiskerRightIso (Canon.BordismPoints.sumIso P P') (Canon.BordismPoints.sumHom G G') ≪≫
        whiskerLeftIso (Canon.BordismPoints.sumHom F₁ F₁')
          (Canon.BordismPoints.sumIso Q Q')).hom :=
    ((hp.disjUnion hp').whiskerRight (hq.source.disjUnion hq'.source)).comp
      (whiskerLeft (hp.target.disjUnion hp'.target) (hq.disjUnion hq'))
  have hpq := ((hp.whiskerRight hq.source).comp (whiskerLeft hp.target hq)).disjUnion
    ((hp'.whiskerRight hq'.source).comp (whiskerLeft hp'.target hq'))
  exact hpq.comp (.comp (eqToHom (FramedPoints.disjUnion_comp_eq f₁ f₁' g₁ g₁' h).symm
    (Canon.BordismPoints.disjUnion_comp_eq F₁ F₁' G₁ G₁' H).symm hpq.target) hsum.inv)

/-- The interchange of disjoint union and composition lies over that of the oriented bordisms. -/
theorem compDisjUnionIso {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X₂ ⟶ Y₂} {g' : Y₂ ⟶ Z₂}
    {F : X' ⟶ Y'} {G : Y' ⟶ Z'} {F' : X₂' ⟶ Y₂'} {G' : Y₂' ⟶ Z₂'}
    (hf : FramedBordism.Underlies f F) (hf' : FramedBordism.Underlies f' F')
    (hg : FramedBordism.Underlies g G) (hg' : FramedBordism.Underlies g' G') :
    Underlies (FramedPoints.compDisjUnionIso f f' g g').hom
      (Canon.BordismPoints.compDisjUnionIso F F' G G').hom :=
  lengthenedIso (FramedPoints.length_pad f f') (Canon.BordismPoints.length_pad F F')
    (shapeIso (M := f) (A := F) (N := FramedPoints.padFst f f')
      (B := Canon.BordismPoints.padFst F F')
      rfl rfl hf
      ⟨hf.source, hf.target, congr_arg₂ max hf.length_eq hf'.length_eq, hf.cylinder_eq⟩)
    (shapeIso (M := f') (A := F') (N := FramedPoints.padSnd f f')
      (B := Canon.BordismPoints.padSnd F F')
      rfl rfl hf'
      ⟨hf'.source, hf'.target, congr_arg₂ max hf.length_eq hf'.length_eq, hf'.cylinder_eq⟩)
    (shapeIso (M := g) (A := G) (N := FramedPoints.padFst g g')
      (B := Canon.BordismPoints.padFst G G')
      rfl rfl hg
      ⟨hg.source, hg.target, congr_arg₂ max hg.length_eq hg'.length_eq, hg.cylinder_eq⟩)
    (shapeIso (M := g') (A := G') (N := FramedPoints.padSnd g g')
      (B := Canon.BordismPoints.padSnd G G')
      rfl rfl hg'
      ⟨hg'.source, hg'.target, congr_arg₂ max hg.length_eq hg'.length_eq, hg'.cylinder_eq⟩)

end FramedTwoCell.Underlies

end CobordismLow
