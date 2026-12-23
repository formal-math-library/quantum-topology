import Canon.DerivedGeometry.CechPrestack
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SieveTransport
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CechImage
import Canon.Lemmas.InfinityCat.MarkedDescent.LeftFibrationSections

/-!
# The geometric realisation of the Čech nerve of a map of prestacks

The geometric realisation of the Čech nerve of a map `f : X ⟶ Y` of prestacks is the image of `f`:
the points of `Y` with a path to the image of a point of `X`.  So a prestack has descent along the
Čech nerve as soon as it does not see the difference between `Y` and this image.

## Main results

* `SSet.isLocalAlong_of_descends`: locality from descent of sections.
* `DerivedGeometry.cechNerve.isLocalAlong_augmentation`: descent from the image of a map.
-/

universe u

open CategoryTheory Simplicial InfinityCat
open SSet hiding fullSubcomplex
open InfinityCat.LeftLocalization (sub subι)

noncomputable section

namespace SSet

/-- A left fibration is local along a map over the base when its sections descend along it. -/
theorem isLocalAlong_of_descends {B : SSet.{u}} {T T' V : Over B} (hV : leftFibrations V.hom)
    (g : T ⟶ T') (h : MarkedPair.Descends V.hom T'.hom g.left) : IsLocalAlong g V := by
  have key {w : T.left ⟶ B} (hw : g.left ≫ T'.hom = w) :
      InfinityCat.IsEquivalence (mapOver.precomp g.left hw V.hom) := by
    subst hw
    have := hV.kanComplex_mapOver T'.hom
    have := hV.kanComplex_mapOver (g.left ≫ T'.hom)
    exact (isEquivalence_iff_isWeakEquivalence _).2
      ((MarkedPair.descends_iff_isWeakEquivalence_precomp hV _).1 h)
  exact (isLocalAlong_iff_isEquivalence_precomp g V).2 (key _)

end SSet

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {X Y : Prestack k}

/-- **Descent from the image.** A prestack has descent along the Čech nerve of a map as soon as it
does not see the difference between the target and the image. -/
theorem cechNerve.isLocalAlong_augmentation (f : X ⟶ Y) {V : Over (animatedAlgebras k)}
    (hV : leftFibrations V.hom) (h : IsLocalAlong (subι Y.proj (fullSubcomplex Y.points
      (imageVertices (Prestack.Hom.points (Prestack.pathReplacement.proj f))))) V) :
    IsLocalAlong (Prestack.totalPoints.map (cechNerve.augmented f)) V := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  let p := Prestack.Hom.points (Prestack.pathReplacement.proj f)
  let W := fullSubcomplex Y.points (imageVertices p)
  let g : Prestack.totalPoints (cechNerve f) ⟶ sub Y.proj W := Over.homMk
    (Subcomplex.lift (strictCechNerve.augmentation p) (range_augmentation_le p))
    (Over.w (Prestack.totalPoints.map (cechNerve.augmented f)))
  have hg : g ≫ subι Y.proj W = Prestack.totalPoints.map (cechNerve.augmented f) := by
    ext1
    exact Subcomplex.lift_ι _ (range_augmentation_le p)
  rw [← hg]
  exact (isLocalAlong_of_descends hV g (descends_lift_augmentation hV.isCoCartesianFibration
    (Prestack.leftFibrations_pathReplacement_proj f) (W.ι ≫ Y.proj))).comp h

end DerivedGeometry

end
