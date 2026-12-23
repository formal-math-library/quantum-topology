import Canon.Lemmas.DefectTQFT.Gray.DualSequenceLaws
import Canon.Lemmas.DefectTQFT.Gray.Presented
import Canon.Lemmas.DefectTQFT.Gray.Slide.Mate

/-!
# Coherence of the duals from the bends and the mate

The laws of daggers, reversals and folds hold for sequences; the equations of the two U-bends and
the mate of the mate give the rest of the coherence of the duals of a presentation.

## Main results

* `DefectTQFT.DualPresentation.isDualCoherent_of`.
-/

open CategoryTheory MonoidalCategory

universe u

namespace DefectTQFT.DualPresentation

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} (P : DualPresentation A)

/-- The duals of a presentation are coherent if both zigzags, the two laws of the coevaluation and
the mate of the mate hold. -/
theorem isDualCoherent_of (hB : P.dualGrayBordisms.toGrayBordisms.IsCoherent)
    (hzd : ∀ {a b : P.dualGrayBordisms.Obj} {f g : P.dualGrayBordisms.Hom₁ a b}
      (X : P.dualGrayBordisms.Hom₂ f g), let B := P.dualGrayBordisms
      ∀ (e : B.comp₂ (B.dagger X) (B.comp₂ X (B.dagger X)) =
          B.comp₂ (B.comp₂ (B.dagger X) X) (B.dagger X))
        (e₀ : B.comp₂ (B.id₂ g) (B.dagger X) = B.dagger X)
        (e₁ : B.comp₂ (B.dagger X) (B.id₂ f) = B.dagger X),
        B.castBall e₀ e₁ (B.vcompBalls (B.hcompBalls (B.coevBall X) (B.idBall (B.dagger X)))
          (B.castBall e rfl (B.hcompBalls (B.idBall (B.dagger X)) (B.evBall X)))) =
            B.idBall (B.dagger X))
    (hz : ∀ {a b : P.dualGrayBordisms.Obj} {f g : P.dualGrayBordisms.Hom₁ a b}
      (X : P.dualGrayBordisms.Hom₂ f g), let B := P.dualGrayBordisms
      ∀ (e : B.comp₂ (B.comp₂ X (B.dagger X)) X = B.comp₂ X (B.comp₂ (B.dagger X) X))
        (e₀ : B.comp₂ X (B.id₂ g) = X) (e₁ : B.comp₂ (B.id₂ f) X = X),
        B.castBall e₀ e₁ (B.vcompBalls (B.hcompBalls (B.idBall X) (B.coevBall X))
          (B.castBall e rfl (B.hcompBalls (B.evBall X) (B.idBall X)))) = B.idBall X)
    (hid : ∀ {a b : P.dualGrayBordisms.Obj} (f : P.dualGrayBordisms.Hom₁ a b),
      let B := P.dualGrayBordisms
      ∀ (e : B.sphere (B.id₂ f) (B.comp₂ (B.dagger (B.id₂ f)) (B.id₂ f)) =
        B.sphere (B.id₂ f) (B.id₂ f)),
        B.coevBall (B.id₂ f) ≫ eqToHom e = B.idBall (B.id₂ f))
    (hcomp : ∀ {a b : P.dualGrayBordisms.Obj} {f g h : P.dualGrayBordisms.Hom₁ a b}
      (X : P.dualGrayBordisms.Hom₂ f g) (Y : P.dualGrayBordisms.Hom₂ g h),
      let B := P.dualGrayBordisms
      ∀ (e : B.comp₂ (B.dagger Y) (B.comp₂ (B.id₂ g) Y) = B.comp₂ (B.dagger Y) Y)
        (e' : B.sphere (B.id₂ h) (B.comp₂ (B.dagger (B.comp₂ X Y)) (B.comp₂ X Y)) =
          B.sphere (B.id₂ h) (B.comp₂ (B.dagger Y) (B.comp₂ (B.comp₂ (B.dagger X) X) Y))),
        B.coevBall (B.comp₂ X Y) ≫ eqToHom e' = B.vcompBalls (B.coevBall Y)
          (B.castBall e rfl (B.insideBalls (B.dagger Y) (B.coevBall X) Y)))
    (hm : ∀ {a b : P.dualGrayBordisms.Obj} {f g : P.dualGrayBordisms.Hom₁ a b}
      (X Y : P.dualGrayBordisms.Hom₂ f g), let B := P.dualGrayBordisms
      ∀ e : B.sphere X Y = B.sphere (B.dagger (B.dagger X)) (B.dagger (B.dagger Y)),
        B.mate hB X Y ≫ B.mate hB (B.dagger Y) (B.dagger X) = eqToHom e) :
    P.dualGrayBordisms.IsDualCoherent where
  dagger_id _ := rfl
  dagger_comp X Y := FoldedSequence.dagger_comp X Y
  dagger_dagger X := FoldedSequence.dagger_dagger X
  dagger_box₂_id X g := FoldedSequence.dagger_box_nil X g
  dagger_id_box₂ f _ _ Y := FoldedSequence.dagger_nil_box f Y
  sharp_sharp f := f.reverse_reverse
  sharp_id _ := rfl
  fold_id _ := HEq.rfl
  sharp_comp f g := SurfaceWord.reverse_comp f g
  fold_comp f g e := by
    refine (FoldedSequence.coev_comp f g e).trans (heq_of_eq ?_)
    congr 2
  zigzag_dagger := hzd
  zigzag := hz
  coev_id := hid
  coev_comp := hcomp
  slide X Y := P.dualGrayBordisms.exists_slide hB (fun Y => hz Y) X Y _ (hm X Y _)

end DefectTQFT.DualPresentation
