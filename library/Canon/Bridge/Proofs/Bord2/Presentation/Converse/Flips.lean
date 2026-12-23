/-
The reversed cusp flips from the relations of the oriented bordism computad.
-/
import Canon.Bridge.Proofs.Bord2.Presentation.Converse.Basic
import Canon.Bridge.Proofs.Bord2.Presentation.Converse.FlipJoins
import Canon.Bridge.Proofs.Bord2.Presentation.Models

/-!
# The reversed cusp flips from the relations of the oriented computad

At either point the relation of `Bordism.bordTwoOrientedComputad` flipping a cusp through the
saddles on a cap, taken with the coherence cells of `leftJoin` and `rightJoin`, gives the reversed
flip of the cell data.

## Main results

* `Canon.Bridge.OrientedDictionary.RelationsHold.cuspFlipPlusRev`,
  `Canon.Bridge.OrientedDictionary.RelationsHold.cuspFlipMinusRev`.
-/

noncomputable section

open CategoryTheory Bicategory

namespace Canon.Bridge.OrientedDictionary

open Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
  Canon.SymmetricMonoidalBicategoryData Canon.SymmetricMonoidalPresentation.Free
open Canon.Bord2 Canon.Bord2.Oriented
open Bordism (BordTwoOrientedGen₁ BordTwoOrientedGen₂ BordTwoOrientedRel)
open Bordism.BordTwoOriented (pt dual cap cup zigzag gen lowerCup upperCup lowerCap upperCap
  lastSlot onLast loop loopRev cosaddleAt saddleRevAt)

universe w v u

section Turned

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B] {p m : B}
  (e : tensorObj p m ⟶ unit) (c : unit ⟶ tensorObj p m)

/-- The loop between two symmetries is the loop of the turned elbows. -/
def loopTurn : (braiding m p ≫ (e ≫ c)) ≫ braiding p m ≅
    (braiding m p ≫ e) ≫ (c ≫ braiding p m) :=
  whiskerRightIso (α_ (braiding m p) e c).symm (braiding p m) ≪≫ α_ _ c _

/-- The joining saddle between two symmetries is that of the turned elbows. -/
theorem saddleTurn_hom (s : CellPair (e ≫ c) (𝟙 (tensorObj p m))) :
    (saddleTurn s).hom = (loopTurn e c).inv ≫
      (((𝟙 (braiding m p) ▷ (e ≫ c) ≫ braiding m p ◁ s.hom) ▷ braiding p m ≫
          (braiding m p ≫ 𝟙 (tensorObj p m)) ◁ 𝟙 (braiding p m)) ≫
        ((ρ_ (braiding m p)).hom ▷ braiding p m ≫ braiding m p ◁ 𝟙 (braiding p m))) ≫
      (syllepsis m p).inv := by
  simp only [CellPair.hom, loopTurn, Iso.trans_inv, whiskerRightIso_inv, Iso.symm_inv]
  bicategory

/-- The separating saddle between two symmetries is that of the turned elbows. -/
theorem saddleTurn_inv (s : CellPair (e ≫ c) (𝟙 (tensorObj p m))) :
    (saddleTurn s).inv =
      (((syllepsis m p).hom ≫
          ((ρ_ (braiding m p)).inv ▷ braiding p m ≫
            (braiding m p ≫ 𝟙 (tensorObj p m)) ◁ 𝟙 (braiding p m))) ≫
        ((𝟙 (braiding m p) ▷ 𝟙 (tensorObj p m) ≫ braiding m p ◁ s.inv) ▷ braiding p m ≫
          (braiding m p ≫ (e ≫ c)) ◁ 𝟙 (braiding p m))) ≫
      (loopTurn e c).hom := by
  simp only [CellPair.inv, loopTurn, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom]
  bicategory

/-- The comparison of the second zigzag of the turned elbows with the first one of the others. -/
abbrev plusTurnIso :=
  zigzagSndCongr (Iso.refl (braiding m p ≫ e)) (coevBraidTwice c) ≪≫
    zigzagFlip e (c ≫ braiding p m)

/-- The comparison of the first zigzag of the turned elbows with the second one of the others. -/
abbrev minusTurnIso :=
  (zigzagFlip (braiding m p ≫ e) c).symm ≪≫
    zigzagSndCongr (evBraidTwice e).symm (Iso.refl (c ≫ braiding p m))

/-- The joins on the bracketed sides at the first point. -/
abbrev plusJoins :=
  let rb := rebracket (SymmetricMonoidalBicategoryData.rightUnitor p).hom
    (tensorHom (𝟙 p) (c ≫ braiding p m))
    (SymmetricMonoidalBicategoryData.associator p m p).inv
    (tensorHom e (𝟙 p)) (SymmetricMonoidalBicategoryData.leftUnitor p).hom
  (leftJoin (e' := braiding m p ≫ e) (c' := c ≫ braiding p m) (𝟙 (e ≫ c)) rb
      (plusTurnIso e c).hom,
    rightJoin (e := e) (loopTurn e c).inv rb)

/-- The joins on the bracketed sides at the second point. -/
abbrev minusJoins :=
  let rb := rebracket (SymmetricMonoidalBicategoryData.rightUnitor m).hom (tensorHom (𝟙 m) c)
    (SymmetricMonoidalBicategoryData.associator m p m).inv
    (tensorHom (braiding m p ≫ e) (𝟙 m)) (SymmetricMonoidalBicategoryData.leftUnitor m).hom
  (leftJoin (e' := e) (c' := c) (loopTurn e c).hom rb (minusTurnIso e c).inv,
    rightJoin (e := braiding m p ≫ e) (𝟙 (e ≫ c)) rb)

end Turned

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {D : CellData M}

/-- The elbows without cells, in the bicategory of coherence cells. -/
abbrev coherenceEv : tensorObj (⟨plusWord⟩ : CoherenceFree) ⟨minusWord⟩ ⟶ unit :=
  Free.ofHom (P := restrict noGens) (a := .tensor plusWord minusWord) Elbow.ev

/-- The coevaluation without cells, in the bicategory of coherence cells. -/
abbrev coherenceCoev : unit ⟶ tensorObj (⟨plusWord⟩ : CoherenceFree) ⟨minusWord⟩ :=
  Free.ofHom (P := restrict noGens) (b := .tensor plusWord minusWord) Elbow.coev

set_option maxHeartbeats 4000000 in
-- The values of long pastings have to be unfolded.
/-- The reversed cusp flip at the positive point. -/
theorem RelationsHold.cuspFlipPlusRev (hR : RelationsHold D) :
    D.elbowCells.flipCuspSaddleRev = D.elbowCells.flipSaddleCuspRev := by
  obtain ⟨φ, hφ, eφ⟩ := exists_coherence
    (f := (BinarySentence.id (pt true)).comp
      ((upperCap true).comp ((loop true).tensor (.id (pt true)))))
    (g := (zigzag true).comp
      ((lowerCap true).comp (onLast true (.id ((dual true).tensor (pt true))))))
    (Φ := includeCell (P := computad.freePresentation) (p := noGens)
      (plusJoins coherenceEv coherenceCoev).1)
    (isPastingOf_includeCell _) D
  obtain ⟨ψ, hψ, eψ⟩ := exists_coherence
    (f := (zigzag true).comp ((upperCap true).comp
      ((BinarySentence.id ((pt true).tensor (dual true))).tensor (.id (pt true)))))
    (g := (BinarySentence.id (pt true)).comp
      ((lowerCap true).comp (onLast true (loopRev true))))
    (Φ := includeCell (P := computad.freePresentation) (p := noGens)
      (plusJoins coherenceEv coherenceCoev).2)
    (isPastingOf_includeCell _) D
  have h := hR _ _ (Or.inr (Or.inr (Or.inl
    (Bordism.IsOrientedCuspFlipRelation.cap true φ ψ hφ hψ))))
  rw [eval₂_append, eval₂_append, eval₂_append, eval₂_append, eφ, eψ] at h
  obtain ⟨k₁, k₂, -, -⟩ := eval₂_cell_cusp D
  refine flipRev_eq D.elbowCells (σ := D.saddle.inv) (Category.comp_id _)
    (saddleTurn_hom D.ev D.coev D.saddle).symm
    (rebracket (SymmetricMonoidalBicategoryData.rightUnitor D.plus).hom
      (tensorHom (𝟙 D.plus) (D.coev ≫ braiding D.plus D.minus))
      (SymmetricMonoidalBicategoryData.associator D.plus D.minus D.plus).inv
      (tensorHom D.ev (𝟙 D.plus)) (SymmetricMonoidalBicategoryData.leftUnitor D.plus).hom)
    (k := (plusTurnIso D.ev D.coev).hom) rfl ?_
  refine ((congrArg (fun q => _ ≫ (_ ≫ _ ◁ q)) k₁).symm.trans h).trans ?_
  exact congrArg (fun q => ((_ ≫ _ ◁ q) ≫ _) ≫ _) k₂

set_option maxHeartbeats 4000000 in
-- The values of long pastings have to be unfolded.
/-- The reversed cusp flip at the negative point. -/
theorem RelationsHold.cuspFlipMinusRev (hR : RelationsHold D) :
    D.turnedCells.flipCuspSaddleRev = D.turnedCells.flipSaddleCuspRev := by
  obtain ⟨φ, hφ, eφ⟩ := exists_coherence
    (f := (BinarySentence.id (pt false)).comp
      ((upperCap false).comp ((loop false).tensor (.id (pt false)))))
    (g := (zigzag false).comp
      ((lowerCap false).comp (onLast false (.id ((dual false).tensor (pt false))))))
    (Φ := includeCell (P := computad.freePresentation) (p := noGens)
      (minusJoins coherenceEv coherenceCoev).1)
    (isPastingOf_includeCell _) D
  obtain ⟨ψ, hψ, eψ⟩ := exists_coherence
    (f := (zigzag false).comp ((upperCap false).comp
      ((BinarySentence.id ((pt false).tensor (dual false))).tensor (.id (pt false)))))
    (g := (BinarySentence.id (pt false)).comp
      ((lowerCap false).comp (onLast false (loopRev false))))
    (Φ := includeCell (P := computad.freePresentation) (p := noGens)
      (minusJoins coherenceEv coherenceCoev).2)
    (isPastingOf_includeCell _) D
  have h := hR _ _ (Or.inr (Or.inr (Or.inl
    (Bordism.IsOrientedCuspFlipRelation.cap false φ ψ hφ hψ))))
  rw [eval₂_append, eval₂_append, eval₂_append, eval₂_append, eφ, eψ] at h
  obtain ⟨-, -, k₃, k₄⟩ := eval₂_cell_cusp D
  refine flipRev_eq D.turnedCells (saddleTurn_inv D.ev D.coev D.saddle).symm
    (τ := D.saddle.hom) (Category.id_comp _)
    (rebracket (SymmetricMonoidalBicategoryData.rightUnitor D.minus).hom
      (tensorHom (𝟙 D.minus) D.coev)
      (SymmetricMonoidalBicategoryData.associator D.minus D.plus D.minus).inv
      (tensorHom (braiding D.minus D.plus ≫ D.ev) (𝟙 D.minus))
      (SymmetricMonoidalBicategoryData.leftUnitor D.minus).hom)
    (k := (minusTurnIso D.ev D.coev).inv) ?_ ?_
  · change D.cuspMinus.hom = (minusTurnIso D.ev D.coev).inv ≫
      ((minusTurnIso D.ev D.coev).hom ≫ D.cuspMinus.hom ≫ 𝟙 _) ≫ 𝟙 _
    rw [Category.comp_id, Category.comp_id, Iso.inv_hom_id_assoc]
  · refine ((congrArg (fun q => _ ≫ (_ ≫ _ ◁ q)) k₃).symm.trans h).trans ?_
    exact congrArg (fun q => ((_ ≫ _ ◁ q) ≫ _) ≫ _) k₄

end Canon.Bridge.OrientedDictionary
