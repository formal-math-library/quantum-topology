/-
Moves behind a pair at the head of a row, and the two ends of that pair.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Frame
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.EndsValues
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.RowPairs
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.IntervalMoves

/-!
# Moves and a pair at the head

A move of the letters behind a pair passes the pair and keeps what acts on it.  The twist on
either end of a pair is the same, as it is on either leg of `u ≫ Δ`.

## Main results

* `Push.pull_after_pairFront`, `Push.pull_after_beforeHom`: a move of the letters.
* `Push.pull_andAfter_afterHom`, `Push.pull_andAfter_beforeHom`: a pair in front of further ones.
* `Push.pull_pairFront_ends`: the two ends of a pair.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest coevHead tensorHom tensorHom₂ tensorObj)

noncomputable section

namespace BordismPresentation.Push

open MappingClass Planar

/-- An automorphism of the 1-cell behind is carried behind. -/
theorem Move.pull_after_beforeHom {B : Type*} [Bicategory B] {Y Y' X Z : B} {f : Y ⟶ X}
    {f' : Y' ⟶ X} (μ : Move f f') {t : X ⟶ Z} (z : Aut t) :
    (μ.after t).pull (beforeHom f t z) = beforeHom f' t z := by
  refine Iso.ext ?_
  simp only [Move.pull_hom, beforeHom_hom, Move.after, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
  generalize (z.hom : t ⟶ t) = w
  calc _ = μ.iso.inv ▷ t ≫ (μ.map ≫ f) ◁ w ≫ μ.iso.hom ▷ t := by bicategory
    _ = _ := by rw [← whisker_exchange_assoc, ← comp_whiskerRight, Iso.inv_hom_id]; simp

/-- A pair in front of further ones carries what is in front of them as the pair does. -/
theorem Move.pull_andAfter_afterHom {B : Type*} [Bicategory B] {Y W X Z : B} {f : W ⟶ X}
    {g : Y ⟶ X} {P : X ⟶ X} (μ : Move f (g ≫ P)) {R : X ⟶ Z} (y : Aut f) :
    (μ.andAfter R).pull (afterHom f R y) = carryHom (α_ g P R) (afterHom (g ≫ P) R (μ.pull y)) :=
  Iso.ext (by simp [Move.andAfter])

/-- A pair in front of further ones keeps what acts on them. -/
theorem Move.pull_andAfter_beforeHom {B : Type*} [Bicategory B] {Y W X Z : B} {f : W ⟶ X}
    {g : Y ⟶ X} {P : X ⟶ X} (μ : Move f (g ≫ P)) {R : X ⟶ Z} (z : Aut R) :
    (μ.andAfter R).pull (beforeHom f R z) = beforeHom g (P ≫ R) (beforeHom P R z) := by
  refine Iso.ext ?_
  simp only [Move.pull_hom, beforeHom_hom, Move.andAfter, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
  generalize (z.hom : R ⟶ R) = w
  calc _ = (α_ g P R).inv ≫ μ.iso.inv ▷ R ≫ (μ.map ≫ f) ◁ w ≫ μ.iso.hom ▷ R ≫
        (α_ g P R).hom := by bicategory
    _ = (α_ g P R).inv ≫ (g ≫ P) ◁ w ≫ (α_ g P R).hom := by
      rw [whisker_exchange_assoc, inv_hom_whiskerRight_assoc]
    _ = _ := by bicategory

/-- Loops which agree after a pair agree after the pair with a further factor. -/
theorem outLoop_pair_beside {B : Type*} [Bicategory B] (S : TensorAssociator B)
    {O X Y Z : B}
    {c : O ⟶ S.tensorObj X Y} {l : Z ⟶ S.tensorObj O Z} {x : 𝟙 X ⟶ 𝟙 X} {y : 𝟙 Y ⟶ 𝟙 Y}
    (h : outLoop c (Planar.pairLoop S x (𝟙 (𝟙 Y))) = outLoop c (Planar.pairLoop S (𝟙 (𝟙 X)) y)) :
    outLoop (l ≫ S.tensorHom c (𝟙 Z) ≫ S.assocApp X Y Z)
        (Planar.pairLoop S x (𝟙 (𝟙 (S.tensorObj Y Z)))) =
      outLoop (l ≫ S.tensorHom c (𝟙 Z) ≫ S.assocApp X Y Z)
        (Planar.pairLoop S (𝟙 (𝟙 X)) (Planar.pairLoop S y (𝟙 (𝟙 Z)))) := by
  rw [← Planar.pairLoop_id S, outLoop_comp₂, outLoop_comp₂, outLoop_comp₂, outLoop_comp₂,
    ← inLoop_assocApp, ← inLoop_assocApp, ← outLoop_whiskerRight, ← outLoop_whiskerRight,
    ← tensorMap₂_outLoop, ← tensorMap₂_outLoop, h]

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q : ℕ}

/-- **A move of the letters passes the pair at the head.** -/
theorem pull_after_pairFront {L L' : List PUnit.{u + 1}}
    (ν : Move (row D.mul D.unit (0 : Fin (q + 1)) L') (row D.mul D.unit (0 : Fin (q + 1)) L))
    (y : Aut (row D.mul D.unit (0 : Fin (q + 1)) (PUnit.unit :: PUnit.unit :: L'))) :
    (ν.after (newestPair (D := D) q)).pull ((pairFront D q L').pull y) =
      (pairFront D q L).pull (ν.lift.lift.pull y) := by
  rw [← Move.pull_comp, ← Move.pull_comp]
  exact (congrArg (fun φ : _ →* _ => φ y)
    (agrees_pairMove (0 : Fin (q + 1)) 0 (cs := constNest 0 L) (cs' := constNest 0 L')
      ν).pull_eq).symm

/-- An automorphism behind a pair at the head is itself in front of the pair. -/
theorem pull_pairFront_behind (L : List PUnit.{u + 1})
    (z : Aut (row D.mul D.unit (0 : Fin (q + 1)) L)) :
    (pairFront D q L).pull (behindLetter (Forest.act D.mul (q + 1) 0) _
        (behindLetter (Forest.act D.mul (q + 1) 0) _ z)) = afterHom _ (newestPair (D := D) q) z :=
  Iso.ext ((Iso.inv_comp_eq _).2 (pairCell_behind (m := D.mul) (i := D.unit)
    (D.unit ≫ D.comul) (0 : Fin (q + 1)) 0 (constNest 0 L) z.hom))

/-- **The twists of the two ends of a pair agree.** -/
theorem pull_pairFront_ends (hR : D.IsRibbon) (L : List PUnit.{u + 1}) :
    (pairFront D q L).pull (newestInterval D (PUnit.unit :: PUnit.unit :: L) 0 1) =
      (pairFront D q L).pull (newestInterval D (PUnit.unit :: PUnit.unit :: L) 1 2) := by
  let p := Forest.act D.mul (q + 1) (0 : Fin (q + 1))
  let r := row D.mul D.unit (0 : Fin (q + 1)) L
  have e₀ : newestInterval D (q := q) (PUnit.unit :: PUnit.unit :: L) 0 1 =
      letterLoop p (cons p r) (D.twist : Aut (𝟙 D.obj)) :=
    headSegment_zero _ (constNest 0 (PUnit.unit :: L))
  have e₁ : newestInterval D (q := q) (PUnit.unit :: PUnit.unit :: L) 1 2 =
      behindLetter p (cons p r) (letterLoop p r (D.twist : Aut (𝟙 D.obj))) :=
    congrArg (behindLetter p _) (headSegment_zero _ (constNest 0 L))
  have key : outLoop (coevHead (D.unit ≫ D.comul) (nest (letterValue D) L))
        (headLoop D.twist.hom (tensorObj D.obj (nest (letterValue D) L))) =
      outLoop (coevHead (D.unit ≫ D.comul) (nest (letterValue D) L))
        (Planar.pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 D.obj))
          (headLoop D.twist.hom (nest (letterValue D) L))) := by
    have hu := outLoop_unit_comul D (ribbonLaw_of_isRibbon hR)
      (biadjointLaw_of_isRibbon hR)
    exact outLoop_pair_beside N.monoidal.toTensorAssociator hu
  rw [e₀, e₁]
  refine Iso.ext ?_
  rw [Move.pull_hom, Move.pull_hom]
  erw [letterLoop_hom]
  refine congrArg (fun t => _ ≫ t ≫ _) ?_
  have h₁ : (behindLetter p (cons p r) (letterLoop p r (D.twist : Aut (𝟙 D.obj)))).hom =
      inLoop (Planar.pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 D.obj))
        (headLoop D.twist.hom (nest (letterValue D) L))) (cons p (cons p r)) := by
    refine (congrArg (· ▷ p) ((congrArg (tensorHom₂ (𝟙 (𝟙 D.obj)) ·) (letterLoop_hom _ _ _)).trans
      (tensorMap₂_inLoop_right _ _ _))).trans ?_
    exact (inLoop_comp₁ _ _ _).symm
  rw [h₁]
  erw [← outLoop_whiskerRight, ← outLoop_whiskerRight]
  exact congrArg (· ▷ _) key

end BordismPresentation.Push
