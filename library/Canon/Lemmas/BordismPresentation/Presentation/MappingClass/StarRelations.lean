/-
The stars and crossings of two neighbouring tori.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Crossed
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.PairAlgebra
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.SkipTorus

/-!
# The stars of two neighbouring tori

In two tori in a row the tubes and loop of each torus and the joining tube satisfy two stars: the
first from the lantern at the neck, the second from the lantern of `m ≫ T`, moved behind the first
copants.  So the tube made by the chain at either torus, the crossed tube and its mirror image,
crosses the loop of the other torus.

## Main definitions

* `BordismPresentation.MappingClass.segmentPart_sourceHom`, `segmentPart_targetHom`: the inputs and
  the output of `m ≫ T` on two tori.

## Main results

* `first_star`, `second_star`: the two stars.
* `chainRight_braid`, `chainLeft_braid`: the two crossings.
-/

universe w v u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.MappingClass

open Planar

section Whisker

variable {B : Type u₁} [Bicategory.{w, v} B] {a b c : B} (f : a ⟶ b) (g : b ⟶ c)

/-- An automorphism at the target of the first factor is inserted between the two. -/
theorem afterHom_targetHom (y : Aut (𝟙 b)) :
    afterHom f g (targetHom f y) = insertHom f g y :=
  Iso.ext (by
    simp only [afterHom_hom, targetHom_hom, insertHom_hom, outLoop]
    generalize y.hom = Y
    bicategory)

/-- An automorphism at the source of the first factor is at that of the composite. -/
theorem afterHom_sourceHom (y : Aut (𝟙 a)) :
    afterHom f g (sourceHom f y) = sourceHom (f ≫ g) y :=
  Iso.ext (by simp only [afterHom_hom, sourceHom_hom, inLoop_comp₁])

/-- An automorphism at the target of the second factor is at that of the composite. -/
theorem beforeHom_targetHom (y : Aut (𝟙 c)) :
    beforeHom f g (targetHom g y) = targetHom (f ≫ g) y :=
  Iso.ext (by simp only [beforeHom_hom, targetHom_hom, outLoop_comp₂])

variable {f g}

/-- The source of a composite is central. -/
theorem commute_afterHom_sourceHom (y : Aut (𝟙 a)) (x : Aut (f ≫ g)) :
    Commute (afterHom f g (sourceHom f y)) x := by
  rw [afterHom_sourceHom]
  exact commute_sourceHom y x

/-- The target of a composite is central. -/
theorem commute_beforeHom_targetHom (y : Aut (𝟙 c)) (x : Aut (f ≫ g)) :
    Commute (beforeHom f g (targetHom g y)) x := by
  rw [beforeHom_targetHom]
  exact commute_targetHom y x

/-- An inserted automorphism misses the first factor. -/
theorem commute_insertHom_afterHom (y : Aut (𝟙 b)) (x : Aut f) :
    Commute (insertHom f g y) (afterHom f g x) := by
  rw [← afterHom_targetHom]
  exact (commute_targetHom y x).map _

/-- An inserted automorphism misses the second factor. -/
theorem commute_insertHom_beforeHom (y : Aut (𝟙 b)) (x : Aut g) :
    Commute (insertHom f g y) (beforeHom f g x) :=
  (commute_sourceHom y x).map _

end Whisker

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} (h : D.IsRibbon)

/-- II of `m ≫ T` is the joining tube. -/
theorem segmentPart_segment :
    segmentPart (D := D) (carryHom (α_ D.mul D.comul D.mul)
        (afterHom (D.mul ≫ D.comul) D.mul (segmentTwist D h))) = joinTube D h :=
  rfl

/-- The inputs of `m ≫ T` are the tubes of the first torus. -/
theorem segmentPart_sourceHom (y : Aut (𝟙 (N.monoidal.tensorObj D.obj D.obj))) :
    segmentPart (D := D) (sourceHom (D.mul ≫ torus D) y) =
      afterHom (torus D) (torus D) (insertHom D.comul D.mul y) :=
  Iso.ext (by
    simp only [segmentPart, MonoidHom.comp_apply, carryHom_hom, beforeHom_hom, afterHom_hom,
      sourceHom_hom, insertHom_hom, inLoop, Iso.symm_hom, Iso.symm_inv]
    generalize y.hom = Y
    bicategory)

/-- The output of `m ≫ T` is the last neck. -/
theorem segmentPart_targetHom :
    segmentPart (D := D) (targetHom (D.mul ≫ torus D) D.twist) =
      beforeHom (torus D) (torus D) (targetHom (torus D) D.twist) :=
  (congrArg (segmentPart (D := D)) (beforeHom_targetHom D.mul (torus D) D.twist)).symm.trans
    (segmentPart_beforeHom _)

/-- The joining tube misses the tubes of the first torus. -/
theorem commute_afterHom_insert_joinTube (y : Aut (𝟙 (N.monoidal.tensorObj D.obj D.obj))) :
    Commute (afterHom (torus D) (torus D) (insertHom D.comul D.mul y)) (joinTube D h) := by
  rw [← segmentPart_sourceHom, ← segmentPart_segment]
  exact (commute_sourceHom _ _).map _

/-- The joining tube misses the tubes of the second torus. -/
theorem commute_beforeHom_insert_joinTube (y : Aut (𝟙 (N.monoidal.tensorObj D.obj D.obj))) :
    Commute (beforeHom (torus D) (torus D) (insertHom D.comul D.mul y)) (joinTube D h) := by
  rw [← segmentPart_beforeHom, ← segmentPart_segment]
  exact ((commute_carry_before_before D.mul D.comul D.mul (segmentTwist D h)
    (sourceHom D.mul y)).map _).symm

variable {b : Aut (torus D)} (hbR : b ∈ carriedRight h) (hbL : b ∈ carriedLeft h)
  (hd : rightTube D * b * rightTube D = b * rightTube D * b)

include hbR hbL hd in
/-- **The chain at the second input**: the right tube, the loop and II of `m ≫ T` have the first
input and the last pair for boundary. -/
theorem mul_chain (hhalf : b * (rightTube D * leftTube D) * b *
      (leftTube D * rightTube D) * (b * (rightTube D * leftTube D) * b *
        (leftTube D * rightTube D)) =
      sourceHom (torus D) D.twist * targetHom (torus D) D.twist) :
    (beforeHom D.mul (torus D) (rightTube D) * beforeHom D.mul (torus D) b *
        carryHom (α_ D.mul D.comul D.mul)
          (afterHom (D.mul ≫ D.comul) D.mul (segmentTwist D h))) ^ 4 =
      sourceHom (D.mul ≫ torus D) (factorAut D 1 D.twist) * lastTwist D h := by
  have hchain : (rightTube D * b * leftTube D) ^ 4 =
      sourceHom (torus D) D.twist * targetHom (torus D) D.twist := by
    rw [← hhalf, pow_four_chain hd (leftTube_braid h hbL hd)
      (commute_leftTube_rightTube D).symm, (commute_leftTube_rightTube D).eq]
  have hb' : carryHom (iotaR h) (beforeHom D.mul (torus D) b) = onRight D b := hbR
  have hd' : carryHom (iotaR h) (beforeHom D.mul (torus D) (rightTube D)) =
      onRight D (rightTube D) := rightTube_mem_carriedRight h
  have hs : carryHom (iotaR h) (sourceHom (D.mul ≫ torus D) (factorAut D 1 D.twist)) =
      onRight D (sourceHom (torus D) D.twist) := by
    refine Iso.ext ?_
    show (iotaR h).inv ≫ inLoop (pairLoop _ (𝟙 _) D.twist.hom) (D.mul ≫ torus D) ≫
        (iotaR h).hom =
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (inLoop D.twist.hom (torus D)) ▷ D.mul
    rw [inLoop_natural, Iso.inv_hom_id_assoc, tensorMap₂_inLoop_right, inLoop_comp₁]
  have ht : carryHom (iotaR h) (lastTwist D h) = onRight D (targetHom (torus D) D.twist) := by
    rw [lastTwist_eq]
    exact Iso.ext (by simp [onRight])
  apply carryHom_injective (iotaR h)
  rw [map_pow, map_mul, map_mul, hd', hb', carryHom_iotaR_segmentTwist h, map_mul, hs, ht,
    ← map_mul, ← map_mul, ← map_pow, hchain, map_mul]

variable (hhalf : b * (rightTube D * leftTube D) * b * (leftTube D * rightTube D) *
    (b * (rightTube D * leftTube D) * b * (leftTube D * rightTube D)) =
      sourceHom (torus D) D.twist * targetHom (torus D) D.twist)
  (hlantern : insertHom (torus D) (torus D) D.twist * joinTube D h *
      (afterHom (torus D) (torus D) (b * (rightTube D * leftTube D) * b *
          (leftTube D * rightTube D)) * joinTube D h *
        (afterHom (torus D) (torus D) (b * (rightTube D * leftTube D) * b *
          (leftTube D * rightTube D)))⁻¹) =
    afterHom (torus D) (torus D) (leftTube D * rightTube D) *
      beforeHom (torus D) (torus D) (rightTube D * leftTube D))
  (h' : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)

include hbL hd hhalf hlantern in
/-- **The star of the first torus.** -/
theorem first_star :
    (afterHom (torus D) (torus D) (rightTube D) * joinTube D h *
        afterHom (torus D) (torus D) (leftTube D) * afterHom (torus D) (torus D) b) ^ 3 =
      afterHom (torus D) (torus D) (sourceHom (torus D) D.twist) *
        beforeHom (torus D) (torus D) (leftTube D) *
          beforeHom (torus D) (torus D) (rightTube D) := by
  let A := afterHom (torus D) (torus D)
  have hH := congrArg A hhalf
  simp only [A, map_mul] at hH hlantern
  rw [show afterHom (torus D) (torus D) (targetHom (torus D) D.twist) =
    insertHom (torus D) (torus D) D.twist from afterHom_targetHom _ _ _] at hH
  refine neck_star (braid_map A hd) (braid_map A (leftTube_braid h hbL hd))
    (joinTube_braid h hbL hd)
    ((commute_leftTube_rightTube D).symm.map A) (commute_afterHom_insert_joinTube h _)
    (commute_afterHom_insert_joinTube h _) ?_ ?_ ?_
    ((commute_leftTube_rightTube D).map _) hH hlantern
  · exact ((commute_insertHom_afterHom _ _).mul_right (commute_insertHom_afterHom _ _)).mul_right
      ((commute_insertHom_beforeHom _ _).mul_right (commute_insertHom_beforeHom _ _))
  · exact commute_afterHom_sourceHom _ _
  · exact commute_afterHom_sourceHom _ _

include hbR hbL hd hhalf h' in
/-- **The star of the second torus.** -/
theorem second_star :
    (beforeHom (torus D) (torus D) (rightTube D) * joinTube D h *
        beforeHom (torus D) (torus D) (leftTube D) * beforeHom (torus D) (torus D) b) ^ 3 =
      beforeHom (torus D) (torus D) (targetHom (torus D) D.twist) *
        afterHom (torus D) (torus D) (leftTube D) *
          afterHom (torus D) (torus D) (rightTube D) := by
  let B := beforeHom (torus D) (torus D)
  let P := segmentPart (D := D)
  have he := leftTube_braid h hbL hd
  have hde : Commute (B (rightTube D)) (B (leftTube D)) :=
    (commute_leftTube_rightTube D).symm.map B
  have hda : Commute (B (rightTube D)) (joinTube D h) := commute_beforeHom_insert_joinTube h _
  have hea : Commute (B (leftTube D)) (joinTube D h) := commute_beforeHom_insert_joinTube h _
  have hl := congrArg P (tube_lantern D h h')
  simp only [P, map_mul, segmentPart_beforeHom, segmentPart_segment h, segmentPart_sourceHom,
    segmentPart_targetHom] at hl
  have hc := congrArg P (mul_chain h hbR hbL hd hhalf)
  simp only [P, map_pow, map_mul, segmentPart_beforeHom, segmentPart_segment h,
    segmentPart_sourceHom] at hc
  rw [pow_four_chain (braid_map B hd) (joinTube_braid' h hbR he) hda] at hc
  have hf := congrArg P (skipTwist_braid h hbL hbR hd)
  simp only [P, map_mul, segmentPart_beforeHom] at hf
  have hzc : ∀ x, Commute (B (targetHom (torus D) D.twist)) x := commute_beforeHom_targetHom _
  have hab : ∀ x y, Commute (afterHom (torus D) (torus D) x) (B y) :=
    commute_afterHom_beforeHom _ _
  refine tube_star (c := P (lastTwist D h)) (braid_map B hd) (braid_map B he)
    (joinTube_braid' h hbR he) hf hde hda hea ?_ ((hzc _).mul_left (hab _ _))
    ((hzc _).mul_left ((hab _ _).mul_right (commute_afterHom_insert_joinTube h _))) ?_ ?_ hl
    ((hab _ _).mul_right (commute_afterHom_insert_joinTube h _))
  · have e : Commute (lastTwist D h) (beforeHom D.mul (torus D) b) := by
      rw [lastTwist_eq, ← carryHom_symm_eq (iotaR h) hbR]
      exact ((commute_targetHom D.twist b).map (onRight D)).map _
    simp only [P, ← segmentPart_beforeHom]
    exact e.map _
  · show Commute (afterHom (torus D) (torus D) (insertHom D.comul D.mul (factorAut D 1 D.twist)))
      (P (lastTwist D h))
    rw [← segmentPart_sourceHom]
    exact (commute_sourceHom _ _).map _
  · rw [hda.symm.eq]
    exact hc

include hbR hbL hd hhalf hlantern h' in
/-- **The crossing of the chain at the first torus.** -/
theorem chainRight_braid :
    (afterHom (torus D) (torus D) (rightTube D) * afterHom (torus D) (torus D) b *
        joinTube D h) ^ 4 * (beforeHom (torus D) (torus D) (rightTube D))⁻¹ *
      beforeHom (torus D) (torus D) b *
        ((afterHom (torus D) (torus D) (rightTube D) * afterHom (torus D) (torus D) b *
          joinTube D h) ^ 4 * (beforeHom (torus D) (torus D) (rightTube D))⁻¹) =
    beforeHom (torus D) (torus D) b *
        ((afterHom (torus D) (torus D) (rightTube D) * afterHom (torus D) (torus D) b *
          joinTube D h) ^ 4 * (beforeHom (torus D) (torus D) (rightTube D))⁻¹) *
      beforeHom (torus D) (torus D) b := by
  let A := afterHom (torus D) (torus D)
  let B := beforeHom (torus D) (torus D)
  have he := leftTube_braid h hbL hd
  have hab : ∀ x y, Commute (A x) (B y) := commute_afterHom_beforeHom _ _
  have hzc : ∀ x, Commute (B (targetHom (torus D) D.twist)) x := commute_beforeHom_targetHom _
  have hz : Commute (insertHom (torus D) (torus D) D.twist)
      (A (leftTube D) * A (rightTube D) * (B (rightTube D) * B (leftTube D))) :=
    ((commute_insertHom_afterHom _ _).mul_right (commute_insertHom_afterHom _ _)).mul_right
      ((commute_insertHom_beforeHom _ _).mul_right (commute_insertHom_beforeHom _ _))
  have hH := congrArg B hhalf
  have hl := hlantern
  simp only [map_mul] at hH hl
  have hK := half_conj_eq (z₁ := insertHom (torus D) (torus D) D.twist) (braid_map B hd)
    (braid_map B he) (joinTube_braid' h hbR he) ((commute_leftTube_rightTube D).symm.map B)
    (commute_beforeHom_insert_joinTube h _) (commute_beforeHom_insert_joinTube h _) hz (hzc _)
    hl (((hab _ _).mul_right (hab _ _)).mul_left ((hab _ _).mul_right (hab _ _))) hH
    (second_star h hbR hbL hd hhalf h')
  exact crossedRight_braid (braid_map A hd) (braid_map A he) (braid_map B hd)
    (braid_map B he) ((commute_leftTube_rightTube D).symm.map A)
    ((commute_leftTube_rightTube D).symm.map B) (hab _ _) (hab _ _) (hab _ _) (hab _ _).symm
    (hab _ _).symm (hab _ _) (hab _ _) (hab _ _) hK (crossedTwist_braid h hbR hbL hd hhalf)

include hbR hbL hd hhalf hlantern h' in
/-- **The crossing of the chain at the second torus.** -/
theorem chainLeft_braid :
    (beforeHom (torus D) (torus D) (rightTube D) * beforeHom (torus D) (torus D) b *
        joinTube D h) ^ 4 * (afterHom (torus D) (torus D) (rightTube D))⁻¹ *
      afterHom (torus D) (torus D) b *
        ((beforeHom (torus D) (torus D) (rightTube D) * beforeHom (torus D) (torus D) b *
          joinTube D h) ^ 4 * (afterHom (torus D) (torus D) (rightTube D))⁻¹) =
    afterHom (torus D) (torus D) b *
        ((beforeHom (torus D) (torus D) (rightTube D) * beforeHom (torus D) (torus D) b *
          joinTube D h) ^ 4 * (afterHom (torus D) (torus D) (rightTube D))⁻¹) *
      afterHom (torus D) (torus D) b :=
  crossedLeft_braid (braid_map (afterHom (torus D) (torus D)) hd)
    (joinTube_braid h hbL hd).symm (joinTube_braid' h hbR (leftTube_braid h hbL hd))
    (braid_map (beforeHom (torus D) (torus D)) hd).symm
    (commute_afterHom_insert_joinTube h _) (commute_afterHom_beforeHom _ _ _ _)
    (commute_afterHom_beforeHom _ _ _ _) (commute_afterHom_beforeHom _ _ _ _)
    (commute_afterHom_beforeHom _ _ _ _) (commute_beforeHom_insert_joinTube h _).symm
    (chainRight_braid h hbR hbL hd hhalf hlantern h')

end BordismPresentation.MappingClass
