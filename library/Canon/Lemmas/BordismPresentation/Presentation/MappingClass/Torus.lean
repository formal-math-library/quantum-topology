/-
The square of the half twist of a torus with two holes.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.ChainAlgebra
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Crossed
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Position
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.SkipTorus
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.UnitTwist
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.BubbleAssoc
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The half twist of a torus

Brought to the unit, the lantern of `m ≫ T` is a lantern in the automorphisms of `T`, so the
fourth power of the chain of a torus is its two necks times a defect `(d b) ^ 6 c⁻¹`, which
slides through the pants and commutes with the tubes.  The defect fixes a torus just inserted,
and the loop of the torus, read as an insertion, a segment and a removal, absorbs it; so there is
no defect.

## Main definitions

* `BordismPresentation.MappingClass.atUnit`: automorphisms of `m ≫ T`, at the unit.

## Main results

* `BordismPresentation.MappingClass.unit_lantern`: the lantern at the unit.
* `BordismPresentation.MappingClass.torus_half_sq`: the half twist squares to the two necks.
-/

universe w v u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.MappingClass

open Planar

section Section_

variable {B : Type u₁} [Bicategory.{w, v} B] {a c c' e : B} {m : c ⟶ a}

/-- A loop at the target is brought down by a section. -/
theorem unitHom_targetHom {p : a ⟶ c} (i : p ≫ m ≅ 𝟙 a) (t : a ⟶ e) (y : Aut (𝟙 e)) :
    unitHom i t (targetHom (m ≫ t) y) = targetHom t y := by
  refine Iso.ext ?_
  simp only [unitHom, MonoidHom.coe_comp, Function.comp_apply, carryHom_hom, beforeHom_hom,
    targetHom_hom]
  rw [← outLoop_comp₂, outLoop_natural, Iso.inv_hom_id_assoc]

/-- A loop at the source is brought down to the loop it becomes after the section. -/
theorem unitHom_sourceHom {p : a ⟶ c} (i : p ≫ m ≅ 𝟙 a) (t : a ⟶ e) {y : Aut (𝟙 c)}
    {x : Aut (𝟙 a)} (hi : p ◁ inLoop y.hom m ≫ i.hom = i.hom ≫ x.hom) :
    unitHom i t (sourceHom (m ≫ t) y) = sourceHom t x := by
  refine Iso.ext ?_
  simp only [unitHom, MonoidHom.coe_comp, Function.comp_apply, carryHom_hom, beforeHom_hom,
    sourceHom_hom, inLoop_comp₁, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerRightIso_inv]
  generalize inLoop y.hom m = P at hi ⊢
  calc _ = (λ_ t).inv ≫ (i.inv ≫ p ◁ P ≫ i.hom) ▷ t ≫ (λ_ t).hom := by bicategory
    _ = _ := by rw [hi, Iso.inv_hom_id_assoc]; rfl

/-- A section made of two steps, the second of which turns a loop into another. -/
theorem section_inLoop {k : a ⟶ c'} {f : c' ⟶ c} {l : c' ⟶ a} (r : f ≫ m ≅ l)
    (i : k ≫ l ≅ 𝟙 a) {P : 𝟙 c ⟶ 𝟙 c} {Q : 𝟙 c' ⟶ 𝟙 c'} {x : 𝟙 a ⟶ 𝟙 a}
    (hf : f ◁ inLoop P m = inLoop Q (f ≫ m)) (hl : inLoop Q l = outLoop l x) :
    (k ≫ f) ◁ inLoop P m ≫ (α_ k f m ≪≫ whiskerLeftIso k r ≪≫ i).hom =
      (α_ k f m ≪≫ whiskerLeftIso k r ≪≫ i).hom ≫ x := by
  rw [comp_whiskerLeft, hf]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
  rw [Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, inLoop_natural, hl,
    whiskerLeft_comp_assoc, ← outLoop_comp₂, outLoop_natural, outLoop_one, inLoop_one]

/-- A cell killed by the second step of a section is killed by the section. -/
theorem section_eq_id {k : a ⟶ c'} {f : c' ⟶ c} {X : m ⟶ m} (hX : f ◁ X = 𝟙 _) :
    (k ≫ f) ◁ X = 𝟙 _ := by
  rw [comp_whiskerLeft, hX]
  simp

/-- A cell of `m ≫ t` which keeps a hole after `m` up to a cell killed by the section keeps the
hole. -/
theorem hole_unitHom {p : a ⟶ c} (i : p ≫ m ≅ 𝟙 a) {t : a ⟶ a} {εd : 𝟙 a ⟶ t}
    {y : Aut (m ≫ t)} {Q : m ⟶ m}
    (hY : (ρ_ m).inv ≫ m ◁ εd ≫ y.hom = Q ≫ (ρ_ m).inv ≫ m ◁ εd) (hQ : p ◁ Q = 𝟙 _) :
    εd ≫ (unitHom i t y).hom = εd := by
  simp only [unitHom, MonoidHom.coe_comp, Function.comp_apply, carryHom_hom, beforeHom_hom,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  generalize y.hom = Y at hY ⊢
  calc _ = 𝟙 _ ⊗≫ (𝟙 a ◁ εd ≫ i.inv ▷ t) ⊗≫ p ◁ Y ⊗≫ i.hom ▷ t ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ i.inv ⊗≫ p ◁ ((ρ_ m).inv ≫ m ◁ εd ≫ Y) ⊗≫ i.hom ▷ t ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ i.inv ⊗≫ ((p ≫ m) ◁ εd ≫ i.hom ▷ t) ⊗≫ 𝟙 _ := by
        rw [hY, whiskerLeft_comp, hQ]; bicategory
    _ = 𝟙 _ ⊗≫ (i.inv ≫ i.hom) ⊗≫ εd ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

end Section_

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

variable (D) in
/-- Automorphisms of `m ≫ T` after the unit on the second input. -/
def atUnit : Aut (D.mul ≫ torus D) →* Aut (torus D) :=
  unitHom (a := D.obj) (m := D.mul) (unitIso D) (torus D)

/-- At the unit a twist of the first input is the twist at the source. -/
theorem whiskerLeft_inLoop_unitIso (x : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    (N.monoidal.tensorUnit.rightUnitor.inv.app D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.unit) ◁
        inLoop (pairLoop N.monoidal.toTensorAssociator x (𝟙 (𝟙 D.obj))) D.mul ≫
        (unitIso D).hom = (unitIso D).hom ≫ x :=
  section_inLoop D.rightUnit _ (by
    rw [← outLoop_whiskerRight, inLoop_comp₁, ← tensorMap₂_outLoop, ← tensorMap₂_inLoop,
      outLoop_one, outLoop_id, inLoop_id]) (inLoop_rApp x)

/-- A loop of the second input dies at the unit with it at the cup. -/
theorem whiskerLeft_inLoop_second {x : 𝟙 D.obj ⟶ 𝟙 D.obj} (hx : outLoop D.unit x = 𝟙 _) :
    (N.monoidal.tensorUnit.rightUnitor.inv.app D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.unit) ◁
        inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 D.obj)) x) D.mul = 𝟙 _ :=
  section_eq_id (a := D.obj) (c' := N.monoidal.tensorObj D.obj N.monoidal.tensorUnit.unit) (by
    rw [← outLoop_whiskerRight, ← tensorMap₂_outLoop, outLoop_id, hx, tensorMap₂_id,
      id_whiskerRight])

/-- `atUnit` undoes whiskering by `m`. -/
theorem atUnit_beforeHom (x : Aut (torus D)) : atUnit D (beforeHom D.mul (torus D) x) = x :=
  unitHom_beforeHom _ _ x

/-- The twist of the output becomes the twist at the target. -/
theorem atUnit_targetHom (x : Aut (𝟙 D.obj)) :
    atUnit D (targetHom (D.mul ≫ torus D) x) = targetHom (torus D) x :=
  unitHom_targetHom _ _ x

/-- The twist of the first input becomes the twist at the source. -/
theorem atUnit_sourceHom (x : Aut (𝟙 D.obj)) :
    atUnit D (sourceHom (D.mul ≫ torus D) (factorAut D x 1)) = sourceHom (torus D) x :=
  unitHom_sourceHom _ _ (whiskerLeft_inLoop_unitIso x.hom)

variable (h : D.IsRibbon)

/-- At the unit a cell of the second input is known after the cup. -/
theorem atUnit_onRight_congr {x y : Aut (torus D)}
    (e : beforeHom D.unit (torus D) x = beforeHom D.unit (torus D) y) :
    atUnit D (carryHom (iotaR h).symm (onRight D x)) =
      atUnit D (carryHom (iotaR h).symm (onRight D y)) := by
  refine congrArg (carryHom _) (Iso.ext ?_)
  refine whiskerLeft_conj_congr (iotaR h).hom (iotaR h).inv ?_
  show N.monoidal.tensorHom (𝟙 D.obj) D.unit ◁
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) x.hom =
    N.monoidal.tensorHom (𝟙 D.obj) D.unit ◁
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) y.hom
  have hu : ∀ w : Aut (torus D), N.monoidal.tensorHom (𝟙 D.obj) D.unit ◁
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) w.hom =
        (N.monoidal.tensorCompLeft D.obj D.unit (torus D)).inv ≫
          tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (D.unit ◁ w.hom) ≫
            (N.monoidal.tensorCompLeft D.obj D.unit (torus D)).hom := fun w => by
    rw [tensorMap₂_whiskerLeft_right]; simp
  rw [hu, hu, show D.unit ◁ x.hom = D.unit ◁ y.hom from congrArg Iso.hom e]

/-- An automorphism carried to the second input stays itself. -/
theorem atUnit_onRight_of_mem {x : Aut (torus D)} (hx : x ∈ carriedRight h) :
    atUnit D (carryHom (iotaR h).symm (onRight D x)) = x := by
  rw [carryHom_symm_eq _ (show carryHom (iotaR h) (beforeHom D.mul (torus D) x) = onRight D x
    from hx), atUnit_beforeHom]

/-- II becomes the right tube. -/
theorem atUnit_segment :
    atUnit D (carryHom (α_ D.mul D.comul D.mul)
      (afterHom (D.mul ≫ D.comul) D.mul (segmentTwist D h))) = rightTube D := by
  rw [← carryHom_symm_eq _ (carryHom_iotaR_segmentTwist h),
    atUnit_onRight_congr h (beforeHom_unit_leftTube D (ribbonLaw_of_isRibbon h)
        (biadjointLaw_of_isRibbon h)),
    atUnit_onRight_of_mem h (rightTube_mem_carriedRight h)]

/-- The twist of the last pair becomes the twist at the end of `u ≫ T`. -/
theorem atUnit_lastTwist : atUnit D (lastTwist D h) = endTwist h D.twist := by
  rw [lastTwist_eq]
  rfl

/-- A twist at the end of `u ≫ T` commutes with what is carried to the second input. -/
theorem commute_endTwist {x : Aut (torus D)} (hx : x ∈ carriedRight h) (y : Aut (𝟙 D.obj)) :
    Commute (endTwist h y) x := by
  have c : Commute (targetHom (torus D) y) x := Iso.ext (by
    simp only [aut_mul_hom, targetHom_hom]
    exact (outLoop_natural _ _).symm)
  rw [← atUnit_onRight_of_mem h hx]
  exact ((c.map (onRight D)).map (carryHom (iotaR h).symm)).map (atUnit D)

/-- **The lantern at the unit.** -/
theorem unit_lantern
    (hH : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid) :
    leftTube D * atUnit D (skipTwist D h) * endTwist h D.twist =
      targetHom (torus D) D.twist * sourceHom (torus D) D.twist *
        (rightTube D * rightTube D) := by
  have e := congrArg (atUnit D) (tube_lantern D h hH)
  simp only [map_mul, atUnit_beforeHom, atUnit_lastTwist, atUnit_targetHom D.twist,
    atUnit_sourceHom D.twist, atUnit_segment h] at e
  rw [e, mul_assoc (targetHom (torus D) D.twist), mul_assoc (targetHom (torus D) D.twist),
    mul_assoc (targetHom (torus D) D.twist),
    (commute_sourceHom D.twist (rightTube D * rightTube D)).eq]

/-- A twist at the end of `u ≫ T` fixes a torus just inserted when it dies at the cup. -/
theorem epsilonDagger_endTwist {y : Aut (𝟙 D.obj)} (hy : D.unit ◁ y.hom = 𝟙 _) :
    D.epsilonDagger ≫ (endTwist h y).hom = D.epsilonDagger := by
  have hy' : outLoop D.unit y.hom = 𝟙 D.unit := by simp [outLoop, hy]
  let P := pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 D.obj)) y.hom
  have hY : (ρ_ D.mul).inv ≫ D.mul ◁ D.epsilonDagger ≫ (iotaR h).hom ≫
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (outLoop (torus D) y.hom) ▷ D.mul ≫
        (iotaR h).inv = inLoop P D.mul ≫ (ρ_ D.mul).inv ≫ D.mul ◁ D.epsilonDagger := by
    have ht : tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) D.epsilonDagger ≫
        tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (outLoop (torus D) y.hom) =
        tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) y.hom ≫
          tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) D.epsilonDagger := by
      rw [← tensorMap₂_comp, ← tensorMap₂_comp, ← outLoop_natural, outLoop_one, inLoop_one]
    have hi := epsilonDagger_iotaR h
    calc _ = ((ρ_ D.mul).inv ≫ D.mul ◁ D.epsilonDagger ≫ (iotaR h).hom) ≫
          tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (outLoop (torus D) y.hom) ▷ D.mul ≫
            (iotaR h).inv := by simp only [Category.assoc]
      _ = inLoop P D.mul ≫ ((ρ_ D.mul).inv ≫ D.mul ◁ D.epsilonDagger ≫ (iotaR h).hom) ≫
            (iotaR h).inv := by
          rw [hi]
          simp only [comp_whiskerRight, Category.assoc]
          rw [← comp_whiskerRight_assoc (tensorMap₂ N.monoidal.tensor _ D.epsilonDagger), ht]
          simp [P, inLoop, pairLoop]
      _ = _ := by simp
  exact hole_unitHom (a := D.obj) (m := D.mul) (unitIso D)
    (y := carryHom (iotaR h).symm (onRight D (targetHom (torus D) y))) hY
    (whiskerLeft_inLoop_second hy')

/-- An automorphism carried to the second input which commutes with the left tube and fixes a
torus just inserted is the identity. -/
theorem eq_one_of_fixes {b q : Aut (torus D)} (hb : b.hom = D.dehnTwistA)
    (hq : q ∈ carriedRight h) (he : Commute q (leftTube D))
    (hε : D.epsilonDagger ≫ q.hom = D.epsilonDagger) : q = 1 := by
  set X := carryHom (α_ D.mul D.comul D.mul)
    (afterHom (D.mul ≫ D.comul) D.mul (segmentTwist D h))
  have hc : Commute (beforeHom D.mul (torus D) q) X := by
    have e := (he.map (onRight D)).map (carryHom (iotaR h).symm)
    rwa [carryHom_symm_eq _ (show carryHom (iotaR h) (beforeHom D.mul (torus D) q) = onRight D q
      from hq), carryHom_symm_eq _ (carryHom_iotaR_segmentTwist h)] at e
  have hX : (X⁻¹).hom ≫ D.mul ◁ q.hom = D.mul ◁ q.hom ≫ (X⁻¹).hom :=
    congrArg Iso.hom hc.inv_right.eq
  have hXi : (X⁻¹).hom =
      (α_ D.mul D.comul D.mul).inv ≫ D.dehnTwistIIInv ▷ D.mul ≫ (α_ D.mul D.comul D.mul).hom := by
    rw [← map_inv, ← map_inv]
    rfl
  rw [hXi] at hX
  have hbq : b.hom ≫ q.hom = b.hom := by
    rw [hb, Position.dehnTwistA_eq_torusBubbleBack h]
    simp only [Position.torusBubbleBack]
    generalize q.hom = r at hX hε
    generalize D.dehnTwistIIInv = Z at hX
    calc _ = 𝟙 _ ⊗≫ torus D ◁ D.epsilonDagger ⊗≫
          D.comul ◁ ((α_ D.mul D.comul D.mul).inv ≫ Z ▷ D.mul ≫ (α_ D.mul D.comul D.mul).hom) ⊗≫
            (D.epsilon ▷ torus D ≫ 𝟙 D.obj ◁ r) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ torus D ◁ D.epsilonDagger ⊗≫
          D.comul ◁ (((α_ D.mul D.comul D.mul).inv ≫ Z ▷ D.mul ≫
            (α_ D.mul D.comul D.mul).hom) ≫ D.mul ◁ r) ⊗≫
            D.epsilon ▷ torus D ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ torus D ◁ (D.epsilonDagger ≫ r) ⊗≫
          D.comul ◁ ((α_ D.mul D.comul D.mul).inv ≫ Z ▷ D.mul ≫
            (α_ D.mul D.comul D.mul).hom) ⊗≫ D.epsilon ▷ torus D ⊗≫ 𝟙 _ := by
          rw [hX]; bicategory
      _ = _ := by rw [hε]; bicategory
  refine Iso.ext ?_
  show q.hom = 𝟙 _
  exact (b.cancel_iso_hom_left _ _).1 (hbq.trans (Category.comp_id _).symm)

/-- Two automorphisms which fix a torus just inserted have a product which does. -/
theorem fixes_mul {x y : Aut (torus D)} (hx : D.epsilonDagger ≫ x.hom = D.epsilonDagger)
    (hy : D.epsilonDagger ≫ y.hom = D.epsilonDagger) :
    D.epsilonDagger ≫ (x * y).hom = D.epsilonDagger := by
  rw [aut_mul_hom, reassoc_of% hy, hx]

/-- **The half twist of a torus squares to its two necks.** -/
theorem torus_half_sq (hD : D.IsAnomalyFree)
    (hH : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)
    {b : Aut (torus D)} (hb : b.hom = D.dehnTwistA)
    (hd : rightTube D * b * rightTube D = b * rightTube D * b) :
    b * (rightTube D * leftTube D) * b * (leftTube D * rightTube D) *
        (b * (rightTube D * leftTube D) * b * (leftTube D * rightTube D)) =
      sourceHom (torus D) D.twist * targetHom (torus D) D.twist := by
  have h := hD.1.1
  have hbR := loop_mem_carriedRight h hb (isLinearLeft_dehnTwistIIInv h)
  have hbL := loop_mem_carriedLeft h hb (isLinearRight_dehnTwistIIInv h)
  have he := leftTube_braid h hbL hd
  have hde : Commute (rightTube D) (leftTube D) := (commute_leftTube_rightTube D).symm
  set f := atUnit D (skipTwist D h)
  set c := endTwist h D.twist
  set Z := targetHom (torus D) D.twist * sourceHom (torus D) D.twist
  have hZ : ∀ x, Commute Z x := fun x =>
    (commute_targetHom D.twist x).mul_left (commute_sourceHom D.twist x)
  have hf : f * b * f = b * f * b := by
    have e := congrArg (atUnit D) (skipTwist_braid h hbL hbR hd)
    simpa only [map_mul, atUnit_beforeHom] using e
  have hl := unit_lantern h hH
  have hcb : Commute c b := commute_endTwist h hbR _
  have hdef := half_sq_eq_defect hd he hf hde hcb (hZ _) (hZ _) hl
  have hq : (rightTube D * b) ^ 6 * c⁻¹ = 1 := by
    refine eq_one_of_fixes h hb
      (mul_mem (pow_mem (mul_mem (rightTube_mem_carriedRight h) hbR) 6)
        (inv_mem (endTwist_mem_carriedRight h _)))
      (commute_chainDefect hd he hf hde hcb (hZ _) (hZ _) (hZ _) hl) ?_
    have hbε : D.epsilonDagger ≫ b.hom = D.epsilonDagger := by
      rw [hb, StandardHandle.epsilonDagger_dehnTwistA D hD]
    have hb' : b.inv = StandardHandle.dehnTwistAInv D :=
      (congrArg Iso.inv (Iso.ext hb : b = Position.loopTwist hD.1)).trans
        (Position.loopTwist_inv hD.1)
    have hflip := StandardHandle.epsilonDagger_halfTwist D hD.1 b hb hb'
    have h3 : (rightTube D * b) ^ 3 = rightTube D * b * b * rightTube D * (b * b) :=
      calc (rightTube D * b) ^ 3
          = rightTube D * b * (rightTube D * b * rightTube D) * b := by
            simp only [pow_three]; group
        _ = rightTube D * b * (b * rightTube D * b) * b := by rw [hd]
        _ = _ := by group
    have hc : D.epsilonDagger ≫ (c⁻¹).hom = D.epsilonDagger := by
      have e := epsilonDagger_endTwist h (y := D.twist) (twistUnit_of_isRibbon h)
      rw [aut_inv_hom]
      exact (Iso.comp_inv_eq c).2 e.symm
    refine fixes_mul ?_ hc
    rw [show (6 : ℕ) = 3 + 3 from rfl, pow_add, h3]
    exact fixes_mul (fixes_mul hflip (fixes_mul hbε hbε)) (fixes_mul hflip (fixes_mul hbε hbε))
  rw [hq, mul_one] at hdef
  rw [← (commute_targetHom D.twist _).eq, show leftTube D * rightTube D = rightTube D * leftTube D
    from hde.eq.symm]
  exact hdef

end BordismPresentation.MappingClass
