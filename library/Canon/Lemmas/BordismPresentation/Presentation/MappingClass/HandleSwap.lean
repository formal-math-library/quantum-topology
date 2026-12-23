/-
The swap of two neighbouring tori by the slides past the copants and the pants.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.HandleSwapAlgebra
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.InsertionPosition
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.LoopBraid
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Middle
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.NeckJoin
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.PositionPaste
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.SlidePair
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Torus
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The swap of two handles

The first of two tori slides past the copants of the second to the first output, and from there
past the pants to after them: an automorphism of two tori in a row.

## Main definitions

* `BordismPresentation.MappingClass.handleSwap`: the swap.

## Main results

* `handleSwap_joinTube`: what the swap does to the next joining tube.
* `epsilonDagger_handleSwap`: it carries a torus inserted after another to one before it.
* `handleSwap_eq`: **the swap is a word in the twists** of the two tori.
-/

universe w v u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.MappingClass

open Planar

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} (h : D.IsRibbon)

/-- The first of two tori moved past the second, by the slides `torusComul` and `iotaL`. -/
def handleSwap : Aut (torus D ≫ torus D) :=
  (α_ (torus D) D.comul D.mul).symm ≪≫ whiskerRightIso (torusComul D h) D.mul ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso D.comul (iotaL h).symm ≪≫ (α_ _ _ _).symm

/-- **The second joining tube of three tori, swapped** with the first two, is the right tube of
the last torus behind. -/
theorem handleSwap_joinTube :
    carryHom (whiskerRightIso (handleSwap h) (torus D))
        (carryHom (α_ (torus D) (torus D) (torus D)).symm
          (beforeHom (torus D) (torus D ≫ torus D) (joinTube D h))) =
      behindHom h (beforeHom (torus D) (torus D) (rightTube D)) := by
  simp only [behindHom, MonoidHom.comp_apply, pairHom_beforeHom,
    carryHom_symm_eq (iotaL h) (carryHom_iotaL_segmentTwist h)]
  rw [← segmentPart_segment]
  refine Iso.ext ?_
  simp only [segmentPart, MonoidHom.comp_apply, carryHom_hom, beforeHom_hom, handleSwap, slideIso,
    behindIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  generalize (α_ D.mul D.comul D.mul).inv ≫ _ ≫ _ = Y
  set F := torusComul D h
  set ι := iotaL h
  calc _ = 𝟙 _ ⊗≫ D.comul ◁ ι.hom ▷ torus D ⊗≫
        (F.inv ▷ (D.mul ≫ torus D) ≫ (torus D ≫ D.comul) ◁ Y) ⊗≫ F.hom ▷ (D.mul ≫ torus D) ⊗≫
          D.comul ◁ ι.inv ▷ torus D ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ D.comul ◁ ι.hom ▷ torus D ⊗≫
        (D.comul ≫ N.monoidal.tensorHom (torus D) (𝟙 D.obj)) ◁ Y ⊗≫
          (F.inv ≫ F.hom) ▷ (D.mul ≫ torus D) ⊗≫ D.comul ◁ ι.inv ▷ torus D ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The mate of the associator is the bend of the associator. -/
theorem comulAssoc_eq_bend :
    (comulAssoc D (biadjointLaw_of_isRibbon h)).hom = (α_ _ _ _).hom ≫
      Position.bend D.eta D.epsilon (N.monoidal.rightTensorUnit D.eta D.obj)
        (𝟙 ((N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫
            N.monoidal.assocInvApp D.obj D.obj D.obj) ≫
            N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul) ⊗≫
          N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁
            (N.monoidal.assocCounitIso D.obj D.obj D.obj).hom ▷
              N.monoidal.tensorHom (𝟙 D.obj) D.mul ⊗≫
          N.monoidal.leftTensorCounit D.obj D.epsilon)
        (α_ _ _ _ ≪≫ D.assoc.symm) := by
  show Bicategory.conjugateEquiv _ _ D.assoc.hom = _
  rw [Bicategory.conjugateEquiv_apply']
  simp only [Position.bend, Position.closePaste, Bicategory.Adjunction.comp,
    Bicategory.Adjunction.compUnit, Bicategory.Adjunction.compCounit, mulAdjunction,
    leftTensorAdjunction, rightTensorAdjunction, Iso.trans_inv, Iso.symm_inv,
    show (N.monoidal.assocAdjunction D.obj D.obj D.obj).counit =
      (N.monoidal.assocCounitIso D.obj D.obj D.obj).hom from rfl]
  bicategory

/-- **A torus inserted after another**, swapped, is inserted before it. -/
theorem epsilonDagger_handleSwap :
    ((ρ_ (torus D)).inv ≫ torus D ◁ D.epsilonDagger) ≫ (handleSwap h).hom =
      (λ_ (torus D)).inv ≫ D.epsilonDagger ▷ torus D := by
  have hR := rigidityLaw_of_isRibbon h
  obtain ⟨⟨hm, hm'⟩, -, ⟨-, hd⟩, -, -⟩ := id (biadjointLaw_of_isRibbon h)
  let a : (N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul) ≫
      D.mul ≅ N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul :=
    α_ _ _ _ ≪≫ D.assoc.symm
  let u₂ := N.monoidal.leftTensorUnit D.obj D.epsilonDagger ⊗≫
      N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁ (N.monoidal.assocCounitIso D.obj D.obj D.obj).inv ▷
        N.monoidal.tensorHom (𝟙 D.obj) D.mul ⊗≫
      𝟙 ((N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫ N.monoidal.assocInvApp D.obj D.obj D.obj) ≫
        N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul)
  let c₂ := 𝟙 ((N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫
        N.monoidal.assocInvApp D.obj D.obj D.obj) ≫
        N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul) ⊗≫
      N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁ (N.monoidal.assocCounitIso D.obj D.obj D.obj).hom ▷
        N.monoidal.tensorHom (𝟙 D.obj) D.mul ⊗≫ N.monoidal.leftTensorCounit D.obj D.epsilon
  have hb := Position.open_bend D.eta D.epsilon (N.monoidal.rightTensorUnit D.eta D.obj)
    (N.monoidal.rightTensorCounit D.epsilon D.obj) c₂ a D.epsilonDagger D.etaDagger hd hm'
    (rightTensorAdjunction _ ⟨D.eta, D.epsilon, hm, hm'⟩ _).left_triangle
    (N.monoidal.rightTensorUnit D.epsilonDagger D.obj) u₂ ?_ ?_
  · have hι : (iotaL h).inv =
        (N.monoidal.tensorCompRight D.comul D.mul D.obj).hom ▷ D.mul ⊗≫
          N.monoidal.tensorHom D.comul (𝟙 D.obj) ◁ D.assoc.hom ⊗≫
            D.frobeniusatorRight ▷ D.mul ⊗≫ 𝟙 (D.mul ≫ torus D) := by
      simp only [iotaL, slide, frobeniusatorRightIso, Iso.trans_inv, Iso.symm_inv,
        whiskerRightIso_inv, whiskerLeftIso_inv]
      bicategory
    simp only [handleSwap, torusComul, frobeniusatorLeftIso, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, frobeniusatorLeftInv_eq_openSeam,
      comulAssoc_eq_bend h]
    rw [hι]
    set X := Position.bend D.eta D.epsilon (N.monoidal.rightTensorUnit D.eta D.obj) c₂ a with hX
    set C := N.monoidal.tensorCompRight D.comul D.mul D.obj
    set u₁ := N.monoidal.leftTensorUnit D.obj D.epsilonDagger
    calc _ = 𝟙 _ ⊗≫ D.comul ◁ (𝟙 D.mul ⊗≫ D.mul ◁ D.epsilonDagger ⊗≫
          openSeam D.etaDagger u₁ (Pseudomonoid.assocInv D.mul D.assoc).hom ▷ D.mul ⊗≫
            𝟙 ((N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫
              N.monoidal.assocInvApp D.obj D.obj D.obj ≫
                N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫ D.mul)) ⊗≫
          X ▷ (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul) ⊗≫
          D.comul ◁ (C.inv ≫ C.hom) ▷ D.mul ⊗≫
          (D.comul ≫ N.monoidal.tensorHom D.comul (𝟙 D.obj)) ◁ D.assoc.hom ⊗≫
          D.comul ◁ D.frobeniusatorRight ▷ D.mul ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ D.comul ◁ u₁ ▷ D.mul ⊗≫ (D.comul ≫ N.monoidal.tensorHom (𝟙 D.obj) D.comul) ◁
            (Pseudomonoid.assocInv D.mul D.assoc).hom ⊗≫
          (X ▷ (N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul) ≫
            (D.comul ≫ N.monoidal.tensorHom D.comul (𝟙 D.obj)) ◁ D.assoc.hom) ⊗≫
          D.comul ◁ D.frobeniusatorRight ▷ D.mul ⊗≫ 𝟙 _ := by
          rw [openSeam_whiskerRight D.epsilonDagger D.etaDagger hd, Iso.inv_hom_id]
          bicategory
      _ = 𝟙 _ ⊗≫ D.comul ◁ u₁ ▷ D.mul ⊗≫ D.comul ◁ N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁
            (N.monoidal.assocCounitIso D.obj D.obj D.obj).inv ▷
              (N.monoidal.tensorHom (𝟙 D.obj) D.mul ≫ D.mul) ⊗≫
          (D.comul ≫ N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫
            N.monoidal.assocInvApp D.obj D.obj D.obj) ◁ (D.assoc.inv ≫ D.assoc.hom) ⊗≫
          X ▷ (N.monoidal.assocApp D.obj D.obj D.obj ≫
            N.monoidal.tensorHom (𝟙 D.obj) D.mul ≫ D.mul) ⊗≫
          D.comul ◁ D.frobeniusatorRight ▷ D.mul ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
          simp only [Pseudomonoid.assocInv, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
            whiskerRightIso_hom]
          bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 D.comul ⊗≫ D.comul ◁ u₂ ⊗≫
            X ▷ (N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul) ⊗≫
              𝟙 (D.comul ≫ N.monoidal.tensorHom D.comul (𝟙 D.obj) ≫
                N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul)) ▷
                D.mul ⊗≫
          D.comul ◁ D.frobeniusatorRight ▷ D.mul ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id]
          simp only [u₂]
          bicategory
      _ = 𝟙 _ ⊗≫ D.epsilonDagger ▷ torus D ⊗≫
          D.comul ◁ (D.frobeniusatorRightInv ≫ D.frobeniusatorRight) ▷ D.mul ⊗≫ 𝟙 _ := by
          rw [hX, ← hb]
          simp only [Position.openPaste, a, frobeniusatorRightInv_eq_openSeam, openSeam,
            Iso.trans_inv, Iso.symm_inv]
          bicategory
      _ = _ := by rw [hR.2.2]; bicategory
  · refine Eq.trans ?_ hR.2.1
    simp only [Position.openPaste, Position.closePaste, a, frobeniusatorRightInv_eq_openSeam,
      frobeniusatorRight_eq_closeSeam, openSeam, closeSeam, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv]
    bicategory
  · have e₁ : Position.openPaste D.etaDagger u₂ a.hom =
        D.frobeniusatorLeftInv ≫ (α_ _ _ _).inv := by
      simp only [Position.openPaste, a, u₂, ModularObjectData.frobeniusatorLeftInv,
        Iso.trans_hom, Iso.symm_hom]
      bicategory
    have e₂ : Position.closePaste D.eta c₂ a.inv = (α_ _ _ _).hom ≫ D.frobeniusatorLeft := by
      simp only [Position.closePaste, a, c₂, ModularObjectData.frobeniusatorLeft,
        Iso.trans_inv, Iso.symm_inv]
      bicategory
    rw [e₁, e₂, Category.assoc, Iso.inv_hom_id_assoc, hR.1.2]

/-- **A torus inserted before a torus** absorbs the square of the chain of the tube between the
two and its loop. -/
theorem insert_torus_inverse (h : D.IsModular) :
    (λ_ (torus D)).inv ≫ D.epsilonDagger ▷ torus D ≫ (joinTube D h.1).inv ≫
        StandardHandle.dehnTwistAInv D ▷ torus D =
      (λ_ (torus D)).inv ≫ D.epsilonDagger ▷ torus D ≫ (joinTube D h.1).hom ≫
        D.dehnTwistA ▷ torus D := by
  obtain ⟨h₁, h₂⟩ := Position.handleBetween_twist h
  have hB := biadjointLaw_of_isRibbon h.1
  have hl := Position.insert_left D.epsilonDagger D.etaDagger D.epsilon hB.2.2.1.1 h₂
  have hl' := Position.insert_left D.epsilonDagger D.etaDagger D.epsilon hB.2.2.1.1 h₁
  rw [← Position.dehnTwistA_eq_torusBubble] at hl
  rw [show Position.torusBubble D.epsilonDagger D.epsilon D.dehnTwistII =
    StandardHandle.dehnTwistAInv D from rfl] at hl'
  rw [← aut_inv_hom, joinTube, ← map_inv, joinHom, betweenHom_hom, betweenHom_hom, aut_inv_hom,
    segmentTwist_hom, segmentTwist_inv]
  refine (Eq.trans ?_ (hl'.trans hl.symm)).trans ?_ <;> dsimp only [torus] <;> bicategory

/-- **The word of the swap after an insertion** before a torus is an insertion after it, between
twists. -/
theorem insertion_swapWord (hD : D.IsAnomalyFree)
    (hH : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)
    {b : Aut (torus D)} (hb : b.hom = D.dehnTwistA) :
    ((λ_ (torus D)).inv ≫ D.epsilonDagger ▷ torus D) ≫
        (((afterHom (torus D) (torus D) (leftTube D))⁻¹ *
          (afterHom (torus D) (torus D) b)⁻¹ * afterHom (torus D) (torus D) (leftTube D) *
          (joinTube D h)⁻¹ * afterHom (torus D) (torus D) b *
          (beforeHom (torus D) (torus D) b)⁻¹ * (beforeHom (torus D) (torus D) (leftTube D))⁻¹ *
          joinTube D h * beforeHom (torus D) (torus D) b)⁻¹).hom =
      (leftTube D * b * leftTube D).hom ≫ ((ρ_ (torus D)).inv ≫ torus D ◁ D.epsilonDagger) ≫
        (afterHom (torus D) (torus D) (leftTube D) * afterHom (torus D) (torus D) b *
          joinTube D h).hom := by
  have hbR := loop_mem_carriedRight h hb (isLinearLeft_dehnTwistIIInv h)
  have hbL := loop_mem_carriedLeft h hb (isLinearRight_dehnTwistIIInv h)
  have hd := rightTube_braid_loop hD hH hb
  have he := leftTube_braid h hbL hd
  have hε := StandardHandle.epsilonDagger_dehnTwistA D hD
  have h₀ : ∀ x : Aut (torus D), ((λ_ (torus D)).inv ≫ D.epsilonDagger ▷ torus D) ≫
      (beforeHom (torus D) (torus D) x).hom =
        x.hom ≫ (λ_ (torus D)).inv ≫ D.epsilonDagger ▷ torus D := fun x => by
    rw [beforeHom_hom, Category.assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc]
  have h₁ : ∀ x : Aut (torus D), ((ρ_ (torus D)).inv ≫ torus D ◁ D.epsilonDagger) ≫
      (afterHom (torus D) (torus D) x).hom =
        x.hom ≫ (ρ_ (torus D)).inv ≫ torus D ◁ D.epsilonDagger := fun x => by
    rw [afterHom_hom, Category.assoc, whisker_exchange, rightUnitor_inv_naturality_assoc]
  obtain rfl : b = Position.loopTwist hD.1 := Iso.ext hb
  refine insertion_word (braid_map (afterHom (torus D) (torus D)) he)
    (joinTube_braid h hbL hd).symm (joinTube_braid' h hbR he)
    (braid_map (beforeHom (torus D) (torus D)) he) (commute_afterHom_beforeHom _ _ _ _)
    (commute_afterHom_beforeHom _ _ _ _) (commute_afterHom_insert_joinTube h _)
    (commute_afterHom_beforeHom _ _ _ _) (commute_afterHom_beforeHom _ _ _ _)
    (commute_beforeHom_insert_joinTube h _) ?_ ?_ ?_ (h₀ _) (h₁ _) (h₁ _)
  · rw [afterHom_hom, Position.loopTwist_hom, Category.assoc, ← comp_whiskerRight, hε]
  · simp only [aut_mul_hom, afterHom_hom, beforeHom_hom, Position.loopTwist_hom, Category.assoc]
    exact (Position.insert_torus hD.1).symm
  · rw [← map_inv]
    simp only [aut_mul_hom, afterHom_hom, aut_inv_hom, Position.loopTwist_hom,
      Position.loopTwist_inv, Category.assoc]
    exact insert_torus_inverse hD.1

/-- **The swap of two handles** is an element of the twists of two tori in a row. -/
theorem handleSwap_eq (hD : D.IsAnomalyFree)
    (hH : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)
    {b : Aut (torus D)} (hb : b.hom = D.dehnTwistA) :
    handleSwap h =
      (afterHom (torus D) (torus D) (leftTube D))⁻¹ * (afterHom (torus D) (torus D) b)⁻¹ *
          afterHom (torus D) (torus D) (leftTube D) * (joinTube D h)⁻¹ *
          afterHom (torus D) (torus D) b * (beforeHom (torus D) (torus D) b)⁻¹ *
          (beforeHom (torus D) (torus D) (leftTube D))⁻¹ * joinTube D h *
          beforeHom (torus D) (torus D) b *
        (afterHom (torus D) (torus D) (leftTube D) * afterHom (torus D) (torus D) b *
          joinTube D h * afterHom (torus D) (torus D) (leftTube D) *
          afterHom (torus D) (torus D) b * afterHom (torus D) (torus D) (leftTube D)) := by
  have hbR := loop_mem_carriedRight h hb (isLinearLeft_dehnTwistIIInv h)
  have hbL := loop_mem_carriedLeft h hb (isLinearRight_dehnTwistIIInv h)
  have hd := rightTube_braid_loop hD hH hb
  have he := leftTube_braid h hbL hd
  have he' := leftTube_mem_carriedLeft h
  have hhalf := torus_half_sq hD hH hb hd
  have hlantern := join_lantern hD hH hb
  let A := afterHom (torus D) (torus D)
  let B := beforeHom (torus D) (torus D)
  let A' := afterHom (torus D ≫ torus D) (torus D)
  let c := carryHom (α_ (torus D) (torus D) (torus D)).symm
    (beforeHom (torus D) (torus D ≫ torus D) (joinTube D h))
  let S := behindHom h (B (rightTube D))
  -- the first torus misses the second joining tube
  have hfirst : ∀ x : Aut (torus D), Commute (A' (A x)) c := fun x => by
    rw [show A' (A x) = carryHom (α_ (torus D) (torus D) (torus D)).symm
      (afterHom (torus D) (torus D ≫ torus D) x) from Iso.ext (by simp [A, A'])]
    exact (commute_afterHom_beforeHom _ _ _ _).map _
  have hjoin : Commute (A' (joinTube D h)) c := by
    simp only [A', c]
    rw [← behindHom_afterHom_rightTube, ← behindHom_joinTube]
    exact (commute_afterHom_insert_joinTube h _).map _
  have hsecond : Commute (A' (B (leftTube D))) c ∧
      c * A' (B b) * c = A' (B b) * c * A' (B b) := by
    simp only [A', B, c]
    rw [← behindHom_afterHom_of_mem h he', ← behindHom_afterHom_of_mem h hbL,
      ← behindHom_joinTube]
    exact ⟨(commute_afterHom_insert_joinTube h _).map _,
      braid_map _ (joinTube_braid h hbL hd)⟩
  have hlast : Commute (beforeHom (torus D ≫ torus D) (torus D) (leftTube D)) c := by
    simp only [c]
    rw [← behindHom_beforeHom_of_mem h he', ← behindHom_joinTube]
    exact (commute_beforeHom_insert_joinTube h _).map _
  have hqS : A' (A b) * S * A' (A b) = S * A' (A b) * S := by
    simp only [S, B, A', A]
    rw [behindHom_beforeHom_rightTube h hbR hbL hd hhalf hlantern hH,
      ← aheadHom_of_fixed h (pairHom_afterHom_of_mem h hbL)]
    exact (braid_map _ (braid_map A hd)).symm
  obtain ⟨Q, hQ⟩ : ∃ Q, (A (leftTube D))⁻¹ * (A b)⁻¹ * A (leftTube D) * (joinTube D h)⁻¹ *
      A b * (B b)⁻¹ * (B (leftTube D))⁻¹ * joinTube D h * B b = Q := ⟨_, rfl⟩
  have hS : S = A' Q * c * (A' Q)⁻¹ := by
    rw [← hQ]
    simp only [map_mul A', map_inv A']
    exact crossing_eq_conj (braid_map A' (braid_map A he))
      (braid_map A' (joinTube_braid h hbL hd).symm) (braid_map A' (joinTube_braid' h hbR he))
      (braid_map A' (braid_map B he)) hsecond.2 hqS
      ((commute_afterHom_beforeHom _ _ _ _).map A') ((commute_afterHom_beforeHom _ _ _ _).map A')
      (hfirst b) ((commute_beforeHom_insert_joinTube h _).map A') hsecond.1 hjoin
      (commute_afterHom_beforeHom _ _ _ _) (commute_afterHom_beforeHom _ _ _ _).symm
      (commute_afterHom_beforeHom _ _ _ _).symm hlast (commute_afterHom_beforeHom _ _ _ _).symm
      (commute_afterHom_beforeHom _ _ _ _).symm (behindHom_star h hbL hd hhalf hlantern)
  set σ := handleSwap h
  set rem := (torus D ≫ torus D) ◁ D.epsilon ≫ (ρ_ (torus D ≫ torus D)).hom with hrem
  have hnat : ∀ z : Aut (torus D ≫ torus D), (A' z).hom ≫ rem = rem ≫ z.hom := fun z => by
    rw [afterHom_hom, hrem, ← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc]
  have hp : (B b).hom =
      ((ρ_ (torus D)).inv ≫ torus D ◁ D.epsilonDagger) ▷ torus D ≫ (c⁻¹).hom ≫ rem := by
    simp only [B, c, rem, ← map_inv, beforeHom_hom, carryHom_hom, Iso.symm_hom, Iso.symm_inv,
      aut_inv_hom, hb, dehnTwistA_eq D h]
    generalize (joinTube D h).inv = J
    bicategory
  have hc : (c⁻¹).hom ≫ σ.hom ▷ torus D = σ.hom ▷ torus D ≫ (S⁻¹).hom := by
    have e := congrArg Iso.hom ((map_inv (carryHom (whiskerRightIso σ (torus D))) c).trans
      (congrArg (·⁻¹) (handleSwap_joinTube h)))
    exact (Iso.inv_comp_eq (whiskerRightIso σ (torus D))).1 e
  have hw : A (leftTube D) * A b * A (leftTube D) = A (leftTube D * b * leftTube D) := by
    rw [map_mul, map_mul]
  have hF : Commute (A (leftTube D) * A b * A (leftTube D)) (B b) := by
    rw [hw]; exact commute_afterHom_beforeHom _ _ _ _
  have hcW : Commute c (A' (A (leftTube D) * A b * joinTube D h)) := by
    rw [map_mul, map_mul]
    exact (((hfirst _).symm.mul_right (hfirst b).symm).mul_right hjoin.symm)
  have key : σ * B b = Q * (A (leftTube D) * A b * joinTube D h) * B b *
      A (leftTube D * b * leftTube D) := by
    refine Iso.ext ?_
    have hS' : (S⁻¹).hom = (A' Q⁻¹).hom ≫ (c⁻¹).hom ≫ (A' Q).hom := by
      rw [hS, map_inv]
      simp [mul_assoc]
    calc (σ * B b).hom = ((ρ_ (torus D)).inv ≫ torus D ◁ D.epsilonDagger) ▷ torus D ≫
          (c⁻¹).hom ≫ σ.hom ▷ torus D ≫ rem := by
          rw [aut_mul_hom, hp, Category.assoc, Category.assoc, ← hnat σ]
          rfl
      _ = (((ρ_ (torus D)).inv ≫ torus D ◁ D.epsilonDagger) ≫ σ.hom) ▷ torus D ≫
          (S⁻¹).hom ≫ rem := by
          rw [reassoc_of% hc]
          simp only [comp_whiskerRight, Category.assoc]
      _ = ((((λ_ (torus D)).inv ≫ D.epsilonDagger ▷ torus D) ≫ (Q⁻¹).hom) ▷ torus D) ≫
          (c⁻¹).hom ≫ rem ≫ Q.hom := by
          rw [epsilonDagger_handleSwap h, hS', comp_whiskerRight_assoc _ (Q⁻¹).hom]
          simp only [Category.assoc, hnat]
          rfl
      _ = ((leftTube D * b * leftTube D).hom ▷ torus D) ≫
          ((ρ_ (torus D)).inv ≫ torus D ◁ D.epsilonDagger) ▷ torus D ≫
            ((A' (A (leftTube D) * A b * joinTube D h)).hom ≫ (c⁻¹).hom) ≫ rem ≫ Q.hom := by
          have hins := insertion_swapWord h hD hH hb
          rw [hQ] at hins
          rw [hins]
          simp only [comp_whiskerRight, Category.assoc]
          rfl
      _ = _ := by
          rw [show (A' (A (leftTube D) * A b * joinTube D h)).hom ≫ (c⁻¹).hom =
              (c⁻¹).hom ≫ (A' (A (leftTube D) * A b * joinTube D h)).hom from
            congrArg Iso.hom hcW.inv_left.eq, Category.assoc, reassoc_of% hnat]
          show _ = (A (leftTube D * b * leftTube D)).hom ≫ (B b).hom ≫
            (A (leftTube D) * A b * joinTube D h).hom ≫ Q.hom
          rw [hp]
          simp only [Category.assoc]
          rfl
  suffices σ = Q * (A (leftTube D) * A b * joinTube D h * A (leftTube D) * A b *
      A (leftTube D)) by rwa [← hQ] at this
  rw [← mul_left_inj (B b), key, ← hw]
  calc _ = Q * (A (leftTube D) * A b * joinTube D h) *
        (B b * (A (leftTube D) * A b * A (leftTube D))) := by group
    _ = _ := by rw [← hF.eq]; group

end BordismPresentation.MappingClass
