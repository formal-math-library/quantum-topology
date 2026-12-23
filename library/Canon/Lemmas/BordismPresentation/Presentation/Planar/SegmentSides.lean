/-
The segment twists of the two sides agree.
-/
import Canon.Lemmas.Bicategory.DualityFull
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Frame
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.SeamRotation
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Carried
import Canon.Lemmas.BordismPresentation.Presentation.Planar.LinearLeft
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The segment twist does not depend on the side

The middle circle of the opened `m ≫ Δ` can be reached by either Frobeniusator.  The loop read by
the right one is the rotation of the loop read by the left one, so both commute with a
multiplication on the left; such a cell is determined by its restriction to a unit on the first
input, and there both loops are the loop at the first output, by the Ribbon relation.

## Main results

* `BordismPresentation.Planar.rotate_segmentLoopLeft`: the rotation of a segment loop.
* `BordismPresentation.Planar.isLinearLeft_segmentLoopLeft`: the segment loop commutes with a
  multiplication on the left.
* `BordismPresentation.Planar.segmentLoopLeft_eq_right`: **the segment twist and its inverse do
  not depend on the side.**
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Planar

open MappingClass

section Plain

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- Cells equal after a 1-cell are equal after an isomorphic one. -/
theorem whiskerLeft_eq_of_iso {p q : a ⟶ b} (i : p ≅ q) {f g : b ⟶ c} {x y : f ⟶ g}
    (h : q ◁ x = q ◁ y) : p ◁ x = p ◁ y := by
  rw [← cancel_mono (i.hom ▷ g), whisker_exchange, whisker_exchange, h]

end Plain

variable {N : SymMonBicat.{w, v, u}} (D : ModularObjectData N)

/-- The rotation of the segment loop of one side is that of the other. -/
theorem rotate_segmentLoopLeft (hR : D.RigidityLaw) (hB : D.BiadjointLaw)
    (x : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    rotate D.epsilonDagger D.etaDagger D.eta D.epsilon (segmentLoopLeft D x) =
      segmentLoopRight D x := by
  obtain ⟨⟨hm, hm'⟩, -, ⟨-, hd⟩, -, -⟩ := hB
  simp only [segmentLoopLeft, segmentLoopRight, frobeniusatorLeftInv_eq_openSeam,
    frobeniusatorLeft_eq_closeSeam, frobeniusatorRightInv_eq_openSeam,
    frobeniusatorRight_eq_closeSeam]
  refine rotate_segment D.epsilonDagger D.etaDagger D.eta D.epsilon hd hm' _ _
    (N.monoidal.rightTensorUnit D.eta D.obj)
    (rightTensorAdjunction _ ⟨D.eta, D.epsilon, hm, hm'⟩ _).left_triangle _ _
    D.assoc (Pseudomonoid.assocInv D.mul D.assoc) (N.monoidal.assocCounitIso D.obj D.obj D.obj)
    ?_ hR.2.1 ?_ (inLoop_assocApp _ (𝟙 _) x (𝟙 _))
  · simp only [Pseudomonoid.assocInv, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    bicategory
  · rw [← frobeniusatorLeftInv_eq_openSeam, ← frobeniusatorLeft_eq_closeSeam]
    exact hR.1.2

/-- A segment loop commutes with a multiplication on the left. -/
theorem isLinearLeft_segmentLoopLeft (h : D.IsRibbon) (x : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    IsLinearLeft D (segmentLoopLeft D x) := by
  simpa only [middleCircle_eq] using isLinearLeft_middleCircle h x

/-- The multiplication on the left makes `m ≫ Δ` a map by the left Frobeniusator. -/
abbrev segmentMap (hR : D.RigidityLaw) :=
  carryComp (μX := N.monoidal.assocInvApp D.obj D.obj D.obj ≫
      N.monoidal.tensorHom D.mul (𝟙 D.obj))
    (mulMap D.mul (Pseudomonoid.assocInv D.mul D.assoc)) (frobeniusatorLeftIso D hR)

variable {D}

/-- A linear cell is carried. -/
theorem IsLinearLeft.carries (hR : D.RigidityLaw) {X : D.mul ≫ D.comul ⟶ D.mul ≫ D.comul}
    (hX : IsLinearLeft D X) : Carries (segmentMap D hR) (segmentMap D hR) X := by
  unfold IsLinearLeft at hX
  have h : ∀ Y, (N.monoidal.assocInvApp D.obj D.obj D.obj ≫
      N.monoidal.tensorHom D.mul (𝟙 D.obj)) ◁ Y =
      𝟙 ((N.monoidal.assocInvApp D.obj D.obj D.obj ≫
          N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫ D.mul ≫ D.comul) ⊗≫
        (N.monoidal.assocInvApp D.obj D.obj D.obj ≫
        N.monoidal.tensorHom D.mul (𝟙 D.obj)) ◁ Y ⊗≫
          ((Pseudomonoid.assocInv D.mul D.assoc).inv ≫
            (Pseudomonoid.assocInv D.mul D.assoc).hom) ▷ D.comul ⊗≫
            𝟙 ((N.monoidal.assocInvApp D.obj D.obj D.obj ≫
              N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫ D.mul ≫ D.comul) := fun Y => by
    rw [Iso.inv_hom_id]; bicategory
  unfold Carries
  rw [← Iso.inv_comp_eq]
  refine Eq.trans ?_ (h X).symm
  calc _ = 𝟙 ((N.monoidal.assocInvApp D.obj D.obj D.obj ≫
          N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫ D.mul ≫ D.comul) ⊗≫
        (𝟙 ((N.monoidal.assocInvApp D.obj D.obj D.obj ≫
            N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫ D.mul ≫ D.comul) ⊗≫
          (Pseudomonoid.assocInv D.mul D.assoc).inv ▷ D.comul ⊗≫
          N.monoidal.tensorHom (𝟙 D.obj) D.mul ◁ D.frobeniusatorLeftInv ⊗≫
          ((N.monoidal.tensorCompLeft D.obj D.mul D.comul).inv ≫
            tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) X ≫
              (N.monoidal.tensorCompLeft D.obj D.mul D.comul).hom) ▷
            (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ⊗≫
          N.monoidal.tensorHom (𝟙 D.obj) D.mul ◁ D.frobeniusatorLeft ⊗≫
          𝟙 (N.monoidal.tensorHom (𝟙 D.obj) D.mul ≫ D.mul ≫ D.comul)) ⊗≫
        (Pseudomonoid.assocInv D.mul D.assoc).hom ▷ D.comul ⊗≫
          𝟙 ((N.monoidal.assocInvApp D.obj D.obj D.obj ≫
            N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫ D.mul ≫ D.comul) := by
        simp only [segmentMap, carryComp, mulMap, frobeniusatorLeftIso, Iso.trans_hom,
          Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom,
          whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv]
        bicategory
    _ = _ := by rw [← hX]; bicategory

/-- **The rotation of a carried cell is carried.** -/
theorem carries_rotate (hR : D.RigidityLaw) (hB : D.BiadjointLaw)
    {X : D.mul ≫ D.comul ⟶ D.mul ≫ D.comul} (hX : Carries (segmentMap D hR) (segmentMap D hR) X) :
    Carries (segmentMap D hR) (segmentMap D hR)
      (rotate D.epsilonDagger D.etaDagger D.eta D.epsilon X) := by
  obtain ⟨⟨hm, hm'⟩, -, ⟨hd', hd⟩, -, -⟩ := hB
  have hc : (frobeniusatorLeftIso D hR).hom = closeSeam D.eta
      (N.monoidal.leftTensorCounit D.obj D.epsilon) (Pseudomonoid.assocInv D.mul D.assoc).inv :=
    frobeniusatorLeft_eq_closeSeam D
  have ho : (frobeniusatorLeftIso D hR).inv = openSeam D.etaDagger
      (N.monoidal.leftTensorUnit D.obj D.epsilonDagger)
      (Pseudomonoid.assocInv D.mul D.assoc).hom :=
    frobeniusatorLeftInv_eq_openSeam D
  let tm := mulMap D.mul (Pseudomonoid.assocInv D.mul D.assoc)
  let td := frobeniusatorLeftIso D hR
  let tM := segmentMap D hR
  have hδ := ((((carries_rightUnitor tm).inv).comp
    (((carries_epsilonDagger _ _ _ _ hd ho).whiskerLeft tm).comp
      (carries_associator tm td tm).inv)).whiskerRight td).comp
        (carries_associator (carryComp tm td) tm td)
  have hγ := ((carries_associator (carryComp tm td) tm td).inv).comp
    (((carries_associator tm td tm).comp
      (((carries_epsilon _ _ _ _ hm hc).whiskerLeft tm).comp (carries_rightUnitor tm))).whiskerRight
        td)
  have h := (carries_rightUnitor tM).inv.comp
    (((carries_eta _ _ _ _ hm hm' hc).whiskerLeft tM).comp
      ((hδ.whiskerLeft tM).comp
        (((hX.whiskerRight tM).whiskerLeft tM).comp
          ((carries_associator tM tM tM).inv.comp
            ((hγ.whiskerRight tM).comp
              (((carries_etaDagger _ _ _ _ hd hd' ho).whiskerRight tM).comp
                (carries_leftUnitor tM)))))))
  refine Eq.subst (motive := Carries (segmentMap D hR) (segmentMap D hR)) ?_ h
  simp only [rotate]
  bicategory

variable (D)

/-- The right segment loop at a unit on the first input is a loop at the first output. -/
theorem unit_segmentLoopRight (x : 𝟙 D.obj ⟶ 𝟙 D.obj) (hR : D.RigidityLaw)
    (hx : outLoop (D.unit ≫ D.comul) (pairLoop N.monoidal.toTensorAssociator x (𝟙 _)) =
      outLoop (D.unit ≫ D.comul) (pairLoop N.monoidal.toTensorAssociator (𝟙 _) x)) :
    N.monoidal.tensorHom D.unit (𝟙 D.obj) ◁ segmentLoopRight D x =
      N.monoidal.tensorHom D.unit (𝟙 D.obj) ◁
        outLoop (D.mul ≫ D.comul) (pairLoop N.monoidal.toTensorAssociator x (𝟙 _)) := by
  have h₁ : outLoop (N.monoidal.tensorHom D.unit (𝟙 D.obj) ≫
        N.monoidal.tensorHom D.comul (𝟙 D.obj))
        (pairLoop _ (pairLoop _ (𝟙 (𝟙 D.obj)) x) (𝟙 (𝟙 D.obj))) =
      outLoop (N.monoidal.tensorHom D.unit (𝟙 D.obj) ≫ N.monoidal.tensorHom D.comul (𝟙 D.obj))
        (pairLoop _ (pairLoop _ x (𝟙 (𝟙 D.obj))) (𝟙 (𝟙 D.obj))) := by
    rw [← cancel_epi (N.monoidal.tensorCompRight D.unit D.comul D.obj).hom, ← outLoop_natural,
      ← outLoop_natural, ← tensorMap₂_outLoop_left, ← tensorMap₂_outLoop_left, hx]
  have e : ∀ y, N.monoidal.tensorHom D.unit (𝟙 D.obj) ◁ N.monoidal.tensorHom D.comul (𝟙 D.obj) ◁
      inLoop y (N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul) =
      (α_ _ _ _).inv ≫ outLoop (N.monoidal.tensorHom D.unit (𝟙 D.obj) ≫
        N.monoidal.tensorHom D.comul (𝟙 D.obj)) y ▷ _ ≫ (α_ _ _ _).hom := fun y => by
    rw [outLoop_whiskerRight]; simp
  have h₂ : outLoop (N.monoidal.assocApp D.obj D.obj D.obj ≫
        N.monoidal.tensorHom (𝟙 D.obj) D.mul) (pairLoop _ x (𝟙 (𝟙 D.obj))) =
      inLoop (pairLoop _ (pairLoop _ x (𝟙 (𝟙 D.obj))) (𝟙 (𝟙 D.obj))) _ := by
    rw [inLoop_comp₁, inLoop_assocApp, outLoop_whiskerRight, pairLoop_id, ← outLoop_tensor_first,
      ← outLoop_comp₂]
  rw [← outLoop_comp₂ (N.monoidal.tensorHom D.unit (𝟙 D.obj))]
  have hn := outLoop_natural D.frobeniusatorRight (pairLoop _ x (𝟙 (𝟙 D.obj)))
  rw [outLoop_comp₂ (N.monoidal.tensorHom D.comul (𝟙 D.obj)), h₂] at hn
  have hm := congrArg (fun t => D.frobeniusatorRightInv ≫ t) hn
  simp only [← Category.assoc, hR.2.2, Category.id_comp] at hm
  rw [outLoop_comp₂, ← hm]
  simp only [segmentLoopRight, whiskerLeft_comp, Category.assoc]
  rw [e, e, h₁]

/-- The left segment loop at a unit on the first input is a loop at the first output. -/
theorem unit_segmentLoopLeft (x : 𝟙 D.obj ⟶ 𝟙 D.obj) (hR : D.RigidityLaw) :
    N.monoidal.tensorHom D.unit (𝟙 D.obj) ◁ segmentLoopLeft D x =
      N.monoidal.tensorHom D.unit (𝟙 D.obj) ◁
        outLoop (D.mul ≫ D.comul) (pairLoop N.monoidal.toTensorAssociator x (𝟙 _)) := by
  have hl : inLoop (pairLoop _ (𝟙 (𝟙 _)) x) (N.monoidal.tensorUnit.lApp D.obj) =
      outLoop (N.monoidal.tensorUnit.lApp D.obj) x := by
    have hn := N.monoidal.tensorUnit.leftUnitor.hom.naturality_naturality (a := D.obj) (b := D.obj)
      (f := 𝟙 D.obj) (g := 𝟙 D.obj) x
    have hi := N.monoidal.tensorUnit.leftUnitor.hom.naturality_id D.obj
    refine Eq.trans ?_ ((inLoop_eq_outLoop_of_square (N.monoidal.tensorUnit.lApp D.obj)
      (((Bicategory.Prod.sectR N.monoidal.tensorUnit.unit N.carrier).toPseudofunctor.comp
        N.monoidal.tensor).mapId D.obj) ((Pseudofunctor.id N.carrier).mapId D.obj)
      (N.monoidal.tensorUnit.leftUnitor.hom.naturality (𝟙 D.obj)) hi hn).trans ?_)
    · congr 1
      change _ = ((N.monoidal.tensor.mapId _).inv ≫
        tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 _)) (𝟙 (𝟙 D.obj))) ≫
          tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 _)) x ≫
            tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 _)) (𝟙 (𝟙 D.obj)) ≫
              (N.monoidal.tensor.mapId _).hom
      simp [pairLoop, TensorAssociator.tensorIdIso, tensorMap₂_id]
    · erw [Category.id_comp, Category.comp_id]
      rfl
  have hu : N.monoidal.tensorHom D.unit (𝟙 D.obj) ◁ inLoop (pairLoop _ (𝟙 (𝟙 D.obj)) x) D.mul =
      N.monoidal.tensorHom D.unit (𝟙 D.obj) ◁ outLoop D.mul x := by
    rw [← outLoop_whiskerRight, outLoop_tensor_second, ← inLoop_comp₁,
      ← outLoop_comp₂, ← cancel_mono D.leftUnit.hom, inLoop_natural, outLoop_natural, hl]
  have hk : N.monoidal.tensorHom (N.monoidal.tensorHom D.unit (𝟙 D.obj)) (𝟙 D.obj) ◁
      inLoop (pairLoop _ (pairLoop _ (𝟙 (𝟙 D.obj)) x) (𝟙 (𝟙 D.obj)))
        (N.monoidal.tensorHom D.mul (𝟙 D.obj)) =
      N.monoidal.tensorHom (N.monoidal.tensorHom D.unit (𝟙 D.obj)) (𝟙 D.obj) ◁
        outLoop (N.monoidal.tensorHom D.mul (𝟙 D.obj)) (pairLoop _ x (𝟙 (𝟙 D.obj))) := by
    have e := congrArg (fun t => tensorMap₂ N.monoidal.tensor t (𝟙 (𝟙 D.obj))) hu
    simp only [tensorMap₂_whiskerLeft_left] at e
    rw [cancel_epi, cancel_mono, tensorMap₂_inLoop_left, tensorMap₂_outLoop_left] at e
    exact e
  let i : (N.monoidal.tensorHom D.unit (𝟙 D.obj) ≫ N.monoidal.tensorHom (𝟙 D.obj) D.comul) ≫
      N.monoidal.assocInvApp D.obj D.obj D.obj ≅ _ :=
    whiskerRightIso (tensorator N.monoidal.tensor D.unit (𝟙 D.obj) (𝟙 D.obj) D.comul ≪≫
      N.monoidal.tensorHomIso (ρ_ D.unit ≪≫ (λ_ D.unit).symm)
        (λ_ D.comul ≪≫ (ρ_ D.comul).symm ≪≫
          whiskerLeftIso D.comul (N.monoidal.tensorIdIso D.obj D.obj).symm) ≪≫
      (tensorator N.monoidal.tensor (𝟙 _) D.unit D.comul
        (N.monoidal.tensorHom (𝟙 D.obj) (𝟙 D.obj))).symm) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (N.monoidal.assocInvNat D.unit (𝟙 D.obj) (𝟙 D.obj)) ≪≫
      (α_ _ _ _).symm
  have hP := whiskerLeft_eq_of_iso i ((comp_whiskerLeft _ _ _).trans
    ((congrArg (fun t => (α_ _ _ _).hom ≫ _ ◁ t ≫ (α_ _ _ _).inv) hk).trans
      (comp_whiskerLeft _ _ _).symm))
  have e₁ : inLoop (pairLoop _ (𝟙 (𝟙 D.obj)) (pairLoop _ x (𝟙 (𝟙 D.obj))))
      (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) =
      N.monoidal.assocInvApp D.obj D.obj D.obj ◁
        inLoop (pairLoop _ (pairLoop _ (𝟙 (𝟙 D.obj)) x) (𝟙 (𝟙 D.obj)))
          (N.monoidal.tensorHom D.mul (𝟙 D.obj)) := by
    rw [inLoop_comp₁, inLoop_assocInvApp, outLoop_whiskerRight]
  have hn := outLoop_natural D.frobeniusatorLeft (pairLoop _ x (𝟙 (𝟙 D.obj)))
  rw [outLoop_comp₂ (N.monoidal.tensorHom (𝟙 D.obj) D.comul),
    outLoop_comp₂ (N.monoidal.assocInvApp D.obj D.obj D.obj)] at hn
  have hm := congrArg (fun t => D.frobeniusatorLeftInv ≫ t) hn
  simp only [← Category.assoc, hR.1.2, Category.id_comp] at hm
  rw [← hm]
  simp only [segmentLoopLeft, e₁, whiskerLeft_comp, Category.assoc]
  simp only [comp_whiskerLeft, cancel_epi, cancel_mono] at hP
  rw [hP]

/-- **The segment loops of the two sides agree** for a loop that passes the bend of `u ≫ Δ`. -/
theorem segmentLoop_eq (h : D.IsRibbon) {x : 𝟙 D.obj ⟶ 𝟙 D.obj}
    (hx : outLoop (D.unit ≫ D.comul) (pairLoop N.monoidal.toTensorAssociator x (𝟙 _)) =
      outLoop (D.unit ≫ D.comul) (pairLoop N.monoidal.toTensorAssociator (𝟙 _) x)) :
    segmentLoopLeft D x = segmentLoopRight D x := by
  have hR := rigidityLaw_of_isRibbon h
  have hL := (isLinearLeft_segmentLoopLeft D h x).carries hR
  have hr := carries_rotate hR (biadjointLaw_of_isRibbon h) hL
  rw [rotate_segmentLoopLeft D hR (biadjointLaw_of_isRibbon h)] at hr
  have hg := (unit_segmentLoopLeft D x hR).trans (unit_segmentLoopRight D x hR hx).symm
  have hF := congrArg (fun t => tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) t) hg
  simp only [tensorMap₂_whiskerLeft_right] at hF
  rw [cancel_epi, cancel_mono] at hF
  unfold Carries at hL hr
  have hw : ∀ X, tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) X ▷
        (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫
          (segmentMap D hR).hom = (segmentMap D hR).hom ≫
        (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ◁ X →
      N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorHom D.unit (𝟙 D.obj)) ◁
          ((N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ◁ X) =
        N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorHom D.unit (𝟙 D.obj)) ◁
            (segmentMap D hR).inv ≫
          (α_ _ _ _).inv ≫ (N.monoidal.tensorHom (𝟙 D.obj)
              (N.monoidal.tensorHom D.unit (𝟙 D.obj)) ◁
            tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) X) ▷ _ ≫ (α_ _ _ _).hom ≫
              N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorHom D.unit (𝟙 D.obj)) ◁
                (segmentMap D hR).hom := fun X hX => by
    rw [← (Iso.inv_comp_eq _).2 hX]
    simp
  have hd : (N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorHom D.unit (𝟙 D.obj)) ≫
      N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ◁
        segmentLoopLeft D x = _ ◁ segmentLoopRight D x := by
    simp only [comp_whiskerLeft (N.monoidal.tensorHom (𝟙 D.obj)
      (N.monoidal.tensorHom D.unit (𝟙 D.obj)))]
    rw [hw _ hL, hw _ hr, hF]
  let j : N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorHom D.unit (𝟙 D.obj)) ≫
      N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj) ≅ _ :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (N.monoidal.assocInvNat (𝟙 D.obj) D.unit (𝟙 D.obj)) _ ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _
        ((N.monoidal.tensorCompRight (N.monoidal.tensorHom (𝟙 D.obj) D.unit) D.mul D.obj).symm ≪≫
          N.monoidal.tensorHomIso D.rightUnit (Iso.refl _))
  refine Bicategory.eq_of_whiskerLeft_eq
    (u' := N.monoidal.tensorHom (N.monoidal.tensorUnit.rightUnitor.inv.app D.obj) (𝟙 D.obj) ≫
      N.monoidal.assocApp D.obj N.monoidal.tensorUnit.unit D.obj)
    ?_ (whiskerLeft_eq_of_iso j.symm hd)
  exact α_ _ _ _ ≪≫ whiskerLeftIso (N.monoidal.tensorHom
      (N.monoidal.tensorUnit.rightUnitor.inv.app D.obj) (𝟙 D.obj))
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (N.monoidal.assocUnitIso _ _ _).symm _ ≪≫ λ_ _) ≪≫
    (N.monoidal.tensorCompRight _ _ D.obj).symm ≪≫
      N.monoidal.tensorHomIso
        { hom := N.monoidal.tensorUnit.rightUnitor.counit.hom.as.app D.obj
          inv := N.monoidal.tensorUnit.rightUnitor.counit.inv.as.app D.obj
          hom_inv_id := congrArg (fun t => t.as.app D.obj)
            N.monoidal.tensorUnit.rightUnitor.counit.hom_inv_id
          inv_hom_id := congrArg (fun t => t.as.app D.obj)
            N.monoidal.tensorUnit.rightUnitor.counit.inv_hom_id } (Iso.refl _) ≪≫
        N.monoidal.tensorIdIso D.obj D.obj

variable {D} in
/-- **The segment twist and its inverse do not depend on the side.** -/
theorem segmentLoopLeft_eq_right (h : D.IsRibbon) :
    segmentLoopLeft D D.twist.hom = segmentLoopRight D D.twist.hom ∧
      segmentLoopLeft D D.twist.inv = segmentLoopRight D D.twist.inv := by
  have hx := outLoop_unit_comul D (ribbonLaw_of_isRibbon h) (biadjointLaw_of_isRibbon h)
  refine ⟨segmentLoop_eq D h hx, segmentLoop_eq D h ?_⟩
  calc _ = outLoop (D.unit ≫ D.comul) (pairLoop N.monoidal.toTensorAssociator D.twist.inv (𝟙 _)) ≫
        outLoop (D.unit ≫ D.comul) (pairLoop N.monoidal.toTensorAssociator (𝟙 _) D.twist.hom) ≫
          outLoop (D.unit ≫ D.comul) (pairLoop _ (𝟙 _) D.twist.inv) := by
        rw [← outLoop_comp, ← outLoop_comp, ← pairLoop_comp, ← pairLoop_comp]
        simp
    _ = _ := by
        rw [← hx, ← outLoop_comp, ← outLoop_comp, ← pairLoop_comp, ← pairLoop_comp]
        simp

end BordismPresentation.Planar
