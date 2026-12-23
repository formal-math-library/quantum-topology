/-
The monodromy of two letters of one colour is a planar loop.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Monodromy
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.OpenPlanar
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Lantern
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.AnomalyCylinder

/-!
# The monodromy of equal colours is planar

By the balance equation the monodromy undone is the inverse twist of the product followed by the
twists of the two factors.  So the loop by which two exchanges of letters of one colour cancel
consists of the twists of the two letters and the scan of an inverse twist by pants, and it is a
planar loop.

## Main results

* `Push.pairWordLoop_selfLoop`: the loop of two equal colours in twists.
* `Push.exists_isOpenPlanar_selfLoop`: the loop of two equal colours is planar.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest tensorIso tensorHom tensorHom₂ tensorObj
  compTensorLeft tensorId)

noncomputable section

namespace BordismPresentation.Push

open Planar

attribute [local instance] Canon.Bridge.symMon

section Generic

variable {M : Type u₁} [Bicategory.{w, v} M] [Canon.SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : Canon.SymmetricMonoidalBicategoryData.unit ⟶ a} {q : ℕ}
  {c d : Fin q} {L : List PUnit.{u + 1}}

/-- Loops of the actions of two colours compose to the composite loop. -/
theorem pairWordLoop_comp (y z : tensorHom (𝟙 a) (Forest.act m q d) ≫ Forest.act m q c ⟶
      tensorHom (𝟙 a) (Forest.act m q d) ≫ Forest.act m q c) (cs : NestColouring q L) :
    Forest.pairWordLoop (i := i) (y ≫ z) cs =
      Forest.pairWordLoop y cs ≫ Forest.pairWordLoop z cs := by
  simp only [Forest.pairWordLoop, Bicategory.whiskerLeft_comp, Category.assoc,
    hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc]

/-- A cell at the letter and one at the other action, as a loop of the open forest. -/
theorem pairWordLoop_tensor (η : 𝟙 a ⟶ 𝟙 a) (ζ : Forest.act m q d ⟶ Forest.act m q d)
    (cs : NestColouring q L) :
    Forest.pairWordLoop (i := i) (c := c) (tensorHom₂ η ζ ▷ Forest.act m q c) cs =
      tensorHom₂ η (tensorHom (𝟙 a) (Forest.openForest m i q cs) ◁ ζ) ▷ Forest.act m q c := by
  have k := Canon.HomFunctor.tensorComp_natural (𝟙 (𝟙 a))
    (𝟙 (tensorHom (𝟙 a) (Forest.openForest m i q cs))) η ζ
  simp only [Canon.HomFunctor.tensorHom₂_id, id_whiskerRight, Category.id_comp] at k
  have e : tensorHom (𝟙 a) (tensorHom (𝟙 a) (Forest.openForest m i q cs)) ◁ tensorHom₂ η ζ ≫
        (compTensorLeft a (tensorHom (𝟙 a) (Forest.openForest m i q cs))
          (Forest.act m q d)).hom =
      (compTensorLeft a (tensorHom (𝟙 a) (Forest.openForest m i q cs)) (Forest.act m q d)).hom ≫
        tensorHom₂ η (tensorHom (𝟙 a) (Forest.openForest m i q cs) ◁ ζ) := by
    simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
      Category.assoc]
    rw [reassoc_of% k]
    erw [← Canon.HomFunctor.tensorHom₂_comp, ← Canon.HomFunctor.tensorHom₂_comp]
    simp [unitors_equal]
  simp only [Forest.pairWordLoop]
  generalize compTensorLeft a (tensorHom (𝟙 a) (Forest.openForest m i q cs))
    (Forest.act m q d) = C at e ⊢
  rw [← associator_naturality_middle_assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight,
    ← comp_whiskerRight, e, Iso.inv_hom_id_assoc]

/-- A loop between two squares of carrying, seen through a merge. -/
theorem whiskered_mergeLoop {B : Type u₁} [Bicategory.{w, v} B] {A A' X X' Z : B} {G : A ⟶ A'}
    {T : A' ⟶ X} {R : X ⟶ Z} {H : A ⟶ X} {U : A ⟶ X'} {g : X' ⟶ X} {P : A' ⟶ X}
    (S : G ≫ P ≅ U ≫ g) (C : G ≫ T ≅ H) (μ : T ≫ R ≅ P ≫ R) (l : 𝟙 X ⟶ 𝟙 X)
    {l' : 𝟙 X' ⟶ 𝟙 X'} (hl : outLoop g l = inLoop l' g) :
    C.inv ▷ R ≫ (α_ G T R).hom ≫ G ◁ (μ.hom ≫ outLoop P l ▷ R ≫ μ.inv) ≫ (α_ G T R).inv ≫
        C.hom ▷ R =
      ((α_ U g R).symm ≪≫ whiskerRightIso S.symm R ≪≫ α_ G P R ≪≫ whiskerLeftIso G μ.symm ≪≫
          (α_ G T R).symm ≪≫ whiskerRightIso C R).inv ≫
        U ◁ inLoop l' (g ≫ R) ≫
        ((α_ U g R).symm ≪≫ whiskerRightIso S.symm R ≪≫ α_ G P R ≪≫ whiskerLeftIso G μ.symm ≪≫
          (α_ G T R).symm ≪≫ whiskerRightIso C R).hom := by
  have h : G ◁ outLoop P l = S.hom ≫ U ◁ inLoop l' g ≫ S.inv := by
    rw [← outLoop_comp₂, ← hl, ← outLoop_comp₂, ← reassoc_of% outLoop_natural S.hom l,
      Iso.hom_inv_id, Category.comp_id]
  rw [inLoop_comp₁]
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = C.inv ▷ R ⊗≫ G ◁ μ.hom ⊗≫ (G ◁ outLoop P l) ▷ R ⊗≫ G ◁ μ.inv ⊗≫ C.hom ▷ R := by
      bicategory
    _ = _ := by rw [h]; bicategory

/-- A scan by a cell isomorphic to pants carries a cell as the pants do. -/
theorem whiskered_layerConj {B : Type u₁} [Bicategory.{w, v} B] {A X Z : B} {f H : A ⟶ X}
    (p : f ≅ H) {O : X ⟶ Z} {O' : A ⟶ Z} (e : H ≫ O ≅ O') (z : O ⟶ O) :
    (whiskerRightIso p O ≪≫ e).inv ≫ f ◁ z ≫ (whiskerRightIso p O ≪≫ e).hom =
      e.inv ≫ H ◁ z ≫ e.hom := by
  simp only [Iso.trans_inv, Iso.trans_hom, whiskerRightIso_inv, whiskerRightIso_hom,
    Category.assoc]
  rw [whisker_exchange_assoc, inv_hom_whiskerRight_assoc]

/-- Loops at the source pass a conjugation. -/
theorem whiskered_loops {B : Type u₁} [Bicategory.{w, v} B] {A X Z : B} {P : A ⟶ X} {R : X ⟶ Z}
    {W : A ⟶ Z} (μ : W ≅ P ≫ R) (o : P ⟶ P) (x y : 𝟙 A ⟶ 𝟙 A) :
    μ.hom ≫ (o ≫ inLoop x P ≫ inLoop y P) ▷ R ≫ μ.inv =
      (μ.hom ≫ o ▷ R ≫ μ.inv) ≫ inLoop x W ≫ inLoop y W := by
  simp only [comp_whiskerRight, Category.assoc, ← inLoop_comp₁]
  rw [inLoop_natural y μ.inv, inLoop_natural_assoc x μ.inv]

end Generic

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) {q : ℕ}
  {L : List PUnit.{u + 1}}

/-- The balance equation undoes the monodromy by twists. -/
theorem doubleBraid_inv
    (hb : BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis D.mul D.braid D.twist) :
    (BalancedPseudomonoid.doubleBraid N.symmetric.syllepsis D.mul D.braid).inv =
      outLoop D.mul D.twist.inv ≫ firstLoop D.mul D.twist.hom ≫
        secondLoop D.mul D.twist.hom := by
  rw [← cancel_mono (BalancedPseudomonoid.doubleBraid N.symmetric.syllepsis D.mul D.braid).hom,
    Iso.inv_hom_id, Category.assoc, Category.assoc,
    ← outLoop_eq_loops N.symmetric.syllepsis D.mul D.braid D.twist hb, ← outLoop_comp,
    Iso.inv_hom_id, outLoop_id]

/-- The monodromy at the head undone, by loops of the head. -/
theorem monodromyHead_inv
    (hb : BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis D.mul D.braid D.twist)
    (Z : N.carrier) :
    (whiskerLeftIso (Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj Z).inv
        (tensorIso (Forest.monodromy D.mul D.braid) (Iso.refl (𝟙 Z)))).inv =
      outLoop (Forest.pantsHead D.mul Z) (headLoop D.twist.inv Z) ≫
        inLoop (headLoop D.twist.hom (tensorObj D.obj Z)) (Forest.pantsHead D.mul Z) ≫
        inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 D.obj)) (headLoop D.twist.hom Z))
          (Forest.pantsHead D.mul Z) := by
  let S := N.monoidal.toTensorAssociator
  have h : (whiskerLeftIso (S.assocInvApp D.obj D.obj Z) (S.tensorHomIso
        (BalancedPseudomonoid.doubleBraid N.symmetric.syllepsis D.mul D.braid)
          (Iso.refl (𝟙 Z)))).inv =
      outLoop (S.assocInvApp D.obj D.obj Z ≫ S.tensorHom D.mul (𝟙 Z))
          (pairLoop S D.twist.inv (𝟙 (𝟙 Z))) ≫
        inLoop (pairLoop S D.twist.hom (𝟙 (𝟙 (S.tensorObj D.obj Z))))
          (S.assocInvApp D.obj D.obj Z ≫ S.tensorHom D.mul (𝟙 Z)) ≫
        inLoop (pairLoop S (𝟙 (𝟙 D.obj)) (pairLoop S D.twist.hom (𝟙 (𝟙 Z))))
          (S.assocInvApp D.obj D.obj Z ≫ S.tensorHom D.mul (𝟙 Z)) := by
    have t : (S.tensorHomIso (BalancedPseudomonoid.doubleBraid N.symmetric.syllepsis D.mul D.braid)
        (Iso.refl (𝟙 Z))).inv = tensorMap₂ S.tensor
          (BalancedPseudomonoid.doubleBraid N.symmetric.syllepsis D.mul D.braid).inv (𝟙 (𝟙 Z)) :=
      rfl
    rw [whiskerLeftIso_inv, t, doubleBraid_inv D hb]
    conv_lhs => rw [show 𝟙 (𝟙 Z) = 𝟙 (𝟙 Z) ≫ 𝟙 (𝟙 Z) ≫ 𝟙 (𝟙 Z) by simp]
    rw [tensorMap₂_comp, tensorMap₂_comp, tensorMap₂_outLoop_left, firstLoop, secondLoop,
      tensorMap₂_inLoop_left, tensorMap₂_inLoop_left, whiskerLeft_comp, whiskerLeft_comp,
      ← outLoop_comp₂, ← outLoop_whiskerRight, ← outLoop_whiskerRight, inLoop_comp₁,
      inLoop_comp₁, ← inLoop_assocInvApp, ← inLoop_assocInvApp]
    simp [pairLoop_id]
  exact h

/-- A loop of the second letter of two actions, as a loop at their source. -/
theorem inLoop_secondLetter {X Y Z : N.carrier} (θ : 𝟙 D.obj ⟶ 𝟙 D.obj)
    (f : tensorObj D.obj X ⟶ Y) (k : tensorObj D.obj Y ⟶ Z) :
    inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 D.obj)) (headLoop θ X))
        (tensorHom (𝟙 D.obj) f ≫ k) =
      tensorHom₂ (𝟙 (𝟙 D.obj)) (inLoop (headLoop θ X) f) ▷ k := by
  rw [inLoop_comp₁]
  exact congrArg (· ▷ k) (tensorMap₂_inLoop_right N.monoidal.toTensorAssociator _ f).symm

/-- A loop at the first factor passes a 1-cell of the second. -/
theorem outLoop_headLoop {X Y : N.carrier} (θ : 𝟙 D.obj ⟶ 𝟙 D.obj) (f : X ⟶ Y) :
    outLoop (tensorHom (𝟙 D.obj) f) (headLoop θ Y) =
      inLoop (headLoop θ X) (tensorHom (𝟙 D.obj) f) :=
  outLoop_tensor_first N.monoidal.toTensorAssociator θ f

/-- **The loop of two equal colours** is the inverse twist of the merged letter followed by the
twists of the two letters, by the balance equation. -/
theorem pairWordLoop_selfLoop
    (hb : BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis D.mul D.braid D.twist)
    (c : Fin q) (cs : NestColouring q L) :
    Forest.pairWordLoop (Forest.selfLoop D.mul D.braid D.assoc c) cs =
      ((Forest.mergeCell (i := D.unit) D.assoc c cs).inv ≫
          Forest.pantsHead D.mul (nest (Forest.letterObj D.obj) L) ◁
            tensorHom₂ D.twist.inv (𝟙 (Forest.openForest D.mul D.unit q cs)) ▷
              Forest.act D.mul q c ≫
            (Forest.mergeCell (i := D.unit) D.assoc c cs).hom) ≫
        tensorHom₂ D.twist.hom
          (𝟙 (Forest.openForest D.mul D.unit q (L := PUnit.unit :: L) (c, cs))) ▷
            Forest.act D.mul q c ≫
        tensorHom₂ (𝟙 (𝟙 D.obj))
          (tensorHom₂ D.twist.hom (𝟙 (Forest.openForest D.mul D.unit q cs)) ▷
            Forest.act D.mul q c) ▷ Forest.act D.mul q c := by
  let p := Forest.act D.mul q c
  have e : Forest.selfLoop D.mul D.braid D.assoc c =
      ((Forest.merge D.mul D.assoc q c).hom ≫
          outLoop (Forest.pantsHead D.mul _) (headLoop D.twist.inv _) ▷ p ≫
            (Forest.merge D.mul D.assoc q c).inv) ≫
        tensorHom₂ D.twist.hom (𝟙 p) ▷ p ≫
          tensorHom₂ (𝟙 (𝟙 D.obj)) (inLoop (headLoop D.twist.hom _) p) ▷ p := by
    change (Forest.merge D.mul D.assoc q c).hom ≫ _ ▷ p ≫ _ = _
    rw [monodromyHead_inv D hb, ← inLoop_secondLetter, tensorHom₂_eq_inLoop, ← inLoop_comp₁]
    exact whiskered_loops (Forest.merge D.mul D.assoc q c) _ _ _
  have e₂ : tensorHom (𝟙 D.obj) (Forest.openForest D.mul D.unit q cs) ◁
      inLoop (headLoop D.twist.hom _) p =
      tensorHom₂ D.twist.hom (𝟙 (Forest.openForest D.mul D.unit q cs)) ▷ p := by
    rw [← outLoop_whiskerRight, outLoop_headLoop, tensorHom₂_eq_inLoop]
  rw [e, pairWordLoop_comp, pairWordLoop_comp, pairWordLoop_tensor, pairWordLoop_tensor,
    Bicategory.whiskerLeft_id, e₂]
  congr 1
  refine (whiskered_mergeLoop (Forest.pantsHeadNat D.mul
    (Forest.openForest D.mul D.unit q cs)) (compTensorLeft D.obj _ _)
    (Forest.merge D.mul D.assoc q c) _ (outLoop_headLoop D D.twist.inv
      (Forest.openForest D.mul D.unit q cs))).trans ?_
  rw [inLoop_comp₁, ← tensorHom₂_eq_inLoop]
  rfl

/-- **The loop of two equal colours** is planar, by the balance equation. -/
theorem exists_isOpenPlanar_selfLoop
    (hb : BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis D.mul D.braid D.twist)
    (c : Fin q) (cs : NestColouring q L) :
    ∃ w, IsOpenPlanar D (L := PUnit.unit :: PUnit.unit :: L) (c, c, cs) w ∧
      w.hom = Forest.pairWordLoop (Forest.selfLoop D.mul D.braid D.assoc c) cs := by
  let S := whiskerRightIso (pantsLayerIso D L)
      (Forest.openForest D.mul D.unit q (L := PUnit.unit :: L) (c, cs)) ≪≫
    Forest.mergeCell (m := D.mul) (i := D.unit) D.assoc c cs
  have hm := IsOpenPlanar.scan (D := D) (.of (RibbonLayer.pants L))
    (c := ((c, cs) : NestColouring q (PUnit.unit :: L)))
    (col := ((c, c, cs) : NestColouring q (PUnit.unit :: PUnit.unit :: L))) (S := S)
    (Sigma.ext rfl (heq_of_eq (Iso.trans_assoc _ _ _).symm))
    (IsOpenPlanar.twist (D := D) (L := L) c cs).symm
  refine ⟨_, hm.trans ((IsOpenPlanar.twist (L := PUnit.unit :: L) c (c, cs)).trans
    ((IsOpenPlanar.twist (L := L) c cs).front c)), ?_⟩
  rw [pairWordLoop_selfLoop D hb]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
  congr 1
  exact whiskered_layerConj (pantsLayerIso D L) (Forest.mergeCell D.assoc c cs) _

end BordismPresentation.Push
