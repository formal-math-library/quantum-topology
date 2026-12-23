/-
The bubble of two loops read at the right frame.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.UnitTorus
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.LoopFrame
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# Bubbles at the right frame

When the copants are written as their right frame, `ε†` opens a unit on the first input, opens a
loop at its cup and reads the associator; `ε` is the reverse.  So a bubble opens such a loop, acts
on the two legs of the right frame, and closes the loop.

## Main definitions

* `BordismPresentation.loopFrameIso`: the loop at the unit on the first input is the right frame
  followed by the pants.

## Main results

* `BordismPresentation.bubble_rightFrame`: the bubble of two loops at the right frame.
-/

universe w v u u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation

open Planar MappingClass

section Regroup

variable {B : Type u} [Bicategory.{w, v} B] {a b c e f : B} (L : a ⟶ b) {U : b ⟶ c} {G : c ⟶ e}
  {M : e ⟶ c} {V : b ⟶ e} {W : b ⟶ c} {X : c ⟶ c} {W' : b ⟶ c} {n' : e ⟶ f} {n : f ⟶ c}
  {m : c ⟶ a} {d : a ⟶ c} {R : b ⟶ a}

/-- A unit torus regrouped into a frame followed by the pants. -/
theorem unitTorus_regroup (P : W ≅ V ≫ M) (T : V ≅ U ≫ G) (C : X ≅ G ≫ M)
    (φ : G ≫ n' ≫ n ≅ m ≫ d) (A : M ≫ m ≅ n' ≫ n ≫ m) (l : U ≫ m ≅ R) (k : L ≫ R ≅ 𝟙 a)
    (T' : W' ≅ U ≫ X) (x : W ≅ W')
    (hx : x.hom = P.hom ≫ T.hom ▷ M ≫ (α_ _ _ _).hom ≫ U ◁ C.inv ≫ T'.inv) :
    (whiskerRightIso (whiskerLeftIso L (x ≪≫ T')) m ≪⊗≫
      whiskerLeftIso (L ≫ U) (slide φ A ≪≫ whiskerRightIso C.symm m).symm ≪⊗≫
      whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso L l ≪≫ k) (d ≫ m) ≪⊗≫ Iso.refl _).hom =
    ((whiskerRightIso (whiskerLeftIso L P ≪≫ (α_ _ _ _).symm) m ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ A ≪≫ whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (α_ _ _ _) m) ≪≫
      whiskerRightIso (whiskerLeftIso L (whiskerRightIso T (n' ≫ n) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso U φ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso l d) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso k d ≪≫ λ_ d) m).hom := by
  simp only [slide, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, hx, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  calc
    _ = 𝟙 ((L ≫ W) ≫ m) ⊗≫ (L ◁ (P.hom ≫ T.hom ▷ M)) ▷ m ⊗≫
        (L ≫ U) ◁ (C.inv ≫ C.hom) ▷ m ⊗≫ (L ≫ U ≫ G) ◁ A.hom ⊗≫
        (L ≫ U) ◁ φ.hom ▷ m ⊗≫ L ◁ l.hom ▷ (d ≫ m) ⊗≫ k.hom ▷ (d ≫ m) ⊗≫ 𝟙 (d ≫ m) := by
      bicategory
    _ = 𝟙 ((L ≫ W) ≫ m) ⊗≫ (L ◁ P.hom) ▷ m ⊗≫
        L ◁ (T.hom ▷ (M ≫ m) ≫ (U ≫ G) ◁ A.hom) ⊗≫
        (L ≫ U) ◁ φ.hom ▷ m ⊗≫ L ◁ l.hom ▷ (d ≫ m) ⊗≫ k.hom ▷ (d ≫ m) ⊗≫ 𝟙 (d ≫ m) := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

end Regroup

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- A torus at a unit on the first input is the right frame followed by the pants, by the
associator. -/
def loopFrameIso :
    (unitLetter D ≫ N.monoidal.tensorHom ((D.unit ≫ D.comul) ≫ D.mul) (𝟙 D.obj)) ≫ D.mul ≅
      rightFrame D ≫ D.mul :=
  whiskerRightIso (whiskerLeftIso _ (N.monoidal.tensorCompRight (D.unit ≫ D.comul) D.mul D.obj) ≪≫
      (α_ _ _ _).symm) D.mul ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ D.assoc ≪≫ whiskerLeftIso _ (α_ _ _ _).symm ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (α_ _ _ _) D.mul

/-- The unit torus is the right frame followed by the pants. -/
theorem unitTorusIso_eq_rightFrame (h : D.RigidityLaw) :
    unitTorusIso D h = loopFrameIso D ≪≫ whiskerRightIso (rightFrameIso D h) D.mul := by
  ext
  have hα : (N.monoidal.tensorHomIso (α_ D.unit D.comul D.mul) (Iso.refl (𝟙 D.obj))).hom =
      (N.monoidal.tensorCompRight (D.unit ≫ D.comul) D.mul D.obj).hom ≫
        (N.monoidal.tensorCompRight D.unit D.comul D.obj).hom ▷ _ ≫ (α_ _ _ _).hom ≫
          _ ◁ (N.monoidal.tensorCompRight D.comul D.mul D.obj).inv ≫
            (N.monoidal.tensorCompRight D.unit (D.comul ≫ D.mul) D.obj).inv :=
    tensorMap₂_associator_left N.monoidal.toTensorAssociator D.unit D.comul D.mul
  exact unitTorus_regroup (unitLetter D) _ _ _ (frobeniusatorRightIso D h) D.assoc D.leftUnit
    { hom := N.monoidal.tensorUnit.leftUnitor.counit.hom.as.app D.obj
      inv := N.monoidal.tensorUnit.leftUnitor.counit.inv.as.app D.obj
      hom_inv_id := congrArg (fun t => t.as.app D.obj)
        N.monoidal.tensorUnit.leftUnitor.counit.hom_inv_id
      inv_hom_id := congrArg (fun t => t.as.app D.obj)
        N.monoidal.tensorUnit.leftUnitor.counit.inv_hom_id } _ _ hα

/-- **A bubble at the right frame.** -/
theorem bubble_rightFrame (hD : D.IsRibbon) (x y : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    D.bubble x y = (unitSection' D).inv ≫
      (unitLetter D ◁ tensorMap₂ N.monoidal.tensor (loopAtCup D) (𝟙 (𝟙 D.obj))) ▷ D.mul ≫
        (loopFrameIso D).hom ≫
          outLoop (rightFrame D) (pairLoop N.monoidal.toTensorAssociator x y) ▷ D.mul ≫
        (loopFrameIso D).inv ≫
      (unitLetter D ◁ tensorMap₂ N.monoidal.tensor (loopAtCupClose D) (𝟙 (𝟙 D.obj))) ▷ D.mul ≫
        (unitSection' D).hom := by
  have h := rigidityLaw_of_isRibbon hD
  have e₁ := epsilonDagger_eq_unitTorus D hD h
  have e₂ := epsilon_eq_unitTorus D hD h
  rw [unitTorusIso_eq_rightFrame, Iso.trans_hom, whiskerRightIso_hom] at e₁
  rw [unitTorusIso_eq_rightFrame, Iso.trans_inv, whiskerRightIso_inv, Category.assoc] at e₂
  have key : D.bubble x y =
      D.epsilonDagger ≫ outLoop D.comul (pairLoop N.monoidal.toTensorAssociator x y) ▷ D.mul ≫
        D.epsilon := by
    simp only [ModularObjectData.bubble, outLoop, pairLoop]
    bicategory
  rw [key, e₁, e₂]
  generalize rightFrameIso D h = φ
  generalize pairLoop N.monoidal.toTensorAssociator x y = p
  have hp : φ.hom ≫ outLoop D.comul p ≫ φ.inv = outLoop (rightFrame D) p := by
    simp only [outLoop]
    calc
      _ = 𝟙 _ ⊗≫ (φ.hom ▷ 𝟙 _ ≫ D.comul ◁ p) ⊗≫ φ.inv ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ rightFrame D ◁ p ⊗≫ (φ.hom ≫ φ.inv) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  simp only [← hp, comp_whiskerRight, Category.assoc, loopAtCup, loopAtCupClose]

end BordismPresentation
