/-
The skipped pair on a product with a torus, read past the braiding.
-/
import Canon.Lemmas.Bicategory.SerreNatComp
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.TubeLantern
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Module
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The skipped pair past the braiding

By the hexagon equation the twist of the first and last of three inputs, the first carried past
the second, is the twist of the last pair after the first input is carried past the product of
the other two.  On `m ≫ T` the other two make the torus, which is carried along by the naturality
of the braiding.

## Main definitions

* `Planar.outerStep`, `Planar.outerTorus`: carrying the first input past a composite on the other.

## Main results

* `Planar.skipFirst_lastPair`: the hexagon step.
* `Planar.outerStep_eq`: the composite is carried as a whole.
* `Planar.outerTorus_natural`: cells of the composite pass.
* `MappingClass.lastTwist_eq`: the last pair is the twist after the torus at the second input.
* `MappingClass.skipTwist_eq`: the skipped pair of `m ≫ T` past the braiding.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Planar

variable {B : Type u} [Bicategory.{w, v} B] {S : TensorAssociator B} {A : B} {β : Braiding S}
  (m : S.tensorObj A A ⟶ A) (α : leftProduct m ≅ S.assocApp A A A ≫ rightProduct m)
  (c : m ≅ β.bApp A A ≫ m) (H : Hexagonators β)

/-- The product of three inputs bracketed to the right, with the first carried past the rest. -/
def carryPast : rightProduct m ≅ β.bApp A (S.tensorObj A A) ≫ leftProduct m :=
  whiskerLeftIso (S.tensorHom (𝟙 A) m) c ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (β.bNat (𝟙 A) m) m ≪≫ α_ _ _ _

/-- **The hexagon step**: the twist of the skipped pair is that of the last pair after the first
input is carried past the product of the other two. -/
theorem skipFirst_lastPair (h : BalancedPseudomonoid.HexagonLaw H m α c) (θ : 𝟙 A ≅ 𝟙 A) :
    skipPair m α c θ = α.hom ≫ S.assocApp A A A ◁
      ((carryPast m c).hom ≫ β.bApp A (S.tensorObj A A) ◁ lastPair m α θ ≫
        (carryPast m c).inv) ≫ α.inv := by
  let X : rightProduct m ⟶ rightProduct m := rightInner m (outLoop m θ.hom)
  have hlast : X ≫ (lastBraid m c).hom =
      (lastBraid m c).hom ≫ S.tensorHom (𝟙 A) (β.bApp A A) ◁ X := by
    have hn : outLoop m θ.hom ≫ c.hom = c.hom ≫ β.bApp A A ◁ outLoop m θ.hom := by
      rw [← outLoop_comp₂, outLoop_natural]
    have hn' := congrArg (fun t => tensorMap₂ S.tensor (𝟙 (𝟙 A)) t ▷ m) hn
    rw [show tensorMap₂ S.tensor (𝟙 (𝟙 A)) (outLoop m θ.hom ≫ c.hom) =
        tensorMap₂ S.tensor (𝟙 (𝟙 A)) (outLoop m θ.hom) ≫
          tensorMap₂ S.tensor (𝟙 (𝟙 A)) c.hom by
        rw [← tensorMap₂_comp, Category.id_comp]] at hn'
    rw [show tensorMap₂ S.tensor (𝟙 (𝟙 A)) (c.hom ≫ β.bApp A A ◁ outLoop m θ.hom) =
        tensorMap₂ S.tensor (𝟙 (𝟙 A)) c.hom ≫
          tensorMap₂ S.tensor (𝟙 (𝟙 A)) (β.bApp A A ◁ outLoop m θ.hom) by
        rw [← tensorMap₂_comp, Category.id_comp], tensorMap₂_whiskerLeft_right] at hn'
    simp only [X, rightInner, lastBraid, Iso.trans_hom, whiskerRightIso_hom,
      TensorAssociator.tensorHomIso, PrelaxFunctor.map₂Iso_hom]
    change _ ≫ ((tensorMap₂ S.tensor (𝟙 (𝟙 A)) c.hom ≫ (S.tensorCompLeft A _ m).hom) ▷ m ≫ _) =
      ((tensorMap₂ S.tensor (𝟙 (𝟙 A)) c.hom ≫ (S.tensorCompLeft A _ m).hom) ▷ m ≫ _) ≫ _
    simp only [comp_whiskerRight, Category.assoc] at hn' ⊢
    rw [reassoc_of% hn']
    simp
  have hex : (hexagonOuter m α c).hom = (hexagonInner m α c H).hom := (hexagonLaw_iff m α c H).1 h
  have hexi : (hexagonOuter m α c).inv = (hexagonInner m α c H).inv := by rw [Iso.ext hex]
  have e : α.hom ≫ S.assocApp A A A ◁
      ((carryPast m c).hom ≫ β.bApp A (S.tensorObj A A) ◁ lastPair m α θ ≫
        (carryPast m c).inv) ≫ α.inv =
      (hexagonOuter m α c).hom ≫
        S.assocApp A A A ◁ β.bApp A (S.tensorObj A A) ◁ S.assocApp A A A ◁ X ≫
          (hexagonOuter m α c).inv := by
    simp [hexagonOuter, outerBraid, carryPast, lastPair, atLeft, X]
  rw [e, hex, hexi]
  have hR : (H.hexR A A A).inv ▷ rightProduct m ≫
      (S.assocApp A A A ≫ β.bApp A (S.tensorObj A A) ≫ S.assocApp A A A) ◁ X ≫
        (H.hexR A A A).hom ▷ rightProduct m =
      (S.tensorHom (β.bApp A A) (𝟙 A) ≫ S.assocApp A A A ≫
        S.tensorHom (𝟙 A) (β.bApp A A)) ◁ X := by
    rw [← whisker_exchange_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
      Category.comp_id]
  have hlast' : (lastBraid m c).hom ≫ S.tensorHom (𝟙 A) (β.bApp A A) ◁ X ≫
      (lastBraid m c).inv = X := by
    rw [← reassoc_of% hlast, Iso.hom_inv_id, Category.comp_id]
  rw [skipPair, skipFirst, lastPair, atLeft]
  conv_lhs => rw [show rightInner m (outLoop m θ.hom) = X from rfl, ← hlast']
  simp only [hexagonInner, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv]
  calc _ = (innerBraid m c).hom ≫ S.tensorHom (β.bApp A A) (𝟙 A) ◁
        (α.hom ≫ S.assocApp A A A ◁ (lastBraid m c).hom) ⊗≫
        ((S.tensorHom (β.bApp A A) (𝟙 A) ≫ S.assocApp A A A ≫
          S.tensorHom (𝟙 A) (β.bApp A A)) ◁ X) ⊗≫
        S.tensorHom (β.bApp A A) (𝟙 A) ◁ (S.assocApp A A A ◁ (lastBraid m c).inv ≫ α.inv) ≫
          (innerBraid m c).inv := by bicategory
    _ = _ := by rw [← hR]; bicategory

section Composite

variable {U V : B} (p : U ⟶ V) (q : V ⟶ A)

/-- The first input carried past a composite on the second, step by step. -/
def outerStep : S.tensorHom (𝟙 A) p ≫ S.tensorHom (𝟙 A) q ≫ m ≅
    β.bApp A U ≫ S.tensorHom p (𝟙 A) ≫ S.tensorHom q (𝟙 A) ≫ m :=
  whiskerLeftIso (S.tensorHom (𝟙 A) p)
      (whiskerLeftIso (S.tensorHom (𝟙 A) q) c ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (β.bNat (𝟙 A) q) m ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (β.bNat (𝟙 A) p) (S.tensorHom q (𝟙 A) ≫ m) ≪≫ α_ _ _ _

/-- The first input carried past a 1-cell on the second. -/
def outerTorus (t : U ⟶ A) : S.tensorHom (𝟙 A) t ≫ m ≅ β.bApp A U ≫ S.tensorHom t (𝟙 A) ≫ m :=
  whiskerLeftIso (S.tensorHom (𝟙 A) t) c ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (β.bNat (𝟙 A) t) m ≪≫ α_ _ _ _

/-- Cells of the 1-cell on the second input pass. -/
theorem outerTorus_natural {t t' : U ⟶ A} (x : t ⟶ t') :
    tensorMap₂ S.tensor (𝟙 (𝟙 A)) x ▷ m ≫ (outerTorus m c t').hom =
      (outerTorus m c t).hom ≫ β.bApp A U ◁ tensorMap₂ S.tensor x (𝟙 (𝟙 A)) ▷ m := by
  have hn : tensorMap₂ S.tensor (𝟙 (𝟙 A)) x ▷ β.bApp A A ≫ (β.bNat (𝟙 A) t').hom =
      (β.bNat (𝟙 A) t).hom ≫ β.bApp A U ◁ tensorMap₂ S.tensor x (𝟙 (𝟙 A)) :=
    β.hom.naturality_naturality (a := (A, U)) (b := (A, A)) (f := 𝟙 A ×ₘ t) (g := 𝟙 A ×ₘ t')
      (𝟙 (𝟙 A) ×ₘ x)
  simp only [outerTorus, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  calc _ = (tensorMap₂ S.tensor (𝟙 (𝟙 A)) x ▷ m ≫ S.tensorHom (𝟙 A) t' ◁ c.hom) ⊗≫
        (β.bNat (𝟙 A) t').hom ▷ m ⊗≫ 𝟙 _ := by bicategory
    _ = S.tensorHom (𝟙 A) t ◁ c.hom ⊗≫
        ((tensorMap₂ S.tensor (𝟙 (𝟙 A)) x ▷ β.bApp A A ≫ (β.bNat (𝟙 A) t').hom) ▷ m) ⊗≫
          𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = _ := by rw [hn]; bicategory

/-- Carrying past the parts is carrying past the composite. -/
theorem outerStep_eq : (outerStep m c p q).hom =
    (α_ _ _ _).inv ≫ (S.tensorCompLeft A p q).inv ▷ m ≫ (outerTorus m c (p ≫ q)).hom ≫
      β.bApp A U ◁ ((S.tensorCompRight p q A).hom ▷ m ≫ (α_ _ _ _).hom) := by
  have hn : tensorMap₂ S.tensor (λ_ (𝟙 A)).hom (𝟙 (p ≫ q)) ▷ β.bApp A A ≫
        (β.bNat (𝟙 A) (p ≫ q)).hom =
      (β.bNat (𝟙 A ≫ 𝟙 A) (p ≫ q)).hom ≫
        β.bApp A U ◁ tensorMap₂ S.tensor (𝟙 (p ≫ q)) (λ_ (𝟙 A)).hom :=
    β.hom.naturality_naturality (a := (A, U)) (b := (A, A))
      (f := (𝟙 A ≫ 𝟙 A) ×ₘ (p ≫ q)) (g := 𝟙 A ×ₘ (p ≫ q)) ((λ_ (𝟙 A)).hom ×ₘ 𝟙 (p ≫ q))
  have hc := β.bNat_comp (𝟙 A) p (𝟙 A) q
  have h1 : (S.tensorCompLeft A p q).inv = (tensorator S.tensor (𝟙 A) (𝟙 A) p q).hom ≫
      tensorMap₂ S.tensor (λ_ (𝟙 A)).hom (𝟙 (p ≫ q)) := rfl
  have h2 : (S.tensorCompRight p q A).hom = tensorMap₂ S.tensor (𝟙 (p ≫ q)) (λ_ (𝟙 A)).inv ≫
      (tensorator S.tensor p q (𝟙 A) (𝟙 A)).inv := rfl
  have key : (S.tensorCompLeft A p q).inv ▷ β.bApp A A ≫ (β.bNat (𝟙 A) (p ≫ q)).hom ≫
      β.bApp A U ◁ (S.tensorCompRight p q A).hom =
        (sqVPaste (β.bNat (𝟙 A) p) (β.bNat (𝟙 A) q)).hom := by
    rw [h1, h2, comp_whiskerRight, Category.assoc, reassoc_of% hn, ← whiskerLeft_comp,
      ← Category.assoc (tensorMap₂ _ _ _), ← tensorMap₂_comp, Category.comp_id,
      Iso.hom_inv_id, tensorMap₂_id, Category.id_comp, reassoc_of% hc, ← whiskerLeft_comp,
      Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]
  simp only [outerStep, outerTorus, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom]
  symm
  calc _ = (α_ _ _ _).inv ≫ ((S.tensorCompLeft A p q).inv ▷ m ≫
        S.tensorHom (𝟙 A) (p ≫ q) ◁ c.hom) ⊗≫ (β.bNat (𝟙 A) (p ≫ q)).hom ▷ m ⊗≫
        β.bApp A U ◁ ((S.tensorCompRight p q A).hom ▷ m ≫ (α_ _ _ _).hom) := by bicategory
    _ = (α_ _ _ _).inv ≫ (S.tensorHom (𝟙 A) p ≫ S.tensorHom (𝟙 A) q) ◁ c.hom ⊗≫
        ((S.tensorCompLeft A p q).inv ▷ β.bApp A A ≫ (β.bNat (𝟙 A) (p ≫ q)).hom ≫
          β.bApp A U ◁ (S.tensorCompRight p q A).hom) ▷ m ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = _ := by rw [key, sqVPaste]; simp; bicategory

end Composite

end BordismPresentation.Planar

namespace BordismPresentation.MappingClass

open Planar

variable {N : SymMonBicat.{w, v, u}} (D : ModularObjectData N)

/-- The twist of the last pair with the torus on the first input. -/
def lastLeft : Aut (N.monoidal.tensorHom (torus D) (𝟙 D.obj) ≫ D.mul) :=
  carryHom ((α_ _ _ _).symm ≪≫
      whiskerRightIso (N.monoidal.tensorCompRight D.comul D.mul D.obj).symm D.mul)
    (beforeHom (N.monoidal.tensorHom D.comul (𝟙 D.obj)) (product₃ D) (lastAut D))

/-- The isomorphism which brings three inputs bracketed to the left to the right. -/
def spreadIso : spread D ≫ product₃ D ≅
    N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫
      rightProduct (S := N.monoidal.toTensorAssociator) D.mul :=
  α_ _ _ _ ≪≫ whiskerLeftIso (N.monoidal.tensorHom (𝟙 D.obj) D.comul)
    (whiskerLeftIso _ D.assoc ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (N.monoidal.assocCounitIso D.obj D.obj D.obj) _ ≪≫ λ_ _)

/-- A cell of the right bracketing, read on `spread`. -/
theorem spread_assoc (Y : rightProduct (S := N.monoidal.toTensorAssociator) D.mul ⟶
    rightProduct (S := N.monoidal.toTensorAssociator) D.mul) :
    spread D ◁ (D.assoc.hom ≫ N.monoidal.assocApp D.obj D.obj D.obj ◁ Y ≫ D.assoc.inv) =
      (spreadIso D).hom ≫ N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁ Y ≫ (spreadIso D).inv := by
  simp only [spreadIso, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv]
  generalize N.monoidal.assocCounitIso D.obj D.obj D.obj = E
  calc _ = spread D ◁ D.assoc.hom ⊗≫ N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁
        ((N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.assocApp D.obj D.obj D.obj) ◁ Y ≫
          (E.hom ≫ E.inv) ▷ _) ⊗≫ spread D ◁ D.assoc.inv := by
        rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [comp_whiskerRight, whisker_exchange_assoc]; bicategory

/-- `iotaR` through the three inputs. -/
theorem iotaR_eq (h : D.IsRibbon) :
    iotaR h = (planarIso D h).symm ≪≫ spreadIso D ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (N.monoidal.tensorCompLeft D.obj D.comul D.mul).symm D.mul :=
  Iso.ext (by
    simp [iotaR, slide, planarIso, spreadIso, frobeniusIso, frobeniusatorLeftIso,
      Pseudomonoid.assocInv])

/-- The twist of the last pair is the twist after the torus at the second input. -/
theorem lastTwist_eq (h : D.IsRibbon) :
    lastTwist D h = carryHom (iotaR h).symm (afterHom _ D.mul
      (tensorAut N.monoidal.toTensorAssociator
        ((1 : Aut (𝟙 D.obj)), targetHom (torus D) D.twist))) := by
  refine Iso.ext ?_
  show (planarIso D h).inv ≫ spread D ◁ (D.assoc.hom ≫ N.monoidal.assocApp D.obj D.obj D.obj ◁
      (tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (outLoop D.mul D.twist.hom) ▷ D.mul) ≫
        D.assoc.inv) ≫ (planarIso D h).hom =
    (iotaR h).hom ≫
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (outLoop (torus D) D.twist.hom) ▷ D.mul ≫
        (iotaR h).inv
  rw [spread_assoc, iotaR_eq, outLoop_comp₂, tensorMap₂_whiskerLeft_right]
  simp

/-- **The skipped pair of `m ≫ T`** is the last pair with the torus carried to the first
input. -/
theorem skipTwist_eq (h : D.IsRibbon) :
    skipTwist D h = carryHom
      (iotaR h ≪≫ outerTorus D.mul D.braid (torus D)).symm
      (beforeHom (N.symmetric.braiding.bApp D.obj D.obj) _ (lastLeft D)) := by
  refine Iso.ext ?_
  show (planarIso D h).inv ≫ spread D ◁ skipPair D.mul D.assoc D.braid D.twist ≫
      (planarIso D h).hom =
    (iotaR h ≪≫ outerTorus D.mul D.braid (torus D)).hom ≫
      N.symmetric.braiding.bApp D.obj D.obj ◁
        (((α_ _ _ _).symm ≪≫
          whiskerRightIso (N.monoidal.tensorCompRight D.comul D.mul D.obj).symm D.mul).inv ≫
          N.monoidal.tensorHom D.comul (𝟙 D.obj) ◁ lastPair D.mul D.assoc D.twist ≫
          ((α_ _ _ _).symm ≪≫
            whiskerRightIso (N.monoidal.tensorCompRight D.comul D.mul D.obj).symm D.mul).hom) ≫
      (iotaR h ≪≫ outerTorus D.mul D.braid (torus D)).inv
  have hO : outerStep D.mul D.braid D.comul D.mul = (α_ _ _ _).symm ≪≫
      whiskerRightIso (N.monoidal.tensorCompLeft D.obj D.comul D.mul).symm D.mul ≪≫
      outerTorus D.mul D.braid (torus D) ≪≫
      whiskerLeftIso (N.symmetric.braiding.bApp D.obj D.obj)
        (whiskerRightIso (N.monoidal.tensorCompRight D.comul D.mul D.obj) D.mul ≪≫ α_ _ _ _) :=
    Iso.ext (outerStep_eq D.mul D.braid D.comul D.mul)
  rw [skipFirst_lastPair D.mul D.assoc D.braid N.symmetric.hexagonators
    (hexagonLaw_of_isRibbon h)]
  set P := carryPast D.mul D.braid with hP
  set K := lastPair D.mul D.assoc D.twist with hK
  have hY : N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁
      (P.hom ≫ N.symmetric.braiding.bApp D.obj (N.monoidal.tensorObj D.obj D.obj) ◁ K ≫ P.inv) =
      (outerStep D.mul D.braid D.comul D.mul).hom ≫
        N.symmetric.braiding.bApp D.obj D.obj ◁ N.monoidal.tensorHom D.comul (𝟙 D.obj) ◁ K ≫
          (outerStep D.mul D.braid D.comul D.mul).inv := by
    simp only [hP, carryPast, outerStep, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv]
    generalize N.symmetric.braiding.bNat (𝟙 D.obj) D.mul = M
    generalize N.symmetric.braiding.bNat (𝟙 D.obj) D.comul = C
    calc _ = N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁
          (N.monoidal.tensorHom (𝟙 D.obj) D.mul ◁ D.braid.hom ⊗≫ M.hom ▷ D.mul) ⊗≫
          ((N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫
            N.symmetric.braiding.bApp D.obj (N.monoidal.tensorObj D.obj D.obj)) ◁ K ≫
            (C.hom ≫ C.inv) ▷ product₃ D) ⊗≫
          N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁
            (M.inv ▷ D.mul ⊗≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul ◁ D.braid.inv) := by
          rw [Iso.hom_inv_id]; bicategory
      _ = _ := by rw [comp_whiskerRight, whisker_exchange_assoc]; bicategory
  rw [spread_assoc, hY, hO]
  have hι := iotaR_eq D h
  simp only [hι, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    whiskerLeft_comp]

end BordismPresentation.MappingClass
