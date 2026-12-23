/-
The reverse of a balanced pseudomonoid.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Planar.ReverseHexagon

/-!
# The reverse of a balanced pseudomonoid

The reverse braiding and the inverse twist make a pseudomonoid in a symmetric monoidal bicategory
balanced again.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace BordismPresentation.Planar

variable {B : Type u} [Bicategory.{w, v} B]

/-- Whiskering by a 1-cell with a left inverse is injective. -/
theorem whiskerLeft_injective {a b c : B} {f : a ⟶ b} {g : b ⟶ a} (ε : g ≫ f ≅ 𝟙 b)
    {h k : b ⟶ c} {x y : h ⟶ k} (e : f ◁ x = f ◁ y) : x = y := by
  have h₁ : (g ≫ f) ◁ x = (g ≫ f) ◁ y := by rw [comp_whiskerLeft, comp_whiskerLeft, e]
  have h₂ : 𝟙 b ◁ x = 𝟙 b ◁ y := by
    rw [← cancel_epi (ε.hom ▷ h), ← whisker_exchange, ← whisker_exchange, h₁]
  rwa [id_whiskerLeft, id_whiskerLeft, cancel_epi, cancel_mono] at h₂

variable {S : TensorAssociator B} {A : B} {β : Braiding S}
  (σ : Syllepsis β) (H : Hexagonators β)
  (m : S.tensorObj A A ⟶ A) (α : leftProduct m ≅ S.assocApp A A A ≫ rightProduct m)
  (c : m ≅ β.bApp A A ≫ m)

/-- A side of the second hexagon equation, closed up to a side of the first one for the reverse
braiding. -/
def closeUp (Y : rightProduct m ⟶ S.assocInvApp A A A ≫ β.bApp (S.tensorObj A A) A ≫
      S.assocInvApp A A A ≫ leftProduct m) :
    S.assocApp A A A ≫ β.bApp A (S.tensorObj A A) ≫ S.assocApp A A A ≫ rightProduct m ⟶
      leftProduct m :=
  𝟙 _ ⊗≫ (S.assocApp A A A ≫ β.bApp A (S.tensorObj A A) ≫ S.assocApp A A A) ◁ Y ⊗≫
    (S.assocApp A A A ≫ β.bApp A (S.tensorObj A A)) ◁ (S.assocUnitIso A A A).inv ▷
      (β.bApp (S.tensorObj A A) A ≫ S.assocInvApp A A A ≫ leftProduct m) ⊗≫
    S.assocApp A A A ◁ (σ.fullTwistIso A (S.tensorObj A A)).hom ▷
      (S.assocInvApp A A A ≫ leftProduct m) ⊗≫
    (S.assocUnitIso A A A).inv ▷ leftProduct m ⊗≫ 𝟙 (leftProduct m)

theorem closeUp_injective : Function.Injective (closeUp (β := β) σ m) := by
  intro X Y h
  unfold closeUp at h
  simp only [bicategoricalComp] at h
  rw [cancel_epi, cancel_epi, cancel_mono] at h
  simp only [comp_whiskerLeft] at h
  rw [cancel_epi, cancel_mono] at h
  have h' := whiskerLeft_injective (S.assocCounitIso A A A) h
  rw [cancel_epi, cancel_mono] at h'
  exact whiskerLeft_injective (S.assocCounitIso A A A)
    (whiskerLeft_injective (β.bCounitIso A (S.tensorObj A A)) h')

/-- The first side of the second hexagon equation, closed up. -/
theorem hexagonOuter_reverseBraid_inv :
    (hexagonOuter m α (reverseBraid σ m c)).inv = closeUp σ m
      ((Pseudomonoid.assocInv m α).hom ⊗≫
        (S.assocInvApp A A A ≫ S.tensorHom m (𝟙 A)) ◁ c.hom ⊗≫
        S.assocInvApp A A A ◁ (β.bNat m (𝟙 A)).hom ▷ m ⊗≫
        (S.assocInvApp A A A ≫ β.bApp (S.tensorObj A A) A) ◁ (Pseudomonoid.assocInv m α).hom ⊗≫
        𝟙 (S.assocInvApp A A A ≫ β.bApp (S.tensorObj A A) A ≫ S.assocInvApp A A A ≫
          leftProduct m)) := by
  have ht : rightZigzag (S.assocCounitIso A A A).inv (S.assocUnitIso A A A).inv =
      (ρ_ _).hom ≫ (λ_ _).inv := (S.assocInvAdjunction A A A).right_triangle
  calc
    _ = 𝟙 _ ⊗≫ (S.assocApp A A A ≫ β.bApp A (S.tensorObj A A)) ◁
          (α.inv ⊗≫ S.tensorHom m (𝟙 A) ◁ c.hom ⊗≫ (β.bNat m (𝟙 A)).hom ▷ m ⊗≫
            𝟙 (β.bApp (S.tensorObj A A) A ≫ rightProduct m)) ⊗≫
        S.assocApp A A A ◁ (σ.fullTwistIso A (S.tensorObj A A)).hom ▷ rightProduct m ⊗≫
        α.inv := by
      simp only [hexagonOuter, outerBraid, reverseBraid, Iso.trans_inv, Iso.trans_hom,
        Iso.symm_inv, Iso.symm_hom, whiskerLeftIso_inv, whiskerLeftIso_hom, whiskerRightIso_inv,
        whiskerRightIso_hom]
      calc
        _ = 𝟙 _ ⊗≫ (S.assocApp A A A ≫ β.bApp A (S.tensorObj A A)) ◁ α.inv ⊗≫
            S.assocApp A A A ◁ ((β.bNat (𝟙 A) m).inv ▷ m ≫
              (S.tensorHom (𝟙 A) m ≫ β.bApp A A) ◁ c.hom) ⊗≫
            S.assocApp A A A ◁ (S.tensorHom (𝟙 A) m ◁ (σ.fullTwistIso A A).hom) ▷ m ⊗≫
            α.inv := by bicategory
        _ = 𝟙 _ ⊗≫ (S.assocApp A A A ≫ β.bApp A (S.tensorObj A A)) ◁ α.inv ⊗≫
            (S.assocApp A A A ≫ β.bApp A (S.tensorObj A A) ≫ S.tensorHom m (𝟙 A)) ◁ c.hom ⊗≫
            S.assocApp A A A ◁ ((β.bNat (𝟙 A) m).inv ▷ β.bApp A A ⊗≫
              S.tensorHom (𝟙 A) m ◁ (σ.fullTwistIso A A).hom ⊗≫
              𝟙 (S.tensorHom (𝟙 A) m)) ▷ m ⊗≫ α.inv := by
          rw [← whisker_exchange]; bicategory
        _ = _ := by rw [fullTwist_natural]; bicategory
    _ = 𝟙 _ ⊗≫ (S.assocApp A A A ≫ β.bApp A (S.tensorObj A A)) ◁
          (α.inv ⊗≫ S.tensorHom m (𝟙 A) ◁ c.hom ⊗≫ (β.bNat m (𝟙 A)).hom ▷ m ⊗≫
            𝟙 (β.bApp (S.tensorObj A A) A ≫ rightProduct m)) ⊗≫
        S.assocApp A A A ◁ ((σ.fullTwistIso A (S.tensorObj A A)).hom ▷ rightProduct m ≫
          𝟙 (S.tensorObj A (S.tensorObj A A)) ◁ (Pseudomonoid.assocInv m α).hom) ⊗≫
        (S.assocUnitIso A A A).inv ▷ leftProduct m ⊗≫ 𝟙 (leftProduct m) := by
      calc
        _ = 𝟙 _ ⊗≫ (S.assocApp A A A ≫ β.bApp A (S.tensorObj A A)) ◁
              (α.inv ⊗≫ S.tensorHom m (𝟙 A) ◁ c.hom ⊗≫ (β.bNat m (𝟙 A)).hom ▷ m ⊗≫
                𝟙 (β.bApp (S.tensorObj A A) A ≫ rightProduct m)) ⊗≫
            S.assocApp A A A ◁ (σ.fullTwistIso A (S.tensorObj A A)).hom ▷ rightProduct m ⊗≫
            (𝟙 (S.assocApp A A A ≫ rightProduct m) ⊗≫
              S.assocApp A A A ◁ (Pseudomonoid.assocInv m α).hom ⊗≫
              (S.assocUnitIso A A A).inv ▷ leftProduct m ⊗≫ 𝟙 (leftProduct m)) := by
          rw [assocInv_unit]
        _ = _ := by bicategory
    _ = 𝟙 _ ⊗≫ (S.assocApp A A A ≫ β.bApp A (S.tensorObj A A)) ◁
          (𝟙 (S.assocApp A A A ≫ rightProduct m) ⊗≫
            rightZigzag (S.assocCounitIso A A A).inv (S.assocUnitIso A A A).inv ▷
              rightProduct m ⊗≫
            α.inv ⊗≫ S.tensorHom m (𝟙 A) ◁ c.hom ⊗≫ (β.bNat m (𝟙 A)).hom ▷ m ⊗≫
            β.bApp (S.tensorObj A A) A ◁ (Pseudomonoid.assocInv m α).hom ⊗≫
            𝟙 (β.bApp (S.tensorObj A A) A ≫ S.assocInvApp A A A ≫ leftProduct m)) ⊗≫
        S.assocApp A A A ◁ (σ.fullTwistIso A (S.tensorObj A A)).hom ▷
          (S.assocInvApp A A A ≫ leftProduct m) ⊗≫
        (S.assocUnitIso A A A).inv ▷ leftProduct m ⊗≫ 𝟙 (leftProduct m) := by
      rw [← whisker_exchange, ht]; bicategory
    _ = 𝟙 _ ⊗≫ (S.assocApp A A A ≫ β.bApp A (S.tensorObj A A)) ◁
          (𝟙 (S.assocApp A A A ≫ rightProduct m) ⊗≫
            S.assocApp A A A ◁ (S.assocCounitIso A A A).inv ▷ rightProduct m ⊗≫
            ((S.assocApp A A A ≫ S.assocInvApp A A A) ◁ (α.inv ⊗≫ S.tensorHom m (𝟙 A) ◁ c.hom ⊗≫
              (β.bNat m (𝟙 A)).hom ▷ m ⊗≫
              β.bApp (S.tensorObj A A) A ◁ (Pseudomonoid.assocInv m α).hom ⊗≫
              𝟙 (β.bApp (S.tensorObj A A) A ≫ S.assocInvApp A A A ≫ leftProduct m)) ≫
            (S.assocUnitIso A A A).inv ▷ (β.bApp (S.tensorObj A A) A ≫ S.assocInvApp A A A ≫
              leftProduct m)) ⊗≫
            𝟙 (β.bApp (S.tensorObj A A) A ≫ S.assocInvApp A A A ≫ leftProduct m)) ⊗≫
        S.assocApp A A A ◁ (σ.fullTwistIso A (S.tensorObj A A)).hom ▷
          (S.assocInvApp A A A ≫ leftProduct m) ⊗≫
        (S.assocUnitIso A A A).inv ▷ leftProduct m ⊗≫ 𝟙 (leftProduct m) := by
      rw [whisker_exchange]; bicategory
    _ = _ := by
      unfold closeUp
      simp only [Pseudomonoid.assocInv, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
        whiskerLeftIso_hom]
      bicategory

variable {σ H} in
/-- The second side of the second hexagon equation, closed up. -/
theorem hexagonInner_reverseBraid_inv (hR : σ.CompatR H) :
    (hexagonInner m α (reverseBraid σ m c) H).inv = closeUp σ m
      ((S.tensorHomIso (Iso.refl (𝟙 A)) c ≪≫ S.tensorCompLeft A (β.bApp A A) m).hom ▷ m ⊗≫
        S.tensorHom (𝟙 A) (β.bApp A A) ◁ (Pseudomonoid.assocInv m α).hom ⊗≫
        (S.tensorHom (𝟙 A) (β.bApp A A) ≫ S.assocInvApp A A A) ◁
          (S.tensorHomIso c (Iso.refl (𝟙 A)) ≪≫ S.tensorCompRight (β.bApp A A) m A).hom ▷ m ⊗≫
        (H.hexS A A A).inv ▷ leftProduct m ⊗≫
        𝟙 (S.assocInvApp A A A ≫ β.bApp (S.tensorObj A A) A ≫ S.assocInvApp A A A ≫
          leftProduct m)) := by
  symm
  calc
    _ = 𝟙 _ ⊗≫ (S.assocApp A A A ≫ β.bApp A (S.tensorObj A A) ≫ S.assocApp A A A) ◁
          ((lastBraid m c).hom ≫ S.tensorHom (𝟙 A) (β.bApp A A) ◁
            ((Pseudomonoid.assocInv m α).hom ≫
              S.assocInvApp A A A ◁ (innerBraid m c).hom)) ⊗≫
        ((S.assocApp A A A ≫ β.bApp A (S.tensorObj A A) ≫ S.assocApp A A A) ◁
            (H.hexS A A A).inv ⊗≫
          (S.assocApp A A A ≫ β.bApp A (S.tensorObj A A)) ◁ (S.assocUnitIso A A A).inv ▷
            (β.bApp (S.tensorObj A A) A ≫ S.assocInvApp A A A) ⊗≫
          S.assocApp A A A ◁ (σ.fullTwistIso A (S.tensorObj A A)).hom ▷
            S.assocInvApp A A A ⊗≫
          (S.assocUnitIso A A A).inv) ▷ leftProduct m ⊗≫ 𝟙 _ := by
      unfold closeUp
      simp only [lastBraid, innerBraid, Iso.trans_hom, whiskerRightIso_hom]
      bicategory
    _ = 𝟙 _ ⊗≫ ((S.assocApp A A A ≫ β.bApp A (S.tensorObj A A) ≫ S.assocApp A A A) ◁
          ((lastBraid m c).hom ≫ S.tensorHom (𝟙 A) (β.bApp A A) ◁
            ((Pseudomonoid.assocInv m α).hom ≫
              S.assocInvApp A A A ◁ (innerBraid m c).hom)) ≫
        (H.hexR A A A).hom ▷ (S.tensorHom (𝟙 A) (β.bApp A A) ≫ S.assocInvApp A A A ≫
          S.tensorHom (β.bApp A A) (𝟙 A) ≫ leftProduct m)) ⊗≫
        (S.tensorHom (β.bApp A A) (𝟙 A) ≫ S.assocApp A A A) ◁
          S.leftTensorCounit A (σ.fullTwistIso A A).hom ▷
            (S.assocInvApp A A A ≫ S.tensorHom (β.bApp A A) (𝟙 A) ≫ leftProduct m) ⊗≫
        S.tensorHom (β.bApp A A) (𝟙 A) ◁ (S.assocUnitIso A A A).inv ▷
          (S.tensorHom (β.bApp A A) (𝟙 A) ≫ leftProduct m) ⊗≫
        S.rightTensorCounit (σ.fullTwistIso A A).hom A ▷ leftProduct m ⊗≫ 𝟙 _ := by
      rw [← roundTrip σ H hR]; bicategory
    _ = 𝟙 _ ⊗≫ (H.hexR A A A).hom ▷ rightProduct m ⊗≫
        (S.tensorHom (β.bApp A A) (𝟙 A) ≫ S.assocApp A A A ≫
          S.tensorHom (𝟙 A) (β.bApp A A)) ◁ (lastBraid m c).hom ⊗≫
        (S.tensorHom (β.bApp A A) (𝟙 A) ≫ S.assocApp A A A) ◁
          ((S.tensorHom (𝟙 A) (β.bApp A A) ≫ S.tensorHom (𝟙 A) (β.bApp A A)) ◁
            ((Pseudomonoid.assocInv m α).hom ≫
              S.assocInvApp A A A ◁ (innerBraid m c).hom) ≫
          S.leftTensorCounit A (σ.fullTwistIso A A).hom ▷
            (S.assocInvApp A A A ≫ S.tensorHom (β.bApp A A) (𝟙 A) ≫ leftProduct m)) ⊗≫
        S.tensorHom (β.bApp A A) (𝟙 A) ◁ (S.assocUnitIso A A A).inv ▷
          (S.tensorHom (β.bApp A A) (𝟙 A) ≫ leftProduct m) ⊗≫
        S.rightTensorCounit (σ.fullTwistIso A A).hom A ▷ leftProduct m ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (H.hexR A A A).hom ▷ rightProduct m ⊗≫
        (S.tensorHom (β.bApp A A) (𝟙 A) ≫ S.assocApp A A A) ◁
          ((lastBraid m (reverseBraid σ m c)).inv ≫ (Pseudomonoid.assocInv m α).hom) ⊗≫
        S.tensorHom (β.bApp A A) (𝟙 A) ◁
          ((S.assocApp A A A ≫ S.assocInvApp A A A) ◁ (innerBraid m c).hom ≫
            (S.assocUnitIso A A A).inv ▷
              (S.tensorHom (β.bApp A A) (𝟙 A) ≫ leftProduct m)) ⊗≫
        S.rightTensorCounit (σ.fullTwistIso A A).hom A ▷ leftProduct m ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, lastBraid_reverseBraid_inv]; bicategory
    _ = 𝟙 _ ⊗≫ (H.hexR A A A).hom ▷ rightProduct m ⊗≫
        (S.tensorHom (β.bApp A A) (𝟙 A) ≫ S.assocApp A A A) ◁
          (lastBraid m (reverseBraid σ m c)).inv ⊗≫
        S.tensorHom (β.bApp A A) (𝟙 A) ◁ (𝟙 (S.assocApp A A A ≫ rightProduct m) ⊗≫
          S.assocApp A A A ◁ (Pseudomonoid.assocInv m α).hom ⊗≫
          (S.assocUnitIso A A A).inv ▷ leftProduct m ⊗≫ 𝟙 (leftProduct m)) ⊗≫
        (innerBraid m (reverseBraid σ m c)).inv := by
      rw [whisker_exchange, innerBraid_reverseBraid_inv]; bicategory
    _ = _ := by
      rw [assocInv_unit]
      simp only [hexagonInner, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
        whiskerRightIso_inv]
      bicategory

variable {σ H m α c} in
/-- **The two hexagon equations are exchanged by the reverse braiding.** -/
theorem hexagonLaw_reverseBraid_iff (hR : σ.CompatR H) :
    BalancedPseudomonoid.HexagonLaw H m α (reverseBraid σ m c) ↔
      BalancedPseudomonoid.HexagonLaw' H m α c := by
  refine ⟨fun h => closeUp_injective σ m ?_, hexagonLaw_reverseBraid hR⟩
  rw [hexagonLaw_iff] at h
  exact (hexagonOuter_reverseBraid_inv σ m α c).symm.trans
    ((congrArg Iso.inv (Iso.ext h)).trans (hexagonInner_reverseBraid_inv m α c hR))

/-- The reverse braiding undone. -/
theorem reverseBraid_inv : (reverseBraid σ m c).inv =
    β.bApp A A ◁ c.hom ≫ (α_ _ _ _).inv ≫ (σ.fullTwistIso A A).hom ▷ m ≫ (λ_ m).hom := rfl

variable {σ} in
/-- In a symmetric monoidal bicategory the reverse of the reverse braiding is the braiding. -/
theorem reverseBraid_reverseBraid (hσ : σ.Symmetric) :
    reverseBraid σ m (reverseBraid σ m c) = c := by
  have hz : leftZigzag (σ.fullTwistIso A A).inv (σ.fullTwistIso A A).hom =
      (λ_ (β.bApp A A)).hom ≫ (ρ_ (β.bApp A A)).inv := hσ A A
  have hs : β.bApp A A ◁ (σ.fullTwistIso A A).hom ⊗≫ 𝟙 (β.bApp A A) =
      𝟙 _ ⊗≫ (σ.fullTwistIso A A).hom ▷ β.bApp A A ⊗≫ 𝟙 (β.bApp A A) := by
    calc
      _ = 𝟙 _ ⊗≫ ((σ.fullTwistIso A A).hom ≫ (σ.fullTwistIso A A).inv) ▷ β.bApp A A ⊗≫
          β.bApp A A ◁ (σ.fullTwistIso A A).hom ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
      _ = 𝟙 _ ⊗≫ (σ.fullTwistIso A A).hom ▷ β.bApp A A ⊗≫
          leftZigzag (σ.fullTwistIso A A).inv (σ.fullTwistIso A A).hom ⊗≫ 𝟙 _ := by
        bicategory
      _ = _ := by rw [hz]; bicategory
  have h : (reverseBraid σ m (reverseBraid σ m c)).inv ≫ c.hom = 𝟙 (β.bApp A A ≫ m) := by
    calc
      _ = β.bApp A A ◁ (reverseBraid σ m c).hom ⊗≫
          ((σ.fullTwistIso A A).hom ▷ m ≫ 𝟙 (S.tensorObj A A) ◁ c.hom) ⊗≫
          𝟙 (β.bApp A A ≫ m) := by
        rw [reverseBraid_inv σ m (reverseBraid σ m c)]; bicategory
      _ = β.bApp A A ◁ (reverseBraid σ m c).hom ⊗≫
          (β.bApp A A ≫ β.bApp A A) ◁ c.hom ⊗≫
          (𝟙 ((β.bApp A A ≫ β.bApp A A) ≫ β.bApp A A) ⊗≫
            (σ.fullTwistIso A A).hom ▷ β.bApp A A ⊗≫ 𝟙 (β.bApp A A)) ▷ m := by
        rw [← whisker_exchange]; bicategory
      _ = β.bApp A A ◁ ((reverseBraid σ m c).hom ≫ (reverseBraid σ m c).inv) := by
        rw [reverseBraid_inv, whiskerLeft_comp]
        calc
          _ = β.bApp A A ◁ (reverseBraid σ m c).hom ⊗≫
              (β.bApp A A ≫ β.bApp A A) ◁ c.hom ⊗≫
              (𝟙 (β.bApp A A ≫ β.bApp A A ≫ β.bApp A A) ⊗≫
                (σ.fullTwistIso A A).hom ▷ β.bApp A A ⊗≫ 𝟙 (β.bApp A A)) ▷ m := by bicategory
          _ = _ := by rw [← hs]; bicategory
      _ = _ := by rw [Iso.hom_inv_id, whiskerLeft_id]
  refine Iso.ext_inv ?_
  rw [← cancel_mono c.hom, h, Iso.inv_hom_id]

/-- The double braiding of the reverse braiding is the inverse of that of the braiding. -/
theorem doubleBraid_reverseBraid (hσ : σ.Symmetric) :
    BalancedPseudomonoid.doubleBraid σ m (reverseBraid σ m c) =
      (BalancedPseudomonoid.doubleBraid σ m c).symm := by
  ext
  rw [← hom_comp_reverseBraid_inv, reverseBraid_reverseBraid m c hσ, Iso.symm_hom]
  rfl

/-- The balance equation in terms of loops. -/
theorem balanceLaw_iff (θ : 𝟙 A ≅ 𝟙 A) : BalancedPseudomonoid.BalanceLaw σ m c θ ↔
    outLoop m θ.hom = inLoop (pairLoop S θ.hom θ.hom) m ≫
      (BalancedPseudomonoid.doubleBraid σ m c).hom := by
  refine iff_of_eq (congrArg (Eq _) ?_)
  simp [inLoop, pairLoop, TensorAssociator.tensorHomIso]

variable {σ m c} in
/-- The reverse braiding and the inverse twist satisfy the balance equation. -/
theorem balanceLaw_reverseBraid (hσ : σ.Symmetric) {θ : 𝟙 A ≅ 𝟙 A}
    (h : BalancedPseudomonoid.BalanceLaw σ m c θ) :
    BalancedPseudomonoid.BalanceLaw σ m (reverseBraid σ m c) θ.symm := by
  rw [balanceLaw_iff] at h ⊢
  have h₁ : outLoop m θ.hom ≫ outLoop m θ.inv = 𝟙 m := by
    rw [← outLoop_comp, Iso.hom_inv_id, outLoop_id]
  have h₂ : inLoop (pairLoop S θ.hom θ.hom) m ≫ inLoop (pairLoop S θ.inv θ.inv) m = 𝟙 m := by
    rw [← inLoop_comp, ← pairLoop_comp, Iso.hom_inv_id, pairLoop_id, inLoop_id]
  rw [doubleBraid_reverseBraid σ m c hσ, Iso.symm_hom, Iso.symm_hom, inLoop_natural]
  have : IsIso (outLoop m θ.hom) := ⟨outLoop m θ.inv, h₁, by
    rw [← outLoop_comp, Iso.inv_hom_id, outLoop_id]⟩
  rw [← cancel_epi (outLoop m θ.hom), h₁, h, Category.assoc, Iso.hom_inv_id_assoc, h₂]

end BordismPresentation.Planar

namespace CategoryTheory.Bicategory.BalancedPseudomonoid

open BordismPresentation.Planar

/-- The *reverse* of a balanced pseudomonoid: the same pseudomonoid with the reverse braiding and
the inverse twist. -/
def reverse {M : SymMonBicat.{w, v, u}} (P : BalancedPseudomonoid M) : BalancedPseudomonoid M where
  toPseudomonoid := P.toPseudomonoid
  braid := reverseBraid M.symmetric.syllepsis P.mul P.braid
  twist := P.twist.symm
  hexagon := hexagonLaw_reverseBraid M.symmetric.compatR P.hexagon'
  hexagon' := (hexagonLaw_reverseBraid_iff M.symmetric.compatR).1
    (by rw [reverseBraid_reverseBraid _ _ M.symmetric.symmetric]; exact P.hexagon)
  balance := balanceLaw_reverseBraid M.symmetric.symmetric P.balance
  twist_one := by
    have h : P.one ◁ P.twist.hom = 𝟙 _ := P.twist_one
    have h' : P.one ◁ P.twist.hom ≫ P.one ◁ P.twist.inv = 𝟙 _ := whiskerLeft_hom_inv _ _
    rwa [h, Category.id_comp] at h'

end CategoryTheory.Bicategory.BalancedPseudomonoid
