/-
The associativity of a multiplication at the head, behind two bracketings.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Heads
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SwapUnitOver
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Passage.Brackets
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Zigzags.Second

/-!
# An associativity cell behind two bracketings

A square on a bracketed product inserts the inverse bracketing.  A cell between two such composites
then moves to the front, by the pentagonator and its inverse.

## Main results

* `Push.isNatural_assocAbsorb`, `Push.isNatural_pantsAssoc`.
-/

universe w v

open CategoryTheory Bicategory
open Canon (BicatSquare WeakInverse IsZigzag)

noncomputable section

namespace BordismPresentation.Push

variable {M : Type*} [Bicategory M] {P P₁ R P₂ P₃ : M} (A : P ≌ P₁) (B : P₁ ≌ R) (C : P₂ ≌ P₃)
  {d : P₃ ⟶ R} {d' : R ⟶ P₃} (D : WeakInverse d d')

/-- A comparison of two bracketings, read behind the units of their inverses. -/
theorem bracketing_unit_comparison (hD : IsZigzag D.counit D.unit.symm) {o : P ⟶ P₂}
    (π : o ≫ C.hom ≫ d ≅ A.hom ≫ B.hom) (τ : (B.inv ≫ A.inv) ≫ o ≅ d' ≫ C.inv)
    (hτ : τ.hom ▷ (C.hom ≫ d) ⊗≫ d' ◁ C.counit.hom ▷ d ⊗≫ D.counit.hom =
      𝟙 _ ⊗≫ (B.inv ≫ A.inv) ◁ π.hom ⊗≫ B.inv ◁ A.counit.hom ▷ B.hom ⊗≫ B.counit.hom) :
    𝟙 o ⊗≫ A.unit.hom ▷ o ⊗≫ A.hom ◁ B.unit.hom ▷ (A.inv ≫ o) ⊗≫
        (A.hom ≫ B.hom) ◁ τ.hom =
      𝟙 o ⊗≫ o ◁ C.unit.hom ⊗≫ (o ≫ C.hom) ◁ D.unit.hom ▷ C.inv ⊗≫ π.hom ▷ (d' ≫ C.inv) ⊗≫
        𝟙 ((A.hom ≫ B.hom) ≫ d' ≫ C.inv) := by
  simp only [IsZigzag, Iso.symm_hom] at hD
  have tC := C.right_triangle_hom
  have tA := A.left_triangle_hom
  have tB := B.left_triangle_hom
  simp only [rightZigzag] at tC
  simp only [leftZigzag] at tA tB
  have hd : d' ◁ D.unit.hom ⊗≫ D.counit.hom ▷ d' = 𝟙 _ ⊗≫ 𝟙 d' ⊗≫ 𝟙 _ := by
    calc _ = d' ◁ D.unit.hom ⊗≫ (D.counit.hom ▷ d' ≫ (λ_ d').hom) ⊗≫ 𝟙 _ := by bicategory
      _ = d' ◁ (D.unit.hom ≫ D.unit.inv) ⊗≫ 𝟙 _ := by rw [hD]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  have e : τ.hom = 𝟙 _ ⊗≫ ((B.inv ≫ A.inv) ≫ o) ◁ C.unit.hom ⊗≫
      ((B.inv ≫ A.inv) ≫ o ≫ C.hom) ◁ D.unit.hom ▷ C.inv ⊗≫
      (B.inv ≫ A.inv) ◁ π.hom ▷ (d' ≫ C.inv) ⊗≫ B.inv ◁ A.counit.hom ▷ (B.hom ≫ d' ≫ C.inv) ⊗≫
      B.counit.hom ▷ (d' ≫ C.inv) ⊗≫ 𝟙 _ := by
    symm
    calc _ = 𝟙 _ ⊗≫ ((B.inv ≫ A.inv) ≫ o) ◁ C.unit.hom ⊗≫
          ((B.inv ≫ A.inv) ≫ o ≫ C.hom) ◁ D.unit.hom ▷ C.inv ⊗≫
          (𝟙 (((B.inv ≫ A.inv) ≫ o) ≫ C.hom ≫ d) ⊗≫ (B.inv ≫ A.inv) ◁ π.hom ⊗≫
            B.inv ◁ A.counit.hom ▷ B.hom ⊗≫ B.counit.hom) ▷ (d' ≫ C.inv) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (((B.inv ≫ A.inv) ≫ o) ◁ (C.unit.hom ⊗≫ C.hom ◁ D.unit.hom ▷ C.inv) ≫
            τ.hom ▷ (C.hom ≫ (d ≫ d') ≫ C.inv)) ⊗≫
          d' ◁ C.counit.hom ▷ (d ≫ d' ≫ C.inv) ⊗≫ D.counit.hom ▷ (d' ≫ C.inv) ⊗≫ 𝟙 _ := by
        rw [← hτ]; bicategory
      _ = 𝟙 _ ⊗≫ τ.hom ⊗≫ d' ◁ C.inv ◁ C.unit.hom ⊗≫
          d' ◁ ((C.inv ≫ C.hom) ◁ D.unit.hom ≫ C.counit.hom ▷ (d ≫ d')) ▷ C.inv ⊗≫
          D.counit.hom ▷ (d' ≫ C.inv) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ τ.hom ⊗≫ d' ◁ (C.inv ◁ C.unit.hom ⊗≫ C.counit.hom ▷ C.inv) ⊗≫
          (d' ◁ D.unit.hom ⊗≫ D.counit.hom ▷ d') ▷ C.inv ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
      _ = _ := by rw [tC, hd]; bicategory
  rw [e]
  calc _ = 𝟙 _ ⊗≫ ((A.unit.hom ⊗≫ A.hom ◁ B.unit.hom ▷ A.inv) ▷ o ≫
          (A.hom ≫ (B.hom ≫ B.inv) ≫ A.inv) ◁ ((ρ_ o).inv ≫ o ◁ C.unit.hom ⊗≫
            (o ≫ C.hom) ◁ D.unit.hom ▷ C.inv ⊗≫ π.hom ▷ (d' ≫ C.inv))) ⊗≫
        (A.hom ≫ B.hom ≫ B.inv) ◁ A.counit.hom ▷ (B.hom ≫ d' ≫ C.inv) ⊗≫
        (A.hom ≫ B.hom) ◁ B.counit.hom ▷ (d' ≫ C.inv) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ o ◁ C.unit.hom ⊗≫ (o ≫ C.hom) ◁ D.unit.hom ▷ C.inv ⊗≫ π.hom ▷ (d' ≫ C.inv) ⊗≫
        A.unit.hom ▷ (A.hom ≫ B.hom ≫ d' ≫ C.inv) ⊗≫
        A.hom ◁ (B.unit.hom ▷ (A.inv ≫ A.hom) ≫ (B.hom ≫ B.inv) ◁ A.counit.hom) ▷
          (B.hom ≫ d' ≫ C.inv) ⊗≫
        (A.hom ≫ B.hom) ◁ B.counit.hom ▷ (d' ≫ C.inv) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ o ◁ C.unit.hom ⊗≫ (o ≫ C.hom) ◁ D.unit.hom ▷ C.inv ⊗≫ π.hom ▷ (d' ≫ C.inv) ⊗≫
        (A.unit.hom ▷ A.hom ⊗≫ A.hom ◁ A.counit.hom) ▷ (B.hom ≫ d' ≫ C.inv) ⊗≫
        A.hom ◁ (B.unit.hom ▷ B.hom ⊗≫ B.hom ◁ B.counit.hom) ▷ (d' ≫ C.inv) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [tA, tB]; bicategory

variable {Q Q' S : M} (E : Q ≌ Q') {f₁ : P ⟶ Q} {g₁ : P₁ ⟶ Q'} {f₂ : P₂ ⟶ Q} {g₂ : P₃ ⟶ Q'}
  {m : Q ⟶ S} {o : P ⟶ P₂}
  (n₁ : BicatSquare A.hom E.hom f₁ g₁) (n₂ : BicatSquare C.hom E.hom f₂ g₂)

/-- An associativity cell, moved to the front through two bracketings. -/
theorem isNatural_assocAbsorb (hD : IsZigzag D.counit D.unit.symm)
    (Φ : f₁ ≫ m ≅ o ≫ f₂ ≫ m) (π : o ≫ C.hom ≫ d ≅ A.hom ≫ B.hom)
    (τ : (B.inv ≫ A.inv) ≫ o ≅ d' ≫ C.inv)
    (hτ : τ.hom ▷ (C.hom ≫ d) ⊗≫ d' ◁ C.counit.hom ▷ d ⊗≫ D.counit.hom =
      𝟙 _ ⊗≫ (B.inv ≫ A.inv) ◁ π.hom ⊗≫ B.inv ◁ A.counit.hom ▷ B.hom ⊗≫ B.counit.hom) :
    BicatSquare.IsNatural
      (BicatSquare.comp
        (n₁ ≪≫ whiskerLeftIso A.hom ((λ_ g₁).symm ≪≫ whiskerRightIso B.unit g₁ ≪≫ α_ _ _ _) ≪≫
          (α_ _ _ _).symm : BicatSquare (A.hom ≫ B.hom) E.hom f₁ (B.inv ≫ g₁))
        (BicatSquare.equivalenceSquare E m (𝟙 S)))
      (BicatSquare.comp (π ≪≫ (ρ_ _).symm : BicatSquare (A.hom ≫ B.hom) (C.hom ≫ d) o (𝟙 R))
        (BicatSquare.comp
          (n₂ ≪≫ whiskerLeftIso C.hom ((λ_ g₂).symm ≪≫ whiskerRightIso D.unit g₂ ≪≫ α_ _ _ _) ≪≫
            (α_ _ _ _).symm : BicatSquare (C.hom ≫ d) E.hom f₂ (d' ≫ g₂))
          (BicatSquare.equivalenceSquare E m (𝟙 S))))
      Φ.hom
      (𝟙 _ ⊗≫ B.inv ◁ (n₁.mate.hom ▷ m ⊗≫ A.inv ◁ Φ.hom) ▷ 𝟙 S ⊗≫ τ.hom ▷ ((f₂ ≫ m) ≫ 𝟙 S) ⊗≫
        d' ◁ n₂.mate.inv ▷ (m ≫ 𝟙 S) ⊗≫ 𝟙 _) := by
  have hc := bracketing_unit_comparison A B C D hD π τ hτ
  have h₁ := BicatSquare.isCompatible_paste_mate n₁
  have h₂ := BicatSquare.isCompatible_paste_mate n₂
  simp only [BicatSquare.IsCompatible] at h₁ h₂
  generalize n₁.mate = W₁ at h₁ ⊢
  generalize n₂.mate = W₂ at h₂ ⊢
  dsimp [BicatSquare.IsNatural, BicatSquare.equivalenceSquare, whiskerLeftIso,
    whiskerRightIso] at h₁ h₂ ⊢
  have h₁' : 𝟙 ((f₁ ≫ E.hom) ≫ E.inv) ⊗≫ n₁.hom ▷ E.inv ⊗≫ A.hom ◁ W₁.hom ⊗≫
      𝟙 ((A.hom ≫ A.inv) ≫ f₁) = 𝟙 _ ⊗≫ f₁ ◁ E.unit.inv ⊗≫ A.unit.hom ▷ f₁ := by
    rw [← cancel_mono (A.unit.inv ▷ f₁), ← cancel_mono (λ_ f₁).hom]
    calc _ = 𝟙 _ ⊗≫ (((α_ f₁ E.hom E.inv).inv ≫ n₁.hom ▷ E.inv ≫ (α_ A.hom g₁ E.inv).hom ≫
          A.hom ◁ W₁.hom ≫ (α_ A.hom A.inv f₁).inv) ≫ A.unit.inv ▷ f₁) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ f₁ ◁ E.unit.inv ⊗≫ (A.unit.hom ≫ A.unit.inv) ▷ f₁ ⊗≫ 𝟙 _ := by
        rw [← h₁, Iso.hom_inv_id]; bicategory
      _ = _ := by bicategory
  have h₂' : 𝟙 f₂ ⊗≫ C.unit.hom ▷ f₂ ⊗≫ C.hom ◁ W₂.inv =
      𝟙 f₂ ⊗≫ f₂ ◁ E.unit.hom ⊗≫ n₂.hom ▷ E.inv ⊗≫ 𝟙 (C.hom ≫ g₂ ≫ E.inv) := by
    rw [← cancel_mono (C.hom ◁ W₂.hom)]
    symm
    calc _ = 𝟙 _ ⊗≫ f₂ ◁ E.unit.hom ⊗≫
          ((α_ f₂ E.hom E.inv).inv ≫ n₂.hom ▷ E.inv ≫ (α_ C.hom g₂ E.inv).hom ≫
            C.hom ◁ W₂.hom ≫ (α_ C.hom C.inv f₂).inv) ≫
            (C.unit.inv ≫ C.unit.hom) ▷ f₂ ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id, id_whiskerRight]; bicategory
      _ = 𝟙 _ ⊗≫ f₂ ◁ E.unit.hom ⊗≫
          (((α_ f₂ E.hom E.inv).inv ≫ n₂.hom ▷ E.inv ≫ (α_ C.hom g₂ E.inv).hom ≫
            C.hom ◁ W₂.hom ≫ (α_ C.hom C.inv f₂).inv) ≫ C.unit.inv ▷ f₂) ≫
            C.unit.hom ▷ f₂ ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ f₂ ◁ (E.unit.hom ≫ E.unit.inv) ⊗≫ C.unit.hom ▷ f₂ ⊗≫ 𝟙 _ := by
        rw [← h₂]; bicategory
      _ = 𝟙 _ ⊗≫ C.unit.hom ▷ f₂ ⊗≫ C.hom ◁ (W₂.inv ≫ W₂.hom) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, Iso.inv_hom_id]; bicategory
      _ = _ := by bicategory
  symm
  calc _ = 𝟙 _ ⊗≫ f₁ ◁ E.unit.hom ▷ m ⊗≫ n₁.hom ▷ (E.inv ≫ m) ⊗≫
        A.hom ◁ (B.unit.hom ▷ (g₁ ≫ E.inv ≫ m) ≫ (B.hom ≫ B.inv) ◁
          (𝟙 (g₁ ≫ E.inv ≫ m) ⊗≫ W₁.hom ▷ m ⊗≫ A.inv ◁ Φ.hom)) ⊗≫
        (A.hom ≫ B.hom) ◁ τ.hom ▷ (f₂ ≫ m) ⊗≫
        (A.hom ≫ B.hom ≫ d') ◁ W₂.inv ▷ m ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ f₁ ◁ E.unit.hom ▷ m ⊗≫
        (𝟙 ((f₁ ≫ E.hom) ≫ E.inv) ⊗≫ n₁.hom ▷ E.inv ⊗≫ A.hom ◁ W₁.hom ⊗≫
          𝟙 ((A.hom ≫ A.inv) ≫ f₁)) ▷ m ⊗≫
        A.hom ◁ (A.inv ◁ Φ.hom ⊗≫ B.unit.hom ▷ (A.inv ≫ o ≫ f₂ ≫ m)) ⊗≫
        (A.hom ≫ B.hom) ◁ τ.hom ▷ (f₂ ≫ m) ⊗≫
        (A.hom ≫ B.hom ≫ d') ◁ W₂.inv ▷ m ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ f₁ ◁ (E.unit.hom ≫ E.unit.inv) ▷ m ⊗≫
        (A.unit.hom ▷ (f₁ ≫ m) ≫ (A.hom ≫ A.inv) ◁ Φ.hom) ⊗≫
        A.hom ◁ B.unit.hom ▷ (A.inv ≫ o ≫ f₂ ≫ m) ⊗≫
        (A.hom ≫ B.hom) ◁ τ.hom ▷ (f₂ ≫ m) ⊗≫
        (A.hom ≫ B.hom ≫ d') ◁ W₂.inv ▷ m ⊗≫ 𝟙 _ := by
      rw [h₁']; bicategory
    _ = 𝟙 _ ⊗≫ Φ.hom ⊗≫
        (𝟙 o ⊗≫ A.unit.hom ▷ o ⊗≫ A.hom ◁ B.unit.hom ▷ (A.inv ≫ o) ⊗≫
          (A.hom ≫ B.hom) ◁ τ.hom) ▷ (f₂ ≫ m) ⊗≫
        (A.hom ≫ B.hom ≫ d') ◁ W₂.inv ▷ m ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, ← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ Φ.hom ⊗≫ o ◁ C.unit.hom ▷ (f₂ ≫ m) ⊗≫
        (o ≫ C.hom) ◁ D.unit.hom ▷ (C.inv ≫ f₂ ≫ m) ⊗≫
        (π.hom ▷ (d' ≫ C.inv ≫ f₂ ≫ m) ≫
          (A.hom ≫ B.hom) ◁ d' ◁ (𝟙 (C.inv ≫ f₂ ≫ m) ⊗≫ W₂.inv ▷ m)) ⊗≫
        𝟙 _ := by
      rw [hc]; bicategory
    _ = 𝟙 _ ⊗≫ Φ.hom ⊗≫ o ◁ C.unit.hom ▷ (f₂ ≫ m) ⊗≫
        o ◁ C.hom ◁ (D.unit.hom ▷ (C.inv ≫ f₂ ≫ m) ≫
          (d ≫ d') ◁ (𝟙 (C.inv ≫ f₂ ≫ m) ⊗≫ W₂.inv ▷ m)) ⊗≫
        π.hom ▷ (d' ≫ g₂ ≫ E.inv ≫ m) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ Φ.hom ⊗≫ o ◁ (𝟙 f₂ ⊗≫ C.unit.hom ▷ f₂ ⊗≫ C.hom ◁ W₂.inv) ▷ m ⊗≫
        (o ≫ C.hom) ◁ D.unit.hom ▷ (g₂ ≫ E.inv ≫ m) ⊗≫
        π.hom ▷ (d' ≫ g₂ ≫ E.inv ≫ m) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [h₂']; bicategory

/-- A comparison of inverse bracketings, from one lying over a comparison of bracketings. -/
theorem bracketingInv_comparison {o' : P₂ ⟶ P} (κ : o' ≫ o ≅ 𝟙 P₂)
    (π : o ≫ C.hom ≫ d ≅ A.hom ≫ B.hom) (G : d' ≫ C.inv ≫ o' ≅ B.inv ≫ A.inv)
    (hG : G.hom ▷ (o ≫ C.hom ≫ d) ⊗≫ (B.inv ≫ A.inv) ◁ π.hom ⊗≫
        B.inv ◁ A.counit.hom ▷ B.hom ⊗≫ B.counit.hom =
      𝟙 _ ⊗≫ (d' ≫ C.inv) ◁ κ.hom ▷ (C.hom ≫ d) ⊗≫ d' ◁ C.counit.hom ▷ d ⊗≫ D.counit.hom) :
    (whiskerRightIso G.symm o ≪≫ (Iso.refl _ ≪⊗≫ whiskerLeftIso (d' ≫ C.inv) κ ≪⊗≫
        Iso.refl (d' ≫ C.inv))).hom ▷ (C.hom ≫ d) ⊗≫ d' ◁ C.counit.hom ▷ d ⊗≫ D.counit.hom =
      𝟙 _ ⊗≫ (B.inv ≫ A.inv) ◁ π.hom ⊗≫ B.inv ◁ A.counit.hom ▷ B.hom ⊗≫ B.counit.hom := by
  dsimp [bicategoricalIsoComp, bicategoricalIso, whiskerLeftIso, whiskerRightIso]
  calc _ = 𝟙 _ ⊗≫ G.inv ▷ (o ≫ C.hom ≫ d) ⊗≫
        (𝟙 ((d' ≫ C.inv ≫ o') ≫ o ≫ C.hom ≫ d) ⊗≫ (d' ≫ C.inv) ◁ κ.hom ▷ (C.hom ≫ d) ⊗≫
          d' ◁ C.counit.hom ▷ d ⊗≫ D.counit.hom) := by bicategory
    _ = 𝟙 _ ⊗≫ (G.inv ≫ G.hom) ▷ (o ≫ C.hom ≫ d) ⊗≫ (B.inv ≫ A.inv) ◁ π.hom ⊗≫
        B.inv ◁ A.counit.hom ▷ B.hom ⊗≫ B.counit.hom := by
      rw [← hG]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The inverse of a comparison of bracketings lies over it. -/
theorem bracketingInv_comparison_isoInv {o' : P₂ ⟶ P} (K : WeakInverse o o')
    (π : o ≫ C.hom ≫ d ≅ A.hom ≫ B.hom) :
    (whiskerRightIso
        (WeakInverse.isoInv (K.comp₃ (.ofEquivalence C) D)
          ((WeakInverse.ofEquivalence A).comp (.ofEquivalence B)) π).symm o ≪≫
      (Iso.refl _ ≪⊗≫ whiskerLeftIso (d' ≫ C.inv) K.counit ≪⊗≫
        Iso.refl (d' ≫ C.inv))).hom ▷ (C.hom ≫ d) ⊗≫ d' ◁ C.counit.hom ▷ d ⊗≫ D.counit.hom =
      𝟙 _ ⊗≫ (B.inv ≫ A.inv) ◁ π.hom ⊗≫ B.inv ◁ A.counit.hom ▷ B.hom ⊗≫ B.counit.hom := by
  refine bracketingInv_comparison A B C D K.counit π _ ?_
  have h := Canon.BicatOver.isOver_isoInv (K.comp₃ (.ofEquivalence C) D)
    ((WeakInverse.ofEquivalence A).comp (.ofEquivalence B)) π
    (Canon.isZigzag_comp (Canon.isZigzag_equivalence _) (Canon.isZigzag_equivalence _))
  simp only [Canon.BicatOver.IsOver] at h
  generalize WeakInverse.isoInv _ _ π = G at h ⊢
  dsimp [whiskerLeftIso, whiskerRightIso] at h ⊢
  refine Eq.trans ?_ (Eq.trans h ?_)
  · bicategory
  · bicategory

open Canon.SymmetricMonoidalBicategoryData in
/-- The associativity of the multiplication at the head, behind the bracketings. -/
theorem isNatural_pantsAssoc {B : Type*} [Bicategory B] [Canon.SymmetricMonoidalBicategory B]
    {a : B} {μ : tensorObj a a ⟶ a}
    (α : tensorHom μ (𝟙 a) ≫ μ ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) μ ≫ μ) (c : B) :
    BicatSquare.IsNatural
      (BicatSquare.comp
        (associatorNatFirst μ a c ≪≫ whiskerLeftIso (associator (tensorObj a a) a c).hom
            ((λ_ _).symm ≪≫ whiskerRightIso (associator a a (tensorObj a c)).unit _ ≪≫
              α_ _ _ _) ≪≫ (α_ _ _ _).symm :
          BicatSquare ((associator (tensorObj a a) a c).hom ≫ (associator a a (tensorObj a c)).hom)
            (associator a a c).hom (tensorHom (tensorHom μ (𝟙 a)) (𝟙 c))
            ((associator a a (tensorObj a c)).inv ≫ tensorHom μ (𝟙 (tensorObj a c))))
        (BicatSquare.equivalenceSquare (associator a a c) (tensorHom μ (𝟙 c))
          (𝟙 (tensorObj a c))))
      (BicatSquare.comp
        (pentagonator a a a c ≪≫ (ρ_ _).symm :
          BicatSquare ((associator (tensorObj a a) a c).hom ≫ (associator a a (tensorObj a c)).hom)
            ((associator a (tensorObj a a) c).hom ≫ tensorHom (𝟙 a) (associator a a c).hom)
            (tensorHom (associator a a a).hom (𝟙 c)) (𝟙 _))
        (BicatSquare.comp
          (associatorNatSecond a μ c ≪≫ whiskerLeftIso (associator a (tensorObj a a) c).hom
              ((λ_ _).symm ≪≫ whiskerRightIso
                (WeakInverse.tensorLeft a (.ofEquivalence (associator a a c))).unit _ ≪≫
                α_ _ _ _) ≪≫ (α_ _ _ _).symm :
            BicatSquare ((associator a (tensorObj a a) c).hom ≫
                tensorHom (𝟙 a) (associator a a c).hom)
              (associator a a c).hom (tensorHom (tensorHom (𝟙 a) μ) (𝟙 c))
              (tensorHom (𝟙 a) (associator a a c).inv ≫ tensorHom (𝟙 a) (tensorHom μ (𝟙 c))))
          (BicatSquare.equivalenceSquare (associator a a c) (tensorHom μ (𝟙 c))
            (𝟙 (tensorObj a c)))))
      (compTensorRight _ μ c ≪≫ tensorIso α (Iso.refl _) ≪≫
        (comp₃TensorRight _ _ μ c).symm).hom
      (𝟙 _ ⊗≫ ((Forest.pantsAssoc α c).inv ≫
        (compTensorLeft a (associator a a c).inv (tensorHom μ (𝟙 c))).inv ▷
          Forest.pantsHead μ c) ▷ 𝟙 (tensorObj a c) ⊗≫ 𝟙 _) := by
  rw [Forest.pantsAssoc, associatorInvNatFirst_eq_mate]
  generalize compTensorRight (tensorHom μ (𝟙 a)) μ c ≪≫ tensorIso α (Iso.refl (𝟙 c)) ≪≫
    (comp₃TensorRight _ _ μ c).symm = Φ
  generalize compTensorLeft a (associator a a c).inv (tensorHom μ (𝟙 c)) = L
  convert isNatural_assocAbsorb (associator (tensorObj a a) a c) (associator a a (tensorObj a c))
    (associator a (tensorObj a a) c) (WeakInverse.tensorLeft a (.ofEquivalence (associator a a c)))
    (associator a a c) (associatorNatFirst μ a c) (associatorNatSecond a μ c)
    (isZigzag_tensorLeft_inv a _) Φ (pentagonator a a a c) _
    (bracketingInv_comparison_isoInv _ _ _ _
      ((WeakInverse.ofEquivalence (associator a a a)).tensorRight c)
      (pentagonator a a a c)) using 1
  delta pentagonatorInv
  generalize WeakInverse.isoInv
    (((WeakInverse.ofEquivalence (associator a a a)).tensorRight c).comp₃
      (.ofEquivalence (associator a (tensorObj a a) c))
      (WeakInverse.tensorLeft a (.ofEquivalence (associator a a c))))
    ((WeakInverse.ofEquivalence (associator (tensorObj a a) a c)).comp
      (.ofEquivalence (associator a a (tensorObj a c)))) (pentagonator a a a c) = G
  generalize ((WeakInverse.ofEquivalence (associator a a a)).tensorRight c).counit = κ
  dsimp only [associatorInvNatSecond, associatorNatSecond, associatorInvNat]
  generalize BicatSquare.mate (associatorNatFirst μ a c) = W₁
  generalize BicatSquare.mate (associatorNat (𝟙 a) μ (𝟙 c)) = W₂
  dsimp [bicategoricalIsoComp, bicategoricalIso, whiskerLeftIso, whiskerRightIso, Forest.pantsHead]
  calc _ = 𝟙 _ ⊗≫ (associator a a (tensorObj a c)).inv ◁
          (W₁.hom ▷ tensorHom μ (𝟙 c) ⊗≫
            (associator (tensorObj a a) a c).inv ◁ Φ.hom) ▷ 𝟙 (tensorObj a c) ⊗≫
        G.inv ▷ (tensorHom (associator a a a).hom (𝟙 c) ≫
          (tensorHom (tensorHom (𝟙 a) μ) (𝟙 c) ≫ tensorHom μ (𝟙 c)) ≫ 𝟙 (tensorObj a c)) ⊗≫
        (tensorHom (𝟙 a) (associator a a c).inv ≫ (associator a (tensorObj a a) c).inv) ◁ κ.hom ▷
          ((tensorHom (tensorHom (𝟙 a) μ) (𝟙 c) ≫ tensorHom μ (𝟙 c)) ≫ 𝟙 (tensorObj a c)) ⊗≫
        tensorHom (𝟙 a) (associator a a c).inv ◁ W₂.inv ▷
          (tensorHom μ (𝟙 c) ≫ 𝟙 (tensorObj a c)) ⊗≫
        (L.hom ≫ L.inv) ▷ ((associator a a c).inv ≫ tensorHom μ (𝟙 c)) ▷ 𝟙 (tensorObj a c) ⊗≫
        𝟙 _ := by bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

end BordismPresentation.Push
