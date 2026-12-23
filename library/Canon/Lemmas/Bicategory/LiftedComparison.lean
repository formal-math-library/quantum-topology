/-
The equation of a comparison with a composite, read between pasted squares.
-/
import Canon.Lemmas.Bicategory.SquareCalculus

/-!
# A comparison with a composite between pasted squares

The equation that a transformation into a composite of two homomorphisms puts on their cells,
read as commuting legs of the squares pasted from the comparisons.

* `CategoryTheory.Bicategory.legsComm_composite_step`,
  `CategoryTheory.Bicategory.legsComm_composite_unit`: the two equations.
* `CategoryTheory.Bicategory.legsComm_composite_natural`: the naturality.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- The equation at two objects. -/
theorem legsComm_composite_step {O O' R₀ R₀' R₃ R₃' Q Q' Q₁ Q₁' W V₀ V₁ V₂ : B} {χab : O ⟶ R₀}
    {Sα : R₀ ⟶ R₃} {P₀ : R₀ ⟶ R₀'} {P₃ : R₃ ⟶ R₃'} {fα : R₀' ⟶ R₃'} {px : O ⟶ O'}
    {χ₀ : O' ⟶ V₀} {fχ : V₀ ⟶ R₀'} {α : O ⟶ Q} {s₁ : Q ⟶ Q₁} {χa : Q₁ ⟶ R₃} {P₁ : Q₁ ⟶ Q₁'}
    {χ₁ : Q₁' ⟶ V₁} {fa : V₁ ⟶ R₃'} {x : Q ⟶ Q'} {y : Q' ⟶ W} {w : W ⟶ Q₁'} {z : Q' ⟶ Q₁'}
    {xy : Q ⟶ W} {χ₂ : W ⟶ V₂} {f₁ : V₂ ⟶ V₁} {α' : O' ⟶ Q'} {fαS : V₀ ⟶ V₂}
    (nα : Sα ≫ P₃ ≅ P₀ ≫ fα) (cab : χab ≫ P₀ ≅ px ≫ χ₀ ≫ fχ)
    (ca : χa ≫ P₃ ≅ P₁ ≫ χ₁ ≫ fa) (K : s₁ ≫ P₁ ≅ x ≫ z) (mq : y ≫ w ≅ z) (mpy : xy ≅ x ≫ y)
    (K₀ : s₁ ≫ P₁ ≅ xy ≫ w) (hK : K.hom = K₀.hom ≫ mpy.hom ▷ w ≫ (α_ x y w).hom ≫ x ◁ mq.hom)
    (χN : w ≫ χ₁ ≅ χ₂ ≫ f₁) (N : α ≫ x ≅ px ≫ α') (ωF : χ₀ ≫ fαS ≅ α' ≫ y ≫ χ₂)
    (ωS : χab ≫ Sα ≅ α ≫ s₁ ≫ χa) (t : fχ ≫ fα ≅ fαS ≫ f₁ ≫ fa)
    (h : χab ◁ nα.inv ⊗≫ ωS.hom ▷ P₃ ⊗≫ (α ≫ s₁) ◁ ca.hom ⊗≫ α ◁ K.hom ▷ (χ₁ ≫ fa) =
      𝟙 _ ⊗≫ cab.hom ▷ fα ⊗≫ px ◁ (α_ χ₀ fχ fα ≪≫ whiskerLeftIso χ₀ t ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso ωF (f₁ ≫ fa) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso α' (α_ _ _ _ ≪≫ whiskerLeftIso y ((α_ _ _ _).symm ≪≫
          whiskerRightIso χN.symm fa ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso mq (χ₁ ≫ fa))).hom ⊗≫ N.inv ▷ (z ≫ χ₁ ≫ fa) ⊗≫ 𝟙 _) :
    LegsComm (sqVPaste (cab ≪≫ (α_ px χ₀ fχ).symm) nα)
      (sqVPaste (pasteNat N ωF.symm)
        (sqVPaste
          (conjSquare (pasteNat K₀ χN) (whiskerRightIso mpy χ₂ ≪≫ α_ x y χ₂) (Iso.refl _))
          (ca ≪≫ (α_ P₁ χ₁ fa).symm)))
      ωS.hom t.hom := by
  simp only [hK, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at h
  simp only [LegsComm, sqVPaste, conjSquare, pasteNat, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_inv, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ χab ◁ (nα.hom ≫ nα.inv) ⊗≫ ωS.hom ▷ P₃ ⊗≫ (α ≫ s₁) ◁ ca.hom ⊗≫
          α ◁ K₀.hom ▷ (χ₁ ≫ fa) ⊗≫ α ◁ mpy.hom ▷ (w ≫ χ₁ ≫ fa) ⊗≫
          (α ≫ x) ◁ y ◁ χN.hom ▷ fa ⊗≫ (N.hom ▷ (y ≫ χ₂) ⊗≫ px ◁ ωF.inv) ▷ (f₁ ≫ fa) ⊗≫
          𝟙 _ := by
      simp only [Iso.hom_inv_id]
      calc
        _ = 𝟙 _ ⊗≫ ωS.hom ▷ P₃ ⊗≫ (α ≫ s₁) ◁ ca.hom ⊗≫ α ◁ K₀.hom ▷ (χ₁ ≫ fa) ⊗≫
              α ◁ (xy ◁ (χN.hom ▷ fa) ≫ (α_ _ _ _).inv) ⊗≫
              α ◁ mpy.hom ▷ χ₂ ▷ (f₁ ≫ fa) ⊗≫
              (N.hom ▷ (y ≫ χ₂) ⊗≫ px ◁ ωF.inv) ▷ (f₁ ≫ fa) ⊗≫ 𝟙 _ := by bicategory
        _ = 𝟙 _ ⊗≫ ωS.hom ▷ P₃ ⊗≫ (α ≫ s₁) ◁ ca.hom ⊗≫ α ◁ K₀.hom ▷ (χ₁ ≫ fa) ⊗≫
              α ◁ (xy ◁ (χN.hom ▷ fa) ≫ mpy.hom ▷ ((χ₂ ≫ f₁) ≫ fa)) ⊗≫
              (N.hom ▷ (y ≫ χ₂) ⊗≫ px ◁ ωF.inv) ▷ (f₁ ≫ fa) ⊗≫ 𝟙 _ := by bicategory
        _ = _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ χab ◁ nα.hom ⊗≫ (χab ◁ nα.inv ⊗≫ ωS.hom ▷ P₃ ⊗≫ (α ≫ s₁) ◁ ca.hom ⊗≫
          α ◁ (K₀.hom ≫ mpy.hom ▷ w ≫ (α_ x y w).hom ≫ x ◁ mq.hom) ▷ (χ₁ ≫ fa)) ⊗≫
          (α ≫ x) ◁ mq.inv ▷ (χ₁ ≫ fa) ⊗≫
          (α ≫ x) ◁ y ◁ χN.hom ▷ fa ⊗≫ (N.hom ▷ (y ≫ χ₂) ⊗≫ px ◁ ωF.inv) ▷ (f₁ ≫ fa) ⊗≫
          𝟙 _ := by
      calc
        _ = 𝟙 _ ⊗≫ χab ◁ (nα.hom ≫ nα.inv) ⊗≫ ωS.hom ▷ P₃ ⊗≫ (α ≫ s₁) ◁ ca.hom ⊗≫
              α ◁ K₀.hom ▷ (χ₁ ≫ fa) ⊗≫ α ◁ mpy.hom ▷ (w ≫ χ₁ ≫ fa) ⊗≫
              (α ≫ x) ◁ (mq.hom ≫ mq.inv) ▷ (χ₁ ≫ fa) ⊗≫
              (α ≫ x) ◁ y ◁ χN.hom ▷ fa ⊗≫ (N.hom ▷ (y ≫ χ₂) ⊗≫ px ◁ ωF.inv) ▷ (f₁ ≫ fa) ⊗≫
              𝟙 _ := by rw [mq.hom_inv_id]; bicategory
        _ = _ := by bicategory
    _ = 𝟙 _ ⊗≫ χab ◁ nα.hom ⊗≫ cab.hom ▷ fα ⊗≫ (px ≫ χ₀) ◁ t.hom ⊗≫
          px ◁ ωF.hom ▷ (f₁ ≫ fa) ⊗≫ (px ≫ α') ◁ y ◁ χN.inv ▷ fa ⊗≫
          (((px ≫ α') ◁ mq.hom ▷ (χ₁ ≫ fa)) ≫ N.inv ▷ (z ≫ χ₁ ≫ fa)) ⊗≫
          (α ≫ x) ◁ mq.inv ▷ (χ₁ ≫ fa) ⊗≫
          (α ≫ x) ◁ y ◁ χN.hom ▷ fa ⊗≫ (N.hom ▷ (y ≫ χ₂) ⊗≫ px ◁ ωF.inv) ▷ (f₁ ≫ fa) ⊗≫
          𝟙 _ := by rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ χab ◁ nα.hom ⊗≫ cab.hom ▷ fα ⊗≫ (px ≫ χ₀) ◁ t.hom ⊗≫
          px ◁ ωF.hom ▷ (f₁ ≫ fa) ⊗≫
          ((px ≫ α') ◁ (y ◁ χN.inv ▷ fa) ≫ N.inv ▷ (y ≫ (w ≫ χ₁) ≫ fa)) ⊗≫
          (α ≫ x) ◁ (mq.hom ≫ mq.inv) ▷ (χ₁ ≫ fa) ⊗≫
          (α ≫ x) ◁ y ◁ χN.hom ▷ fa ⊗≫ (N.hom ▷ (y ≫ χ₂) ⊗≫ px ◁ ωF.inv) ▷ (f₁ ≫ fa) ⊗≫
          𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ χab ◁ nα.hom ⊗≫ cab.hom ▷ fα ⊗≫ (px ≫ χ₀) ◁ t.hom ⊗≫
          px ◁ ωF.hom ▷ (f₁ ≫ fa) ⊗≫ N.inv ▷ (y ≫ (χ₂ ≫ f₁) ≫ fa) ⊗≫
          (α ≫ x) ◁ y ◁ (χN.inv ≫ χN.hom) ▷ fa ⊗≫
          (N.hom ▷ (y ≫ χ₂) ⊗≫ px ◁ ωF.inv) ▷ (f₁ ≫ fa) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ χab ◁ nα.hom ⊗≫ cab.hom ▷ fα ⊗≫ (px ≫ χ₀) ◁ t.hom ⊗≫
          px ◁ ωF.hom ▷ (f₁ ≫ fa) ⊗≫ (N.inv ≫ N.hom) ▷ (y ≫ χ₂ ≫ f₁ ≫ fa) ⊗≫
          px ◁ ωF.inv ▷ (f₁ ≫ fa) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ χab ◁ nα.hom ⊗≫ cab.hom ▷ fα ⊗≫ (px ≫ χ₀) ◁ t.hom ⊗≫
          px ◁ (ωF.hom ≫ ωF.inv) ▷ (f₁ ≫ fa) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The equation at one object. -/
theorem legsComm_composite_unit {O O' R₀ R₀' R₃ R₃' V₀ : B} {χI : O ⟶ R₀} {Sη : R₀ ⟶ R₃}
    {η : O ⟶ R₃} {P₀ : R₀ ⟶ R₀'} {P₃ : R₃ ⟶ R₃'} {fη : R₀' ⟶ R₃'} {px : O ⟶ O'}
    {η' : O' ⟶ R₃'} {χ₀ : O' ⟶ V₀} {fχ : V₀ ⟶ R₀'} {fη₀ : V₀ ⟶ R₃'} (γS : η ≅ χI ≫ Sη)
    (nη : Sη ≫ P₃ ≅ P₀ ≫ fη) (cI : χI ≫ P₀ ≅ px ≫ χ₀ ≫ fχ) (N : px ≫ η' ≅ η ≫ P₃)
    (γF : η' ≅ χ₀ ≫ fη₀) (t : fη₀ ≅ fχ ≫ fη)
    (h : γS.hom ▷ P₃ ⊗≫ χI ◁ nη.hom ⊗≫ cI.hom ▷ fη =
      N.inv ⊗≫ px ◁ (γF ≪≫ whiskerLeftIso χ₀ t ≪≫ (α_ χ₀ fχ fη).symm).hom ⊗≫ 𝟙 _) :
    LegsComm (N.symm ≪≫ whiskerLeftIso px γF ≪≫ (α_ px χ₀ fη₀).symm)
      (sqVPaste (cI ≪≫ (α_ px χ₀ fχ).symm) nη) γS.hom t.hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom] at h
  simp only [LegsComm, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (γS.hom ▷ P₃ ⊗≫ χI ◁ nη.hom ⊗≫ cI.hom ▷ fη) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [h]; bicategory

/-- The naturality. -/
theorem legsComm_composite_natural {a b a₁ b₁ R R' R₁ R₁' V V' : B} {g : a ⟶ b} {χ : a ⟶ R}
    {χ' : b ⟶ R'} {fx : R ⟶ R'} {P : R ⟶ R₁} {P' : R' ⟶ R₁'} {fR : R₁ ⟶ R₁'} {pa : a ⟶ a₁}
    {pb : b ⟶ b₁} {g₁ : a₁ ⟶ b₁} {χ₀ : a₁ ⟶ V} {χ₀' : b₁ ⟶ V'} {fg : V ⟶ V'} {fχ : V ⟶ R₁}
    {fχ' : V' ⟶ R₁'} (Nχ : g ≫ χ' ≅ χ ≫ fx) (Np : fx ≫ P' ≅ P ≫ fR) (A : g ≫ pb ≅ pa ≫ g₁)
    (M₀ : g₁ ≫ χ₀' ≅ χ₀ ≫ fg) (Mχ : fg ≫ fχ' ≅ fχ ≫ fR) (c : χ ≫ P ≅ pa ≫ χ₀ ≫ fχ)
    (c' : χ' ≫ P' ≅ pb ≫ χ₀' ≫ fχ')
    (h : g ◁ c'.hom ≫ (pasteNat A (pasteNat M₀ Mχ)).hom =
      (pasteNat Nχ Np).hom ≫ c.hom ▷ fR) :
    LegsComm (sqVPaste (pasteNat A M₀) (c' ≪≫ (α_ pb χ₀' fχ').symm))
      (sqVPaste (c ≪≫ (α_ pa χ₀ fχ).symm) Np) Nχ.hom Mχ.hom := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at h
  simp only [LegsComm, sqVPaste, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (((α_ g χ' P').inv ≫ Nχ.hom ▷ P' ≫ (α_ χ fx P').hom ≫ χ ◁ Np.hom ≫
          (α_ χ P fR).inv) ≫ c.hom ▷ fR) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← h]; bicategory

end CategoryTheory.Bicategory
