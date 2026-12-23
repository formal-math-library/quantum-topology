/-
States with two components read through the pairs of each.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Transpose.Head

/-!
# States with two components

The value of a state with two components in front of the rest is read by moving the pairs of the
rest past both caps and scanning the two components.  A transposition pushed keeps the rest as it
is, so what remains of it is at the heads of the two components.

## Main definitions

* `Push.headRegroup`: the pairs of the rest moved past two caps.
* `Push.pushHeads`, `Push.splitHeads`, `Push.passHeads`: the cells which remain at the heads.
* `Push.readHeads`: the value of a state read through them.

## Main results

* `Push.pushed_regroup`, `Push.split_states`, `Push.transposed_value`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.BicatSquare

noncomputable section

namespace BordismPresentation.Push

section Cells

variable {B : Type*} [Bicategory B] {Z₀ Z₁ Q Q₁ Q₂ : B} {A : Z₀ ⟶ Q} {U : Q ⟶ Q₁}
  {U' : Q₁ ⟶ Q₂} {K' : Q₂ ⟶ Q₁} {K : Q₁ ⟶ Q} {d : Q ⟶ Z₁}
  {L L' X X' P₂ : Q₂ ⟶ Q₂} {P : Q ⟶ Q}

variable (A U U' d) in
/-- The pairs of the rest moved past two caps. -/
abbrev headRegroup (κ : L ≅ X ≫ P₂) (C : BicatSquare P₂ P (K' ≫ K) (K' ≫ K)) :
    ((A ≫ U) ≫ U') ≫ L ≫ K' ≫ K ≫ d ⟶ A ≫ (U ≫ U' ≫ X ≫ K' ≫ K) ≫ P ≫ d :=
  𝟙 _ ⊗≫ ((A ≫ U) ≫ U') ◁ κ.hom ▷ (K' ≫ K ≫ d) ⊗≫ A ◁ U ◁ U' ◁ X ◁ C.inv ▷ d ⊗≫ 𝟙 _

/-- A transposition pushed at the heads of the two slots. -/
abbrev pushHeads {T : Q₂ ⟶ Q₂} (τX : BicatSquare X X' T T) (e : K' ≫ K ≅ T ≫ K' ≫ K)
    (ψ : U ≫ U' ≫ T ≅ U ≫ U') : U ≫ U' ≫ X ≫ K' ≫ K ⟶ U ≫ U' ≫ X' ≫ K' ≫ K :=
  𝟙 _ ⊗≫ U ◁ U' ◁ X ◁ e.hom ⊗≫ U ◁ U' ◁ τX.inv ▷ (K' ≫ K) ⊗≫ ψ.hom ▷ (X' ≫ K' ≫ K) ⊗≫ 𝟙 _

/-- Two components split off at the heads of their slots. -/
abbrev splitHeads {La Lb : Q₁ ⟶ Q₁} {La' Mb : Q₂ ⟶ Q₂} (kb : BicatSquare Mb Lb K' K')
    (sU : BicatSquare (U ≫ La ≫ K) (U' ≫ La' ≫ K') U U) :
    U ≫ U' ≫ (La' ≫ Mb) ≫ K' ≫ K ⟶ (U ≫ La ≫ K) ≫ U ≫ Lb ≫ K :=
  𝟙 _ ⊗≫ U ◁ U' ◁ La' ◁ kb.inv ▷ K ⊗≫ sU.hom ▷ (Lb ≫ K) ⊗≫ 𝟙 _

/-- Pairs passed at the heads before a cell there. -/
abbrev passHeads {X₁ X₂ : Q₂ ⟶ Q₂} {E : Q ⟶ Q} (σ : X₁ ≅ X₂)
    (hd : U ≫ U' ≫ X₂ ≫ K' ≫ K ⟶ E) : U ≫ U' ≫ X₁ ≫ K' ≫ K ⟶ E :=
  𝟙 _ ⊗≫ U ◁ U' ◁ σ.hom ▷ (K' ≫ K) ⊗≫ hd

/-- The value of a state with two components read through a cell at their heads. -/
abbrev readHeads {E : Q ⟶ Q} {S₁ S₂ : Z₀ ⟶ Z₀} {F : Z₀ ⟶ Z₁} (κ : L ≅ X ≫ P₂)
    (C : BicatSquare P₂ P (K' ≫ K) (K' ≫ K)) (hd : U ≫ U' ≫ X ≫ K' ≫ K ⟶ E)
    (ts : A ≫ E ⟶ (S₁ ≫ S₂) ≫ A) (M₀ : A ≫ P ≫ d ⟶ F) :
    ((A ≫ U) ≫ U') ≫ L ≫ K' ≫ K ≫ d ⟶ S₁ ≫ S₂ ≫ F :=
  headRegroup A U U' d κ C ⊗≫ A ◁ hd ▷ (P ≫ d) ⊗≫ ts ▷ (P ≫ d) ⊗≫ S₁ ◁ S₂ ◁ M₀

/-- A transposition pushed keeps the pairs of the rest and pushes those in front at the heads. -/
theorem pushed_regroup {T : Q₂ ⟶ Q₂} (n : BicatSquare L L' T T) (τX : BicatSquare X X' T T)
    (τP : BicatSquare P₂ P₂ T T) (κ : L ≅ X ≫ P₂) (κ' : L' ≅ X' ≫ P₂)
    (hn : IsCompatible n (BicatSquare.paste τX τP) κ κ')
    (C : BicatSquare P₂ P (K' ≫ K) (K' ≫ K)) (e : K' ≫ K ≅ T ≫ K' ≫ K)
    (hP : IsNatural C (BicatSquare.comp τP C) e.hom e.hom) (ψ : U ≫ U' ≫ T ≅ U ≫ U') :
    (((A ≫ U) ≫ U') ◁
        (L ◁ ((α_ K' K d).symm ≪≫ whiskerRightIso e d ≪≫ α_ _ _ _ ≪≫
              whiskerLeftIso T (α_ _ _ _)).hom ≫
          (α_ _ _ _).inv ≫ n.inv ▷ (K' ≫ K ≫ d) ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫
          (α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso A ψ ≪≫ (α_ _ _ _).symm).hom ▷
            (L' ≫ K' ≫ K ≫ d)) ≫ headRegroup A U U' d κ' C =
      headRegroup A U U' d κ C ⊗≫ A ◁ pushHeads τX e ψ ▷ (P ≫ d) ⊗≫ 𝟙 _ := by
  have hn' : n.inv ≫ T ◁ κ'.hom = κ.hom ▷ T ≫ (BicatSquare.paste τX τP).inv := by
    simp only [IsCompatible] at hn
    rw [Iso.inv_comp_eq, ← reassoc_of% hn, Iso.hom_inv_id, Category.comp_id]
  have hP' : P₂ ◁ e.hom ≫ (BicatSquare.comp τP C).inv = C.inv ≫ e.hom ▷ P := by
    simp only [IsNatural] at hP
    rw [Iso.eq_inv_comp, ← reassoc_of% hP, Iso.hom_inv_id, Category.comp_id]
  let g : L' ≫ K' ≫ K ≫ d ⟶ X' ≫ K' ≫ K ≫ P ≫ d :=
    κ'.hom ▷ (K' ≫ K ≫ d) ⊗≫ X' ◁ C.inv ▷ d ⊗≫ 𝟙 _
  calc
    _ = 𝟙 _ ⊗≫ A ◁ U ◁ U' ◁ L ◁ e.hom ▷ d ⊗≫ A ◁ U ◁ U' ◁ n.inv ▷ (K' ≫ K ≫ d) ⊗≫
          A ◁ (ψ.hom ▷ (L' ≫ K' ≫ K ≫ d) ≫ (U ≫ U') ◁ g) ⊗≫ 𝟙 _ := by
      dsimp [g, whiskerLeftIso, whiskerRightIso]
      bicategory
    _ = 𝟙 _ ⊗≫ A ◁ U ◁ U' ◁ L ◁ e.hom ▷ d ⊗≫
          A ◁ U ◁ U' ◁ (n.inv ≫ T ◁ κ'.hom) ▷ (K' ≫ K ≫ d) ⊗≫
          A ◁ U ◁ U' ◁ T ◁ X' ◁ C.inv ▷ d ⊗≫ A ◁ ψ.hom ▷ (X' ≫ K' ≫ K ≫ P ≫ d) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      dsimp [g]
      bicategory
    _ = 𝟙 _ ⊗≫ A ◁ U ◁ U' ◁ (L ◁ e.hom ≫ κ.hom ▷ (T ≫ K' ≫ K)) ▷ d ⊗≫
          A ◁ U ◁ U' ◁ X ◁ τP.inv ▷ (K' ≫ K ≫ d) ⊗≫
          A ◁ U ◁ U' ◁ (τX.inv ▷ (P₂ ≫ K' ≫ K) ≫ (T ≫ X') ◁ C.inv) ▷ d ⊗≫
          A ◁ ψ.hom ▷ (X' ≫ K' ≫ K ≫ P ≫ d) ⊗≫ 𝟙 _ := by
      rw [hn']
      dsimp [BicatSquare.paste, whiskerLeftIso, whiskerRightIso]
      bicategory
    _ = 𝟙 _ ⊗≫ A ◁ U ◁ U' ◁ κ.hom ▷ (K' ≫ K ≫ d) ⊗≫
          A ◁ U ◁ U' ◁ X ◁ (P₂ ◁ e.hom ≫ (BicatSquare.comp τP C).inv) ▷ d ⊗≫
          A ◁ U ◁ U' ◁ τX.inv ▷ (K' ≫ K ≫ P ≫ d) ⊗≫
          A ◁ ψ.hom ▷ (X' ≫ K' ≫ K ≫ P ≫ d) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, ← whisker_exchange τX.inv]
      dsimp [BicatSquare.comp, whiskerLeftIso, whiskerRightIso]
      bicategory
    _ = _ := by
      rw [hP']
      dsimp [pushHeads, headRegroup]
      bicategory

variable {Sa Sb : Z₀ ⟶ Z₀} {La Lb P₁ W : Q₁ ⟶ Q₁} {La' Mb W' R : Q₂ ⟶ Q₂} {F : Z₀ ⟶ Z₁}

/-- The components of a state split in two are read past both caps. -/
theorem split_states (s : L ≅ La' ≫ W') (ap : R ≅ La' ≫ W') (cap : BicatSquare W' W K' K')
    (κW' : W' ≅ Mb ≫ P₂) (κW : W ≅ Lb ≫ P₁) (kb : BicatSquare Mb Lb K' K')
    (c₁ : BicatSquare P₂ P₁ K' K') (hcap : IsCompatible cap (BicatSquare.paste kb c₁) κW' κW)
    (c₀ : BicatSquare P₁ P K K) (sU : BicatSquare (U ≫ La ≫ K) (U' ≫ La' ≫ K') U U)
    (csA : A ≫ (U ≫ La ≫ K) ≅ Sa ≫ A) (csB : A ≫ (U ≫ Lb ≫ K) ≅ Sb ≫ A)
    (M₀ : A ≫ P ≫ d ⟶ F) :
    ((A ≫ U) ≫ U') ◁ (s ≪≫ ap.symm).hom ▷ (K' ≫ K ≫ d) ≫
        (α_ _ _ _ ≪≫
            whiskerLeftIso (A ≫ U)
              (whiskerLeftIso U' (whiskerRightIso ap _ ≪≫ α_ _ _ _ ≪≫
                  whiskerLeftIso La' ((α_ _ _ _).symm ≪≫
                    whiskerRightIso cap.symm _ ≪≫ α_ _ _ _) ≪≫
                  (α_ _ _ _).symm) ≪≫
                (α_ _ _ _).symm) ≪≫
            (α_ _ _ _).symm ≪≫
            whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso A sU ≪≫ (α_ _ _ _).symm ≪≫
              whiskerRightIso csA U ≪≫ α_ _ _ _) _ ≪≫
            α_ _ _ _).hom ≫
          Sa ◁ ((α_ _ _ _ ≪≫
              whiskerLeftIso A
                (whiskerLeftIso U (whiskerRightIso κW _ ≪≫ α_ _ _ _ ≪≫
                    whiskerLeftIso Lb ((α_ _ _ _).symm ≪≫
                      whiskerRightIso c₀.symm _ ≪≫ α_ _ _ _) ≪≫
                    (α_ _ _ _).symm) ≪≫
                  (α_ _ _ _).symm) ≪≫
              (α_ _ _ _).symm ≪≫ whiskerRightIso csB _ ≪≫ α_ _ _ _).hom ≫ Sb ◁ M₀) =
      readHeads (s ≪≫ whiskerLeftIso La' κW' ≪≫ (α_ _ _ _).symm)
        (BicatSquare.comp c₁ c₀) (splitHeads kb sU)
        ((α_ _ _ _).symm ≪≫ whiskerRightIso csA _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso Sa csB ≪≫
          (α_ _ _ _).symm).hom M₀ := by
  have hcap' : cap.inv ≫ K' ◁ κW.hom = κW'.hom ▷ K' ≫ (BicatSquare.paste kb c₁).inv := by
    simp only [IsCompatible] at hcap
    rw [Iso.inv_comp_eq, ← reassoc_of% hcap, Iso.hom_inv_id, Category.comp_id]
  calc
    _ = 𝟙 _ ⊗≫ A ◁ U ◁ U' ◁ s.hom ▷ (K' ≫ K ≫ d) ⊗≫
          A ◁ U ◁ U' ◁ (ap.inv ≫ ap.hom) ▷ (K' ≫ K ≫ d) ⊗≫
          A ◁ U ◁ U' ◁ La' ◁ cap.inv ▷ (K ≫ d) ⊗≫ A ◁ sU.hom ▷ (W ≫ K ≫ d) ⊗≫
          (csA.hom ▷ (U ≫ W ≫ K ≫ d) ≫ (Sa ≫ A) ◁ (U ◁ κW.hom ▷ (K ≫ d) ⊗≫
            U ◁ Lb ◁ c₀.inv ▷ d ⊗≫ 𝟙 _ : U ≫ W ≫ K ≫ d ⟶ U ≫ Lb ≫ K ≫ P ≫ d)) ⊗≫
          Sa ◁ csB.hom ▷ (P ≫ d) ⊗≫ Sa ◁ Sb ◁ M₀ := by
      dsimp [whiskerLeftIso, whiskerRightIso]
      bicategory
    _ = 𝟙 _ ⊗≫ A ◁ U ◁ U' ◁ s.hom ▷ (K' ≫ K ≫ d) ⊗≫
          A ◁ U ◁ U' ◁ La' ◁ cap.inv ▷ (K ≫ d) ⊗≫
          A ◁ (sU.hom ▷ (W ≫ K ≫ d) ≫ ((U ≫ La ≫ K) ≫ U) ◁ (κW.hom ▷ (K ≫ d) ⊗≫
            Lb ◁ c₀.inv ▷ d ⊗≫ 𝟙 _ : W ≫ K ≫ d ⟶ Lb ≫ K ≫ P ≫ d)) ⊗≫
          csA.hom ▷ (U ≫ Lb ≫ K ≫ P ≫ d) ⊗≫
          Sa ◁ csB.hom ▷ (P ≫ d) ⊗≫ Sa ◁ Sb ◁ M₀ := by
      rw [← whisker_exchange, Iso.inv_hom_id]
      bicategory
    _ = 𝟙 _ ⊗≫ A ◁ U ◁ U' ◁ s.hom ▷ (K' ≫ K ≫ d) ⊗≫
          A ◁ U ◁ U' ◁ La' ◁ (cap.inv ≫ K' ◁ κW.hom) ▷ (K ≫ d) ⊗≫
          A ◁ U ◁ U' ◁ La' ◁ K' ◁ Lb ◁ c₀.inv ▷ d ⊗≫
          A ◁ sU.hom ▷ (Lb ≫ K ≫ P ≫ d) ⊗≫
          csA.hom ▷ (U ≫ Lb ≫ K ≫ P ≫ d) ⊗≫
          Sa ◁ csB.hom ▷ (P ≫ d) ⊗≫ Sa ◁ Sb ◁ M₀ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ A ◁ U ◁ U' ◁ s.hom ▷ (K' ≫ K ≫ d) ⊗≫
          A ◁ U ◁ U' ◁ La' ◁ κW'.hom ▷ (K' ≫ K ≫ d) ⊗≫
          A ◁ U ◁ U' ◁ La' ◁ Mb ◁ c₁.inv ▷ (K ≫ d) ⊗≫
          A ◁ U ◁ U' ◁ La' ◁ (kb.inv ▷ (P₁ ≫ K) ≫ (K' ≫ Lb) ◁ c₀.inv) ▷ d ⊗≫
          A ◁ sU.hom ▷ (Lb ≫ K ≫ P ≫ d) ⊗≫
          csA.hom ▷ (U ≫ Lb ≫ K ≫ P ≫ d) ⊗≫
          Sa ◁ csB.hom ▷ (P ≫ d) ⊗≫ Sa ◁ Sb ◁ M₀ := by
      rw [hcap']
      dsimp [BicatSquare.paste, whiskerLeftIso, whiskerRightIso]
      bicategory
    _ = _ := by
      rw [← whisker_exchange]
      dsimp [readHeads, headRegroup, splitHeads, BicatSquare.comp, whiskerLeftIso, whiskerRightIso]
      bicategory

/-- A transposition pushed reads as the braiding of the two components in front of the rest. -/
theorem transposed_value {X'' : Q₂ ⟶ Q₂} {E₁ E₂ : Q ⟶ Q}
    (κ : L ≅ X ≫ P₂) (κ' : L' ≅ X'' ≫ P₂) (C : BicatSquare P₂ P (K' ≫ K) (K' ≫ K))
    (σ' : X ≅ X') (z : ((A ≫ U) ≫ U') ≫ L ≫ K' ≫ K ≫ d ⟶ ((A ≫ U) ≫ U') ≫ L' ≫ K' ≫ K ≫ d)
    (push : U ≫ U' ≫ X ≫ K' ≫ K ⟶ U ≫ U' ≫ X'' ≫ K' ≫ K)
    (hz : z ≫ headRegroup A U U' d κ' C =
      headRegroup A U U' d κ C ⊗≫ A ◁ push ▷ (P ≫ d) ⊗≫ 𝟙 _)
    (hd : U ≫ U' ≫ X' ≫ K' ≫ K ⟶ E₁) (hd' : U ≫ U' ≫ X'' ≫ K' ≫ K ⟶ E₂)
    (ts : A ≫ E₁ ⟶ (Sa ≫ Sb) ≫ A) (ts' : A ≫ E₂ ⟶ (Sb ≫ Sa) ≫ A)
    (β : Sa ≫ Sb ≅ Sb ≫ Sa) (M₀ : A ≫ P ≫ d ⟶ F)
    (hh : A ◁ (push ≫ hd') ≫ ts' = A ◁ passHeads σ' hd ≫ ts ≫ β.hom ▷ A) :
    z ≫ readHeads κ' C hd' ts' M₀ =
      readHeads (κ ≪≫ whiskerRightIso σ' P₂) C hd ts M₀ ≫
        (α_ _ _ _).inv ≫ β.hom ▷ F ≫ (α_ _ _ _).hom := by
  calc
    _ = (z ≫ headRegroup A U U' d κ' C) ⊗≫ A ◁ hd' ▷ (P ≫ d) ⊗≫ ts' ▷ (P ≫ d) ⊗≫
          Sb ◁ Sa ◁ M₀ := by
      simp only [readHeads, bicategoricalComp, Category.assoc]
    _ = headRegroup A U U' d κ C ⊗≫ (A ◁ (push ≫ hd') ≫ ts') ▷ (P ≫ d) ⊗≫ Sb ◁ Sa ◁ M₀ := by
      rw [hz]
      bicategory
    _ = headRegroup A U U' d κ C ⊗≫
          A ◁ U ◁ U' ◁ σ'.hom ▷ (K' ≫ K ≫ P ≫ d) ⊗≫ A ◁ hd ▷ (P ≫ d) ⊗≫ ts ▷ (P ≫ d) ⊗≫
            (β.hom ▷ (A ≫ P ≫ d) ≫ (Sb ≫ Sa) ◁ M₀) ⊗≫ 𝟙 _ := by
      rw [hh]
      dsimp [passHeads]
      bicategory
    _ = 𝟙 _ ⊗≫ ((A ≫ U) ≫ U') ◁ κ.hom ▷ (K' ≫ K ≫ d) ⊗≫
          A ◁ U ◁ U' ◁ (X ◁ C.inv ≫ σ'.hom ▷ ((K' ≫ K) ≫ P)) ▷ d ⊗≫
          A ◁ hd ▷ (P ≫ d) ⊗≫ ts ▷ (P ≫ d) ⊗≫
            (Sa ≫ Sb) ◁ M₀ ⊗≫ β.hom ▷ F ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      dsimp [headRegroup]
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      dsimp [readHeads, headRegroup, whiskerRightIso]
      bicategory

end Cells

end BordismPresentation.Push
