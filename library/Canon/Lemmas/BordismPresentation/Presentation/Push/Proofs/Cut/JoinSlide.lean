/-
A join slides past two transpositions.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Cut.Depth
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Cut.AssocSquares
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.JoinSlide
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapCells
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CupCapExchange

/-!
# Joins slide past transpositions

The exchange which moves the pants to the second place carries the unit of the pants to that of
the pants behind.  As splittings are mates of the units, a splitting after a transposition is two
transpositions and a splitting behind.

## Main results

* `Push.slide_split`, `Push.Forest.pantsSwap_leftUnit`, `Push.hasSlideSquares`.
-/

universe w v u₁

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (tensorHom tensorIso tensorId compTensorLeft)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Cells

variable {B : Type*} [Bicategory B] {Q₁ Q₂ Q₃ I : B} {U₁ : Q₁ ⟶ Q₂} {C₁ P : Q₂ ⟶ Q₁}
  {s : Q₂ ⟶ Q₂} {U₂ TU : Q₂ ⟶ Q₃} {C₂ P' TC TP : Q₃ ⟶ Q₂} {TS S' : Q₃ ⟶ Q₃} {R : Q₁ ⟶ I}

/-- A splitting after an exchange is two exchanges and a splitting behind, given the cubes of
their squares. -/
theorem slide_split (ll' : U₂ ≫ P' ≅ 𝟙 Q₂) (ll : U₁ ≫ P ≅ 𝟙 Q₁) (μ : 𝟙 Q₃ ⟶ C₂ ≫ U₂)
    (δ₂ : U₂ ≫ C₂ ⟶ 𝟙 Q₂) (δ₁ : U₁ ≫ C₁ ⟶ 𝟙 Q₁)
    (hz : (λ_ C₂).inv ≫ μ ▷ C₂ ≫ (α_ _ _ _).hom ≫ C₂ ◁ δ₂ ≫ (ρ_ C₂).hom = 𝟙 C₂)
    (ψ : P' ≫ s ≅ TS ≫ S' ≫ TP) (nS : BicatSquare C₂ C₂ TS s) (mS : BicatSquare U₂ U₂ s TS)
    (hs : s ◁ δ₂ ≫ (BicatSquare.id s).hom = (BicatSquare.paste mS nS).hom ≫ δ₂ ▷ s)
    (nC : BicatSquare C₂ C₁ TC C₁) (mC : BicatSquare U₂ U₁ C₁ TC)
    (hc : C₁ ◁ δ₁ ≫ (BicatSquare.id C₁).hom = (BicatSquare.paste mC nC).hom ≫ δ₂ ▷ C₁)
    (σc : S' ≫ C₂ ≅ TC ≫ 𝟙 Q₂) (σu : U₂ ≫ S' ≅ TU) (nU : BicatSquare C₁ C₂ TU U₁)
    (hΦ : mC ≪≫ whiskerLeftIso U₂ ((ρ_ TC).symm ≪≫ σc.symm) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso σu C₂ = nU.symm)
    (nP : BicatSquare C₂ C₁ TP P) (l₁ : TU ≫ TP ≅ 𝟙 Q₂)
    (hN : TU ◁ nP.hom ≫ (α_ _ _ _).inv ≫ nU.hom ▷ P ≫ (α_ _ _ _).hom ≫ C₁ ◁ ll.hom ≫
        (ρ_ C₁).hom = (α_ _ _ _).inv ≫ l₁.hom ▷ C₁ ≫ (λ_ C₁).hom)
    (hA : U₂ ◁ ψ.hom ≫ (α_ _ _ _).inv ≫ mS.inv ▷ (S' ≫ TP) ≫ (α_ _ _ _).hom ≫
        s ◁ ((α_ _ _ _).inv ≫ σu.hom ▷ TP ≫ l₁.hom) ≫ (ρ_ s).hom =
      (α_ _ _ _).inv ≫ ll'.hom ▷ s ≫ (λ_ s).hom)
    (h : P ⟶ C₁)
    (hh : U₁ ◁ (h ▷ R) ≫ (α_ _ _ _).inv ≫ δ₁ ▷ R ≫ (λ_ R).hom =
      (α_ _ _ _).inv ≫ ll.hom ▷ R ≫ (λ_ R).hom) :
    mateBackward ll' μ ▷ (s ≫ C₁ ≫ R) =
      𝟙 (P' ≫ s ≫ C₁ ≫ R) ⊗≫ ψ.hom ▷ (C₁ ≫ R) ⊗≫ TS ◁ S' ◁ nP.hom ▷ R ⊗≫
        TS ◁ S' ◁ C₂ ◁ h ▷ R ⊗≫ TS ◁ σc.hom ▷ (C₁ ≫ R) ⊗≫ TS ◁ nC.hom ▷ R ⊗≫
          nS.hom ▷ (C₁ ≫ R) ⊗≫ 𝟙 (C₂ ≫ s ≫ C₁ ≫ R) := by
  simp only [BicatSquare.paste, BicatSquare.id, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at hs hc
  have hs' : U₂ ◁ nS.hom ⊗≫ δ₂ ▷ s ⊗≫ 𝟙 s =
      𝟙 (U₂ ≫ TS ≫ C₂) ⊗≫ mS.inv ▷ C₂ ⊗≫ s ◁ δ₂ ⊗≫ 𝟙 s := by
    calc
      _ = 𝟙 _ ⊗≫ (mS.inv ≫ mS.hom) ▷ C₂ ⊗≫ U₂ ◁ nS.hom ⊗≫ δ₂ ▷ s ⊗≫ 𝟙 s := by
        rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ mS.inv ▷ C₂ ⊗≫ (s ◁ δ₂ ≫ (ρ_ s).hom ≫ (λ_ s).inv) ⊗≫ 𝟙 s := by
        rw [hs]; bicategory
      _ = _ := by bicategory
  have hc' : U₂ ◁ nC.hom ⊗≫ δ₂ ▷ C₁ ⊗≫ 𝟙 C₁ =
      𝟙 (U₂ ≫ TC ≫ C₁) ⊗≫ mC.inv ▷ C₁ ⊗≫ C₁ ◁ δ₁ ⊗≫ 𝟙 C₁ := by
    calc
      _ = 𝟙 _ ⊗≫ (mC.inv ≫ mC.hom) ▷ C₁ ⊗≫ U₂ ◁ nC.hom ⊗≫ δ₂ ▷ C₁ ⊗≫ 𝟙 C₁ := by
        rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ mC.inv ▷ C₁ ⊗≫ (C₁ ◁ δ₁ ≫ (ρ_ C₁).hom ≫ (λ_ C₁).inv) ⊗≫ 𝟙 C₁ := by
        rw [hc]; bicategory
      _ = _ := by bicategory
  have hn : U₂ ◁ σc.hom ⊗≫ mC.inv = 𝟙 (U₂ ≫ S' ≫ C₂) ⊗≫ σu.hom ▷ C₂ ⊗≫ nU.hom := by
    calc
      _ = 𝟙 _ ⊗≫ (σu.hom ≫ σu.inv) ▷ C₂ ⊗≫ U₂ ◁ (σc.hom ≫ (ρ_ TC).hom) ≫ mC.inv := by
        rw [Iso.hom_inv_id]; bicategory
      _ = 𝟙 _ ⊗≫ σu.hom ▷ C₂ ⊗≫ (mC ≪≫ whiskerLeftIso U₂ ((ρ_ TC).symm ≪≫ σc.symm) ≪≫
            (α_ _ _ _).symm ≪≫ whiskerRightIso σu C₂).inv := by
        simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
        bicategory
      _ = _ := by rw [hΦ]; rfl
  -- The older splitting followed by the death of the older colour is its unit.
  have inner : U₂ ◁ S' ◁ nP.hom ▷ R ⊗≫ U₂ ◁ S' ◁ C₂ ◁ h ▷ R ⊗≫ U₂ ◁ σc.hom ▷ (C₁ ≫ R) ⊗≫
        (U₂ ◁ nC.hom ⊗≫ δ₂ ▷ C₁ ⊗≫ 𝟙 C₁) ▷ R =
      𝟙 (U₂ ≫ S' ≫ (TP ≫ C₁) ≫ R) ⊗≫ σu.hom ▷ (TP ≫ C₁ ≫ R) ⊗≫ l₁.hom ▷ (C₁ ≫ R) ⊗≫
        𝟙 (C₁ ≫ R) := by
    rw [hc']
    calc
      _ = 𝟙 _ ⊗≫ U₂ ◁ S' ◁ nP.hom ▷ R ⊗≫
            ((U₂ ≫ S' ≫ C₂) ◁ (h ▷ R) ≫ (U₂ ◁ σc.hom ⊗≫ mC.inv) ▷ (C₁ ≫ R)) ⊗≫
              C₁ ◁ δ₁ ▷ R ⊗≫ 𝟙 (C₁ ≫ R) := by bicategory
      _ = 𝟙 _ ⊗≫ U₂ ◁ S' ◁ nP.hom ▷ R ⊗≫ (U₂ ◁ σc.hom ⊗≫ mC.inv) ▷ (P ≫ R) ⊗≫
            C₁ ◁ (U₁ ◁ (h ▷ R) ≫ (α_ _ _ _).inv ≫ δ₁ ▷ R ≫ (λ_ R).hom) ⊗≫ 𝟙 (C₁ ≫ R) := by
        rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ ((U₂ ≫ S') ◁ (nP.hom ▷ R) ≫ σu.hom ▷ ((C₂ ≫ P) ≫ R)) ⊗≫
            nU.hom ▷ (P ≫ R) ⊗≫ C₁ ◁ ll.hom ▷ R ⊗≫ 𝟙 (C₁ ≫ R) := by
        rw [hn, hh]; bicategory
      _ = 𝟙 _ ⊗≫ σu.hom ▷ (TP ≫ C₁ ≫ R) ⊗≫
            (TU ◁ nP.hom ≫ (α_ _ _ _).inv ≫ nU.hom ▷ P ≫ (α_ _ _ _).hom ≫ C₁ ◁ ll.hom ≫
              (ρ_ C₁).hom) ▷ R ⊗≫ 𝟙 (C₁ ≫ R) := by
        rw [whisker_exchange]; bicategory
      _ = _ := by rw [hN]; bicategory
  dsimp only [mateBackward]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 Q₃ ◁ (ψ.hom ▷ (C₁ ≫ R) ⊗≫ TS ◁ S' ◁ nP.hom ▷ R ⊗≫
          TS ◁ S' ◁ C₂ ◁ h ▷ R ⊗≫ TS ◁ σc.hom ▷ (C₁ ≫ R) ⊗≫ TS ◁ nC.hom ▷ R ⊗≫
            nS.hom ▷ (C₁ ≫ R) ⊗≫ 𝟙 (C₂ ≫ s ≫ C₁ ≫ R)) ⊗≫
          ((λ_ C₂).inv ≫ μ ▷ C₂ ≫ (α_ _ _ _).hom ≫ C₂ ◁ δ₂ ≫ (ρ_ C₂).hom) ▷
            (s ≫ C₁ ≫ R)) ⊗≫ 𝟙 _ := by
      rw [hz]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 Q₃ ◁ (ψ.hom ▷ (C₁ ≫ R) ⊗≫ TS ◁ S' ◁ nP.hom ▷ R ⊗≫
          TS ◁ S' ◁ C₂ ◁ h ▷ R ⊗≫ TS ◁ σc.hom ▷ (C₁ ≫ R) ⊗≫ TS ◁ nC.hom ▷ R ⊗≫
            nS.hom ▷ (C₁ ≫ R) ⊗≫ 𝟙 (C₂ ≫ s ≫ C₁ ≫ R)) ≫ μ ▷ (C₂ ≫ s ≫ C₁ ≫ R)) ⊗≫
          C₂ ◁ δ₂ ▷ (s ≫ C₁ ≫ R) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ μ ▷ (P' ≫ s ≫ C₁ ≫ R) ⊗≫ C₂ ◁
          (U₂ ◁ ψ.hom ▷ (C₁ ≫ R) ⊗≫ U₂ ◁ TS ◁ S' ◁ nP.hom ▷ R ⊗≫
            U₂ ◁ TS ◁ S' ◁ C₂ ◁ h ▷ R ⊗≫ U₂ ◁ TS ◁ σc.hom ▷ (C₁ ≫ R) ⊗≫
              U₂ ◁ TS ◁ nC.hom ▷ R ⊗≫ (U₂ ◁ nS.hom ⊗≫ δ₂ ▷ s ⊗≫ 𝟙 s) ▷ (C₁ ≫ R) ⊗≫
                𝟙 (s ≫ C₁ ≫ R)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ μ ▷ (P' ≫ s ≫ C₁ ≫ R) ⊗≫ C₂ ◁
          (U₂ ◁ ψ.hom ▷ (C₁ ≫ R) ⊗≫
            ((U₂ ≫ TS) ◁ (S' ◁ nP.hom ▷ R ⊗≫ S' ◁ C₂ ◁ h ▷ R ⊗≫ σc.hom ▷ (C₁ ≫ R) ⊗≫
              nC.hom ▷ R ⊗≫ 𝟙 (C₂ ≫ C₁ ≫ R)) ≫ mS.inv ▷ (C₂ ≫ C₁ ≫ R)) ⊗≫
              s ◁ δ₂ ▷ (C₁ ≫ R) ⊗≫ 𝟙 (s ≫ C₁ ≫ R)) ⊗≫ 𝟙 _ := by
      rw [hs']; bicategory
    _ = 𝟙 _ ⊗≫ μ ▷ (P' ≫ s ≫ C₁ ≫ R) ⊗≫ C₂ ◁
          (U₂ ◁ ψ.hom ▷ (C₁ ≫ R) ⊗≫ mS.inv ▷ (S' ≫ TP ≫ C₁ ≫ R) ⊗≫
            s ◁ (U₂ ◁ S' ◁ nP.hom ▷ R ⊗≫ U₂ ◁ S' ◁ C₂ ◁ h ▷ R ⊗≫
              U₂ ◁ σc.hom ▷ (C₁ ≫ R) ⊗≫ (U₂ ◁ nC.hom ⊗≫ δ₂ ▷ C₁ ⊗≫ 𝟙 C₁) ▷ R) ⊗≫
                𝟙 (s ≫ C₁ ≫ R)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ μ ▷ (P' ≫ s ≫ C₁ ≫ R) ⊗≫ C₂ ◁
          (U₂ ◁ ψ.hom ≫ (α_ _ _ _).inv ≫ mS.inv ▷ (S' ≫ TP) ≫ (α_ _ _ _).hom ≫
            s ◁ ((α_ _ _ _).inv ≫ σu.hom ▷ TP ≫ l₁.hom) ≫ (ρ_ s).hom) ▷ (C₁ ≫ R) ⊗≫ 𝟙 _ := by
      rw [inner]; bicategory
    _ = _ := by rw [hA]; bicategory

/-- A cell dying to a unit, followed by further cells. -/
theorem dying_unit_whisker {Q₀ : B} {C₀ : Q₁ ⟶ Q₀} {Dr : Q₀ ⟶ I} {h : P ⟶ C₁}
    {δ : U₁ ≫ C₁ ⟶ 𝟙 Q₁} {ll : U₁ ≫ P ≅ 𝟙 Q₁}
    (hh : U₁ ◁ (h ▷ C₀) ≫ (α_ _ _ _).inv ≫ δ ▷ C₀ ≫ (λ_ C₀).hom =
      (α_ _ _ _).inv ≫ ll.hom ▷ C₀ ≫ (λ_ C₀).hom) :
    U₁ ◁ (h ▷ (C₀ ≫ Dr)) ≫ (α_ _ _ _).inv ≫ δ ▷ (C₀ ≫ Dr) ≫ (λ_ _).hom =
      (α_ _ _ _).inv ≫ ll.hom ▷ (C₀ ≫ Dr) ≫ (λ_ _).hom := by
  calc
    _ = 𝟙 _ ⊗≫ (U₁ ◁ (h ▷ C₀) ≫ (α_ _ _ _).inv ≫ δ ▷ C₀ ≫ (λ_ C₀).hom) ▷ Dr ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by rw [hh]; bicategory

/-- The same as slid, read on tails without pairs. -/
theorem slide_pull {h' : P' ⟶ C₂} {ψ : P' ≫ s ≅ TS ≫ S' ≫ TP} {nS : BicatSquare C₂ C₂ TS s}
    {nC : BicatSquare C₂ C₁ TC C₁} {σc : S' ≫ C₂ ≅ TC ≫ 𝟙 Q₂} {nP : BicatSquare C₂ C₁ TP P}
    {h : P ⟶ C₁}
    (key : h' ▷ (s ≫ C₁ ≫ R) =
      𝟙 (P' ≫ s ≫ C₁ ≫ R) ⊗≫ ψ.hom ▷ (C₁ ≫ R) ⊗≫ TS ◁ S' ◁ nP.hom ▷ R ⊗≫
        TS ◁ S' ◁ C₂ ◁ h ▷ R ⊗≫ TS ◁ σc.hom ▷ (C₁ ≫ R) ⊗≫ TS ◁ nC.hom ▷ R ⊗≫
          nS.hom ▷ (C₁ ≫ R) ⊗≫ 𝟙 (C₂ ≫ s ≫ C₁ ≫ R))
    (d : C₁ ≫ R ≅ s ≫ C₁ ≫ R) (d' : C₂ ≫ C₁ ≫ R ≅ S' ≫ C₂ ≫ C₁ ≫ R)
    (hd' : d' = (α_ _ _ _).symm ≪≫ whiskerRightIso (nC.symm ≪≫
      whiskerRightIso ((ρ_ TC).symm ≪≫ σc.symm) C₁ ≪≫ α_ _ _ _) R ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso S' (α_ _ _ _))
    (t₁ : 𝟙 Q₂ ≫ C₁ ≫ R ≅ C₁ ≫ 𝟙 Q₁ ≫ R)
    (ht₁ : t₁ = (α_ _ _ _).symm ≪≫ whiskerRightIso (ρ_ C₁ ≪≫ (λ_ C₁).symm).symm R ≪≫ α_ _ _ _)
    (t₂ : 𝟙 Q₃ ≫ C₂ ≫ C₁ ≫ R ≅ C₂ ≫ 𝟙 Q₂ ≫ C₁ ≫ R)
    (ht₂ : t₂ = (α_ _ _ _).symm ≪≫ whiskerRightIso (ρ_ C₂ ≪≫ (λ_ C₂).symm).symm (C₁ ≫ R) ≪≫
      α_ _ _ _) :
    P' ◁ ((α_ s (𝟙 Q₂) _).inv ≫ (ρ_ s ≪≫ (λ_ s).symm).hom ▷ (C₁ ≫ R) ≫ (α_ _ _ _).hom ≫
        𝟙 Q₂ ◁ d.inv) ≫ h' ▷ (𝟙 Q₂ ≫ C₁ ≫ R) ≫ t₂.inv =
      (α_ P' s _).inv ≫ (ψ ≪≫ (α_ _ _ _).symm).hom ▷ (𝟙 Q₂ ≫ C₁ ≫ R) ≫ (α_ _ _ _).hom ≫
        (TS ≫ S') ◁ (TP ◁ t₁.hom ≫ (α_ _ _ _).inv ≫ nP.hom ▷ (𝟙 Q₁ ≫ R) ≫ (α_ _ _ _).hom ≫
          C₂ ◁ (h ▷ (𝟙 Q₁ ≫ R) ≫ t₁.inv) ≫ t₂.inv) ≫
          (α_ TS S' _).hom ≫
            TS ◁ ((α_ S' (𝟙 Q₃) _).inv ≫ (ρ_ S' ≪≫ (λ_ S').symm).hom ▷ (C₂ ≫ C₁ ≫ R) ≫
              (α_ _ _ _).hom ≫ 𝟙 Q₃ ◁ d'.inv) ≫
            TS ◁ t₂.hom ≫ (α_ _ _ _).inv ≫ nS.hom ▷ (𝟙 Q₂ ≫ C₁ ≫ R) ≫ (α_ _ _ _).hom ≫
              C₂ ◁ ((α_ s (𝟙 Q₂) _).inv ≫ (ρ_ s ≪≫ (λ_ s).symm).hom ▷ (C₁ ≫ R) ≫
                (α_ _ _ _).hom ≫ 𝟙 Q₂ ◁ d.inv) ≫ t₂.inv := by
  subst hd' ht₁ ht₂
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv]
  calc
    _ = 𝟙 _ ⊗≫ (P' ◁ d.inv ≫ h' ▷ (C₁ ≫ R)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ h' ▷ (s ≫ C₁ ≫ R) ⊗≫ C₂ ◁ d.inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [key]; bicategory

/-- The cups of the two composites around a join slid past transpositions agree, given the cubes
of the units. -/
theorem slide_cups {A₀ : B} {O : A₀ ⟶ Q₁} {c : (O ≫ U₁) ≫ s ≅ O ≫ U₁} (ll' : U₂ ≫ P' ≅ 𝟙 Q₂)
    (ll : U₁ ≫ P ≅ 𝟙 Q₁) (ψ : P' ≫ s ≅ TS ≫ S' ≫ TP) (mS : BicatSquare U₂ U₂ s TS)
    (σu : U₂ ≫ S' ≅ TU) (mU : BicatSquare U₁ U₂ U₁ TU) (mP : BicatSquare U₂ U₁ P TP)
    (l₁ : TU ≫ TP ≅ 𝟙 Q₂)
    (hA : U₂ ◁ ψ.hom ≫ (α_ _ _ _).inv ≫ mS.inv ▷ (S' ≫ TP) ≫ (α_ _ _ _).hom ≫
        s ◁ ((α_ _ _ _).inv ≫ σu.hom ▷ TP ≫ l₁.hom) ≫ (ρ_ s).hom =
      (α_ _ _ _).inv ≫ ll'.hom ▷ s ≫ (λ_ s).hom)
    (hM : mU.inv ▷ TP ≫ (α_ _ _ _).hom ≫ U₁ ◁ mP.inv ≫ (α_ _ _ _).inv ≫ ll.hom ▷ U₁ ≫
        (λ_ U₁).hom = (α_ _ _ _).hom ≫ U₁ ◁ l₁.hom ≫ (ρ_ U₁).hom) :
    (α_ _ _ _).symm ≪≫ whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso (O ≫ U₁) ll' ≪≫ ρ_ _) s ≪≫
        c =
      whiskerLeftIso ((O ≫ U₁) ≫ U₂) (ψ ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso ((α_ _ _ _).symm ≪≫
          whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso (O ≫ U₁) mS.symm ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso c U₂) S' ≪≫
          (α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso O (whiskerLeftIso U₁ σu ≪≫ mU.symm) ≪≫
            (α_ _ _ _).symm)) TP ≪≫
        (α_ _ _ _ ≪≫ whiskerLeftIso (O ≫ U₁) mP.symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso O ll ≪≫ ρ_ _) U₁) := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (O ≫ U₁) ◁ U₂ ◁ ψ.hom ⊗≫ (O ≫ U₁) ◁ mS.inv ▷ (S' ≫ TP) ⊗≫
          c.hom ▷ (U₂ ≫ S' ≫ TP) ⊗≫ (O ≫ U₁) ◁ σu.hom ▷ TP ⊗≫
            O ◁ (mU.inv ▷ TP ≫ (α_ _ _ _).hom ≫ U₁ ◁ mP.inv ≫ (α_ _ _ _).inv ≫ ll.hom ▷ U₁ ≫
              (λ_ U₁).hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (O ≫ U₁) ◁ U₂ ◁ ψ.hom ⊗≫ (O ≫ U₁) ◁ mS.inv ▷ (S' ≫ TP) ⊗≫
          (c.hom ▷ (U₂ ≫ S' ≫ TP) ≫ (O ≫ U₁) ◁ ((α_ _ _ _).inv ≫ σu.hom ▷ TP ≫ l₁.hom)) ⊗≫
            𝟙 _ := by
      rw [hM]; bicategory
    _ = 𝟙 _ ⊗≫ (O ≫ U₁) ◁
          (U₂ ◁ ψ.hom ≫ (α_ _ _ _).inv ≫ mS.inv ▷ (S' ≫ TP) ≫ (α_ _ _ _).hom ≫
            s ◁ ((α_ _ _ _).inv ≫ σu.hom ▷ TP ≫ l₁.hom) ≫ (ρ_ s).hom) ⊗≫
            c.hom ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [hA]; bicategory

end Cells

namespace Forest

open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

variable {M : Type*} [Bicategory M] [SymmetricMonoidalBicategory M] {a : M}

/-- The cap at the head carries a cancellation. -/
theorem capHead_cancel (e : a ⟶ unit) {c c' : M} {F : c ⟶ c'} {G : c' ⟶ c} (φ : F ≫ G ≅ 𝟙 c) :
    tensorHom (𝟙 a) F ◁ (capHeadNat e G).hom ≫ (α_ _ _ _).inv ≫ (capHeadNat e F).hom ▷ G ≫
        (α_ _ _ _).hom ≫ capHead e c ◁ φ.hom ≫ (ρ_ _).hom =
      (α_ _ _ _).inv ≫ (cancelTensorLeft a φ).hom ▷ capHead e c ≫ (λ_ _).hom := by
  have h := capHeadNat_natural (e := e) φ.hom
  rw [capHeadNat_comp, capHeadNat_id] at h
  simp only [cancelTensorLeft]
  generalize (compTensorLeft a F G) = T at h ⊢
  simp only [IsNatural, BicatSquare.changeSides, BicatSquare.comp,
    BicatSquare.idSides, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, whiskerLeft_id, Category.assoc,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom] at h ⊢
  calc
    _ = 𝟙 _ ⊗≫ (T.hom ≫ T.inv) ▷ capHead e c ⊗≫ tensorHom (𝟙 a) F ◁ (capHeadNat e G).hom ⊗≫
          (capHeadNat e F).hom ▷ G ⊗≫ capHead e c ◁ φ.hom ⊗≫ 𝟙 (capHead e c) := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ T.hom ▷ capHead e c ⊗≫ (tensorHom₂ (𝟙 (𝟙 a)) φ.hom ▷ capHead e c ≫
          (tensorId a c).hom ▷ capHead e c ≫ (λ_ _).hom ≫ (ρ_ _).inv) ⊗≫
            𝟙 (capHead e c) := by
      rw [h]; bicategory
    _ = _ := by bicategory

/-- The cup at the head carries a cancellation. -/
theorem cupHead_cancel (i : unit ⟶ a) {c c' : M} {F : c ⟶ c'} {G : c' ⟶ c} (φ : F ≫ G ≅ 𝟙 c) :
    (cupHeadNat i F).inv ▷ tensorHom (𝟙 a) G ≫ (α_ _ _ _).hom ≫ F ◁ (cupHeadNat i G).inv ≫
        (α_ _ _ _).inv ≫ φ.hom ▷ cupHead i c ≫ (λ_ _).hom =
      (α_ _ _ _).hom ≫ cupHead i c ◁ (cancelTensorLeft a φ).hom ≫ (ρ_ _).hom := by
  have h := cupHeadNat_natural (i := i) φ.hom
  rw [cupHeadNat_comp, cupHeadNat_id] at h
  simp only [cancelTensorLeft]
  generalize (compTensorLeft a F G) = T at h ⊢
  simp only [IsNatural, BicatSquare.changeSides, BicatSquare.comp,
    BicatSquare.idSides, Iso.trans_hom, Iso.symm_hom, Iso.refl_inv, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, id_whiskerRight, Category.id_comp, Category.assoc,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom] at h ⊢
  have h' : φ.hom ▷ cupHead i c ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫
      cupHead i c ◁ (tensorId a c).inv =
      (α_ F G (cupHead i c)).hom ≫ F ◁ (cupHeadNat i G).hom ≫ (α_ _ _ _).inv ≫
        (cupHeadNat i F).hom ▷ tensorHom (𝟙 a) G ≫ (α_ _ _ _).hom ≫ cupHead i c ◁ T.hom ≫
          cupHead i c ◁ tensorHom₂ (𝟙 (𝟙 a)) φ.hom := by
    simpa only [Category.assoc] using h
  calc
    _ = 𝟙 _ ⊗≫ (cupHeadNat i F).inv ▷ tensorHom (𝟙 a) G ⊗≫ F ◁ (cupHeadNat i G).inv ⊗≫
          (φ.hom ▷ cupHead i c ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫ cupHead i c ◁ (tensorId a c).inv) ⊗≫
            cupHead i c ◁ (tensorId a c).hom ⊗≫ 𝟙 (cupHead i c) := by
      calc
        _ = 𝟙 _ ⊗≫ (cupHeadNat i F).inv ▷ tensorHom (𝟙 a) G ⊗≫ F ◁ (cupHeadNat i G).inv ⊗≫
              φ.hom ▷ cupHead i c ⊗≫
                cupHead i c ◁ ((tensorId a c).inv ≫ (tensorId a c).hom) ⊗≫ 𝟙 (cupHead i c) := by
          rw [Iso.inv_hom_id]; bicategory
        _ = _ := by bicategory
    _ = 𝟙 _ ⊗≫ (cupHeadNat i F).inv ▷ tensorHom (𝟙 a) G ⊗≫
          F ◁ ((cupHeadNat i G).inv ≫ (cupHeadNat i G).hom) ⊗≫
            (cupHeadNat i F).hom ▷ tensorHom (𝟙 a) G ⊗≫ cupHead i c ◁ T.hom ⊗≫
              cupHead i c ◁ tensorHom₂ (𝟙 (𝟙 a)) φ.hom ⊗≫
                cupHead i c ◁ (tensorId a c).hom ⊗≫ 𝟙 (cupHead i c) := by
      rw [h']; bicategory
    _ = 𝟙 _ ⊗≫ ((cupHeadNat i F).inv ≫ (cupHeadNat i F).hom) ▷ tensorHom (𝟙 a) G ⊗≫
          cupHead i c ◁ (T.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) φ.hom ≫ (tensorId a c).hom) ⊗≫
            𝟙 (cupHead i c) := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

variable {m : tensorObj a a ⟶ a} {i : unit ⟶ a}
  {α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m}
  {l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom}

/-- The exchange which moves the pants to the second place carries their unit to that of the
pants behind. -/
theorem pantsSwap_leftUnit {q : ℕ} (ht : (ColourMap.transpose (m := m) q).IsNatural α l) :
    cupHead i (slots a (q + 2)) ◁ ((pantsSwap m (slots a q)).symm).hom ≫ (α_ _ _ _).inv ≫
        (cupHeadNat i (swapHead a a (slots a q))).inv ▷
          (swapHead a a (slots a (q + 1)) ≫ tensorHom (𝟙 a) (pantsHead m (slots a q))) ≫
        (α_ _ _ _).hom ≫ swapHead a a (slots a q) ◁ ((α_ _ _ _).inv ≫
          (cupSwap i (slots a (q + 1))).hom ▷ tensorHom (𝟙 a) (pantsHead m (slots a q)) ≫
            (cancelTensorLeft a (pantsLeftUnit l (slots a q))).hom) ≫ (ρ_ _).hom =
      (α_ _ _ _).inv ≫ (pantsLeftUnit l (slots a (q + 1))).hom ▷ swapHead a a (slots a q) ≫
        (λ_ _).hom := by
  have h : BicatSquare.IsCompatible
      (BicatSquare.paste (cupHeadNat i (swapHead a a (slots a q))) (pantsSwap m (slots a q)))
      (BicatSquare.id (swapHead a a (slots a q))) (pantsLeftUnit l (slots a (q + 1)))
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (cupSwap i (slots a (q + 1))) _ ≪≫
        compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (pantsLeftUnit l (slots a q)) ≪≫
          tensorId _ _) :=
    ht.absorb 0
  simp only [cancelTensorLeft]
  generalize pantsSwap m (slots a q) = ψ at h ⊢
  generalize cupHeadNat i (swapHead a a (slots a q)) = N at h ⊢
  generalize (compTensorLeft a (cupHead i (slots a (q + 1))) (pantsHead m (slots a q))) = T at h ⊢
  generalize (tensorIso (Iso.refl (𝟙 a)) (pantsLeftUnit l (slots a q))) = L at h ⊢
  generalize cupSwap i (slots a (q + 1)) = σ at h ⊢
  generalize pantsLeftUnit l (slots a (q + 1)) = ll' at h ⊢
  simp only [IsCompatible, BicatSquare.paste, BicatSquare.id, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom] at h ⊢
  calc
    _ = 𝟙 _ ⊗≫ cupHead i (slots a (q + 2)) ◁ ψ.inv ⊗≫
          N.inv ▷ (swapHead a a (slots a (q + 1)) ≫ tensorHom (𝟙 a) (pantsHead m (slots a q))) ⊗≫
          (swapHead a a (slots a q) ◁ ((α_ _ _ _).inv ≫ σ.hom ▷ _ ≫ T.hom ≫ L.hom ≫
            (tensorId a _).hom) ≫ (ρ_ _).hom ≫ (λ_ _).inv) ⊗≫
          𝟙 (swapHead a a (slots a q)) := by bicategory
    _ = 𝟙 _ ⊗≫ cupHead i (slots a (q + 2)) ◁ ψ.inv ⊗≫ (N.inv ≫ N.hom) ▷
            (swapHead a a (slots a (q + 1)) ≫ tensorHom (𝟙 a) (pantsHead m (slots a q))) ⊗≫
          cupHead i (slots a (q + 2)) ◁ ψ.hom ⊗≫ ll'.hom ▷ swapHead a a (slots a q) ⊗≫
            𝟙 (swapHead a a (slots a q)) := by rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ cupHead i (slots a (q + 2)) ◁ (ψ.inv ≫ ψ.hom) ⊗≫
          ll'.hom ▷ swapHead a a (slots a q) ⊗≫ 𝟙 (swapHead a a (slots a q)) := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

end Forest

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) (hB : D.BiadjointLaw)
  (hu : Forest.UnitsAgree D.leftUnit D.rightUnit)
  (ht : ∀ q, (Forest.ColourMap.transpose D.mul q).IsNatural D.assoc D.leftUnit)

set_option maxHeartbeats 1000000 in
-- The moves unfold to their cells.
/-- The square of a join slid past two transpositions. -/
def slideSquare (q : ℕ) :
    MoveSquare (TailMove.join D (q + 1) [])
      ((TailMove.transpose D q []).behind.seq (TailMove.transpose D (q + 1) []) rfl)
      (TailMove.transpose D q []) (TailMove.join D q []).behind where
  source := rfl
  right := rfl
  down := rfl
  target := rfl
  iso := (Forest.pantsSwap D.mul (Forest.slots D.obj q)).symm ≪≫ (α_ _ _ _).symm
  colours c := by
    obtain ⟨h, -⟩ := Forest.respects_join_transpose D.braid (ht q) c
    exact h.symm
  respects c := by
    obtain ⟨-, h⟩ := Forest.respects_join_transpose D.braid (ht q) c
    have hR := h.trans (Forest.respects_assoc _ _ _).symm
    induction c using Fin.cases with
    | zero => exact hR
    | succ c =>
      induction c using Fin.cases with
      | zero => exact hR
      | succ c =>
        induction c using Fin.cases with
        | zero => exact hR
        | succ c => exact hR
  cups :=
    slide_cups (O := Forest.addAll D.unit (q + 1)) (c := Forest.addTranspose D.unit q)
      (Forest.pantsLeftUnit D.leftUnit (Forest.slots D.obj (q + 1)))
      (Forest.pantsLeftUnit D.leftUnit (Forest.slots D.obj q))
      (Forest.pantsSwap D.mul (Forest.slots D.obj q)).symm
      (Forest.cupHeadNat D.unit _) (Forest.cupSwap D.unit (Forest.slots D.obj (q + 1)))
      (Forest.cupHeadNat D.unit _) (Forest.cupHeadNat D.unit _)
      (Canon.SymmetricMonoidalBicategoryData.cancelTensorLeft D.obj
        (Forest.pantsLeftUnit D.leftUnit (Forest.slots D.obj q)))
      (Forest.pantsSwap_leftUnit (ht q)) (Forest.cupHead_cancel D.unit _)

include hB hu ht

/-- **Joins slide past transpositions.** -/
theorem hasSlideSquares : HasSlideSquares D := by
  intro q
  refine ⟨slideSquare D ht q, ?_⟩
  have hh := dying_unit_whisker (Dr := Forest.dropAll D.counit q)
    ((congrArg (fun x => Forest.cupHead D.unit (Forest.slots D.obj (q + 1)) ◁ x ≫ _)
      (Forest.joinSplit_eq hu (counitAdjunction D hB) q)).symm.trans
      (Forest.dyingCell_joinSplit hu (counitAdjunction D hB) q))
  have key := slide_split (Forest.pantsLeftUnit D.leftUnit (Forest.slots D.obj (q + 1)))
    (Forest.pantsLeftUnit D.leftUnit (Forest.slots D.obj q))
    (Forest.capSplit D.muDagger _) (Forest.dyingCell D.nuDagger _)
    (Forest.dyingCell D.nuDagger _)
    (Forest.capSplit_dyingCell (counitAdjunction D hB) _)
    (Forest.pantsSwap D.mul (Forest.slots D.obj q)).symm
    (Forest.capHeadNat D.counit _) (Forest.cupHeadNat D.unit _)
    (Forest.dyingCell_natural D.nuDagger _)
    (Forest.capHeadNat D.counit _) (Forest.cupHeadNat D.unit _)
    (Forest.dyingCell_natural D.nuDagger _)
    (Forest.capSlide D.counit (Forest.slots D.obj (q + 1)))
    (Forest.cupSwap D.unit (Forest.slots D.obj (q + 1)))
    (Forest.capHeadNat D.counit _) (Forest.exchangeCupCap_eq D.unit D.counit _)
    (Forest.capHeadNat D.counit _)
    (Canon.SymmetricMonoidalBicategoryData.cancelTensorLeft D.obj
      (Forest.pantsLeftUnit D.leftUnit (Forest.slots D.obj q)))
    (Forest.capHead_cancel D.counit _) (Forest.pantsSwap_leftUnit (ht q)) _ hh
  have e := slide_pull key (Forest.transposeDrop D.counit q)
    (Forest.transposeDrop D.counit (q + 1)) rfl
    (tailBehind D (q := q + 1) []) rfl (tailBehind D (q := q + 2) []) rfl
  have eT := TailMove.join_inv_mate D hB hu (q := q + 1)
  have eJ := TailMove.join_inv_mate D hB hu (q := q)
  have eV : (TailMove.transpose D q []).invAt rfl rfl = (TailMove.transpose D q []).inv :=
    TailMove.invAt_rfl _
  have eV' : (TailMove.transpose D (q + 1) []).invAt rfl rfl =
      (TailMove.transpose D (q + 1) []).inv := TailMove.invAt_rfl _
  simp only [MoveSquare.IsPull]
  refine Eq.trans ?_ (e.trans ?_)
  · exact congrArg₂ (· ≫ ·)
      (congrArg (fun x => Forest.pantsHead D.mul (Forest.slots D.obj (q + 1)) ◁ x) eV) eT
  · have eW : (TailMove.join D q []).behind.invAt rfl rfl = (TailMove.join D q []).behind.inv :=
      TailMove.invAt_rfl _
    let U := (TailMove.transpose D q []).behind.seq (TailMove.transpose D (q + 1) []) rfl
    have eU : U.invAt rfl rfl = U.inv := TailMove.invAt_rfl _
    have eW' := eW.trans (congrArg (fun x => tensorHom (𝟙 D.obj)
      (TailMove.join D q []).map.hom ◁ (tailBehind D (q := q + 1) []).hom ≫ (α_ _ _ _).inv ≫
        (Forest.capHeadNat D.counit (TailMove.join D q []).map.hom).hom ▷
          tail D (q := q + 1) [] ≫ (α_ _ _ _).hom ≫
            Forest.capHead D.counit (Forest.slots D.obj (q + 2)) ◁ x ≫
              (tailBehind D (q := q + 2) []).inv) eJ)
    have eU' := eU.trans (congrArg (fun x => (α_ _ _ _).hom ≫
      (TailMove.transpose D q []).behind.map.hom ◁ x ≫
        (TailMove.transpose D q []).behind.inv) eV')
    exact (congrArg₂ (fun a b => (α_ _ _ _).inv ≫ (slideSquare D ht q).iso.hom ▷ _ ≫
      (α_ _ _ _).hom ≫ U.map.hom ◁ a ≫ b) eW' eU').symm

end BordismPresentation.Push
