/-
The flip of an exchange undoes it, and the merge absorbs both.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CupPass
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.HandleRow
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeInvolution

/-!
# Exchanges by flips

An exchange followed by the exchange by the flip is the move which changes nothing, by the
cancellation of the two exchanges.  So the merge of two letters of one colour absorbs the exchange
by the flip as it absorbs the exchange.

## Main results

* `Push.Move.agrees_exchange_flip`: an exchange and its flip cancel.
* `Push.hasFlipAbsorbed`: the merge absorbs the flip.
-/

universe w v u₁ u

open CategoryTheory Bicategory CategoryTheory.Prod
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

section Agreement

variable {B : Type u₁} [Bicategory.{w, v} B] {X Y Y' Y'' Z : B} {f : Y ⟶ X} {f' : Y' ⟶ X}
  {f'' : Y'' ⟶ X} {g : Z ⟶ X}

/-- Agreement is transitive. -/
theorem Move.Agrees.trans {μ ν ρ : Move f f'} (h : Agrees μ ν) (h' : Agrees ν ρ) :
    Agrees μ ρ := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨θ', hθ'⟩ := h'
  exact ⟨θ ≪≫ θ', by rw [hθ, hθ']; ext; simp⟩

/-- Agreement is symmetric. -/
theorem Move.Agrees.symm {μ ν : Move f f'} (h : Agrees μ ν) : Agrees ν μ := by
  obtain ⟨θ, hθ⟩ := h
  exact ⟨θ.symm, by rw [hθ]; ext; simp⟩

/-- Agreeing moves stay so after a further move. -/
theorem Move.Agrees.comp_right {μ ν : Move f f'} (h : Agrees μ ν) (ρ : Move f' f'') :
    Agrees (μ.comp ρ) (ν.comp ρ) := by
  obtain ⟨θ, hθ⟩ := h
  exact ⟨whiskerLeftIso ρ.map θ, by ext; simp [Move.comp, hθ]⟩

/-- Agreeing moves stay so before a further move. -/
theorem Move.Agrees.comp_left {μ ν : Move f' f''} (ρ : Move f f') (h : Agrees μ ν) :
    Agrees (ρ.comp μ) (ρ.comp ν) := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨whiskerRightIso θ ρ.map, ?_⟩
  ext
  simp only [Move.comp, hθ, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [whisker_exchange_assoc]
  simp

/-- Composition of moves is associative. -/
theorem Move.agrees_assoc (μ : Move f f') (ν : Move f' f'') (ρ : Move f'' g) :
    Agrees ((μ.comp ν).comp ρ) (μ.comp (ν.comp ρ)) :=
  ⟨(α_ _ _ _).symm, by ext; simp [Move.comp]⟩

/-- The move which changes nothing is neutral. -/
theorem Move.agrees_comp_refl (μ : Move f f') : Agrees (μ.comp (Move.refl f')) μ :=
  ⟨λ_ _, by ext; simp [Move.comp, Move.refl]⟩

end Agreement

/-- Two exchanges of a square and its flip cancel with the cancellations. -/
theorem exchangeFlipChase {B : Type u₁} [Bicategory.{w, v} B] {Y₂ X₂ X₁ X₀ : B} {S : Y₂ ⟶ Y₂}
    {T : X₂ ⟶ X₂} {P : Y₂ ⟶ X₂} {A A' : X₂ ⟶ X₁} {R R' : X₁ ⟶ X₀} {Q Q' : Y₂ ⟶ X₁}
    (N : P ≫ T ≅ S ≫ P) (I : S ≫ S ≅ 𝟙 Y₂) (J : T ≫ T ≅ 𝟙 X₂) (C : P ≫ A ≅ Q) (C' : P ≫ A' ≅ Q')
    (σ : A' ≫ R ≅ (T ≫ A) ≫ R')
    (h : I.hom ▷ P ≫ (λ_ P).hom ≫ (ρ_ P).inv =
      ((α_ S S P).hom ≫ S ◁ N.inv ≫ (α_ S P T).inv ≫ N.inv ▷ T ≫ (α_ P T T).hom) ≫
        P ◁ J.hom) :
    (α_ S S (Q ≫ R')).hom ≫
      S ◁ ((α_ S Q R').inv ≫ (S ◁ C.inv ≫ (α_ S P A).inv ≫ N.inv ▷ A ≫ (α_ P T A).hom) ▷ R' ≫
          (α_ P (T ≫ A) R').hom ≫ P ◁ σ.inv ≫ (α_ P A' R).inv ≫ C'.hom ▷ R) ≫
        (α_ S Q' R).inv ≫
          (S ◁ C'.inv ≫ (α_ S P A').inv ≫ N.inv ▷ A' ≫ (α_ P T A').hom) ▷ R ≫
            (α_ P (T ≫ A') R).hom ≫
              P ◁ (((((α_ T A' R).hom ≫ T ◁ (σ.hom ≫ (α_ T A R').hom)) ≫
                  (α_ T T (A ≫ R')).inv) ≫ J.hom ▷ (A ≫ R')) ≫ (λ_ (A ≫ R')).hom) ≫
                (α_ P A R').inv ≫ C.hom ▷ R' =
      I.hom ▷ (Q ≫ R') ≫ (λ_ (Q ≫ R')).hom := by
  calc
    _ = 𝟙 _ ⊗≫ S ◁ S ◁ C.inv ▷ R' ⊗≫ S ◁ N.inv ▷ A ▷ R' ⊗≫ (S ≫ P) ◁ σ.inv ⊗≫
          S ◁ (C'.hom ≫ C'.inv) ▷ R ⊗≫ N.inv ▷ (A' ≫ R) ⊗≫ P ◁ T ◁ σ.hom ⊗≫
          P ◁ J.hom ▷ A ▷ R' ⊗≫ C.hom ▷ R' := by bicategory
    _ = 𝟙 _ ⊗≫ S ◁ S ◁ C.inv ▷ R' ⊗≫ S ◁ N.inv ▷ A ▷ R' ⊗≫
          ((S ≫ P) ◁ σ.inv ≫ N.inv ▷ (A' ≫ R)) ⊗≫ P ◁ T ◁ σ.hom ⊗≫
          P ◁ J.hom ▷ A ▷ R' ⊗≫ C.hom ▷ R' := by rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ S ◁ S ◁ C.inv ▷ R' ⊗≫ S ◁ N.inv ▷ A ▷ R' ⊗≫
          N.inv ▷ ((T ≫ A) ≫ R') ⊗≫ P ◁ T ◁ (σ.inv ≫ σ.hom) ⊗≫
          P ◁ J.hom ▷ A ▷ R' ⊗≫ C.hom ▷ R' := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ S ◁ S ◁ C.inv ▷ R' ⊗≫
          (((α_ S S P).hom ≫ S ◁ N.inv ≫ (α_ S P T).inv ≫ N.inv ▷ T ≫ (α_ P T T).hom) ≫
            P ◁ J.hom) ▷ A ▷ R' ⊗≫ C.hom ▷ R' := by rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ ((S ≫ S) ◁ C.inv ≫ I.hom ▷ (P ≫ A)) ▷ R' ⊗≫ C.hom ▷ R' := by
      rw [← h]; bicategory
    _ = 𝟙 _ ⊗≫ I.hom ▷ Q ▷ R' ⊗≫ (C.inv ≫ C.hom) ▷ R' := by rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

variable {M : Type u₁} [Bicategory.{w, v} M] [Canon.SymmetricMonoidalBicategory M] {a X Y : M}
  {p p' : tensorObj a X ⟶ X} {f : Y ⟶ X}

/-- **An exchange and the exchange by its flip cancel.** -/
theorem Move.agrees_exchange_flip (σ₀ : Forest.Carries (Forest.shift p) p p') :
    Agrees ((Move.exchange f σ₀).comp (Move.exchange f σ₀.flip))
      (Move.refl (cons p' (cons p f))) := by
  refine ⟨swapHeadInvolution a a Y, Iso.ext ?_⟩
  have k := swapHeadInvolution_natural (𝟙 a) (𝟙 a) f
  simp only [BicatSquare.IsCompatible] at k
  simp only [Move.comp, Move.exchange, Move.refl, Forest.Carries.flip]
  generalize swapHeadNat (𝟙 a) (𝟙 a) f = N at k ⊢
  generalize swapHeadInvolution a a Y = I at k ⊢
  generalize swapHeadInvolution a a X = J at k ⊢
  generalize compTensorLeft a (tensorHom (𝟙 a) f) p = C
  generalize compTensorLeft a (tensorHom (𝟙 a) f) p' = C'
  dsimp [whiskerLeftIso, whiskerRightIso] at k ⊢
  have h := Forest.square_twice_cancel N I J k
  exact exchangeFlipChase N I J C C' σ₀ h

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q : ℕ}

/-- **The merge absorbs the exchange by the flip.** -/
theorem hasFlipAbsorbed (hl : HasPlanarColourLaws D (q + 1)) :
    HasFlipAbsorbed.{w, v, u₁, u} D q := fun L => by
  let f := row D.mul D.unit (0 : Fin (q + 1)) L
  let σ := Forest.pass D.mul D.assoc D.braid (q + 1) 0 0
  have hm := (hl.self 0).exchange_merge f
  exact (hm.symm.comp_right _).trans ((Move.agrees_assoc _ _ _).trans
    ((Move.Agrees.comp_left _ (Move.agrees_exchange_flip σ)).trans (Move.agrees_comp_refl _)))

end BordismPresentation.Push
