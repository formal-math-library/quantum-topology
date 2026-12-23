/-
A new colour is natural.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapCells
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CupPass
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Flip
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadIdentities
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Natural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.TwoCups
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.PairExchange

/-!
# A new colour is natural

The cup at the head carries an action to the shifted action naturally.  So it carries merges,
absorptions and exchanges of colours to those behind the new slot: adding a colour is a natural
map of colours.

## Main results

* `Push.Forest.isCompatible_cupCarries`, `Push.Forest.isCompatible_cupMerge`,
  `Push.Forest.isCompatible_cupAbsorb`, `Push.Forest.isCompatible_cupPass`.
* `Push.Forest.ColourMap.isNatural_add`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  (i : unit ⟶ a)

variable {X Y : M} {p : tensorObj a X ⟶ X} {r : tensorObj a Y ⟶ Y} {F : X ⟶ Y}

/-- The cup carrying an action to the shifted action is natural. -/
theorem isCompatible_cupCarries (c : Carries p r F) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (cupHeadNat i F)) c.shift)
      (BicatSquare.paste c (cupHeadNat i F))
      (cupCarries i p) (cupCarries i r) := by
  have h := (cupSlide_natural i F).symm.pasteFaces (isCompatible_cupHeadNat_squares i c).symm
  exact ((BicatSquare.isCompatible_refl c.shift).symm.pasteLeft _).trans
    (h.trans ((isCompatible_id_paste c).pasteRight _))

/-- The cup carries a passage to the passage behind a further slot. -/
theorem isCompatible_cupPass {p r : tensorObj a X ⟶ X} (P : Carries (Forest.shift p) p r) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (cupCarries i r))
        (cupCarries i p))
      (BicatSquare.paste (cupCarries i p).shift (cupCarries i r))
      P ((swapCarries p).comp P.shift) := by
  have hid : (BicatSquare.id (𝟙 a) : BicatSquare (𝟙 a) (𝟙 a) (𝟙 a) (𝟙 a)).symm =
      BicatSquare.id (𝟙 a) := by ext; simp [unitors_equal]
  have hP : BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (u' := r) (v' := tensorHom (𝟙 a) r)
          (f' := cupHead i (tensorObj a X)) (g' := cupHead i X) (BicatSquare.id (𝟙 a))
          (cupHeadNat i r).symm)
        (cupCarries i p))
      (BicatSquare.paste (cupCarries i (Forest.shift p))
        (Iso.symm (cupHeadNat i r) :
          BicatSquare r (tensorHom (𝟙 a) r) (cupHead i (tensorObj a X)) (cupHead i X)))
      P P.shift := by
    refine BicatSquare.IsNatural.isCompatible_paste ?_
    have h := (isCompatible_cupCarries i P).rotate
    rw [← Iso.symm_hom, ← Iso.symm_hom, BicatSquare.tensor_symm, hid] at h
    exact h
  have h := (isCompatible_carriesComp (isCompatible_swapCarries_cup i p) hP).changeFaces
    ((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 a))).tensor
      (BicatSquare.isCompatible_changeEnds (λ_ r) (Iso.refl _) _))
    (BicatSquare.isCompatible_changeEnds (λ_ r) (Iso.refl _) _)
  rw [(respects_leftUnitor P).changeSides_eq, tensorIso_refl, BicatSquare.changeSides_refl] at h
  exact h

section Absorb

variable {B : Type u} [Bicategory.{w, v} B] {x y z : B} {c : x ⟶ y} {d : y ⟶ z} {σ : z ⟶ z}
  {P : z ⟶ y} {p : y ⟶ x} {c' : y ⟶ z} {W W' : y ⟶ y}

/-- Moving a cup behind one with an absorption, given the two orders of two cups and the
naturality of the square of the cup in that absorption. -/
theorem absorb_behind (N : c ≫ c' ≅ c ≫ d) (Np : p ≫ c ≅ d ≫ P) (C : c' ≫ P ≅ W) (K : d ≫ σ ≅ c')
    (S : (c' ≫ σ) ≅ 𝟙 y ≫ d) (κ : c ≫ p ≅ 𝟙 x) (κ' : W ≅ W') (T : W' ≅ 𝟙 y)
    (h₂ : (α_ c d σ).hom ≫ c ◁ K.hom ≫ N.hom =
      N.inv ▷ σ ≫ (α_ c c' σ).hom ≫ c ◁ (S.hom ≫ (λ_ d).hom))
    (hn : κ.hom ▷ c ≫ (λ_ c).hom ≫ (ρ_ c).inv ≫ c ◁ T.inv =
      (α_ c p c).hom ≫ c ◁ Np.hom ≫ (α_ c d P).inv ≫ N.inv ▷ P ≫ (α_ c c' P).hom ≫
        c ◁ C.hom ≫ c ◁ κ'.hom) :
    c ◁ ((α_ d σ P).inv ≫ K.hom ▷ P ≫ C.hom ≫ κ'.hom ≫ T.hom) ≫ (ρ_ c).hom ≫ (λ_ c).inv =
      (c ◁ (α_ d σ P).inv ≫ (α_ c (d ≫ σ) P).inv ≫ (α_ c d σ).inv ▷ P ≫
        N.inv ▷ σ ▷ P ≫ (α_ c c' σ).hom ▷ P ≫ (α_ c (c' ≫ σ) P).hom ≫
        c ◁ (S.hom ▷ P ≫ (α_ _ d P).hom ≫ (λ_ _).hom ≫ Np.inv) ≫ (α_ c p c).inv) ≫ κ.hom ▷ c := by
  have hn' : c ◁ C.inv ⊗≫ N.hom ▷ P ⊗≫ c ◁ Np.inv ⊗≫ κ.hom ▷ c ⊗≫ 𝟙 c =
      c ◁ κ'.hom ⊗≫ c ◁ T.hom ⊗≫ 𝟙 c := by
    calc
      _ = c ◁ C.inv ⊗≫ N.hom ▷ P ⊗≫ c ◁ Np.inv ⊗≫
            κ.hom ▷ c ⊗≫ c ◁ (T.inv ≫ T.hom) ⊗≫ 𝟙 c := by
        rw [Iso.inv_hom_id]; bicategory
      _ = c ◁ C.inv ⊗≫ N.hom ▷ P ⊗≫ c ◁ Np.inv ⊗≫
            (κ.hom ▷ c ≫ (λ_ c).hom ≫ (ρ_ c).inv ≫ c ◁ T.inv) ⊗≫ c ◁ T.hom ⊗≫ 𝟙 c := by
        bicategory
      _ = c ◁ C.inv ⊗≫ N.hom ▷ P ⊗≫ c ◁ (Np.inv ≫ Np.hom) ⊗≫ N.inv ▷ P ⊗≫ c ◁ C.hom ⊗≫
            c ◁ κ'.hom ⊗≫ c ◁ T.hom ⊗≫ 𝟙 c := by rw [hn]; bicategory
      _ = c ◁ C.inv ⊗≫ (N.hom ≫ N.inv) ▷ P ⊗≫ c ◁ C.hom ⊗≫
            c ◁ κ'.hom ⊗≫ c ◁ T.hom ⊗≫ 𝟙 c := by rw [Iso.inv_hom_id]; bicategory
      _ = c ◁ (C.inv ≫ C.hom) ⊗≫ c ◁ κ'.hom ⊗≫ c ◁ T.hom ⊗≫ 𝟙 c := by
        rw [Iso.hom_inv_id]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  calc
    _ = 𝟙 _ ⊗≫ c ◁ K.hom ▷ P ⊗≫ c ◁ C.hom ⊗≫
          (c ◁ κ'.hom ⊗≫ c ◁ T.hom ⊗≫ 𝟙 c) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ c ◁ K.hom ▷ P ⊗≫ c ◁ (C.hom ≫ C.inv) ⊗≫ N.hom ▷ P ⊗≫
          c ◁ Np.inv ⊗≫ κ.hom ▷ c ⊗≫ 𝟙 _ := by rw [← hn']; bicategory
    _ = 𝟙 _ ⊗≫ ((α_ c d σ).hom ≫ c ◁ K.hom ≫ N.hom) ▷ P ⊗≫
          c ◁ Np.inv ⊗≫ κ.hom ▷ c ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [h₂]; bicategory

end Absorb

/-- The cup carries an absorption to the absorption behind a further slot. -/
theorem isCompatible_cupAbsorb {p : tensorObj a X ⟶ X} (κ : cupHead i X ≫ p ≅ 𝟙 X) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (cupHeadNat i (cupHead i X)) (cupCarries i p))
      (BicatSquare.id (cupHead i X)) κ
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (cupSwap i X) (tensorHom (𝟙 a) p) ≪≫
        compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) κ ≪≫ tensorId _ _) := by
  have h₂ := congrArg Iso.hom (twoCups_eq i i X)
  simp only [twoCupsMoved, twoCupsPassed] at h₂
  rw [show cupMoved i a X = cupSwap i X from rfl, show cupPassing i a X = cupSlide i X from rfl]
    at h₂
  have hn := cupHeadNat_natural (i := i) κ.hom
  rw [cupHeadNat_comp, cupHeadNat_id] at hn
  simp only [BicatSquare.IsNatural] at hn
  rw [show tensorHom₂ (𝟙 (𝟙 a)) κ.hom = (tensorIso (Iso.refl (𝟙 a)) κ).hom from rfl] at hn
  simp only [BicatSquare.IsCompatible, cupCarries]
  refine Eq.trans ?_ ((absorb_behind (cupHeadNat i (cupHead i X)).symm (cupHeadNat i p)
    (compTensorLeft a (cupHead i X) p) (cupSwap i X) (cupSlide i X).symm κ
    (tensorIso (Iso.refl (𝟙 a)) κ) (tensorId a X) (by simpa using h₂) ?_).trans ?_)
  · simp
  · simpa using hn
  · dsimp [BicatSquare.paste, BicatSquare.changeEnds, whiskerLeftIso, whiskerRightIso]
    bicategory

section Merge

variable {B : Type u} [Bicategory.{w, v} B] {X₀ X₁ Y₀ Y₁ : B} {pX : X₀ ⟶ X₁} {pY sh : Y₀ ⟶ Y₁}
  {cc c₀ cY : X₀ ⟶ Y₀} {c₁ cX : X₁ ⟶ Y₁} {S T : Y₀ ⟶ Y₀} {σ : Y₁ ⟶ Y₁} {ι : X₀ ⟶ X₀}

/-- Pants slid past a cup, rearranged as a cube, given the slide and its square on inverses. -/
theorem cupSlideCube_eq (jι : ι ≅ 𝟙 X₀) (I : σ ≫ σ ≅ 𝟙 Y₁) (u : 𝟙 Y₀ ≅ (S ≫ T) ≫ (T ≫ S))
    (P : (S ≫ T) ≫ pY ≅ sh ≫ σ) (K : pY ≫ σ ≅ (T ≫ S) ≫ sh) (N : cc ≫ pY ≅ pX ≫ c₁)
    (N₀ : pX ≫ cX ≅ cY ≫ sh) (ζ : cc ≅ cY ≫ (S ≫ T)) (φ : cX ≫ σ ≅ c₁) (f : c₁ ≫ σ ≅ 𝟙 X₁ ≫ cX)
    (τ : cc ≫ T ≅ ι ≫ c₀) (g : c₀ ≫ S ≅ 𝟙 X₀ ≫ cY)
    (hK : (S ≫ T) ◁ K.hom = (α_ _ _ σ).inv ≫ P.hom ▷ σ ≫ (α_ _ _ _).hom ≫ sh ◁ I.hom ≫
      (ρ_ sh).hom ≫ (λ_ sh).inv ≫ u.hom ▷ sh ≫ (α_ _ _ _).hom)
    (hN : N.hom = ζ.hom ▷ pY ≫ (α_ _ _ _).hom ≫ cY ◁ P.hom ≫ (α_ _ _ _).inv ≫ N₀.inv ▷ σ ≫
      (α_ _ _ _).hom ≫ pX ◁ φ.hom)
    (hA : φ.hom ▷ σ ≫ f.hom = (α_ _ _ _).hom ≫ cX ◁ I.hom ≫ (ρ_ cX).hom ≫ (λ_ cX).inv)
    (hB : cY ◁ u.hom ≫ (α_ _ _ _).inv ≫ ζ.inv ▷ (T ≫ S) ≫ (α_ _ _ _).inv ≫ τ.hom ▷ S ≫
      (α_ _ _ _).hom ≫ ι ◁ (g.hom ≫ (λ_ cY).hom) ≫ jι.hom ▷ cY ≫ (λ_ cY).hom = (ρ_ cY).hom) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (τ : BicatSquare ι T cc c₀)
        (BicatSquare.changeEnds (λ_ pX) (Iso.refl _)
          (BicatSquare.paste (g : BicatSquare (𝟙 X₀) S c₀ cY)
            (N₀.symm : BicatSquare pX sh cY cX))))
      (BicatSquare.paste (N : BicatSquare pX pY cc c₁) (f : BicatSquare (𝟙 X₁) σ c₁ cX))
      (whiskerRightIso jι pX ≪≫ λ_ pX ≪≫ (ρ_ pX).symm) ((α_ _ _ _).symm ≪≫ K.symm) := by
  simp only [BicatSquare.IsCompatible]
  dsimp [BicatSquare.changeEnds, BicatSquare.paste, whiskerLeftIso, whiskerRightIso]
  have hccK : cc ◁ K.hom =
      ζ.hom ▷ (pY ≫ σ) ≫ (α_ _ _ _).hom ≫ cY ◁ ((S ≫ T) ◁ K.hom) ≫ (α_ _ _ _).inv ≫
        ζ.inv ▷ ((T ≫ S) ≫ sh) := by
    rw [← comp_whiskerLeft_assoc, ← whisker_exchange_assoc]
    simp
  have key : (α_ cc pY σ).inv ≫ N.hom ▷ σ ≫ (α_ _ _ _).hom ≫ pX ◁ f.hom =
      cc ◁ K.hom ⊗≫ τ.hom ▷ S ▷ sh ⊗≫ ι ◁ g.hom ▷ sh ⊗≫ ι ◁ N₀.inv ⊗≫
        jι.hom ▷ (pX ≫ cX) ⊗≫ 𝟙 _ := by
    rw [hccK, hK]
    calc
      _ = 𝟙 _ ⊗≫ ζ.hom ▷ (pY ≫ σ) ⊗≫ cY ◁ P.hom ▷ σ ⊗≫ N₀.inv ▷ σ ▷ σ ⊗≫
            pX ◁ (φ.hom ▷ σ ≫ f.hom) ⊗≫ 𝟙 _ := by rw [hN]; bicategory
      _ = 𝟙 _ ⊗≫ ζ.hom ▷ (pY ≫ σ) ⊗≫ cY ◁ P.hom ▷ σ ⊗≫
            (N₀.inv ▷ (σ ≫ σ) ≫ (pX ≫ cX) ◁ I.hom) ⊗≫ 𝟙 _ := by rw [hA]; bicategory
      _ = 𝟙 _ ⊗≫ ζ.hom ▷ (pY ≫ σ) ⊗≫ cY ◁ P.hom ▷ σ ⊗≫ cY ◁ sh ◁ I.hom ⊗≫
            (ρ_ cY).hom ▷ sh ⊗≫ N₀.inv ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ ζ.hom ▷ (pY ≫ σ) ⊗≫ cY ◁ P.hom ▷ σ ⊗≫ cY ◁ sh ◁ I.hom ⊗≫
            cY ◁ u.hom ▷ sh ⊗≫ ζ.inv ▷ ((T ≫ S) ≫ sh) ⊗≫ τ.hom ▷ S ▷ sh ⊗≫ ι ◁ g.hom ▷ sh ⊗≫
            (jι.hom ▷ (cY ≫ sh) ≫ 𝟙 X₀ ◁ N₀.inv) ⊗≫ 𝟙 _ := by rw [← hB]; bicategory
      _ = _ := by rw [← whisker_exchange]; bicategory
  calc
    _ = cc ◁ ((α_ _ _ _).inv ≫ K.inv) ⊗≫
          ((α_ cc pY σ).inv ≫ N.hom ▷ σ ≫ (α_ _ _ _).hom ≫ pX ◁ f.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ cc ◁ (K.inv ≫ K.hom) ⊗≫ τ.hom ▷ S ▷ sh ⊗≫ ι ◁ g.hom ▷ sh ⊗≫ ι ◁ N₀.inv ⊗≫
          jι.hom ▷ (pX ≫ cX) ⊗≫ 𝟙 _ := by rw [key]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The two units of the exchanges cancel against the two ways of moving a cup. -/
theorem cupUnit_eq (jι : ι ≅ 𝟙 X₀) (I₀ : S ≫ S ≅ 𝟙 Y₀) (J : T ≫ T ≅ 𝟙 Y₀)
    (φ : cY ≫ S ≅ c₀) (ψ : c₀ ≫ T ≅ cc) (τ : cc ≫ T ≅ ι ≫ c₀) (g : c₀ ≫ S ≅ 𝟙 X₀ ≫ cY)
    (hg : φ.hom ▷ S ≫ g.hom = (α_ _ _ _).hom ≫ cY ◁ I₀.hom ≫ (ρ_ cY).hom ≫ (λ_ cY).inv)
    (hτ : ψ.hom ▷ T ≫ τ.hom =
      (α_ _ _ _).hom ≫ c₀ ◁ J.hom ≫ (ρ_ c₀).hom ≫ (λ_ c₀).inv ≫ jι.inv ▷ c₀) :
    cY ◁ (I₀.inv ≫ S ◁ ((λ_ S).inv ≫ J.inv ▷ S ≫ (α_ T T S).hom) ≫ (α_ S T (T ≫ S)).inv) ≫
      (α_ _ _ _).inv ≫ ((α_ cY S T).inv ≫ φ.hom ▷ T ≫ ψ.hom) ▷ (T ≫ S) ≫ (α_ _ _ _).inv ≫
      τ.hom ▷ S ≫ (α_ _ _ _).hom ≫ ι ◁ (g.hom ≫ (λ_ cY).hom) ≫ jι.hom ▷ cY ≫ (λ_ cY).hom =
    (ρ_ cY).hom := by
  calc
    _ = 𝟙 _ ⊗≫ cY ◁ I₀.inv ⊗≫ cY ◁ S ◁ J.inv ▷ S ⊗≫ φ.hom ▷ T ▷ T ▷ S ⊗≫
          (ψ.hom ▷ T ≫ τ.hom) ▷ S ⊗≫ ι ◁ g.hom ⊗≫ jι.hom ▷ cY ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ cY ◁ I₀.inv ⊗≫ cY ◁ S ◁ J.inv ▷ S ⊗≫
          (φ.hom ▷ (T ≫ T) ≫ c₀ ◁ J.hom) ▷ S ⊗≫ jι.inv ▷ c₀ ▷ S ⊗≫ ι ◁ g.hom ⊗≫
          jι.hom ▷ cY ⊗≫ 𝟙 _ := by rw [hτ]; bicategory
    _ = 𝟙 _ ⊗≫ cY ◁ I₀.inv ⊗≫ cY ◁ S ◁ (J.inv ≫ J.hom) ▷ S ⊗≫ φ.hom ▷ S ⊗≫
          (jι.inv ▷ (c₀ ≫ S) ≫ ι ◁ g.hom) ⊗≫ jι.hom ▷ cY ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ cY ◁ I₀.inv ⊗≫ (φ.hom ▷ S ≫ g.hom) ⊗≫
          (jι.inv ≫ jι.hom) ▷ cY ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, ← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ cY ◁ (I₀.inv ≫ I₀.hom) ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id, hg]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A cup moved past an exchange and back. -/
theorem moved_slide_eq {P Q : B} {c : P ⟶ Q} {d : P ⟶ Q} {s : Q ⟶ Q} (I : s ≫ s ≅ 𝟙 Q)
    (w : 𝟙 P ≫ c ≅ d ≫ s) (z : I.hom ▷ s ≫ (λ_ s).hom = (α_ s s s).hom ≫ s ◁ I.hom ≫ (ρ_ s).hom) :
    (whiskerRightIso ((λ_ c).symm ≪≫ w) s ≪≫ α_ d s s ≪≫ whiskerLeftIso d I ≪≫ ρ_ d).hom ▷ s ≫
        w.inv =
      (α_ c s s).hom ≫ c ◁ I.hom ≫ (ρ_ c).hom ≫ (λ_ c).inv := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ w.hom ▷ s ▷ s ⊗≫ d ◁ (I.hom ▷ s ≫ (λ_ s).hom) ⊗≫ w.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (w.hom ▷ (s ≫ s) ≫ (d ≫ s) ◁ I.hom) ⊗≫ w.inv ⊗≫ 𝟙 _ := by rw [z]; bicategory
    _ = 𝟙 _ ⊗≫ c ◁ I.hom ⊗≫ (w.hom ≫ w.inv) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

end Merge

/-- Moving a cup behind a factor and sliding it back cancels the two exchanges. -/
theorem cupSwap_slide (X : M) :
    (cupSwap i X).hom ▷ swapHead a a X ≫ (cupSlide i X).inv =
      (α_ _ _ _).hom ≫ cupHead i (tensorObj a X) ◁ (swapHeadInvolution a a X).hom ≫
        (ρ_ _).hom ≫ (λ_ _).inv :=
  moved_slide_eq _ _ (isZigzag_swapHeadInvolution a a X)

/-- A factor in front of a cup moved past an exchange and back. -/
theorem tensorLeft_moved_slide {P Q : M} {c d : P ⟶ Q} {s : Q ⟶ Q} (I : s ≫ s ≅ 𝟙 Q)
    (φ : c ≫ s ≅ d) (f : d ≫ s ≅ 𝟙 P ≫ c)
    (h : φ.hom ▷ s ≫ f.hom = (α_ c s s).hom ≫ c ◁ I.hom ≫ (ρ_ c).hom ≫ (λ_ c).inv) :
    (compTensorLeft a c s ≪≫ tensorIso (Iso.refl _) φ).hom ▷ tensorHom (𝟙 a) s ≫
        (compTensorLeft a d s ≪≫ tensorIso (Iso.refl _) f ≪≫ (compTensorLeft a (𝟙 P) c).symm).hom =
      (α_ _ _ _).hom ≫ tensorHom (𝟙 a) c ◁ (cancelTensorLeft a I).hom ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫
        (tensorId a P).inv ▷ tensorHom (𝟙 a) c := by
  change ((compTensorLeft a c s).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) φ.hom) ▷ _ ≫
      (compTensorLeft a d s).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) f.hom ≫ (compTensorLeft a (𝟙 P) c).inv =
    _ ≫ _ ◁ ((compTensorLeft a s s).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) I.hom ≫ (tensorId a Q).hom) ≫ _
  rw [comp_whiskerRight, Category.assoc,
    ← Category.assoc (tensorHom₂ (𝟙 (𝟙 a)) φ.hom ▷ _),
    HomFunctor.compTensorLeft_natural_left, Category.assoc,
    ← Category.assoc (tensorHom₂ (𝟙 (𝟙 a)) (φ.hom ▷ s)), ← HomFunctor.tensorHom₂_comp,
    Category.id_comp, h]
  have split : ∀ {U V W : P ⟶ Q} (η : U ⟶ V) (θ : V ⟶ W),
      tensorHom₂ (𝟙 (𝟙 a)) (η ≫ θ) = tensorHom₂ (𝟙 (𝟙 a)) η ≫ tensorHom₂ (𝟙 (𝟙 a)) θ := by
    intro U V W η θ
    rw [← HomFunctor.tensorHom₂_comp, Category.id_comp]
  have hl : tensorHom₂ (𝟙 (𝟙 a)) (λ_ c).inv ≫ (compTensorLeft a (𝟙 P) c).inv =
      (λ_ (tensorHom (𝟙 a) c)).inv ≫ (tensorId a P).inv ▷ tensorHom (𝟙 a) c := by
    rw [← cancel_mono (compTensorLeft a (𝟙 P) c).hom,
      ← cancel_mono (tensorIso (Iso.refl (𝟙 a)) (λ_ c)).hom]
    change _ ≫ tensorHom₂ (𝟙 (𝟙 a)) (λ_ c).hom = _ ≫ tensorHom₂ (𝟙 (𝟙 a)) (λ_ c).hom
    simp only [Category.assoc, compTensorLeft_id_comp, Iso.inv_hom_id, Category.id_comp]
    rw [← split, Iso.inv_hom_id]
    exact HomFunctor.tensorHom₂_id _ _
  rw [split, split, split]
  simp only [Category.assoc, hl]
  rw [reassoc_of% compTensorLeft_assoc a c s s,
    ← reassoc_of% HomFunctor.compTensorLeft_natural_right a c I.hom]
  have hr := compTensorLeft_comp_id a c
  simp only [← hr, Bicategory.whiskerLeft_comp, Category.assoc, whiskerLeft_hom_inv_assoc]

/-- A cup and pants in either order, as a cube. -/
theorem isCompatible_pantsSwap_cup (m : tensorObj a a ⟶ a) (X : M) :
    BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 a))
          (Iso.symm (cupSlide i X) :
            BicatSquare (𝟙 (tensorObj a X)) (swapHead a a X) (tensorHom (𝟙 a) (cupHead i X))
              (cupHead i (tensorObj a X))))
        (cupCarries i (pantsHead m X)))
      (BicatSquare.paste (pantsHeadNat m (cupHead i X))
        (Iso.symm (cupSlide i X) :
          BicatSquare (𝟙 (tensorObj a X)) (swapHead a a X) (tensorHom (𝟙 a) (cupHead i X))
            (cupHead i (tensorObj a X))))
      (Carries.id (pantsHead m X)) (pantsSwap m X) := by
  have hC : Carries.id (pantsHead m X) = whiskerRightIso (tensorId a (tensorObj a X)) _ ≪≫ λ_ _ ≪≫
      (ρ_ _).symm := by
    ext
    simp [Carries.id, BicatSquare.changeSides, BicatSquare.idSides]
  rw [hC]
  refine cupSlideCube_eq (tensorId a (tensorObj a X)) (swapHeadInvolution a a X)
    (swapPairInverse X).unit (pantsSlide m X) _ (pantsHeadNat m (cupHead i X))
    (cupHeadNat i (pantsHead m X))
    (tensorIso (Iso.refl _) (cupSwap i X).symm ≪≫
      (compTensorLeft a _ _).symm ≪≫ whiskerRightIso (cupSwap i (tensorObj a X)).symm _ ≪≫
        α_ _ _ _)
    (cupSwap i X) (cupSlide i X).symm _ _ ?_ ?_ (cupSwap_slide i X) ?_
  · refine Eq.trans (WeakInverse.whiskerLeft_whiskerLeftPreimage _ _) ?_
    simp
  · rw [show pantsHeadNat m (cupHead i X) = cupPantsSlide i m X from (cupPantsSlide_eq i m X).symm]
    rfl
  · refine Eq.trans ?_ (cupUnit_eq (tensorId a (tensorObj a X))
      (swapHeadInvolution a a (tensorObj a X)) (cancelTensorLeft a (swapHeadInvolution a a X))
      (cupSwap i (tensorObj a X))
      (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (cupSwap i X))
      (BicatSquare.tensor (BicatSquare.id (𝟙 a))
        (Iso.symm (cupSlide i X) :
          BicatSquare (𝟙 (tensorObj a X)) (swapHead a a X) (tensorHom (𝟙 a) (cupHead i X))
            (cupHead i (tensorObj a X))))
      (cupSlide i (tensorObj a X)).symm
      (cupSwap_slide i (tensorObj a X)) ?_)
    · simp [swapPairInverse]
    · rw [tensor_id_square]
      exact tensorLeft_moved_slide _ _ _ (cupSwap_slide i X)


variable {m : tensorObj a a ⟶ a}
  (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)
  (l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom) {q : ℕ}

/-- The cup carries the merge of a colour to its merge behind the new slot. -/
theorem isCompatible_cupMerge (c : Fin q) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (cupCarries i (act m q c)))
        (cupCarries i (act m q c)))
      (BicatSquare.paste (pantsHeadNat m (cupHead i (slots a q))) (cupCarries i (act m q c)))
      (merge m α q c) (merge m α (q + 1) c.succ) := by
  let A := act m q c
  have hid : (BicatSquare.id (𝟙 a) : BicatSquare (𝟙 a) (𝟙 a) (𝟙 a) (𝟙 a)).symm =
      BicatSquare.id (𝟙 a) := by ext; simp [unitors_equal]
  have hP : BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (u' := A) (v' := tensorHom (𝟙 a) A)
          (f' := cupHead i (slots a (q + 1))) (g' := cupHead i (slots a q))
          (BicatSquare.id (𝟙 a)) (cupHeadNat i A).symm)
        (cupCarries i A))
      (BicatSquare.paste (cupCarries i (pantsHead m (slots a q)))
        (Iso.symm (cupHeadNat i A) :
          BicatSquare A (tensorHom (𝟙 a) A) (cupHead i (slots a (q + 1))) (cupHead i (slots a q))))
      (merge m α q c) (merge m α q c).shift := by
    refine BicatSquare.IsNatural.isCompatible_paste ?_
    have h := (isCompatible_cupCarries i (merge m α q c)).rotate
    rw [← Iso.symm_hom, ← Iso.symm_hom, BicatSquare.tensor_symm, hid] at h
    exact h
  have h := (isCompatible_carriesComp (isCompatible_pantsSwap_cup i m (slots a q)) hP).changeFaces
    ((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 a))).tensor
      (BicatSquare.isCompatible_changeEnds (λ_ A) (Iso.refl _) _))
    (BicatSquare.isCompatible_changeEnds (λ_ A) (Iso.refl _) _)
  rw [(respects_leftUnitor (merge m α q c)).changeSides_eq, tensorIso_refl,
    BicatSquare.changeSides_refl] at h
  exact h

/-- **Adding a colour is natural.** -/
theorem ColourMap.isNatural_add (q : ℕ) : (ColourMap.add m i q).IsNatural α l where
  merge c := isCompatible_cupMerge i α c
  absorb c := isCompatible_cupAbsorb i (absorb m l q c)
  pass c d h h' := by
    change BicatSquare.IsCompatible _ _ _ (passDistinct m (q + 1) c.succ d.succ _)
    rw [passDistinct_succ_succ m c d h]
    exact isCompatible_cupPass i (passDistinct m q c d h)

end BordismPresentation.Push.Forest
