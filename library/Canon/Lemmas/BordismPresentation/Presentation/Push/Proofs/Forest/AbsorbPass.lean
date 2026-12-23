/-
The absorption of a cup respects the passages of colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.ActMap
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.JoinUnit
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Flip

/-!
# Absorptions respect passages

A cup multiplied into a colour disappears.  So does a cup slid past a letter of a second colour
and multiplied into the first after the two colours pass: the absorption respects the passage.
For two different colours this is the naturality of the action of a colour, for one colour that
of the reversed passage, which starts from the compatibility of the braiding with the unit.

## Main results

* `Push.Forest.isCompatible_absorb_passBack`, `Push.Forest.respects_absorb_pass`.
* `Push.Forest.exchangeCell_unitCell`: a cup slid past a letter on open forests.
-/

universe o w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

open SymmetricMonoidalHomomorphism (leftTensoring)

section Abstract

variable {B : Type u} [Bicategory.{w, v} B]

/-- The image of a square undone and followed by a cancellation. -/
theorem mapPseudofunctor_unitCell {C : Type u} [Bicategory.{w, v} C] (Φ : B ⥤ᵖ C) {y x y' x' : B}
    {c : y ⟶ y'} {c₀ : x ⟶ x'} {O : y ⟶ x} {O' : y' ⟶ x'} {A : x' ⟶ x} (n : BicatSquare c c₀ O O')
    (L : c₀ ≫ A ≅ 𝟙 x) :
    Φ.map c ◁ (Φ.mapComp O' A).inv ≫ (Φ.mapComp c (O' ≫ A)).inv ≫
        Φ.map₂ ((α_ c O' A).inv ≫ n.inv ▷ A ≫ (α_ O c₀ A).hom ≫ O ◁ L.hom ≫ (ρ_ O).hom) =
      (α_ _ _ _).inv ≫ (mapPseudofunctor Φ n).inv ▷ Φ.map A ≫ (α_ _ _ _).hom ≫
        Φ.map O ◁ ((Φ.mapComp c₀ A).inv ≫ Φ.map₂ L.hom ≫ (Φ.mapId x).hom) ≫ (ρ_ _).hom := by
  rw [Φ.map₂_comp, Φ.map₂_comp, Φ.map₂_comp, Φ.map₂_comp, Φ.map₂_whisker_left,
    Φ.map₂_whisker_right, Φ.map₂_right_unitor, Φ.map₂_associator, map₂_associator_inv]
  simp [BicatSquare.mapPseudofunctor]

variable {W W₂ X' X₂ X : B} {U K : W ⟶ W₂} {σ : W₂ ⟶ W₂} {f : W ⟶ X'} {F₂ : W₂ ⟶ X₂}
  {U₀ K₀ : X' ⟶ X₂} {σ₀ : X₂ ⟶ X₂} {p A : X' ⟶ X} {u : X ⟶ X'} {tp tA : X₂ ⟶ X'}
  {g₁ g₂ : W₂ ⟶ X'} (c₁ : F₂ ≫ tp ≅ g₁) (c₂ : F₂ ≫ tA ≅ g₂) (Λ : U ≫ g₂ ≅ f)
  (Sl : 𝟙 W ≫ K ≅ U ≫ σ) (Sl₀ : 𝟙 X' ≫ K₀ ≅ U₀ ≫ σ₀) (Nf : f ≫ K₀ ≅ K ≫ F₂)
  (Np : p ≫ u ≅ K₀ ≫ tp) (tN : f ≫ U₀ ≅ U ≫ F₂) (Sw : F₂ ≫ σ₀ ≅ σ ≫ F₂)
  (C : tA ≫ p ≅ (σ₀ ≫ tp) ≫ A) (L : u ≫ A ≅ 𝟙 X) (tL : U₀ ≫ tA ≅ 𝟙 X')

/-- A cup slid past a letter and absorbed, computed in any bicategory: the slide is natural, the
lifted absorption is that of the tail and the absorption respects the passage. -/
theorem absorbPass_eq (N : (f ≫ p) ≫ u ≅ K ≫ g₁)
    (hN : N = BicatSquare.changeSides (Iso.refl _) c₁ (BicatSquare.comp Nf Np))
    (hΛ : U ◁ c₂.hom ≫ Λ.hom =
      (α_ _ _ _).inv ≫ tN.inv ▷ tA ≫ (α_ _ _ _).hom ≫ f ◁ tL.hom ≫ (ρ_ f).hom)
    (hS : U ◁ Sw.inv ⊗≫ tN.inv ▷ σ₀ ⊗≫ f ◁ Sl₀.inv =
      𝟙 _ ⊗≫ Sl.inv ▷ F₂ ⊗≫ Nf.inv ⊗≫ 𝟙 _)
    (hL : 𝟙 (U₀ ≫ tA ≫ p) ⊗≫ U₀ ◁ C.hom ⊗≫ Sl₀.inv ▷ (tp ≫ A) ⊗≫ Np.inv ▷ A ⊗≫ p ◁ L.hom =
      𝟙 _ ⊗≫ tL.hom ▷ p ⊗≫ 𝟙 (p ≫ 𝟙 X)) :
    U ◁ ((α_ σ g₁ A).symm ≪≫
        whiskerRightIso (whiskerLeftIso σ c₁.symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso Sw.symm tp ≪≫ α_ _ _ _) A ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso F₂ C.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso c₂ p).hom ≫
      (α_ U g₂ p).inv ≫ Λ.hom ▷ p =
    (α_ U σ (g₁ ≫ A)).inv ≫ (Sl.inv ≫ (λ_ K).hom) ▷ (g₁ ≫ A) ≫
      ((α_ _ _ _).symm ≪≫ whiskerRightIso N.symm A ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (f ≫ p) L ≪≫ ρ_ _).hom := by
  subst hN
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ U ◁ σ ◁ c₁.inv ▷ A ⊗≫ U ◁ Sw.inv ▷ (tp ≫ A) ⊗≫ (U ≫ F₂) ◁ C.inv ⊗≫
          (U ◁ c₂.hom ≫ Λ.hom) ▷ p ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ U ◁ σ ◁ c₁.inv ▷ A ⊗≫ U ◁ Sw.inv ▷ (tp ≫ A) ⊗≫
          ((U ≫ F₂) ◁ C.inv ≫ tN.inv ▷ (tA ≫ p)) ⊗≫ f ◁ tL.hom ▷ p ⊗≫ 𝟙 _ := by
      rw [hΛ]; bicategory
    _ = 𝟙 _ ⊗≫ U ◁ σ ◁ c₁.inv ▷ A ⊗≫ U ◁ Sw.inv ▷ (tp ≫ A) ⊗≫
          tN.inv ▷ ((σ₀ ≫ tp) ≫ A) ⊗≫ f ◁ U₀ ◁ C.inv ⊗≫
          f ◁ (𝟙 (U₀ ≫ tA ≫ p) ⊗≫ tL.hom ▷ p ⊗≫ 𝟙 (p ≫ 𝟙 X)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ U ◁ σ ◁ c₁.inv ▷ A ⊗≫ U ◁ Sw.inv ▷ (tp ≫ A) ⊗≫
          tN.inv ▷ ((σ₀ ≫ tp) ≫ A) ⊗≫ f ◁ U₀ ◁ (C.inv ≫ C.hom) ⊗≫
          f ◁ Sl₀.inv ▷ (tp ≫ A) ⊗≫ f ◁ Np.inv ▷ A ⊗≫ (f ≫ p) ◁ L.hom ⊗≫ 𝟙 _ := by
      rw [← hL]; bicategory
    _ = 𝟙 _ ⊗≫ U ◁ σ ◁ c₁.inv ▷ A ⊗≫
          (U ◁ Sw.inv ⊗≫ tN.inv ▷ σ₀ ⊗≫ f ◁ Sl₀.inv) ▷ (tp ≫ A) ⊗≫
          f ◁ Np.inv ▷ A ⊗≫ (f ≫ p) ◁ L.hom ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ ((U ≫ σ) ◁ c₁.inv ≫ Sl.inv ▷ (F₂ ≫ tp)) ▷ A ⊗≫ Nf.inv ▷ (tp ≫ A) ⊗≫
          f ◁ Np.inv ▷ A ⊗≫ (f ≫ p) ◁ L.hom ⊗≫ 𝟙 _ := by
      rw [hS]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- A natural slide, with its cells undone. -/
theorem slide_inv (h : BicatSquare.IsCompatible (BicatSquare.paste (BicatSquare.id f) Nf)
      (BicatSquare.paste tN Sw) Sl Sl₀) :
    U ◁ Sw.inv ⊗≫ tN.inv ▷ σ₀ ⊗≫ f ◁ Sl₀.inv = 𝟙 _ ⊗≫ Sl.inv ▷ F₂ ⊗≫ Nf.inv ⊗≫ 𝟙 _ := by
  have k := congrArg Iso.inv (Iso.ext (α := whiskerLeftIso f Sl₀ ≪≫ BicatSquare.paste tN Sw)
    (β := BicatSquare.paste (BicatSquare.id f) Nf ≪≫ whiskerRightIso Sl F₂) h)
  dsimp [whiskerLeftIso, whiskerRightIso] at k
  simp only [Category.assoc] at k
  calc
    _ = 𝟙 _ ⊗≫ ((α_ U σ F₂).hom ≫ U ◁ Sw.inv ≫ (α_ U F₂ σ₀).inv ≫ tN.inv ▷ σ₀ ≫
          (α_ f U₀ σ₀).hom ≫ f ◁ Sl₀.inv) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [k]; bicategory

end Abstract

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a}
  {α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m}
  {l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom} {β : m ≅ braiding a a ≫ m}

/-- The absorption of a cup by a colour goes along the reversed passage of the colour by itself. -/
theorem isCompatible_absorb_passBack (hb : BraidUnit α l β)
    (ht : ∀ q, (ColourMap.transpose (m := m) q).IsNatural α l) : ∀ (q : ℕ) (c : Fin q),
    BicatSquare.IsCompatible
      (BicatSquare.paste (cupHeadNat i (act m q c)) (passSelf m α β q c).flip)
      (BicatSquare.id (act m q c)) (absorb m l (q + 1) c.succ) (absorb m l q c)
  | 0, c => c.elim0
  | q + 1, c => by
    induction c using Fin.cases with
    | zero => exact hb q
    | succ c =>
      have h₀ : BicatSquare.IsCompatible
          (BicatSquare.paste (cupHeadNat i (swapHead a a (slots a q))) (swapCarries (act m q c)))
          (BicatSquare.id (swapHead a a (slots a q)))
          (absorb m l (q + 2) c.succ.succ) (absorb m l (q + 2) c.succ.succ) :=
        (ht q).absorb c.succ.succ
      have hs : BicatSquare.IsCompatible
          (BicatSquare.paste (cupHeadNat i (tensorHom (𝟙 a) (act m q c)))
            (passSelf m α β q c).flip.shift)
          (BicatSquare.id (tensorHom (𝟙 a) (act m q c)))
          (absorb m l (q + 2) c.succ.succ) (absorb m l (q + 1) c.succ) := by
        have h := (cupSwap_natural i (act m q c)).pasteRight
          (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (passSelf m α β q c).flip)
        exact (isCompatible_paste_assoc _ _ _).symm.trans (h.trans
          ((isCompatible_compTensorLeft _ _ _).trans
            (((isCompatible_refl _).tensor (isCompatible_absorb_passBack hb ht q c)).trans
              (isCompatible_tensor_id _ _))))
      have h := h₀.comp hs
      rw [← BicatSquare.comp_paste, BicatSquare.id_comp] at h
      rw [passSelf_succ m β α q c]
      erw [Carries.flip_shiftComp]
      change BicatSquare.IsCompatible
        (BicatSquare.paste (cupHeadNat i (swapHead a a (slots a q) ≫ tensorHom (𝟙 a) _))
          ((swapCarries (act m q c)).comp (passSelf m α β q c).flip.shift))
        (BicatSquare.id (swapHead a a (slots a q) ≫ tensorHom (𝟙 a) _))
        (absorb m l (q + 2) c.succ.succ) (absorb m l (q + 1) c.succ)
      rw [cupHeadNat_comp, Carries.comp, BicatSquare.paste_changeSides,
        BicatSquare.changeSides_refl]
      exact h

/-- The absorption of a cup by a colour respects the passage of any colour by it. -/
theorem respects_absorb_pass (hb : BraidUnit α l β)
    (ht : ∀ q, (ColourMap.transpose (m := m) q).IsNatural α l)
    (hj : ∀ q, (ColourMap.join α β q).IsNatural α l) {q : ℕ} (x y : Fin q) :
    Respects (absorb m l q x) ((cupCarries i (act m q y)).comp (pass m α β q y x))
      (Carries.id (act m q y)) := by
  have h : BicatSquare.IsCompatible
      (BicatSquare.paste (cupHeadNat i (act m q y)) (pass m α β q y x).flip)
      (BicatSquare.id (act m q y)) (absorb m l (q + 1) x.succ) (absorb m l q x) := by
    by_cases e : y = x
    · subst e
      rw [pass, dif_pos rfl]
      exact isCompatible_absorb_passBack hb ht q y
    · have hp : (pass m α β q y x).flip = pass m α β q x y := by
        rw [pass, dif_neg e, pass, dif_neg (Ne.symm e), passDistinct_symm m y x e]
      rw [hp]
      exact isCompatible_absorb_pass ht hj q x y
  exact flipUnit_eq (cupSlide i (slots a q)) (cupHeadNat i (act m q y))
    (swapHeadInvolution a a _) (isZigzag_swapHeadInvolution a a _) (pass m α β q y x)
    (pass m α β q y x).flip rfl (absorb m l q x) (compTensorLeft a _ _)
    (tensorIso (Iso.refl _) (absorb m l q x)) (tensorId a _) h

/-- A cup slid past a letter and absorbed after the colours pass, on the slots. -/
theorem absorbed_of_respects {q : ℕ} {x y : Fin q}
    {e : Carries (shift (act m q y)) (act m q y) (act m q x)}
    (he : Respects (absorb m l q x) ((cupCarries i (act m q y)).comp e)
      (Carries.id (act m q y))) :
    𝟙 (tensorHom (𝟙 a) (cupHead i (slots a q)) ≫ tensorHom (𝟙 a) (act m q x) ≫ act m q y) ⊗≫
        tensorHom (𝟙 a) (cupHead i (slots a q)) ◁ e.hom ⊗≫
        (cupSlide i (slots a q)).inv ▷ (tensorHom (𝟙 a) (act m q y) ≫ act m q x) ⊗≫
        (cupHeadNat i (act m q y)).inv ▷ act m q x ⊗≫
        act m q y ◁ (absorb m l q x).hom =
      𝟙 _ ⊗≫ (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (absorb m l q x) ≪≫
          tensorId a _).hom ▷ act m q y ⊗≫ 𝟙 (act m q y ≫ 𝟙 (slots a q)) := by
  simp only [Respects, BicatSquare.IsNatural, Carries.comp, Carries.id] at he
  generalize compTensorLeft a (cupHead i (slots a q)) (act m q x) = cT,
    tensorIso (Iso.refl (𝟙 a)) (absorb m l q x) = tL, tensorId a (slots a q) = tI at he ⊢
  dsimp [whiskerLeftIso, whiskerRightIso, cupCarries] at he ⊢
  calc
    _ = 𝟙 (tensorHom (𝟙 a) (cupHead i (slots a q)) ≫ tensorHom (𝟙 a) (act m q x) ≫
          act m q y) ⊗≫ (cT.hom ≫ cT.inv) ▷ act m q y ⊗≫
        tensorHom (𝟙 a) (cupHead i (slots a q)) ◁ e.hom ⊗≫
        (cupSlide i (slots a q)).inv ▷ (tensorHom (𝟙 a) (act m q y) ≫ act m q x) ⊗≫
        (cupHeadNat i (act m q y)).inv ▷ act m q x ⊗≫
        act m q y ◁ (absorb m l q x).hom := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 (tensorHom (𝟙 a) (cupHead i (slots a q)) ≫ tensorHom (𝟙 a) (act m q x) ≫
          act m q y) ⊗≫ cT.hom ▷ act m q y ⊗≫
        (tL.hom ▷ act m q y ≫ tI.hom ▷ act m q y ≫
          ((λ_ (act m q y)).hom ≫ (ρ_ (act m q y)).inv) ≫
            act m q y ◁ 𝟙 (𝟙 (slots a q))) := by
      rw [he]; bicategory
    _ = _ := by bicategory

/-- A cup at the head slid past a letter and multiplied into a colour, after the colours pass. -/
theorem exchangeCell_unitCell {q : ℕ} {x y : Fin q}
    {e : Carries (shift (act m q y)) (act m q y) (act m q x)}
    (he : Respects (absorb m l q x) ((cupCarries i (act m q y)).comp e) (Carries.id (act m q y)))
    {L : List PUnit.{o + 1}} (cs : NestColouring q L) :
    tensorHom (𝟙 a) (cupHead i (nest (letterObj a) L)) ◁
          (exchangeCell (i := i) e cs).hom ≫
        (liftCell (m := m) (i := i) (L := L) (L' := PUnit.unit :: L)
          (cs := ((x, cs) : NestColouring q (PUnit.unit :: L))) (cs' := cs) y
          (unitCell l x cs)).hom =
      (α_ _ _ _).inv ≫
        ((cupSlide i (nest (letterObj a) L)).inv ≫ (λ_ _).hom) ▷
          openForest m i q (L := PUnit.unit :: PUnit.unit :: L) (x, y, cs) ≫
        (unitCell l x (L := PUnit.unit :: L) (y, cs)).hom := by
  let O := openForest m i q cs
  let tN : BicatSquare (tensorHom (𝟙 a) (cupHead i (nest (letterObj a) L)))
      (tensorHom (𝟙 a) (cupHead i (slots a q))) (tensorHom (𝟙 a) O)
      (tensorHom (𝟙 a) (tensorHom (𝟙 a) O)) :=
    BicatSquare.tensor (BicatSquare.id (𝟙 a)) (cupHeadNat i O)
  refine absorbPass_eq (compTensorLeft a _ _) (compTensorLeft a _ _)
    (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (unitCell l x cs))
    (cupSlide i (nest (letterObj a) L)) (cupSlide i (slots a q))
    (cupHeadNat i (tensorHom (𝟙 a) O)) (cupHeadNat i (act m q y)) tN
    (swapHeadNat (𝟙 a) (𝟙 a) O) e (absorb m l q x)
    (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (absorb m l q x) ≪≫ tensorId a _) _
    (cupHeadNat_comp i) ?_
    (slide_inv _ _ _ _ _ (cupSlide_natural i O)) ?_
  · have h := mapPseudofunctor_unitCell (leftTensoring a) (cupHeadNat i O) (absorb m l q x)
    simp only [tN, tensor_id_eq_leftTensoring, SymmetricMonoidalHomomorphism.compTensorLeft_eq,
      leftTensoring_mapId, unitCell, Iso.symm_hom] at h ⊢
    exact h
  · have h := absorbed_of_respects he
    dsimp at h ⊢
    refine Eq.trans ?_ (h.trans ?_) <;> bicategory

end BordismPresentation.Push.Forest
