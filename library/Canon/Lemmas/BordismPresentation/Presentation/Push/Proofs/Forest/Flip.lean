/-
Flips of shifted exchanges.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Respects
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Slots
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BraidTransport
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.FurtherFactor.Inverse

/-!
# Flips of shifted exchanges

Two colours behind a further slot pass each other in the two directions by cells which are flips
of one another, by the braid relation with its first two factors exchanged.

## Main results

* `Push.Forest.Carries.flip_shiftComp`.
* `Push.Forest.passDistinct_succ_succ`, `Push.Forest.passDistinct_symm`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

open SymmetricMonoidalHomomorphism (leftTensoring)

/-- The image of a flipped exchange. -/
theorem mapPseudofunctor_flip {B C : Type u} [Bicategory.{w, v} B] [Bicategory.{w, v} C]
    (Φ : B ⥤ᵖ C) {x z : B} {s : x ⟶ x} (ι : s ≫ s ≅ 𝟙 x) {P Q : x ⟶ z} {z' : B} {p q : z ⟶ z'}
    (e : BicatSquare (s ≫ P) p Q q) :
    (mapPseudofunctor Φ ((λ_ _).symm ≪≫ whiskerRightIso ι.symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ e.symm) ≪≫ (α_ _ _ _).symm :
          BicatSquare (s ≫ Q) q P p)).hom =
      (λ_ _).inv ≫ (((Φ.mapComp s s).symm ≪≫ Φ.map₂Iso ι ≪≫ Φ.mapId x).inv ▷ _) ≫ (α_ _ _ _).hom ≫
        Φ.map s ◁ ((α_ _ _ _).inv ≫ (Φ.mapComp s P).inv ▷ _ ≫ (mapPseudofunctor Φ e).inv) ≫
        (α_ _ _ _).inv ≫ (Φ.mapComp s Q).inv ▷ _ := by
  rw [mapPseudofunctor_hom]
  simp [BicatSquare.mapPseudofunctor, map₂_associator_inv,
    map₂_leftUnitor_inv]
  rw [← whisker_exchange_assoc]
  simp

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X Y X' Y' : M}

/-- A factor in front of a square is its image under tensoring with that factor. -/
theorem tensor_id_eq_leftTensoring {u : X ⟶ Y} {v : X' ⟶ Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (s : BicatSquare u v f g) :
    BicatSquare.tensor (BicatSquare.id (𝟙 a)) s = mapPseudofunctor (leftTensoring a) s := by
  have h : BicatSquare.tensor (BicatSquare.id (𝟙 a)) s =
      compTensorLeft a f v ≪≫ tensorIso (Iso.refl (𝟙 a)) s ≪≫ (compTensorLeft a u g).symm := by
    ext
    simp [unitors_equal]
    erw [← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
    simp
  rw [h, SymmetricMonoidalHomomorphism.compTensorLeft_eq,
    SymmetricMonoidalHomomorphism.compTensorLeft_eq]
  rfl

/-- The cancellation behind a factor is the image of the cancellation. -/
theorem cancelTensorLeft_eq (c : M) {f g : X ⟶ X} (p : f ≫ g ≅ 𝟙 X) :
    cancelTensorLeft c p =
      ((leftTensoring c).mapComp f g).symm ≪≫ (leftTensoring c).map₂Iso p ≪≫
        (leftTensoring c).mapId X := by
  rw [cancelTensorLeft, SymmetricMonoidalHomomorphism.compTensorLeft_eq, leftTensoring_mapId]
  rfl

section Abstract

variable {B : Type u} [Bicategory.{w, v} B] {A₁ A₂ C : B} {sh σ : A₁ ⟶ A₁} {s : A₂ ⟶ A₂}
  {P₁ Q₁ Rp Rq : A₁ ⟶ A₂} {P Q : A₂ ⟶ C} (ιh : sh ≫ sh ≅ 𝟙 A₁) (ισ : σ ≫ σ ≅ 𝟙 A₁)
  (Br : sh ≫ σ ≫ sh ≅ σ ≫ sh ≫ σ) (Np : P₁ ≫ s ≅ sh ≫ P₁) (Nq : Q₁ ≫ s ≅ sh ≫ Q₁)
  (cp : σ ≫ P₁ ≅ Rp) (cq : σ ≫ Q₁ ≅ Rq) (eT : Q₁ ≫ P ≅ Rp ≫ Q) (xT : P₁ ≫ Q ≅ Rq ≫ P)

/-- The flip of an exchange behind a factor, computed in any bicategory. -/
theorem flip_changeSides_comp
    (hW : 𝟙 (σ ≫ sh) ⊗≫ ιh.inv ▷ (σ ≫ sh) ⊗≫ sh ◁ Br.hom ⊗≫ 𝟙 (sh ≫ σ ≫ sh ≫ σ) =
      𝟙 (σ ≫ sh) ⊗≫ (σ ≫ sh) ◁ ισ.inv ⊗≫ Br.inv ▷ σ ⊗≫ 𝟙 (sh ≫ σ ≫ sh ≫ σ))
    (hx : xT.hom = (λ_ _).inv ≫ ισ.inv ▷ _ ≫ (α_ _ _ _).hom ≫
      σ ◁ ((α_ _ _ _).inv ≫ cp.hom ▷ _ ≫ eT.inv) ≫ (α_ _ _ _).inv ≫ cq.hom ▷ _) :
    ((λ_ _).symm ≪≫ whiskerRightIso ιh.symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
          Iso.symm (BicatSquare.changeSides cq (Iso.refl (s ≫ Q))
            (BicatSquare.comp
              (BicatSquare.changeEnds (α_ sh σ P₁ ≪≫ whiskerLeftIso sh cp)
                (α_ sh σ P₁ ≪≫ whiskerLeftIso sh cp)
                (BicatSquare.paste (Br.symm ≪≫ (α_ _ _ _).symm : BicatSquare (sh ≫ σ) (sh ≫ σ) σ sh)
                  (Iso.symm Np : BicatSquare P₁ P₁ sh s)))
              (BicatSquare.paste Nq eT : BicatSquare (sh ≫ Rp) (s ≫ P) Q₁ Q)))) ≪≫
        (α_ _ _ _).symm : Rp ≫ s ≫ Q ≅ (sh ≫ Rq) ≫ s ≫ P).hom =
      (BicatSquare.changeSides cp (Iso.refl (s ≫ P))
        (BicatSquare.comp
          (BicatSquare.changeEnds (α_ sh σ Q₁ ≪≫ whiskerLeftIso sh cq)
            (α_ sh σ Q₁ ≪≫ whiskerLeftIso sh cq)
            (BicatSquare.paste (Br.symm ≪≫ (α_ _ _ _).symm : BicatSquare (sh ≫ σ) (sh ≫ σ) σ sh)
              (Iso.symm Nq : BicatSquare Q₁ Q₁ sh s)))
          (BicatSquare.paste Np xT : BicatSquare (sh ≫ Rq) (s ≫ Q) P₁ P))).hom := by
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.refl_inv, Iso.refl_hom, hx]
  calc
    _ = 𝟙 _ ⊗≫ (ιh.inv ▷ (Rp ≫ s) ≫ (sh ≫ sh) ◁ cp.inv ▷ s) ▷ Q ⊗≫
          (sh ≫ sh ≫ σ) ◁ Np.hom ▷ Q ⊗≫ sh ◁ Br.hom ▷ (P₁ ≫ Q) ⊗≫
          (sh ≫ σ ≫ sh) ◁ cp.hom ▷ Q ⊗≫ (sh ≫ σ ≫ sh) ◁ eT.inv ⊗≫
          (sh ≫ σ) ◁ Nq.inv ▷ P ⊗≫ sh ◁ cq.hom ▷ (s ≫ P) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ cp.inv ▷ (s ≫ Q) ⊗≫ (ιh.inv ▷ (σ ≫ P₁ ≫ s) ≫ (sh ≫ sh) ◁ σ ◁ Np.hom) ▷ Q ⊗≫
          sh ◁ Br.hom ▷ (P₁ ≫ Q) ⊗≫
          (sh ≫ σ ≫ sh) ◁ cp.hom ▷ Q ⊗≫ (sh ≫ σ ≫ sh) ◁ eT.inv ⊗≫
          (sh ≫ σ) ◁ Nq.inv ▷ P ⊗≫ sh ◁ cq.hom ▷ (s ≫ P) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ cp.inv ▷ (s ≫ Q) ⊗≫ σ ◁ Np.hom ▷ Q ⊗≫
          (𝟙 (σ ≫ sh) ⊗≫ ιh.inv ▷ (σ ≫ sh) ⊗≫ sh ◁ Br.hom ⊗≫ 𝟙 (sh ≫ σ ≫ sh ≫ σ)) ▷
            (P₁ ≫ Q) ⊗≫
          (sh ≫ σ ≫ sh) ◁ cp.hom ▷ Q ⊗≫ (sh ≫ σ ≫ sh) ◁ eT.inv ⊗≫
          (sh ≫ σ) ◁ Nq.inv ▷ P ⊗≫ sh ◁ cq.hom ▷ (s ≫ P) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ cp.inv ▷ (s ≫ Q) ⊗≫ σ ◁ Np.hom ▷ Q ⊗≫ (σ ≫ sh) ◁ ισ.inv ▷ (P₁ ≫ Q) ⊗≫
          (Br.inv ▷ (σ ≫ P₁) ≫ (sh ≫ σ ≫ sh) ◁ cp.hom) ▷ Q ⊗≫
          (sh ≫ σ ≫ sh) ◁ eT.inv ⊗≫
          (sh ≫ σ) ◁ Nq.inv ▷ P ⊗≫ sh ◁ cq.hom ▷ (s ≫ P) ⊗≫ 𝟙 _ := by
      rw [hW]; bicategory
    _ = 𝟙 _ ⊗≫ cp.inv ▷ (s ≫ Q) ⊗≫ σ ◁ Np.hom ▷ Q ⊗≫ (σ ≫ sh) ◁ ισ.inv ▷ (P₁ ≫ Q) ⊗≫
          (σ ≫ sh ≫ σ) ◁ cp.hom ▷ Q ⊗≫
          (Br.inv ▷ (Rp ≫ Q) ≫ (sh ≫ σ ≫ sh) ◁ eT.inv) ⊗≫
          (sh ≫ σ) ◁ Nq.inv ▷ P ⊗≫ sh ◁ cq.hom ▷ (s ≫ P) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ cp.inv ▷ (s ≫ Q) ⊗≫ σ ◁ Np.hom ▷ Q ⊗≫ (σ ≫ sh) ◁ ισ.inv ▷ (P₁ ≫ Q) ⊗≫
          (σ ≫ sh ≫ σ) ◁ cp.hom ▷ Q ⊗≫ (σ ≫ sh ≫ σ) ◁ eT.inv ⊗≫
          (σ ≫ sh) ◁ (cq.hom ≫ cq.inv) ▷ P ⊗≫ Br.inv ▷ (Q₁ ≫ P) ⊗≫
          (sh ≫ σ) ◁ Nq.inv ▷ P ⊗≫ sh ◁ cq.hom ▷ (s ≫ P) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, Iso.hom_inv_id]; bicategory
    _ = _ := by bicategory

omit s P₁ Q₁ Rp Rq P Q in
/-- A braid relation mated along cancellations on its two sides. -/
theorem braid_mate
    (h : (sh ◁ Br.hom ⊗≫ Br.hom ▷ σ ⊗≫ (σ ≫ sh) ◁ ισ.hom ⊗≫ 𝟙 (σ ≫ sh)) =
      𝟙 _ ⊗≫ ιh.hom ▷ (σ ≫ sh) ⊗≫ 𝟙 (σ ≫ sh)) :
    𝟙 (σ ≫ sh) ⊗≫ ιh.inv ▷ (σ ≫ sh) ⊗≫ sh ◁ Br.hom ⊗≫ 𝟙 (sh ≫ σ ≫ sh ≫ σ) =
      𝟙 (σ ≫ sh) ⊗≫ (σ ≫ sh) ◁ ισ.inv ⊗≫ Br.inv ▷ σ ⊗≫ 𝟙 (sh ≫ σ ≫ sh ≫ σ) := by
  calc
    _ = 𝟙 (σ ≫ sh) ⊗≫ ιh.inv ▷ (σ ≫ sh) ⊗≫ sh ◁ Br.hom ⊗≫ (Br.hom ≫ Br.inv) ▷ σ ⊗≫
          𝟙 (sh ≫ σ ≫ sh ≫ σ) := by rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 (σ ≫ sh) ⊗≫ ιh.inv ▷ (σ ≫ sh) ⊗≫ sh ◁ Br.hom ⊗≫ Br.hom ▷ σ ⊗≫
          (σ ≫ sh) ◁ (ισ.hom ≫ ισ.inv) ⊗≫ Br.inv ▷ σ ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id ισ]; bicategory
    _ = 𝟙 (σ ≫ sh) ⊗≫ ιh.inv ▷ (σ ≫ sh) ⊗≫
          (sh ◁ Br.hom ⊗≫ Br.hom ▷ σ ⊗≫ (σ ≫ sh) ◁ ισ.hom ⊗≫ 𝟙 (σ ≫ sh)) ⊗≫
          (σ ≫ sh) ◁ ισ.inv ⊗≫ Br.inv ▷ σ ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 (σ ≫ sh) ⊗≫ (ιh.inv ≫ ιh.hom) ▷ (σ ≫ sh) ⊗≫
          (σ ≫ sh) ◁ ισ.inv ⊗≫ Br.inv ▷ σ ⊗≫ 𝟙 _ := by rw [h]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

end Abstract

variable {p q : tensorObj a X ⟶ X}

/-- The flip of an exchange of shifted actions is the shift of the flip. -/
theorem Carries.flip_shiftComp (e : Carries (Forest.shift p) p q) :
    Carries.flip ((swapCarries p).comp e.shift) = (swapCarries q).comp e.flip.shift := by
  have h := swapHeadBraid_swap_fst (a := a) (b := a) (c := a) (d := X)
  have hx : (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e.flip).hom =
      (λ_ _).inv ≫ (cancelTensorLeft a (swapHeadInvolution a a X)).inv ▷ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ ((α_ _ _ _).inv ≫ (compTensorLeft a (swapHead a a X) (tensorHom (𝟙 a) p)).hom ▷ _ ≫
          (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e).inv) ≫
        (α_ _ _ _).inv ≫ (compTensorLeft a (swapHead a a X) (tensorHom (𝟙 a) q)).hom ▷ _ := by
    rw [tensor_id_eq_leftTensoring, tensor_id_eq_leftTensoring, cancelTensorLeft_eq,
      SymmetricMonoidalHomomorphism.compTensorLeft_eq,
      SymmetricMonoidalHomomorphism.compTensorLeft_eq]
    exact mapPseudofunctor_flip (leftTensoring a) (s := swapHead a a X)
      (P := tensorHom (𝟙 a) p) (Q := tensorHom (𝟙 a) q) (p := p) (q := q)
      (swapHeadInvolution a a X) e
  ext
  refine flip_changeSides_comp (swapHeadInvolution a a (tensorObj a X))
    (cancelTensorLeft a (swapHeadInvolution a a X)) (swapHeadBraid a a a X)
    (swapHeadNat (𝟙 a) (𝟙 a) p) (swapHeadNat (𝟙 a) (𝟙 a) q) (compTensorLeft a _ _)
    (compTensorLeft a _ _) (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e)
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e.flip) ?_ hx
  refine braid_mate _ _ _ ?_
  simpa [bicategoricalComp] using h

variable (m : tensorObj a a ⟶ a) {k : ℕ}

/-- The exchange of two colours in the other order is the flip. -/
theorem passDistinct_symm (c d : Fin k) (h : c ≠ d) :
    passDistinct m k d c h.symm = (passDistinct m k c d h).flip := by
  rcases Nat.lt_or_gt_of_ne (fun e => h (Fin.ext e)) with hcd | hcd
  · rw [passDistinct, dif_pos (show c < d from hcd), passDistinct,
      dif_neg (fun e : d < c => Nat.lt_asymm hcd e), Carries.flip_flip]
  · rw [passDistinct, dif_neg (fun e : c < d => Nat.lt_asymm hcd e), passDistinct,
      dif_pos (show d < c from hcd)]

/-- Two older colours pass behind the newest slot. -/
theorem passDistinct_succ_succ (c d : Fin k) (h : c ≠ d) :
    passDistinct m (k + 1) c.succ d.succ (fun e => h (Fin.succ_inj.1 e)) =
      (swapCarries (act m k c)).comp (passDistinct m k c d h).shift := by
  rcases Nat.lt_or_gt_of_ne (fun e => h (Fin.ext e)) with hcd | hcd
  · have e₁ : passDistinct m (k + 1) c.succ d.succ (fun e => h (Fin.succ_inj.1 e)) =
        (passOlder m (k + 1) d.succ c.succ (Fin.succ_lt_succ_iff.2 hcd)).flip :=
      dif_neg fun e => Nat.lt_asymm hcd (Fin.succ_lt_succ_iff.1 e)
    have e₂ : passDistinct m k c d h = (passOlder m k d c hcd).flip :=
      dif_neg fun e => Nat.lt_asymm hcd e
    exact e₁.trans ((Carries.flip_shiftComp (passOlder m k d c hcd)).trans (by rw [e₂]))
  · have e₂ : passDistinct m k c d h = passOlder m k c d hcd := dif_pos _
    exact (dif_pos (Fin.succ_lt_succ_iff.2 hcd)).trans
      ((passOlder_succ_succ m k c d (Fin.succ_lt_succ_iff.2 hcd)).trans (by rw [e₂]))

end BordismPresentation.Push.Forest
