/-
A join at pairs of older colours is the merge at the head.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Join.HeadCarries
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Cut.AssocSquares
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.MoveSquares.Carried

/-!
# Joins at pairs of older colours

The merge and the split at the head commute with the passages of the pairs of older colours.  So
at these pairs a join is the merge at the head beside the tail of the pairs, and backward the
split.

## Main results

* `Push.pairPass_natural`: cells natural in two actions commute with the passage of their pair.
* `Push.join_homAt_shift`, `Push.join_invAt_shift`.
-/

universe w v u₁

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (tensorHom tensorHom₂)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Cells

variable {B : Type*} [Bicategory B] {Y X Z : B} {C G : Y ⟶ X} {A R : Y ⟶ Y} {A' R' : X ⟶ X}
  {d' : X ⟶ Z} (c : C ≫ A' ≅ A ≫ C) (g : G ≫ A' ≅ A ≫ G) (k : C ≫ R' ≅ R ≫ C)

/-- A pair before a cell at the head forward. -/
theorem headForward_cons (κ : C ⟶ G) (h : κ ▷ A' ≫ g.hom = c.hom ≫ A ◁ κ)
    {δ : R ≫ C ≫ d' ⟶ G ≫ R' ≫ d'}
    (hδ : δ = ((α_ R C d').symm ≪≫ whiskerRightIso k.symm d' ≪≫ α_ C R' d').hom ≫
      κ ▷ (R' ≫ d')) :
    (α_ A R (C ≫ d')).hom ≫ passForward g δ ≫ G ◁ (α_ A' R' d').inv =
      ((α_ (A ≫ R) C d').symm ≪≫
        whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso c R' ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso A k ≪≫ (α_ _ _ _).symm).symm d' ≪≫ α_ C (A' ≫ R') d').hom ≫
        κ ▷ ((A' ≫ R') ≫ d') := by
  have h' : A ◁ κ ≫ g.inv = c.inv ≫ κ ▷ A' := by
    rw [Iso.eq_inv_comp, ← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]
  subst hδ
  simp only [passForward, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  calc
    _ = 𝟙 _ ⊗≫ A ◁ k.inv ▷ d' ⊗≫ (A ◁ κ ≫ g.inv) ▷ (R' ≫ d') ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by rw [h']; bicategory

/-- A pair before a cell at the head backward. -/
theorem headBackward_cons (κ : G ⟶ C) (h : κ ▷ A' ≫ c.hom = g.hom ≫ A ◁ κ)
    {δ : G ≫ R' ≫ d' ⟶ R ≫ C ≫ d'}
    (hδ : δ = κ ▷ (R' ≫ d') ≫
      ((α_ R C d').symm ≪≫ whiskerRightIso k.symm d' ≪≫ α_ C R' d').inv) :
    G ◁ (α_ A' R' d').hom ≫ passBackward g δ ≫ (α_ A R (C ≫ d')).inv =
      κ ▷ ((A' ≫ R') ≫ d') ≫
        ((α_ (A ≫ R) C d').symm ≪≫
          whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso c R' ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso A k ≪≫ (α_ _ _ _).symm).symm d' ≪≫ α_ C (A' ≫ R') d').inv := by
  subst hδ
  simp only [passBackward, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_inv]
  calc
    _ = 𝟙 _ ⊗≫ (g.hom ≫ A ◁ κ) ▷ (R' ≫ d') ⊗≫ A ◁ k.hom ▷ d' ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by rw [← h]; bicategory

end Cells

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) {q r : ℕ}
  {F F' : Forest.slots D.obj q ⟶ Forest.slots D.obj r} {a b : Fin q} {a' b' : Fin r}

/-- Cells natural in two actions commute with the passage of their pair. -/
theorem pairPass_natural {κ : F ⟶ F'}
    {ea : Forest.Carries (Forest.act D.mul q a) (Forest.act D.mul r a') F}
    {eb : Forest.Carries (Forest.act D.mul q b) (Forest.act D.mul r b') F}
    {ea' : Forest.Carries (Forest.act D.mul q a) (Forest.act D.mul r a') F'}
    {eb' : Forest.Carries (Forest.act D.mul q b) (Forest.act D.mul r b') F'}
    (ha : BicatSquare.IsNatural ea ea' (tensorHom₂ (𝟙 (𝟙 D.obj)) κ) κ)
    (hb : BicatSquare.IsNatural eb eb' (tensorHom₂ (𝟙 (𝟙 D.obj)) κ) κ) :
    BicatSquare.IsNatural (pairPass D ea eb) (pairPass D ea' eb') κ κ := by
  rw [pairPass_eq, pairPass_eq]
  exact (Canon.SymmetricMonoidalBicategoryData.coevHeadNat_natural _ κ).paste
    (((BicatSquare.isNatural_id (𝟙 (𝟙 D.obj))).tensor hb).paste ha)

variable (hB : D.BiadjointLaw) (hu : Forest.UnitsAgree D.leftUnit D.rightUnit)
  (hb : Forest.BraidUnit D.assoc D.leftUnit D.braid)
  (hn : ∀ q, (Forest.ColourMap.transpose (m := D.mul) q).IsNatural D.assoc D.leftUnit)
include hb hn

/-- The merge at the head carries the colour of a joined action. -/
theorem isNatural_join_mergeHead (x : Fin (q + 1)) :
    BicatSquare.IsNatural (Forest.capCarries D.counit (Forest.act D.mul (q + 1) x))
      ((Forest.ColourMap.join D.assoc D.braid q).carries x.succ)
      (tensorHom₂ (𝟙 (𝟙 D.obj)) (Forest.mergeHead D.leftUnit D.mu (Forest.slots D.obj q)))
      (Forest.mergeHead D.leftUnit D.mu (Forest.slots D.obj q)) :=
  Forest.isNatural_mergeHead D.mu _ (Forest.respects_add_join hb (hn q) x)

/-- The split at the head carries the colour of a joined action. -/
theorem isNatural_join_splitHead (x : Fin (q + 1)) :
    BicatSquare.IsNatural ((Forest.ColourMap.join D.assoc D.braid q).carries x.succ)
      (Forest.capCarries D.counit (Forest.act D.mul (q + 1) x))
      (tensorHom₂ (𝟙 (𝟙 D.obj)) (Forest.splitHead D.leftUnit D.muDagger (Forest.slots D.obj q)))
      (Forest.splitHead D.leftUnit D.muDagger (Forest.slots D.obj q)) :=
  Forest.isNatural_splitHead D.muDagger _ (Forest.respects_add_join hb (hn q) x)

include hB hu

/-- **A join at pairs of older colours is the merge at the head.** -/
theorem join_homAt_shift : ∀ (ps : List (Fin (q + 1) × Fin (q + 1)))
    (h' : (TailMove.join D q (ps.map fun x => (x.1.succ, x.2.succ))).target = ps),
    (TailMove.join D q (ps.map fun x => (x.1.succ, x.2.succ))).homAt rfl h' =
      (tailBehind D ps).hom ≫
        Forest.mergeHead D.leftUnit D.mu (Forest.slots D.obj q) ▷ tail D ps
  | [], _ => (TailMove.homAt_rfl _).trans (TailMove.join_hom_mate D hB hu)
  | p :: ps, h' => by
    have ht : (TailMove.join D q (ps.map fun x => (x.1.succ, x.2.succ))).target = ps :=
      (List.cons.inj h').2
    have ih := join_homAt_shift ps ht
    have hc := TailMove.homAt_cons (a := p.1.succ) (b := p.2.succ)
      (TailMove.join D q (ps.map fun x => (x.1.succ, x.2.succ))) (x := p.1) (y := p.2)
      rfl ht rfl rfl
    have e : (TailMove.join D q (ps.map fun x => (x.1.succ, x.2.succ))).cons p.1.succ p.2.succ =
        TailMove.join D q ((p :: ps).map fun x => (x.1.succ, x.2.succ)) :=
      TailMove.ofDrop_cons D _ _ _ _ _ _ _
    have tr : ∀ {M M' : TailMove D (q + 2) (q + 1)} (_ : M = M')
        (s₁ : M.source = (p :: ps).map fun x => (x.1.succ, x.2.succ))
        (t₁ : M.target = p :: ps) (s₂ : M'.source = (p :: ps).map fun x => (x.1.succ, x.2.succ))
        (t₂ : M'.target = p :: ps), M.homAt s₁ t₁ ≍ M'.homAt s₂ t₂ := by
      rintro _ _ rfl _ _ _ _; rfl
    refine (eq_of_heq (tr e rfl (congrArg _ ht) rfl h')).symm.trans (hc.trans ?_)
    have hκ := pairPass_natural (q := q + 2) (r := q + 1)
      (F := Forest.capHead D.counit (Forest.slots D.obj (q + 1)))
      (F' := Forest.pantsHead D.mul (Forest.slots D.obj q)) D
      (isNatural_join_mergeHead D hb hn p.1)
      (isNatural_join_mergeHead D hb hn p.2)
    exact headForward_cons _ _ (capPairs D ps) _ hκ ih

/-- **A split at pairs of older colours is the split at the head.** -/
theorem join_invAt_shift : ∀ (ps : List (Fin (q + 1) × Fin (q + 1)))
    (h' : (TailMove.join D q (ps.map fun x => (x.1.succ, x.2.succ))).target = ps),
    (TailMove.join D q (ps.map fun x => (x.1.succ, x.2.succ))).invAt rfl h' =
      Forest.splitHead D.leftUnit D.muDagger (Forest.slots D.obj q) ▷ tail D ps ≫
        (tailBehind D ps).inv
  | [], _ => (TailMove.invAt_rfl _).trans (TailMove.join_inv_mate D hB hu)
  | p :: ps, h' => by
    have ht : (TailMove.join D q (ps.map fun x => (x.1.succ, x.2.succ))).target = ps :=
      (List.cons.inj h').2
    have ih := join_invAt_shift ps ht
    have hc := TailMove.invAt_cons (a := p.1.succ) (b := p.2.succ)
      (TailMove.join D q (ps.map fun x => (x.1.succ, x.2.succ))) (x := p.1) (y := p.2)
      rfl ht rfl rfl
    have e : (TailMove.join D q (ps.map fun x => (x.1.succ, x.2.succ))).cons p.1.succ p.2.succ =
        TailMove.join D q ((p :: ps).map fun x => (x.1.succ, x.2.succ)) :=
      TailMove.ofDrop_cons D _ _ _ _ _ _ _
    have tr : ∀ {M M' : TailMove D (q + 2) (q + 1)} (_ : M = M')
        (s₁ : M.source = (p :: ps).map fun x => (x.1.succ, x.2.succ))
        (t₁ : M.target = p :: ps) (s₂ : M'.source = (p :: ps).map fun x => (x.1.succ, x.2.succ))
        (t₂ : M'.target = p :: ps), M.invAt s₁ t₁ ≍ M'.invAt s₂ t₂ := by
      rintro _ _ rfl _ _ _ _; rfl
    refine (eq_of_heq (tr e rfl (congrArg _ ht) rfl h')).symm.trans (hc.trans ?_)
    have hκ := pairPass_natural (q := q + 2) (r := q + 1)
      (F' := Forest.capHead D.counit (Forest.slots D.obj (q + 1)))
      (F := Forest.pantsHead D.mul (Forest.slots D.obj q)) D
      (isNatural_join_splitHead D hb hn p.1)
      (isNatural_join_splitHead D hb hn p.2)
    exact headBackward_cons _ _ (capPairs D ps) _ hκ ih

end BordismPresentation.Push
