/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.RegionWeights
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.ExcursionTarget
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.WordCrossing

/-!
# Maps at the gaps of a region absorbed gap by gap

One map at each gap of a region is, in the word of the region, that map on the block of each gap.
So what absorbs the map at each gap absorbs them on the whole region.

## Main results

* `FieldTheoryResults.Orbifold.blockOp_gapsEndo_absorbed`: the maps at the gaps of a region.
* `FieldTheoryResults.Orbifold.blockOp_restContraction_absorbed`: the contractions of a region of a sweep.
-/

open CategoryTheory MonoidalCategory BraidedCategory Autonomous
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.BookCells (couponFront)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Words

variable {L : Type w} {E : Type u} [Category.{v} E] [MonoidalCategory E] (o : L → E)

/-- A block behind more letters is a later block. -/
theorem blockOp_listWhiskerLeft_append (pre q : List L) {a : List L}
    (f : listObj o a ⟶ listObj o a) (post : List L) :
    blockOp o pre (listWhiskerLeft o q f) post =
      (castIso o (by simp)).hom ≫ blockOp o (pre ++ q) f post ≫ (castIso o (by simp)).hom := by
  change listWhiskerLeft o pre (blockOp o [] (listWhiskerLeft o q f) post) = _
  rw [blockOp_listWhiskerLeft]
  simp only [blockOp, listWhiskerLeft_append o pre q, listWhiskerLeft_comp,
    listWhiskerLeft_castIso, Category.assoc, castIso_hom_trans_assoc, castIso_hom_trans]

/-- A map that absorbs a piece and the block behind it absorbs both on their block. -/
theorem blockOp_absorbed_pieces {W pre post a q R : List L} {X : E} {f : X ⟶ listObj o W}
    (h : W = pre ++ ((a ++ (q ++ R)) ++ post)) {x : listObj o a ⟶ listObj o a}
    {z : listObj o R ⟶ listObj o R}
    (hx : ∀ (post' : List L) (h' : W = pre ++ (a ++ post')),
      f ≫ (castIso o h').hom ≫ blockOp o pre x post' ≫ (castIso o h'.symm).hom = f)
    (hz : ∀ (h' : W = (pre ++ (a ++ q)) ++ (R ++ post)),
      f ≫ (castIso o h').hom ≫ blockOp o (pre ++ (a ++ q)) z post ≫ (castIso o h'.symm).hom = f) :
    f ≫ (castIso o h).hom ≫ blockOp o pre (blockOp o [] x (q ++ R) ≫
      listWhiskerLeft o a (listWhiskerLeft o q z)) post ≫ (castIso o h.symm).hom = f := by
  have hd : listWhiskerLeft o a (listWhiskerLeft o q z) =
      (castIso o (List.append_assoc a q R).symm).hom ≫ listWhiskerLeft o (a ++ q) z ≫
        (castIso o (List.append_assoc a q R)).hom := by
    simp [listWhiskerLeft_append]
  have first : f ≫ (castIso o h).hom ≫ blockOp o pre (blockOp o [] x (q ++ R)) post ≫
      (castIso o h.symm).hom = f := by
    refine Eq.trans (congrArg (f ≫ ·) ?_) (hx ((q ++ R) ++ post) (by simpa using h))
    rw [blockOp_blockOp]
    simp only [Category.assoc, castIso_hom_trans_assoc, castIso_hom_trans]
    exact castIso_blockOp_congr o x (List.append_nil pre) rfl _ _ _ _
  have last : f ≫ (castIso o h).hom ≫ blockOp o pre (listWhiskerLeft o a (listWhiskerLeft o q z))
      post ≫ (castIso o h.symm).hom = f := by
    refine Eq.trans (congrArg (f ≫ ·) ?_) (hz (by simpa using h))
    rw [hd, blockOp_comp, blockOp_comp, blockOp_castIso, blockOp_castIso,
      blockOp_listWhiskerLeft_append]
    simp only [Category.assoc, castIso_hom_trans_assoc, castIso_hom_trans]
  have inner : (castIso o h.symm).hom ≫ (castIso o h).hom = 𝟙 _ := by simp [castIso_hom_trans]
  rw [blockOp_comp, Category.assoc]
  calc f ≫ (castIso o h).hom ≫ blockOp o pre (blockOp o [] x (q ++ R)) post ≫
        blockOp o pre (listWhiskerLeft o a (listWhiskerLeft o q z)) post ≫ (castIso o h.symm).hom
      = (f ≫ (castIso o h).hom ≫ blockOp o pre (blockOp o [] x (q ++ R)) post ≫
          (castIso o h.symm).hom) ≫ (castIso o h).hom ≫
            blockOp o pre (listWhiskerLeft o a (listWhiskerLeft o q z)) post ≫
              (castIso o h.symm).hom := by
        simp only [Category.assoc, reassoc_of% inner]
    _ = f := by rw [first, last]

end Words

attribute [local instance] linePairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- **What absorbs a map at each gap of a region absorbs the maps at all its gaps.** -/
theorem blockOp_gapsEndo_absorbed {W : List (SweepLetter C)} {X : C}
    (f : X ⟶ listObj sweepObj W) (γ : D.T ⊗ (D.Tᘁ : C) ⟶ D.T ⊗ (D.Tᘁ : C)) :
    ∀ {g : ℕ} (sl : Fin g → C) (pre post : List (SweepLetter C))
      (h : W = pre ++ (regionWord D.T sl ++ post))
      (_ : ∀ j ≤ g, ∀ (pre' post' : List (SweepLetter C))
        (h' : W = pre' ++ (gapWord D.T ++ post')), pre'.length = pre.length + 5 * j →
          f ≫ (castIso sweepObj h').hom ≫
            blockOp sweepObj pre' (a := gapWord D.T) (b := gapWord D.T)
              (by exact couponFront γ (𝟙_ C)) post' ≫
            (castIso sweepObj h'.symm).hom = f),
      f ≫ (castIso sweepObj h).hom ≫ blockOp sweepObj pre ((restWord D sl).hom ≫
          gapsEndo D (fun s => ((sl s)ᘁ : C)) γ ≫ (restWord D sl).inv) post ≫
        (castIso sweepObj h.symm).hom = f
  | 0, sl, pre, post, h, hγ => by
    have e : regionWord D.T sl = gapWord D.T := by simp [regionWord]
    have move : ∀ {M : List (SweepLetter C)} (e : regionWord D.T sl = M)
        (x : listObj sweepObj M ⟶ listObj sweepObj M) (h' : W = pre ++ (M ++ post)),
        f ≫ (castIso sweepObj h').hom ≫ blockOp sweepObj pre x post ≫
            (castIso sweepObj h'.symm).hom = f →
        f ≫ (castIso sweepObj h).hom ≫ blockOp sweepObj pre ((castIso sweepObj e).hom ≫ x ≫
            (castIso sweepObj e).inv) post ≫ (castIso sweepObj h.symm).hom = f := by
      rintro M rfl x h' hx
      simpa using hx
    have := move e (by exact couponFront γ (𝟙_ C)) (e ▸ h)
      (hγ 0 le_rfl pre post (e ▸ h) (by simp))
    refine Eq.trans (congrArg (fun x => f ≫ _ ≫ blockOp sweepObj pre x post ≫ _) ?_) this
    have assoc4 : ∀ {P Q R S U V : C} (c : P ⟶ Q) (a : Q ⟶ R) (m : R ⟶ S) (b : S ⟶ U)
        (d : U ⟶ V), (c ≫ a) ≫ m ≫ b ≫ d = c ≫ (a ≫ m ≫ b) ≫ d := by
      intros
      simp only [Category.assoc]
    have conj : ∀ {T Q : C} (c : T ⊗ Q ⟶ T ⊗ Q),
        T ◁ (ρ_ Q).hom ≫ c ≫ T ◁ (ρ_ Q).inv = couponFront c (𝟙_ C) := fun c => by
      simp only [couponFront]
      monoidal
    exact (assoc4 (castIso sweepObj e).hom (D.T ◁ (ρ_ (D.Tᘁ : C)).hom) γ
      (D.T ◁ (ρ_ (D.Tᘁ : C)).inv) (castIso sweepObj e).inv).trans
        (congrArg (fun x => (castIso sweepObj e).hom ≫ x ≫ (castIso sweepObj e).inv) (conj γ))
  | g + 1, sl, pre, post, h, hγ => by
    have h₁ : W = pre ++ ((gapWord D.T ++ (slotWord D.T (sl 0) ++
        regionWord D.T fun s => sl s.succ)) ++ post) := regionWord_succ D.T sl ▸ h
    have ih := fun h' => blockOp_gapsEndo_absorbed f γ (fun s => sl s.succ)
      (pre ++ (gapWord D.T ++ slotWord D.T (sl 0))) post h'
      fun j hj pre' post' e hl => hγ (j + 1) (by omega) pre' post' e (by
        rw [hl]; simp [gapWord, slotWord]; omega)
    have main := blockOp_absorbed_pieces sweepObj h₁ (x := (by exact couponFront γ (𝟙_ C)))
      (fun post' h' => hγ 0 (Nat.zero_le _) pre post' h' (by simp)) ih
    have move : ∀ {M : List (SweepLetter C)} (e : regionWord D.T sl = M)
        (x : listObj sweepObj M ⟶ listObj sweepObj M) (h' : W = pre ++ (M ++ post)),
        f ≫ (castIso sweepObj h').hom ≫ blockOp sweepObj pre x post ≫
            (castIso sweepObj h'.symm).hom = f →
        f ≫ (castIso sweepObj h).hom ≫ blockOp sweepObj pre ((castIso sweepObj e).hom ≫ x ≫
            (castIso sweepObj e).inv) post ≫ (castIso sweepObj h.symm).hom = f := by
      rintro M rfl x h' hx
      simpa using hx
    refine Eq.trans (congrArg (fun x => f ≫ _ ≫ blockOp sweepObj pre x post ≫ _) ?_)
      (move (regionWord_succ D.T sl) _ h₁ main)
    have key : ∀ {T Q S B B' : C} (c : T ⊗ Q ⟶ T ⊗ Q) (r : B ≅ B') (m : B' ⟶ B'),
        (whiskerLeftIso T (whiskerLeftIso Q (whiskerLeftIso T (whiskerLeftIso S
              (whiskerLeftIso Q r)))) ≪≫ restShift T Q S B').hom ≫
            (c ⊗ₘ ((T ⊗ S) ⊗ Q) ◁ m) ≫
          (whiskerLeftIso T (whiskerLeftIso Q (whiskerLeftIso T (whiskerLeftIso S
              (whiskerLeftIso Q r)))) ≪≫ restShift T Q S B').inv =
        ((T ◁ (Q ◁ (λ_ _).inv ≫ (α_ Q _ _).inv) ≫ (α_ T (Q ⊗ 𝟙_ C) _).inv) ≫
            couponFront c (𝟙_ C) ▷ _ ≫
            (α_ T (Q ⊗ 𝟙_ C) _).hom ≫ T ◁ ((α_ Q _ _).hom ≫ Q ◁ (λ_ _).hom)) ≫
          T ◁ Q ◁ T ◁ S ◁ Q ◁ (r.hom ≫ m ≫ r.inv) := by
      intro T Q S B B' c r m
      have pass : T ◁ Q ◁ T ◁ S ◁ Q ◁ r.hom ≫ (restShift T Q S B').hom =
          (restShift T Q S B).hom ≫ (T ⊗ Q) ◁ ((T ⊗ S) ⊗ Q) ◁ r.hom := by
        simp only [restShift]
        monoidal
      have back : (restShift T Q S B').inv ≫ T ◁ Q ◁ T ◁ S ◁ Q ◁ r.inv =
          (T ⊗ Q) ◁ ((T ⊗ S) ⊗ Q) ◁ r.inv ≫ (restShift T Q S B).inv := by
        simp only [restShift]
        monoidal
      simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
      rw [back, pass, Category.assoc, ← id_tensorHom (T ⊗ Q) (((T ⊗ S) ⊗ Q) ◁ r.hom),
        ← id_tensorHom (T ⊗ Q) (((T ⊗ S) ⊗ Q) ◁ r.inv),
        tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp,
        Category.comp_id]
      simp only [← MonoidalCategory.whiskerLeft_comp, Category.assoc]
      generalize r.hom ≫ m ≫ r.inv = n'
      simp only [restShift, couponFront, MonoidalCategory.tensorHom_def,
        MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      monoidal
    have e := key (S := ((sl 0)ᘁ : C)) γ (restWord D fun s => sl s.succ)
      (gapsEndo D (fun s => ((sl s.succ)ᘁ : C)) γ)
    rw [restWord, gapsEndo, Iso.trans_hom, Iso.trans_inv, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    refine Eq.trans ?_ (congrArg (· ≫ _) e)
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

/-- **What absorbs the contraction at each gap of a sweep absorbs those of each of its regions.** -/
theorem blockOp_restContraction_absorbed {n : ℕ} (sl : Fin n → C) {X : C}
    (f : X ⟶ listObj sweepObj (sweepWord D.T sl))
    {g b : ℕ} (hf : ∀ j, b ≤ j → j ≤ b + g → f ≫ sweepContract D sl j = f) (c : Fin g → C)
    {pre post : List (SweepLetter C)}
    (hW : sweepWord D.T sl = pre ++ (regionWord D.T c ++ post))
    (hp : pre.length = 5 * b + 1) :
    f ≫ (castIso sweepObj hW).hom ≫ blockOp sweepObj pre ((restWord D c).hom ≫
        restContraction D (fun s => ((c s)ᘁ : C)) ≫ (restWord D c).inv) post ≫
      (castIso sweepObj hW.symm).hom = f :=
  blockOp_gapsEndo_absorbed D f (gapContraction D) c pre post hW fun j hj _ _ h' hl =>
    (congrArg (f ≫ ·) (blockOp_gapsContract D (j := b + j) h' (by omega))).trans
      (hf (b + j) (Nat.le_add_right b j) (by omega))

end FieldTheoryResults.Orbifold

end
