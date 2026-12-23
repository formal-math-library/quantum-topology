/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Autonomous.ListSlide
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.WordCrossing

/-!
# Operators on separated blocks of a word

Morphisms on two blocks of a word that do not overlap commute.  So the operators on separated
blocks compose block by block.

## Main results

* `FieldTheoryResults.Orbifold.blockOp_exchange`: two separated blocks.
* `FieldTheoryResults.Orbifold.blocksOp_comp`: the composite, block by block.
-/

open CategoryTheory MonoidalCategory Autonomous

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {L : Type w} {D : Type u} [Category.{v} D] [MonoidalCategory D] (o : L → D)

/-- **Morphisms on separated blocks of a word commute.** -/
theorem blockOp_exchange {W pre mid post pre' mid' post' : List L}
    (h : W = pre ++ (mid ++ post)) (h' : W = pre' ++ (mid' ++ post'))
    (le : pre.length + mid.length ≤ pre'.length) (f : listObj o mid ⟶ listObj o mid)
    (g : listObj o mid' ⟶ listObj o mid') :
    ((castIso o h).hom ≫ blockOp o pre f post ≫ (castIso o h.symm).hom) ≫
        ((castIso o h').hom ≫ blockOp o pre' g post' ≫ (castIso o h'.symm).hom) =
      ((castIso o h').hom ≫ blockOp o pre' g post' ≫ (castIso o h'.symm).hom) ≫
        ((castIso o h).hom ≫ blockOp o pre f post ≫ (castIso o h.symm).hom) := by
  obtain ⟨between, rfl, rfl⟩ : ∃ between, pre' = pre ++ (mid ++ between) ∧
      post = between ++ (mid' ++ post') := by
    have e : (pre ++ mid) ++ post = pre' ++ (mid' ++ post') := by
      rw [List.append_assoc, ← h, h']
    rcases List.append_eq_append_iff.1 e with ⟨c, hc, hp⟩ | ⟨c, hc, hp⟩
    · exact ⟨c, by rw [hc, List.append_assoc], hp⟩
    · obtain rfl : c = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg List.length hc
        simp only [List.length_append] at this
        omega)
      exact ⟨[], by simpa using hc.symm, by simpa using hp.symm⟩
  subst h
  have deep : ∀ (p q r : List L) {a b : List L} (x : listObj o a ⟶ listObj o b)
      (e : p ++ (q ++ (r ++ a)) = (p ++ (q ++ r)) ++ a)
      (e' : (p ++ (q ++ r)) ++ b = p ++ (q ++ (r ++ b))),
      (castIso o e).hom ≫ listWhiskerLeft o (p ++ (q ++ r)) x ≫ (castIso o e').hom =
        listWhiskerLeft o p (listWhiskerLeft o q (listWhiskerLeft o r x)) := by
    intro p q r a b x e e'
    rw [listWhiskerLeft_append o p (q ++ r), listWhiskerLeft_append o q r]
    simp only [listWhiskerLeft_comp, listWhiskerLeft_castIso, Category.assoc,
      castIso_hom_trans_assoc, castIso_hom_trans, castIso_refl, Iso.refl_hom, Category.id_comp,
      Category.comp_id]
  simp only [blockOp, castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id]
  erw [deep pre mid between]
  rw [← listWhiskerLeft_comp, ← listWhiskerLeft_comp]
  exact congrArg (listWhiskerLeft o pre) (appIso_conj_listWhiskerLeft o f _)

/-- A block passes the separated blocks behind it. -/
theorem blocksOp_exchange {W pre mid post : List L} (h : W = pre ++ (mid ++ post))
    (f : listObj o mid ⟶ listObj o mid) : ∀ {r : ℕ} (pre' mid' post' : Fin r → List L)
    (h' : ∀ i, W = pre' i ++ (mid' i ++ post' i))
    (_ : ∀ i, pre.length + mid.length ≤ (pre' i).length ∨
      (pre' i).length + (mid' i).length ≤ pre.length)
    (G : ∀ i, listObj o (mid' i) ⟶ listObj o (mid' i)),
    ((castIso o h).hom ≫ blockOp o pre f post ≫ (castIso o h.symm).hom) ≫
        blocksOp o W pre' mid' post' h' G =
      blocksOp o W pre' mid' post' h' G ≫
        ((castIso o h).hom ≫ blockOp o pre f post ≫ (castIso o h.symm).hom)
  | 0, _, _, _, _, _, _ => by simp [blocksOp]
  | r + 1, pre', mid', post', h', hs, G => by
    have step : ∀ {X : D} {F P Q : X ⟶ X}, F ≫ P = P ≫ F → F ≫ Q = Q ≫ F →
        F ≫ P ≫ Q = (P ≫ Q) ≫ F := fun hP hQ => by rw [reassoc_of% hP, hQ, Category.assoc]
    have one := (hs 0).elim (fun l => blockOp_exchange o h (h' 0) l f (G 0))
      fun l => (blockOp_exchange o (h' 0) h l (G 0) f).symm
    have e := step one (blocksOp_exchange h f (fun i => pre' i.succ) (fun i => mid' i.succ)
      (fun i => post' i.succ) (fun i => h' i.succ) (fun i => hs i.succ) fun i => G i.succ)
    simp only [blocksOp, Category.assoc] at e ⊢
    exact e

/-- **Operators on separated blocks compose block by block.** -/
theorem blocksOp_comp (W : List L) : ∀ {r : ℕ} (pre mid post : Fin r → List L)
    (h : ∀ i, W = pre i ++ (mid i ++ post i))
    (_ : ∀ i j, i < j → (pre i).length + (mid i).length ≤ (pre j).length ∨
      (pre j).length + (mid j).length ≤ (pre i).length)
    (F G : ∀ i, listObj o (mid i) ⟶ listObj o (mid i)),
    blocksOp o W pre mid post h F ≫ blocksOp o W pre mid post h G =
      blocksOp o W pre mid post h fun i => F i ≫ G i
  | 0, _, _, _, _, _, _, _ => Category.comp_id _
  | r + 1, pre, mid, post, h, hs, F, G => by
    have ih := blocksOp_comp W (fun i => pre i.succ) (fun i => mid i.succ)
      (fun i => post i.succ) (fun i => h i.succ)
      (fun i j hij => hs i.succ j.succ (Fin.succ_lt_succ_iff.2 hij))
      (fun i => F i.succ) fun i => G i.succ
    have ex := blocksOp_exchange o (h 0) (G 0) (fun i => pre i.succ) (fun i => mid i.succ)
      (fun i => post i.succ) (fun i => h i.succ) (fun i => hs 0 i.succ (Fin.succ_pos i))
      fun i => F i.succ
    have step : ∀ {X : D} {P Q R S T U : X ⟶ X}, R ≫ Q = Q ≫ R → P ≫ R = T → Q ≫ S = U →
        (P ≫ Q) ≫ R ≫ S = T ≫ U := fun hQR hT hU => by
      subst hT hU
      simp only [Category.assoc]
      rw [← reassoc_of% hQR]
    have head : ((castIso o (h 0)).hom ≫ blockOp o (pre 0) (F 0) (post 0) ≫
          (castIso o (h 0).symm).hom) ≫
        ((castIso o (h 0)).hom ≫ blockOp o (pre 0) (G 0) (post 0) ≫
          (castIso o (h 0).symm).hom) =
        (castIso o (h 0)).hom ≫ blockOp o (pre 0) (F 0 ≫ G 0) (post 0) ≫
          (castIso o (h 0).symm).hom := by
      simp [blockOp_comp, castIso_hom_trans_assoc]
    have e := step ex head ih
    simp only [blocksOp, Category.assoc] at e ⊢
    exact e

end FieldTheoryResults.Orbifold

end
