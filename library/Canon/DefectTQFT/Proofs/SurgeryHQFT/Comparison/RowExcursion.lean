/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Cover
import Canon.Lemmas.StateSum.RowLetter

/-!
# A letter and the opposite letter on the slits of a row

A letter on the slits of a row is undone by the opposite letter at the same place: the cut that
moved gets back its degree and the push of the block is followed by its inverse.  So letters each
followed by their inverses change neither the slits after a word nor its morphism.

## Main results

* `StateSum.letterRow_letterRow_not`, `StateSum.letterMap_comp_not`: a letter and the opposite
  one.
* `StateSum.wordLetters_excursion`, `StateSum.wordMap_excursion`: excursions before a word.
* `StateSum.wordLetters_bookWord`, `StateSum.wordMap_bookWord`: the word of an open book.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (excursion excursion_cons allLetters bookWord)

universe u u₁ v₁ w

noncomputable section

namespace StateSum

variable {G : Type w} [Group G] {J : Type*} (deg : J → G)

/-- A letter and the opposite one keep the slits. -/
theorem letterRow_letterRow_not : ∀ (i : ℕ) (e : Bool) (ts : List (G × J × J)),
    letterRow deg i (!e) (letterRow deg i e ts) = ts
  | 0, false, [] => rfl
  | 0, false, [_] => rfl
  | 0, true, [] => rfl
  | 0, true, [_] => rfl
  | 0, false, t₁ :: t₂ :: ts => by simp [letterRow]
  | 0, true, t₁ :: t₂ :: ts => by simp [letterRow]
  | _ + 1, _, [] => rfl
  | i + 1, e, t :: ts => congrArg (t :: ·) (letterRow_letterRow_not i e ts)

/-- Excursions do not change the slits after a word. -/
theorem wordLetters_excursion {m : ℕ} : ∀ (l w : List (Fin (m - 1) × Bool))
    (ts : List (G × J × J)), wordLetters deg (excursion l ++ w) ts = wordLetters deg w ts
  | [], _, _ => rfl
  | a :: l, w, ts => by
    rw [excursion_cons, List.cons_append, List.cons_append, wordLetters, wordLetters,
      letterRow_letterRow_not, wordLetters_excursion l w ts]

/-- The word of an open book has the slits of the word. -/
theorem wordLetters_bookWord {m : ℕ} (w : List (Fin (m - 1) × Bool)) (ts : List (G × J × J)) :
    wordLetters deg (bookWord w) ts = wordLetters deg w ts :=
  wordLetters_excursion deg (allLetters m) w ts

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] {γ : Grading G C} {n : G → ℕ}
  {R : ∀ g, Fin (n g) → C} (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {S S' : J → C}
  {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} (D : ∀ j, TraceDual tr (S j) (S' j))
  (hS : ∀ j, γ.component (deg j) (S j))

/-- **A letter and the opposite one** compose to the identity. -/
theorem letterMap_comp_not : ∀ (i : ℕ) (e : Bool) (ts : List (G × J × J)) (X : C),
    letterMap deg hR D hS i e ts X ≫ letterMap deg hR D hS i (!e) (letterRow deg i e ts) X =
      eqToHom (congrArg (fun l => slotsObj S S' R l X) (letterRow_letterRow_not deg i e ts).symm)
  | 0, false, [], _ => Category.id_comp _
  | 0, false, [_], _ => Category.id_comp _
  | 0, true, [], _ => Category.id_comp _
  | 0, true, [_], _ => Category.id_comp _
  | _ + 1, _, [], _ => Category.id_comp _
  | i + 1, e, t :: ts, X => by
    refine ((comp_whiskerRight _ _ _).symm.trans
      (congrArg (· ▷ cutObj S S' R t) (letterMap_comp_not i e ts X))).trans ?_
    exact eqToHom_whiskerRight _ _
  | 0, false, t₁ :: t₂ :: ts, X => by
    have key : ∀ (a : G) (h : a = t₂.1) (he : a * slotDegree deg t₁ = t₂.1 * slotDegree deg t₁),
        segHom (hR t₂.1) (hR (t₂.1 * slotDegree deg t₁)) (S t₂.2.1 ⊗ S' t₂.2.2) (cutObj S S' R t₁)
            ((cutObj S S' R t₁)ᘁ : C) (component_cutObj deg hR D hS t₁) rfl ≫
          segInv (hR a) (hR (t₂.1 * slotDegree deg t₁)) (S t₂.2.1 ⊗ S' t₂.2.2) (cutObj S S' R t₁)
            (component_cutObj deg hR D hS t₁) he =
        eqToHom (congrArg (fun c => cutObj S S' R (c, t₂.2) ⊗ cutObj S S' R t₁) h.symm) := by
      rintro _ rfl he
      exact segHom_segInv _ _ _ _ _ he
    refine (pair _ _ _ (key _ (mul_inv_cancel_right _ _) (inv_mul_cancel_right _ _))).trans ?_
    exact left_flat _ (congrArg (fun c => cutObj S S' R (c, t₂.2)) (mul_inv_cancel_right _ _).symm)
  | 0, true, t₁ :: t₂ :: ts, X => by
    have key : ∀ (b : G) (h : b = t₁.1)
        (he : t₁.1 * (slotDegree deg t₂)⁻¹ * slotDegree deg t₂ = b),
        segInv (hR (t₁.1 * (slotDegree deg t₂)⁻¹)) (hR t₁.1) (S t₁.2.1 ⊗ S' t₁.2.2)
            (cutObj S S' R t₂) (component_cutObj deg hR D hS t₂) (inv_mul_cancel_right t₁.1 _) ≫
          segHom (hR (t₁.1 * (slotDegree deg t₂)⁻¹)) (hR b) (S t₁.2.1 ⊗ S' t₁.2.2)
            (cutObj S S' R t₂) ((cutObj S S' R t₂)ᘁ : C) (component_cutObj deg hR D hS t₂) he =
        eqToHom (congrArg (fun c => cutObj S S' R t₂ ⊗ cutObj S S' R (c, t₁.2)) h.symm) := by
      rintro _ rfl _
      exact segInv_segHom _ _ _ _ _ _
    refine (pair _ _ _ (key _ (inv_mul_cancel_right _ _) rfl)).trans ?_
    exact right_flat _ (congrArg (fun c => cutObj S S' R (c, t₁.2)) (inv_mul_cancel_right _ _).symm)
where
  pair {O A B A' B' A'' B'' : C} (φ : A ⊗ B ⟶ A' ⊗ B') (ψ : A' ⊗ B' ⟶ A'' ⊗ B'')
      (χ : A ⊗ B ⟶ A'' ⊗ B'') (h : φ ≫ ψ = χ) :
      ((α_ O A B).hom ≫ O ◁ φ ≫ (α_ O A' B').inv) ≫
          (α_ O A' B').hom ≫ O ◁ ψ ≫ (α_ O A'' B'').inv =
        (α_ O A B).hom ≫ O ◁ χ ≫ (α_ O A'' B'').inv := by
    simp [← h]
  left_flat {O B B' : C} (A : C) (p : B = B') :
      (α_ O B A).hom ≫ O ◁ eqToHom (congrArg (· ⊗ A) p) ≫ (α_ O B' A).inv =
        eqToHom (congrArg (fun Z => (O ⊗ Z) ⊗ A) p) := by
    subst p
    simp
  right_flat {O B B' : C} (A : C) (p : B = B') :
      (α_ O A B).hom ≫ O ◁ eqToHom (congrArg (A ⊗ ·) p) ≫ (α_ O A B').inv =
        eqToHom (congrArg (fun Z => (O ⊗ A) ⊗ Z) p) := by
    subst p
    simp

/-- **Excursions do not change the morphism of a word.** -/
theorem wordMap_excursion {m : ℕ} : ∀ (l w : List (Fin (m - 1) × Bool)) (ts : List (G × J × J))
    (X : C), wordMap deg hR D hS (excursion l ++ w) ts X ≫
        eqToHom (congrArg (fun q => slotsObj S S' R q X) (wordLetters_excursion deg l w ts)) =
      wordMap deg hR D hS w ts X
  | [], _, _, _ => Category.comp_id _
  | a :: l, w, ts, X => by
    have key : ∀ (ts' : List (G × J × J)) (p : ts' = ts)
        (q : wordLetters deg (excursion l ++ w) ts' = wordLetters deg w ts),
        eqToHom (congrArg (fun r => slotsObj S S' R r X) p.symm) ≫
            wordMap deg hR D hS (excursion l ++ w) ts' X ≫
              eqToHom (congrArg (fun r => slotsObj S S' R r X) q) =
          wordMap deg hR D hS w ts X := by
      rintro _ rfl q
      simpa using wordMap_excursion l w _ X
    show (letterMap deg hR D hS a.1.val a.2 ts X ≫ letterMap deg hR D hS a.1.val (!a.2)
      (letterRow deg a.1.val a.2 ts) X ≫ wordMap deg hR D hS (excursion l ++ w)
        (letterRow deg a.1.val (!a.2) (letterRow deg a.1.val a.2 ts)) X) ≫ eqToHom _ = _
    rw [← Category.assoc (letterMap deg hR D hS a.1.val a.2 ts X), letterMap_comp_not,
      Category.assoc]
    exact key _ (letterRow_letterRow_not deg _ _ ts)
      (by rw [letterRow_letterRow_not]; exact wordLetters_excursion deg l w ts)

/-- **The word of an open book** has the morphism of the word. -/
theorem wordMap_bookWord {m : ℕ} (w : List (Fin (m - 1) × Bool)) (ts : List (G × J × J)) (X : C)
    {ts' : List (G × J × J)} (h : wordLetters deg (bookWord w) ts = ts') :
    wordMap deg hR D hS (bookWord w) ts X ≫ eqToHom (congrArg (fun r => slotsObj S S' R r X) h) =
      wordMap deg hR D hS w ts X ≫ eqToHom (congrArg (fun r => slotsObj S S' R r X)
        ((wordLetters_bookWord deg w ts).symm.trans h)) := by
  subst h
  rw [← wordMap_excursion deg hR D hS (allLetters m) w ts X, Category.assoc, eqToHom_trans]
  rfl

end StateSum

end
