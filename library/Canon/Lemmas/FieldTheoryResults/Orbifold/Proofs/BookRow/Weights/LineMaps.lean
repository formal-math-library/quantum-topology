/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Weights.TurnedLegs

/-!
# Endomorphisms of the lines of a row

A word whose letters carry endomorphisms has their product as an endomorphism of its object.
Equal decorated words give the same endomorphism, and blocks of decorated letters give the
endomorphisms of the blocks.

## Main definitions

* `FieldTheoryResults.Orbifold.Decor`: letters with endomorphisms, with the product `lineMap`.
* `FieldTheoryResults.Orbifold.lineDecor`: a line of either direction with an endomorphism of its object.
* `FieldTheoryResults.Orbifold.rowLines`: endomorphisms at the triangles of a row at rest.

## Main results

* `FieldTheoryResults.Orbifold.lineMap_congr`: equal decorated words.
* `FieldTheoryResults.Orbifold.factorMap_naturality`: a morphism of blocks that passes them.
-/

open CategoryTheory MonoidalCategory Autonomous
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.BookPage (pictureStrands)
open TangleB.RibbonCat (signedObj)

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable (C) in
/-- **A letter with an endomorphism** of its object. -/
abbrev Decor : Type max u v :=
  Σ x : C × Bool, signedObj x ⟶ signedObj x

/-- **The endomorphisms of the letters of a word, side by side.** -/
def lineMap : ∀ D : List (Decor C),
    listObj signedObj (D.map Sigma.fst) ⟶ listObj signedObj (D.map Sigma.fst)
  | [] => 𝟙 _
  | d :: D => d.2 ⊗ₘ lineMap D

/-- A line with an endomorphism of its object, transposed if it runs down. -/
def lineDecor {X : C} (p : (X ⟶ X) × Bool) : Decor C :=
  ⟨(X, p.2), signedEnd p.1 p.2⟩

/-- **Equal decorated words have one endomorphism.** -/
theorem lineMap_congr {D D' : List (Decor C)} (h : D = D') {u : List (C × Bool)}
    (e : u = D.map Sigma.fst) :
    (castIso signedObj e).hom ≫ lineMap D ≫ (castIso signedObj e).inv =
      (castIso signedObj (e.trans (congrArg (List.map Sigma.fst) h))).hom ≫ lineMap D' ≫
        (castIso signedObj (e.trans (congrArg (List.map Sigma.fst) h))).inv := by
  subst h
  rfl

/-- A decorated word without endomorphisms has the identity. -/
theorem lineMap_eq_id : ∀ {D : List (Decor C)}, (∀ d ∈ D, d.2 = 𝟙 _) → lineMap D = 𝟙 _
  | [], _ => rfl
  | d :: D, h => by
    show d.2 ⊗ₘ lineMap D = _
    rw [h d List.mem_cons_self, lineMap_eq_id fun e he => h e (List.mem_cons_of_mem d he)]
    exact id_tensorHom_id _ _

/-- A concatenation has the two endomorphisms side by side. -/
theorem lineMap_append : ∀ (A B : List (Decor C))
    (e : A.map Sigma.fst ++ B.map Sigma.fst = (A ++ B).map Sigma.fst),
    (lineMap A ⊗ₘ lineMap B) ≫ (appIso signedObj (A.map Sigma.fst) (B.map Sigma.fst)).inv ≫
        (castIso signedObj e).hom =
      ((appIso signedObj (A.map Sigma.fst) (B.map Sigma.fst)).inv ≫ (castIso signedObj e).hom) ≫
        lineMap (A ++ B)
  | [], B, e => by
    show (𝟙 _ ⊗ₘ lineMap B) ≫ (λ_ _).hom ≫ 𝟙 _ = ((λ_ _).hom ≫ 𝟙 _) ≫ lineMap B
    simp [id_tensorHom]
  | d :: A, B, e => by
    have ih := lineMap_append A B (List.map_append).symm
    have hcast : (castIso signedObj e).hom = signedObj d.1 ◁
        (castIso signedObj (List.map_append (f := Sigma.fst) (l₁ := A) (l₂ := B)).symm).hom :=
      castIso_cons signedObj d.1 _
    rw [hcast]
    have aux : ∀ {P Q R S : C} {a : signedObj d.1 ⟶ signedObj d.1} {α : P ⟶ P} {β : Q ⟶ Q}
        (i : P ⊗ Q ⟶ R) (c : R ⟶ S) {γ : S ⟶ S}, (α ⊗ₘ β) ≫ i ≫ c = (i ≫ c) ≫ γ →
        ((a ⊗ₘ α) ⊗ₘ β) ≫ ((α_ _ _ _).hom ≫ signedObj d.1 ◁ i) ≫ signedObj d.1 ◁ c =
          (((α_ _ _ _).hom ≫ signedObj d.1 ◁ i) ≫ signedObj d.1 ◁ c) ≫ (a ⊗ₘ γ) := by
      intro P Q R S a α β i c γ h
      simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
      rw [associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, h, Category.assoc]
    exact aux _ _ ih

/-! ### Blocks -/

variable {L₁ : Type*} {E : L₁ → List (C × Bool)} (G : L₁ → List (Decor C))
  (hG : ∀ x, E x = (G x).map Sigma.fst)

/-- The endomorphism of a block. -/
def blockEnd (x : L₁) : listObj signedObj (E x) ⟶ listObj signedObj (E x) :=
  (castIso signedObj (hG x)).hom ≫ lineMap (G x) ≫ (castIso signedObj (hG x)).inv

include hG in
/-- The letters of blocks of decorated letters. -/
theorem flatMap'_decor (W : List L₁) : flatMap' E W = (flatMap' G W).map Sigma.fst := by
  simp only [flatMap', List.map_flatMap]
  exact List.flatMap_congr fun x _ => hG x

/-- **The endomorphisms of the blocks of a row are those of its decorated word.** -/
theorem mapList_flatIso : ∀ W : List L₁,
    mapList (fun x => listObj signedObj (E x)) (blockEnd G hG) W ≫
        (flatIso signedObj E W).hom ≫ (castIso signedObj (flatMap'_decor G hG W)).hom =
      ((flatIso signedObj E W).hom ≫ (castIso signedObj (flatMap'_decor G hG W)).hom) ≫
        lineMap (flatMap' G W)
  | [] => by
    show 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
    simp
  | x :: W => by
    have ih := mapList_flatIso W
    have split : ∀ {A B : List (C × Bool)} (a : A = (G x).map Sigma.fst)
        (b : B = (flatMap' G W).map Sigma.fst)
        (e : A ++ B = (G x ++ flatMap' G W).map Sigma.fst),
        (appIso signedObj A B).inv ≫ (castIso signedObj e).hom =
          ((castIso signedObj a).hom ⊗ₘ (castIso signedObj b).hom) ≫
            (appIso signedObj ((G x).map Sigma.fst) ((flatMap' G W).map Sigma.fst)).inv ≫
            (castIso signedObj (List.map_append).symm).hom := by
      rintro _ _ rfl rfl e
      simp
    have e₀ := split (hG x) (flatMap'_decor G hG W) (flatMap'_decor G hG (x :: W))
    have aux : ∀ {P P' Q Q' Q'' R S : C} (β : P ⟶ P) (μ : Q ⟶ Q) (F : Q ⟶ Q') (p : P ⊗ Q' ⟶ R)
        (c : R ⟶ S) (a : P ⟶ P') (b : Q' ⟶ Q'') (q : P' ⊗ Q'' ⟶ S) (α : P' ⟶ P')
        (γ : Q'' ⟶ Q'') (Γ : S ⟶ S), β ≫ a = a ≫ α → μ ≫ F ≫ b = (F ≫ b) ≫ γ →
        p ≫ c = (a ⊗ₘ b) ≫ q → (α ⊗ₘ γ) ≫ q = q ≫ Γ →
        (β ⊗ₘ μ) ≫ (P ◁ F ≫ p) ≫ c = ((P ◁ F ≫ p) ≫ c) ≫ Γ := by
      intro P P' Q Q' Q'' R S β μ F p c a b q α γ Γ hβ hμ hp hq
      simp only [Category.assoc, ← id_tensorHom] at hμ ⊢
      simp only [reassoc_of% hp, hp]
      rw [← hq]
      simp only [tensorHom_comp_tensorHom_assoc, Category.id_comp, hβ, hμ]
    refine aux _ _ _ _ _ _ _ _ (lineMap (G x)) _ _ ?_ ih e₀ ?_
    · simp [blockEnd]
    · exact (lineMap_append (G x) (flatMap' G W) (List.map_append).symm).trans rfl

/-- **A morphism of blocks that passes their endomorphisms passes those of their letters.** -/
theorem factorMap_naturality {l m : List L₁}
    {f f' : listObj (fun x => listObj signedObj (E x)) l ⟶
      listObj (fun x => listObj signedObj (E x)) m}
    (h : mapList (fun x => listObj signedObj (E x)) (blockEnd G hG) l ≫ f' =
      f ≫ mapList (fun x => listObj signedObj (E x)) (blockEnd G hG) m) :
    factorMap signedObj E f ≫ (castIso signedObj (flatMap'_decor G hG m)).hom ≫
        lineMap (flatMap' G m) ≫ (castIso signedObj (flatMap'_decor G hG m)).inv =
      ((castIso signedObj (flatMap'_decor G hG l)).hom ≫ lineMap (flatMap' G l) ≫
        (castIso signedObj (flatMap'_decor G hG l)).inv) ≫ factorMap signedObj E f' := by
  have key : ∀ W, (flatIso signedObj E W).hom ≫
      (castIso signedObj (flatMap'_decor G hG W)).hom ≫ lineMap (flatMap' G W) ≫
        (castIso signedObj (flatMap'_decor G hG W)).inv =
      mapList (fun x => listObj signedObj (E x)) (blockEnd G hG) W ≫
        (flatIso signedObj E W).hom := fun W => by
    rw [← Category.assoc, ← Category.assoc, ← mapList_flatIso G hG W]
    simp
  simp only [factorMap, Category.assoc]
  rw [key, ← reassoc_of% h, eq_comm, ← cancel_epi (flatIso signedObj E l).hom,
    reassoc_of% key l]
  simp

/-! ### A row at rest -/

variable {n : ℕ} {X : C}

/-- The letter of a strand of a row at rest with an endomorphism at its triangle. -/
def pageDecor (g : Fin (4 * (n + 1)) → (X ⟶ X)) (sl : Fin n → C) : PageStrand n → Decor C :=
  Sum.elim (fun x => lineDecor (g x, !(rowTable n x).2)) fun i => ⟨(sl i, false), 𝟙 _⟩

/-- The letters of a decorated row. -/
theorem rowWord_eq_decor (g : Fin (4 * (n + 1)) → (X ⟶ X)) (sl : Fin n → C) :
    rowWord X sl = ((pictureStrands n).map (pageDecor g sl)).map Sigma.fst := by
  rw [rowWord, List.map_map]
  refine List.map_congr_left fun z _ => ?_
  rcases z with x | i <;> rfl

/-- **Endomorphisms at the triangles of a row at rest.** -/
def rowLines (g : Fin (4 * (n + 1)) → (X ⟶ X)) (sl : Fin n → C) :
    listObj signedObj (rowWord X sl) ⟶ listObj signedObj (rowWord X sl) :=
  (castIso signedObj (rowWord_eq_decor g sl)).hom ≫
    lineMap ((pictureStrands n).map (pageDecor g sl)) ≫
      (castIso signedObj (rowWord_eq_decor g sl)).inv

end FieldTheoryResults.Orbifold

end
