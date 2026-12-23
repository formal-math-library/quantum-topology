import Canon.Lemmas.BordismPresentation.StringNet.Words.Post
import Canon.Lemmas.StringNet.BlockMap

/-!
# Morphisms on the blocks of a word

Morphisms on the blocks of a concatenation act on the whole word, block by block.

## Main definitions and results

* `BordismPresentation.StringNets.blockLift`: the action.
* `BordismPresentation.StringNets.blockLift_comp_blockMap`, `blockLift_single`.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous

universe w w' v u

variable {ι : Type w} {κ : Type w'} {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C}
  {s t r : κ → List ι}

/-- Morphisms on the blocks of a concatenation, side by side. -/
def blockLift (g : ∀ x, listObj o (s x) ⟶ listObj o (t x)) :
    ∀ l : List κ, listObj o (l.flatMap s) ⟶ listObj o (l.flatMap t)
  | [] => 𝟙 _
  | x :: l => inWord (o := o) [] (l.flatMap s) rfl rfl (g x) ≫
      inWord (o := o) (t x) [] (by simp) (by simp) (blockLift g l)

/-- A first block and the others, side by side. -/
theorem inWord_head_tail {X X' Y Y' : List ι} (f : listObj o X ⟶ listObj o X')
    (g : listObj o Y ⟶ listObj o Y') (h : X ++ Y = [] ++ (X ++ Y)) (h' : X' ++ Y = [] ++ (X' ++ Y))
    (k : X' ++ Y = X' ++ (Y ++ [])) (k' : X' ++ Y' = X' ++ (Y' ++ [])) :
    inWord (o := o) [] Y h h' f ≫ inWord (o := o) X' [] k k' g =
      (appIso o X Y).hom ≫ (f ⊗ₘ g) ≫ (appIso o X' Y').inv := by
  simp only [inWord, onRight_nil, onLeft_nil, castIso_refl, Iso.refl_hom, Category.comp_id,
    onRight_comp, onRight_castIso, castIso_hom_trans, castIso_hom_trans_assoc, Category.assoc]
  simp [onLeft, onRight, tensorHom_def]

/-- Morphisms on blocks followed by morphisms out of the blocks. -/
theorem blockLift_comp_blockMap {B : κ → C} (g : ∀ x, listObj o (s x) ⟶ listObj o (t x))
    (m : ∀ x, listObj o (t x) ⟶ B x) (l : List κ) :
    blockLift g l ≫ blockMap t m l = blockMap s (fun x => g x ≫ m x) l := by
  induction l with
  | nil => exact Category.id_comp _
  | cons x l ih =>
    rw [blockLift, blockMap_cons, blockMap_cons, ← ih]
    refine (congrArg (· ≫ _) (inWord_head_tail (g x) (blockLift g l) _ _ _ _)).trans ?_
    simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom]

/-- Equalities on the blocks are an equality on the whole. -/
theorem blockLift_eq_castIso (g : ∀ x, listObj o (s x) ⟶ listObj o (t x)) {l : List κ}
    (hg : ∀ x ∈ l, ∃ h : s x = t x, g x = (castIso o h).hom) :
    ∃ h : l.flatMap s = l.flatMap t, blockLift g l = (castIso o h).hom := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons x l ih =>
    obtain ⟨h, hx⟩ := hg x List.mem_cons_self
    obtain ⟨h', hl⟩ := ih fun y hy => hg y (List.mem_cons_of_mem x hy)
    refine ⟨by simp [h, h'], ?_⟩
    rw [blockLift, hx, hl, inWord_castIso, inWord_castIso, castIso_hom_trans]

/-- Morphisms that are equalities off one block act on that block alone. -/
theorem blockLift_single (g : ∀ x, listObj o (s x) ⟶ listObj o (t x)) (l₁ l₂ : List κ) (d : κ)
    (hg₁ : ∀ x ∈ l₁, ∃ h : s x = t x, g x = (castIso o h).hom)
    (hg₂ : ∀ x ∈ l₂, ∃ h : s x = t x, g x = (castIso o h).hom)
    (h : (l₁ ++ d :: l₂).flatMap s = l₁.flatMap s ++ (s d ++ l₂.flatMap s))
    (h' : (l₁ ++ d :: l₂).flatMap t = l₁.flatMap s ++ (t d ++ l₂.flatMap s)) :
    blockLift g (l₁ ++ d :: l₂) =
      inWord (o := o) (l₁.flatMap s) (l₂.flatMap s) h h' (g d) := by
  induction l₁ with
  | nil =>
    obtain ⟨h₂, e₂⟩ := blockLift_eq_castIso g hg₂
    refine (congrArg (inWord (o := o) [] _ rfl rfl (g d) ≫ ·)
      ((congrArg (inWord (o := o) (t d) [] (by simp) (by simp)) e₂).trans
        (inWord_castIso _ _ _ _ h₂))).trans ?_
    rw [inWord_comp_castIso]
    rfl
  | cons x l ih =>
    obtain ⟨hx, ex⟩ := hg₁ x List.mem_cons_self
    change inWord (o := o) [] ((l ++ d :: l₂).flatMap s) rfl rfl (g x) ≫
      inWord (o := o) (t x) [] (by simp) (by simp) (blockLift g (l ++ d :: l₂)) = _
    rw [ex, inWord_castIso, castIso_comp_inWord,
      ih (fun y hy => hg₁ y (List.mem_cons_of_mem x hy)) (by simp) (by
        simpa [hx] using h'), inWord_nest]
    refine eq_of_heq (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _) <;> simp [hx]

end BordismPresentation.StringNets
