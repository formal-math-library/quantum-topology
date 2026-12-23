/-
Chains of moves of two points in a word of a braided category, and points moved as a block.
-/
import Canon.Lemmas.CategoryTheory.BraidSlidePair
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Chains of moves of two points

The moves of one or two points in a word are natural in the letters and in the points, a point
that stands just left of a letter may be absorbed in it, and the roles of the two points may be
exchanged. Two chains of moves commute when every link of the one and every link of the other
form a square (`BraidSlide.grid`). Two adjacent points that move in the same sense, one after
the other, are moved as their product, times their monodromy when the one has to pass the other
(`BraidSlide.link_eq_block`).
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.BraidSlide

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ### Maps of words -/

/-- The sources of a word of morphisms. -/
@[reducible] def sources : List (Arrow C) → List C
  | [] => []
  | f :: fs => f.left :: sources fs

/-- The targets of a word of morphisms. -/
@[reducible] def targets : List (Arrow C) → List C
  | [] => []
  | f :: fs => f.right :: targets fs

/-- A word of morphisms as a morphism of words. -/
def wordMap : ∀ fs : List (Arrow C), word (sources fs) ⟶ word (targets fs)
  | [] => 𝟙 (𝟙_ C)
  | f :: fs => f.hom ⊗ₘ wordMap fs

/-- Morphisms of the letters, beside a point. -/
def insLetters (S : C) : ∀ (fs : List (Arrow C)) (i : ℕ),
    insWord S (sources fs) i ⟶ insWord S (targets fs) i
  | [], _ => 𝟙 (S ⊗ 𝟙_ C)
  | f :: fs, 0 => S ◁ wordMap (f :: fs)
  | f :: fs, i + 1 => f.hom ⊗ₘ insLetters S fs i

/-- A morphism of a point in a word. -/
def insMap {S S' : C} (g : S ⟶ S') : ∀ (l : List C) (i : ℕ), insWord S l i ⟶ insWord S' l i
  | [], _ => g ▷ 𝟙_ C
  | X :: l, 0 => g ▷ word (X :: l)
  | X :: l, i + 1 => X ◁ insMap g l i

/-- Inserting the identity of a point in a word gives the identity. -/
theorem insMap_id (S : C) : ∀ (l : List C) (i : ℕ), insMap (𝟙 S) l i = 𝟙 (insWord S l i)
  | [], _ => id_whiskerRight S (𝟙_ C)
  | _ :: _, 0 => id_whiskerRight S _
  | X :: l, i + 1 => by simp [insMap, insMap_id S l i]

/-- Inserting morphisms of a point respects composition. -/
@[reassoc]
theorem insMap_comp {S S' S'' : C} (g : S ⟶ S') (g' : S' ⟶ S'') : ∀ (l : List C) (i : ℕ),
    insMap g l i ≫ insMap g' l i = insMap (g ≫ g') l i
  | [], _ => by simp [insMap]
  | _ :: _, 0 => by simp [insMap]
  | X :: l, i + 1 => by simp [insMap, ← insMap_comp g g' l i]

variable [BraidedCategory C]

/-- A passage is natural in all three objects. -/
@[reassoc]
theorem pass_naturality_all (o : Bool) {S S' X X' W W' : C} (g : S ⟶ S') (f : X ⟶ X')
    (h : W ⟶ W') :
    (g ⊗ₘ (f ⊗ₘ h)) ≫ (pass o S' X' W').hom = (pass o S X W).hom ≫ (f ⊗ₘ (g ⊗ₘ h)) := by
  simp only [MonoidalCategory.tensorHom_def, whiskerLeft_comp, Category.assoc]
  rw [pass_naturality, pass_naturality_passed_assoc, pass_naturality_point_assoc,
    whisker_exchange_assoc (f := f)]

/-- Putting a point in place is natural in the point. -/
@[reassoc]
theorem place_naturality_point (o : Bool) {S S' : C} (g : S ⟶ S') : ∀ (l : List C) (i : ℕ),
    g ▷ word l ≫ (place o S' l i).hom = (place o S l i).hom ≫ insMap g l i
  | [], _ => by simp [place, insMap]
  | _ :: _, 0 => by simp [place, insMap]
  | X :: l, i + 1 => by
    simp only [place, insMap, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
    rw [pass_naturality_point_assoc, ← whiskerLeft_comp, place_naturality_point o g l i,
      whiskerLeft_comp]

/-- Putting a point in place is natural in the letters. -/
@[reassoc]
theorem place_naturality_letters (o : Bool) (S : C) : ∀ (fs : List (Arrow C)) (i : ℕ),
    S ◁ wordMap fs ≫ (place o S (targets fs) i).hom =
      (place o S (sources fs) i).hom ≫ insLetters S fs i
  | [], _ => by simp [place, insLetters, wordMap]
  | _ :: _, 0 => by simp [place, insLetters]
  | f :: fs, i + 1 => by
    simp only [place, insLetters, wordMap, Iso.trans_hom, whiskerLeftIso_hom,
      Category.assoc]
    rw [← id_tensorHom, pass_naturality_all_assoc]
    congr 1
    rw [id_tensorHom, ← id_tensorHom f.right, ← id_tensorHom f.left, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
      place_naturality_letters o S fs i]

/-- The move of a point from the gap `i` to the gap `j`. -/
def movePoint (o : Bool) (S : C) (l : List C) (i j : ℕ) : insWord S l i ≅ insWord S l j :=
  (place o S l i).symm ≪≫ place o S l j

/-- Moves are natural in the point. -/
@[reassoc]
theorem movePoint_naturality_point (o : Bool) {S S' : C} (g : S ⟶ S') (l : List C) (i j : ℕ) :
    insMap g l i ≫ (movePoint o S' l i j).hom = (movePoint o S l i j).hom ≫ insMap g l j := by
  simp only [movePoint, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← cancel_epi (place o S l i).hom, ← place_naturality_point_assoc]
  simp [← place_naturality_point]

/-- Moves are natural in the letters. -/
@[reassoc]
theorem movePoint_naturality_letters (o : Bool) (S : C) (fs : List (Arrow C)) (i j : ℕ) :
    insLetters S fs i ≫ (movePoint o S (targets fs) i j).hom =
      (movePoint o S (sources fs) i j).hom ≫ insLetters S fs j := by
  simp only [movePoint, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← cancel_epi (place o S (sources fs) i).hom, ← place_naturality_letters_assoc]
  simp [← place_naturality_letters]

/-! ### A standing point absorbed in a letter -/

/-- The configuration of a standing point before letter number `n` and a point in the gap `g` of
the word in which the first is absorbed in that letter. -/
@[reducible] def absorbSlot : ℕ → ℕ → Slot
  | n, 0 => .secondHere n
  | 0, g + 1 => .firstHere (g + 1)
  | n + 1, g + 1 => .behind (absorbSlot n g)

/-- The word with `S` absorbed in the letter `X` is the word with `S` before `X`. -/
def absorbWord (S X : C) : ∀ pre post : List C,
    word (pre ++ (S ⊗ X) :: post) ≅ insWord S (pre ++ X :: post) pre.length
  | [], post => α_ S X (word post)
  | Y :: pre, post => whiskerLeftIso Y (absorbWord S X pre post)

/-- The absorption of a standing point, beside a moving one. -/
def absorb (S T X : C) : ∀ (pre post : List C) (g : ℕ),
    insWord T (pre ++ (S ⊗ X) :: post) g ≅
      pairWord S T (absorbSlot pre.length g) (pre ++ X :: post)
  | [], post, 0 => whiskerLeftIso T (absorbWord S X [] post)
  | [], post, g + 1 => α_ S X (insWord T post g)
  | Y :: pre, post, 0 => whiskerLeftIso T (absorbWord S X (Y :: pre) post)
  | Y :: pre, post, g + 1 => whiskerLeftIso Y (absorb S T X pre post g)

/-- Putting a point in place beside a letter that has absorbed another point. -/
theorem place_absorb (o o' : Bool) (S T X : C) : ∀ (pre post : List C) (g : ℕ),
    (place o' T (pre ++ (S ⊗ X) :: post) g).hom ≫ (absorb S T X pre post g).hom =
      T ◁ ((absorbWord S X pre post).hom ≫ (place o S (pre ++ X :: post) pre.length).inv) ≫
        (frameInner o o' S T (absorbSlot pre.length g) (pre ++ X :: post)).hom
  | [], post, 0 => by simp [place, absorb, absorbWord, frameInner, absorbSlot]
  | [], post, g + 1 => by
    simp only [List.nil_append, List.length_nil, absorb, absorbWord, frameInner, absorbSlot,
      place, Iso.trans_hom, whiskerLeftIso_hom, Iso.refl_inv, Category.comp_id, Category.assoc,
      pass_tensor, whiskerLeft_comp]
    simp
  | Y :: pre, post, 0 => by simp [place, absorb, absorbWord, frameInner, absorbSlot]
  | Y :: pre, post, g + 1 => by
    simp only [List.cons_append, List.length_cons, absorb, absorbWord, frameInner, absorbSlot,
      place, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc,
      whiskerLeft_comp]
    rw [← whiskerLeft_comp, place_absorb o o' S T X pre post g, whiskerLeft_comp,
      ← whiskerLeft_comp_assoc T (pass o S Y _).inv, Iso.inv_hom_id, whiskerLeft_id,
      Category.id_comp, ← pass_naturality_assoc, whiskerLeft_comp]
    simp

/-- The move of a point alone, beside a letter that has absorbed a standing point, is the move of
the second of two points, for either sense of the standing one. -/
theorem movePoint_absorb (o o' : Bool) (S T X : C) (pre post : List C) (g g' : ℕ) :
    (movePoint o' T (pre ++ (S ⊗ X) :: post) g g').hom ≫ (absorb S T X pre post g').hom =
      (absorb S T X pre post g).hom ≫
        (moveSecond o o' S T (pre ++ X :: post) (absorbSlot pre.length g)
          (absorbSlot pre.length g')).hom := by
  simp only [movePoint, moveSecond, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    place_absorb o o']
  rw [Iso.inv_comp_eq, reassoc_of% place_absorb o o' S T X pre post g, Iso.hom_inv_id_assoc]

/-- The move of the second point, the first standing in front of the whole word. -/
theorem moveSecond_front (o o' : Bool) (S T : C) (l : List C) (g g' : ℕ) :
    moveSecond o o' S T l (.firstHere g) (.firstHere g') =
      whiskerLeftIso S (movePoint o' T l g g') := by
  ext
  simp [moveSecond, frameInner, movePoint]

/-! ### Exchanging the two points -/

/-- The configuration with the roles of the points exchanged. -/
@[reducible] def Slot.swap : Slot → Slot
  | .firstHere k => .secondHere k
  | .secondHere i => .firstHere i
  | .behind p => .behind p.swap

/-- Exchanging the names of the two points. -/
def swapPair (S T : C) : ∀ (p : Slot) (l : List C), pairWord S T p l ≅ pairWord T S p.swap l
  | .firstHere _, _ => Iso.refl _
  | .secondHere _, _ => Iso.refl _
  | .behind p, [] => swapPair S T p []
  | .behind p, X :: l => whiskerLeftIso X (swapPair S T p l)

/-- The outer point of one naming is the outer point of the other. -/
theorem frameOuter_swap (o o' : Bool) (S T : C) : ∀ (p : Slot) (l : List C),
    (frameOuter o o' S T p l).hom ≫ (swapPair S T p l).hom = (frameInner o' o T S p.swap l).hom
  | .firstHere _, _ => Category.comp_id _
  | .secondHere _, _ => Category.comp_id _
  | .behind p, [] => frameOuter_swap o o' S T p []
  | .behind p, X :: l => by
    simp [frameOuter, frameInner, swapPair, ← frameOuter_swap o o' S T p l]

/-- Exchanging the names exchanges the moves. -/
theorem moveFirst_swap (o o' : Bool) (S T : C) (l : List C) (p q : Slot) :
    (moveFirst o o' S T l p q).hom ≫ (swapPair S T q l).hom =
      (swapPair S T p l).hom ≫ (moveSecond o' o T S l p.swap q.swap).hom := by
  simp only [moveFirst, moveSecond, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    ← frameOuter_swap]
  rw [Iso.inv_comp_eq, reassoc_of% frameOuter_swap o o' S T p l, Iso.hom_inv_id_assoc]

/-! ### The standing point's sense does not matter -/

/-- The gap of the first point. -/
def Slot.gapFirst : Slot → ℕ
  | .firstHere _ => 0
  | .secondHere i => i
  | .behind p => p.gapFirst + 1

/-- The gap of the second point. -/
def Slot.gapSecond : Slot → ℕ
  | .firstHere k => k
  | .secondHere _ => 0
  | .behind p => p.gapSecond + 1

/-- Exchanging the roles of the two points makes the first gap the old second gap. -/
theorem Slot.gapFirst_swap : ∀ p : Slot, p.swap.gapFirst = p.gapSecond
  | .firstHere _ => rfl
  | .secondHere _ => rfl
  | .behind p => congrArg (· + 1) (gapFirst_swap p)

/-- Placing the standing point and then undoing it leaves no trace of its sense. -/
theorem place_inv_frameInner (o₁ o₂ o' : Bool) (S T : C) : ∀ (p : Slot) (l : List C),
    T ◁ (place o₁ S l p.gapFirst).inv ≫ (frameInner o₁ o' S T p l).hom =
      T ◁ (place o₂ S l p.gapFirst).inv ≫ (frameInner o₂ o' S T p l).hom
  | .firstHere _, [] => rfl
  | .firstHere _, _ :: _ => rfl
  | .secondHere _, _ => by simp [frameInner, Slot.gapFirst]
  | .behind p, [] => by
    have hp : ∀ o i, place o S ([] : List C) i = Iso.refl _ := fun _ _ => rfl
    have h := place_inv_frameInner o₁ o₂ o' S T p []
    simp only [hp] at h ⊢
    exact h
  | .behind p, X :: l => by
    simp only [frameInner, Slot.gapFirst, place, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv, whiskerLeft_comp, Category.assoc]
    simp only [← whiskerLeft_comp_assoc T (pass _ S X _).inv, Iso.inv_hom_id, whiskerLeft_id,
      Category.id_comp]
    rw [pass_naturality_assoc, pass_naturality_assoc, ← whiskerLeft_comp, ← whiskerLeft_comp,
      place_inv_frameInner o₁ o₂ o' S T p l]

/-- The move of the second point does not depend on the sense of the first. -/
theorem moveSecond_sense (o₁ o₂ o' : Bool) (S T : C) (l : List C) {p q : Slot}
    (h : p.gapFirst = q.gapFirst) :
    moveSecond o₁ o' S T l p q = moveSecond o₂ o' S T l p q := by
  ext
  simp only [moveSecond, Iso.trans_hom, Iso.symm_hom]
  have hp := place_inv_frameInner o₁ o₂ o' S T p l
  have hq := place_inv_frameInner o₁ o₂ o' S T q l
  rw [← h] at hq
  rw [Iso.inv_comp_eq, ← cancel_epi (T ◁ (place o₁ S l p.gapFirst).inv), hq,
    reassoc_of% hp, Iso.hom_inv_id_assoc]

/-- The move of the first point does not depend on the sense of the second. -/
theorem moveFirst_sense (o o₁ o₂ : Bool) (S T : C) (l : List C) {p q : Slot}
    (h : p.gapSecond = q.gapSecond) :
    moveFirst o o₁ S T l p q = moveFirst o o₂ S T l p q := by
  ext
  rw [← cancel_mono (swapPair S T q l).hom, moveFirst_swap, moveFirst_swap,
    moveSecond_sense o₁ o₂ o T S l (by simpa only [Slot.gapFirst_swap] using h)]

/-! ### Chains -/

section Chain

variable {α β : Type*}

/-- The last position of a chain. -/
@[reducible] def chainEnd : α → List (Bool × α) → α
  | a, [] => a
  | _, (_, a') :: L => chainEnd a' L

/-- The links of a chain: sense, from, to. -/
def links : α → List (Bool × α) → List (Bool × α × α)
  | _, [] => []
  | a, (o, a') :: L => (o, a, a') :: links a' L

variable (S T : C) (l : List C) (conf : α → β → Slot)

/-- A chain of moves of the first point. -/
def chainFirst : ∀ (a : α) (L : List (Bool × α)) (b : β),
    pairWord S T (conf a b) l ≅ pairWord S T (conf (chainEnd a L) b) l
  | _, [], _ => Iso.refl _
  | a, (o, a') :: L, b => moveFirst o o S T l (conf a b) (conf a' b) ≪≫ chainFirst a' L b

/-- A chain of moves of the second point. -/
def chainSecond : ∀ (a : α) (b : β) (K : List (Bool × β)),
    pairWord S T (conf a b) l ≅ pairWord S T (conf a (chainEnd b K)) l
  | _, _, [] => Iso.refl _
  | a, b, (o, b') :: K => moveSecond o o S T l (conf a b) (conf a b') ≪≫ chainSecond a b' K

/-- The hypothesis of the square for a link of the first point and one of the second. -/
def SquareOK (x : Bool × α × α) (y : Bool × β × β) : Prop :=
  x.1 ≠ y.1 ∨
    ((conf x.2.1 y.2.1).secondBefore = (conf x.2.1 y.2.2).secondBefore ∧
      (conf x.2.2 y.2.1).secondBefore = (conf x.2.2 y.2.2).secondBefore) ∨
    ((conf x.2.1 y.2.1).secondBefore = (conf x.2.2 y.2.1).secondBefore ∧
      (conf x.2.1 y.2.2).secondBefore = (conf x.2.2 y.2.2).secondBefore)

variable {conf} (hS : ∀ a b b', (conf a b).gapFirst = (conf a b').gapFirst)
  (hT : ∀ a a' b, (conf a b).gapSecond = (conf a' b).gapSecond)

include hS hT in
/-- **The square of two links**, each with its own sense. -/
theorem link_square {o o' : Bool} {a a' : α} {b b' : β}
    (h : SquareOK conf (o, a, a') (o', b, b')) :
    moveSecond o' o' S T l (conf a b) (conf a b') ≪≫
        moveFirst o o S T l (conf a b') (conf a' b') =
      moveFirst o o S T l (conf a b) (conf a' b) ≪≫
        moveSecond o' o' S T l (conf a' b) (conf a' b') := by
  rw [moveSecond_sense o' o o' S T l (hS a b b'), moveSecond_sense o' o o' S T l (hS a' b b'),
    moveFirst_sense o o o' S T l (hT a a' b'), moveFirst_sense o o o' S T l (hT a a' b),
    moveFirst_moveSecond S T l h]

include hS hT in
/-- A link of the second point commutes with a chain of the first. -/
theorem link_chain {o' : Bool} {b b' : β} : ∀ (a : α) (L : List (Bool × α)),
    (∀ x ∈ links a L, SquareOK conf x (o', b, b')) →
      moveSecond o' o' S T l (conf a b) (conf a b') ≪≫ chainFirst S T l conf a L b' =
        chainFirst S T l conf a L b ≪≫
          moveSecond o' o' S T l (conf (chainEnd a L) b) (conf (chainEnd a L) b')
  | a, [], _ => by simp [chainFirst, chainEnd]
  | a, (o, a') :: L, h => by
    simp only [chainFirst, chainEnd]
    rw [← Iso.trans_assoc, link_square S T l hS hT (h _ (List.mem_cons_self ..)),
      Iso.trans_assoc, link_chain a' L fun x hx => h x (List.mem_cons_of_mem _ hx),
      Iso.trans_assoc]

include hS hT in
/-- **The grid**: two chains commute when every pair of their links forms a square. -/
theorem grid (a : α) (L : List (Bool × α)) : ∀ (b : β) (K : List (Bool × β)),
    (∀ x ∈ links a L, ∀ y ∈ links b K, SquareOK conf x y) →
      chainSecond S T l conf a b K ≪≫ chainFirst S T l conf a L (chainEnd b K) =
        chainFirst S T l conf a L b ≪≫ chainSecond S T l conf (chainEnd a L) b K
  | b, [], _ => by simp [chainSecond, chainEnd]
  | b, (o', b') :: K, h => by
    simp only [chainSecond, chainEnd]
    rw [Iso.trans_assoc, grid a L b' K fun x hx y hy => h x hx y (List.mem_cons_of_mem _ hy),
      ← Iso.trans_assoc, link_chain S T l hS hT a L fun x hx => h x hx _ (List.mem_cons_self ..),
      Iso.trans_assoc]

end Chain

/-! ### Adjacent points as a block -/

/-- The adjacent configuration in the gap `i`, the second point before the first when `c`. -/
@[reducible] def adjSlot (c : Bool) : ℕ → Slot
  | 0 => bif c then .secondHere 0 else .firstHere 0
  | i + 1 => .behind (adjSlot c i)

/-- In the adjacent configuration the second point comes first exactly when the flag is set. -/
theorem secondBefore_adjSlot (c : Bool) : ∀ i, (adjSlot c i).secondBefore = c
  | 0 => by cases c <;> rfl
  | i + 1 => secondBefore_adjSlot c i

/-- The product of two adjacent points, as the two points. -/
def blockSplit (S T : C) : ∀ (i : ℕ) (l : List C),
    insWord (S ⊗ T) l i ≅ pairWord S T (adjSlot false i) l
  | 0, [] => α_ S T (𝟙_ C)
  | 0, X :: l => α_ S T (word (X :: l))
  | i + 1, [] => blockSplit S T i []
  | i + 1, X :: l => whiskerLeftIso X (blockSplit S T i l)

/-- The adjacent configuration in which the second point is the left one, named from the
other side. -/
def swapAdj (S T : C) : ∀ (i : ℕ) (l : List C),
    pairWord T S (adjSlot false i) l ≅ pairWord S T (adjSlot true i) l
  | 0, _ => Iso.refl _
  | i + 1, [] => swapAdj S T i []
  | i + 1, X :: l => whiskerLeftIso X (swapAdj S T i l)

/-- The isomorphism that a morphism of a point gives on the words. -/
def insMapIso {S S' : C} (g : S ≅ S') (l : List C) (i : ℕ) : insWord S l i ≅ insWord S' l i where
  hom := insMap g.hom l i
  inv := insMap g.inv l i
  hom_inv_id := by rw [insMap_comp, g.hom_inv_id, insMap_id]
  inv_hom_id := by rw [insMap_comp, g.inv_hom_id, insMap_id]

/-- The product as the adjacent points in either order, the crossing being in the sense `o`. -/
def blockIso (o : Bool) (S T : C) (l : List C) : ∀ (c : Bool) (i : ℕ),
    insWord (S ⊗ T) l i ≅ pairWord S T (adjSlot c i) l
  | false, i => blockSplit S T i l
  | true, i => insMapIso (crossing o S T) l i ≪≫ blockSplit T S i l ≪≫ swapAdj S T i l

/-- Putting the product in place is putting adjacent points in place. -/
theorem frameOuter_adjSlot_false (o : Bool) (S T : C) : ∀ (i : ℕ) (l : List C),
    (frameOuter o o S T (adjSlot false i) l).hom =
      (α_ S T (word l)).inv ≫ (place o (S ⊗ T) l i).hom ≫ (blockSplit S T i l).hom
  | 0, [] => by
    change S ◁ 𝟙 (T ⊗ 𝟙_ C) = (α_ S T (𝟙_ C)).inv ≫ 𝟙 _ ≫ (α_ S T (𝟙_ C)).hom
    simp
  | 0, X :: l => by simp [frameOuter, place, blockSplit]
  | i + 1, [] => by
    have h := frameOuter_adjSlot_false o S T i []
    simp only [place, blockSplit, frameOuter, adjSlot] at h ⊢
    exact h
  | i + 1, X :: l => by
    simp only [frameOuter, place, blockSplit, adjSlot, Iso.trans_hom, whiskerLeftIso_hom,
      pass_block, Category.assoc, Iso.inv_hom_id_assoc, frameOuter_adjSlot_false o S T i l,
      whiskerLeft_comp]

/-- Putting the product in place, seen from the point that is outer. -/
theorem frameInner_adjSlot_true (o : Bool) (S T : C) : ∀ (i : ℕ) (l : List C),
    (frameInner o o S T (adjSlot true i) l).hom =
      (α_ T S (word l)).inv ≫ (place o (T ⊗ S) l i).hom ≫
        (blockSplit T S i l).hom ≫ (swapAdj S T i l).hom
  | 0, [] => by
    change T ◁ 𝟙 (S ⊗ 𝟙_ C) = (α_ T S (𝟙_ C)).inv ≫ 𝟙 _ ≫ (α_ T S (𝟙_ C)).hom ≫ 𝟙 _
    simp
  | 0, X :: l => by simp [frameInner, place, blockSplit, swapAdj]
  | i + 1, [] => by
    have h := frameInner_adjSlot_true o S T i []
    simp only [place, blockSplit, frameInner, swapAdj, adjSlot] at h ⊢
    exact h
  | i + 1, X :: l => by
    simp only [frameInner, place, blockSplit, swapAdj, adjSlot, Iso.trans_hom, whiskerLeftIso_hom,
      pass_block, Category.assoc, Iso.inv_hom_id_assoc, frameInner_adjSlot_true o S T i l,
      whiskerLeft_comp]

/-- The frame at an adjacent configuration is the placing of the product, up to the crossing in
front. -/
@[reassoc]
theorem frameOuter_adjSlot (o : Bool) (S T : C) (c : Bool) (i : ℕ) (l : List C) :
    (frameOuter o o S T (adjSlot c i) l).hom =
      (α_ S T (word l)).inv ≫ (place o (S ⊗ T) l i).hom ≫ (blockIso o S T l c i).hom := by
  cases c
  · exact frameOuter_adjSlot_false o S T i l
  · rw [frameOuter_eq, secondBefore_adjSlot, frameInner_adjSlot_true]
    simp only [frontCrossing, blockIso, insMapIso, Iso.trans_hom]
    rw [← place_naturality_point_assoc]
    simp [pass]

/-- The monodromy of two points, both crossings in the sense `o`. -/
def monodromy (o : Bool) (S T : C) : S ⊗ T ≅ S ⊗ T := crossing o S T ≪≫ crossing o T S

/-- What remains when the second of two adjacent points, first moved, comes from the side `c` to
the side `b` of the other. -/
def linkTwist (o : Bool) (S T : C) : Bool → Bool → (S ⊗ T ≅ S ⊗ T)
  | true, false => monodromy o S T
  | false, true => (monodromy o S T).symm
  | _, _ => Iso.refl _

/-- Passing there in front, seen on the product. -/
theorem frontCrossing_comp_symm (o : Bool) (S T W : C) (c b : Bool) :
    (frontCrossing o o S T W c).hom ≫ (frontCrossing o o S T W b).inv =
      (α_ S T W).inv ≫ (linkTwist o S T c b).hom ▷ W ≫ (α_ S T W).hom := by
  cases c <;> cases b <;> simp [frontCrossing, linkTwist, monodromy, pass]

/-- **One link of the block**: the second point moved first and the first after it, between
adjacent configurations with the second on the side `c` at both ends, is the link of the
product times their monodromy when the second passes the first. -/
theorem link_eq_block (o : Bool) (S T : C) (l : List C) (c : Bool) (i j : ℕ) (m : Slot) :
    (blockIso o S T l c i).hom ≫ (moveSecond o o S T l (adjSlot c i) m).hom ≫
        (moveFirst o o S T l m (adjSlot c j)).hom =
      (movePoint o (S ⊗ T) l i j).hom ≫ insMap (linkTwist o S T c m.secondBefore).hom l j ≫
        (blockIso o S T l c j).hom := by
  have hi : (frameInner o o S T (adjSlot c i) l).inv =
      (frameOuter o o S T (adjSlot c i) l).inv ≫ (frontCrossing o o S T (word l) c).hom := by
    rw [Iso.eq_inv_comp, frameOuter_eq, secondBefore_adjSlot, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hm : (frameInner o o S T m l).hom =
      (frontCrossing o o S T (word l) m.secondBefore).inv ≫ (frameOuter o o S T m l).hom := by
    rw [frameOuter_eq, Iso.inv_hom_id_assoc]
  simp only [moveSecond, moveFirst, movePoint, Iso.trans_hom, Iso.symm_hom, Category.assoc, hi,
    hm, Iso.hom_inv_id_assoc]
  rw [reassoc_of% frontCrossing_comp_symm o S T (word l) c m.secondBefore, frameOuter_adjSlot,
    Iso.hom_inv_id_assoc, place_naturality_point_assoc]
  have key : (blockIso o S T l c i).hom ≫ (frameOuter o o S T (adjSlot c i) l).inv ≫
      (α_ S T (word l)).inv = (place o (S ⊗ T) l i).inv := by
    rw [← cancel_epi (place o (S ⊗ T) l i).hom, Iso.hom_inv_id,
      ← cancel_epi (α_ S T (word l)).inv, ← frameOuter_adjSlot_assoc, Iso.hom_inv_id_assoc,
      Category.comp_id]
  rw [reassoc_of% key]

/-- The crossings of a block in the two senses differ by a monodromy. -/
theorem blockIso_sense (o o₀ : Bool) (S T : C) (l : List C) (c : Bool) (i : ℕ) :
    (blockIso o S T l c i).hom =
      insMap (bif c && (o != o₀) then (monodromy o S T).hom else 𝟙 _) l i ≫
        (blockIso o₀ S T l c i).hom := by
  cases c
  · simp [blockIso, insMap_id]
  · cases o <;> cases o₀ <;>
      simp [blockIso, insMapIso, insMap_id, insMap_comp_assoc, monodromy, crossing]

/-- Monodromies commute. -/
theorem linkTwist_comm (o : Bool) (S T : C) (c b : Bool) :
    (monodromy o S T).hom ≫ (linkTwist o S T c b).hom =
      (linkTwist o S T c b).hom ≫ (monodromy o S T).hom := by
  cases c <;> cases b <;> simp [linkTwist]

/-- A link of the block, the crossing of the product being in any sense `o₀`. -/
theorem link_eq_block' (o o₀ : Bool) (S T : C) (l : List C) (c : Bool) (i j : ℕ) (m : Slot) :
    (blockIso o₀ S T l c i).hom ≫ (moveSecond o o S T l (adjSlot c i) m).hom ≫
        (moveFirst o o S T l m (adjSlot c j)).hom =
      (movePoint o (S ⊗ T) l i j).hom ≫ insMap (linkTwist o S T c m.secondBefore).hom l j ≫
        (blockIso o₀ S T l c j).hom := by
  have h := link_eq_block o S T l c i j m
  rw [blockIso_sense o o₀ S T l c i, blockIso_sense o o₀ S T l c j, Category.assoc] at h
  set d := (bif c && (o != o₀) then (monodromy o S T).hom else 𝟙 (S ⊗ T)) with hd
  have hcomm : (linkTwist o S T c m.secondBefore).hom ≫ d =
      d ≫ (linkTwist o S T c m.secondBefore).hom := by
    rw [hd]
    cases c && (o != o₀)
    · simp
    · exact (linkTwist_comm o S T c _).symm
  have hiso : IsIso d := by
    rw [hd]
    cases c && (o != o₀) <;> simp only [cond_true, cond_false] <;> infer_instance
  have : IsIso (insMap d l i) := ⟨insMap (inv d) l i, by rw [insMap_comp, IsIso.hom_inv_id,
    insMap_id], by rw [insMap_comp, IsIso.inv_hom_id, insMap_id]⟩
  rw [← cancel_epi (insMap d l i), h, movePoint_naturality_point_assoc, insMap_comp_assoc,
    insMap_comp_assoc, hcomm]

end CategoryTheory.BraidSlide
