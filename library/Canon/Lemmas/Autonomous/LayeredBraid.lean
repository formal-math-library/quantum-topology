/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Autonomous.ListCross
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Layered braids on list tensor products

A word of crossings of neighbouring factors of a list tensor product in a braided category is
layered for a depth of the factors when at every crossing the factor of smaller depth is in front.
Two layered words that end at the same list give the same morphism, whatever their lengths and
whatever crossings they make on the way.

## Main definitions

* `Autonomous.swapAt`, `Autonomous.braidList`, `Autonomous.braidMap`: words of crossings.
* `Autonomous.IsLayered`: the condition on the depths.

## Main results

* `Autonomous.braidMap_eq_of_isLayered`: layered words with the same end give one morphism.
-/

universe v u w

open CategoryTheory MonoidalCategory

namespace Autonomous

variable {L : Type w} {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  (o : L → D)

/-- The list with its factors at `i` and `i + 1` exchanged. -/
def swapAt : ℕ → List L → List L
  | 0, a :: b :: r => b :: a :: r
  | i + 1, a :: r => a :: swapAt i r
  | _, r => r

/-- The list at the end of a word of crossings. -/
def braidList : List (ℕ × Bool) → List L → List L
  | [], l => l
  | s :: w, l => braidList w (swapAt s.1 l)

/-- The depths of the two factors at every crossing say which is in front, smaller meaning in
front. -/
def IsLayered (d : L → ℕ) : List (ℕ × Bool) → List L → Bool
  | [], _ => true
  | s :: w, l =>
    (match l.drop s.1 with
      | a :: b :: _ => d a != d b && s.2 == decide (d a < d b)
      | _ => false) && IsLayered d w (swapAt s.1 l)

/-- The first two of three factors crossing, `true` when the first passes in front. -/
def swapFirst (p : Bool) (A B R : D) : A ⊗ (B ⊗ R) ⟶ B ⊗ (A ⊗ R) :=
  (α_ A B R).inv ≫ crossMap p A B ▷ R ≫ (α_ B A R).hom

/-- The crossing of the factors at `i` and `i + 1`. -/
def crossAt (p : Bool) : (i : ℕ) → (l : List L) → (listObj o l ⟶ listObj o (swapAt i l))
  | 0, a :: b :: r => swapFirst p (o a) (o b) (listObj o r)
  | i + 1, a :: r => o a ◁ crossAt p i r
  | 0, [] => 𝟙 _
  | 0, [_] => 𝟙 _
  | _ + 1, [] => 𝟙 _

/-- The morphism of a word of crossings. -/
def braidMap : (w : List (ℕ × Bool)) → (l : List L) → (listObj o l ⟶ listObj o (braidList w l))
  | [], _ => 𝟙 _
  | s :: w, l => crossAt o s.2 s.1 l ≫ braidMap w (swapAt s.1 l)

/-- Crossings undo each other. -/
theorem swapFirst_comp_not (p : Bool) (A B R : D) :
    swapFirst p A B R ≫ swapFirst (!p) B A R = 𝟙 _ := by
  cases p <;> simp [swapFirst, crossMap]

/-- A crossing is natural in the factors after it. -/
theorem swapFirst_naturality (p : Bool) (A B : D) {R R' : D} (f : R ⟶ R') :
    A ◁ B ◁ f ≫ swapFirst p A B R' = swapFirst p A B R ≫ B ◁ A ◁ f := by
  calc A ◁ B ◁ f ≫ swapFirst p A B R'
      = 𝟙 _ ⊗≫ ((A ⊗ B) ◁ f ≫ crossMap p A B ▷ R') ⊗≫ 𝟙 _ := by
        simp only [swapFirst]; monoidal
    _ = 𝟙 _ ⊗≫ (crossMap p A B ▷ R ≫ (B ⊗ A) ◁ f) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by simp only [swapFirst]; monoidal

/-- Passing a third factor commutes with a crossing. -/
theorem swapFirst_yang_baxter (p q : Bool) (A B C R : D) :
    swapFirst p A B (C ⊗ R) ≫ B ◁ swapFirst q A C R ≫ swapFirst q B C (A ⊗ R) =
      A ◁ swapFirst q B C R ≫ swapFirst q A C (B ⊗ R) ≫ C ◁ swapFirst p A B R := by
  have hn : ∀ {X Y : D} (f : X ⟶ Y), f ▷ C ≫ crossMap q Y C = crossMap q X C ≫ C ◁ f := by
    intro X Y f
    cases q
    · exact BraidedCategory.braiding_inv_naturality_left f C
    · exact BraidedCategory.braiding_naturality_left f C
  have ht : ∀ X Y : D, crossMap q (X ⊗ Y) C = (α_ X Y C).hom ≫ X ◁ crossMap q Y C ≫
      (α_ X C Y).inv ≫ crossMap q X C ▷ Y ≫ (α_ C X Y).hom := fun X Y => by
    cases q
    · exact BraidedCategory.braiding_tensor_right_inv C X Y
    · exact BraidedCategory.braiding_tensor_left_hom X Y C
  have h := hn (crossMap p A B)
  rw [ht, ht] at h
  calc swapFirst p A B (C ⊗ R) ≫ B ◁ swapFirst q A C R ≫ swapFirst q B C (A ⊗ R)
      = 𝟙 _ ⊗≫ (crossMap p A B ▷ C ≫ ((α_ B A C).hom ≫ B ◁ crossMap q A C ≫
          (α_ B C A).inv ≫ crossMap q B C ▷ A ≫ (α_ C B A).hom)) ▷ R ⊗≫ 𝟙 _ := by
        simp only [swapFirst]; monoidal
    _ = 𝟙 _ ⊗≫ (((α_ A B C).hom ≫ A ◁ crossMap q B C ≫ (α_ A C B).inv ≫
          crossMap q A C ▷ B ≫ (α_ C A B).hom) ≫ C ◁ crossMap p A B) ▷ R ⊗≫ 𝟙 _ := by
        rw [h]
    _ = _ := by simp only [swapFirst]; monoidal

/-! ### Sorting -/

variable (d : L → ℕ)

/-- A morphism before a morphism into some list. -/
def precomp {A B : D} (f : A ⟶ B) (s : Σ m : List L, (B ⟶ listObj o m)) :
    Σ m : List L, (A ⟶ listObj o m) :=
  ⟨s.1, f ≫ s.2⟩

omit [BraidedCategory D] in
theorem precomp_precomp {A B B' : D} (f : A ⟶ B) (g : B ⟶ B')
    (s : Σ m : List L, (B' ⟶ listObj o m)) :
    precomp o f (precomp o g s) = precomp o (f ≫ g) s :=
  Sigma.ext rfl (heq_of_eq (Category.assoc _ _ _).symm)

omit [BraidedCategory D] in
theorem precomp_id {A : D} (s : Σ m : List L, (A ⟶ listObj o m)) : precomp o (𝟙 A) s = s :=
  Sigma.ext rfl (heq_of_eq (Category.id_comp _))

/-- A factor put before the list at the end. -/
def consThen (b : L) {A : D} (s : Σ m : List L, (A ⟶ listObj o m)) :
    Σ m : List L, (o b ⊗ A ⟶ listObj o m) :=
  ⟨b :: s.1, o b ◁ s.2⟩

omit [BraidedCategory D] in
theorem consThen_precomp (b : L) {A B : D} (f : A ⟶ B) (s : Σ m : List L, (B ⟶ listObj o m)) :
    consThen o b (precomp o f s) = precomp o (o b ◁ f) (consThen o b s) :=
  Sigma.ext rfl (heq_of_eq (MonoidalCategory.whiskerLeft_comp _ _ _))

/-- A factor put into a list at the first deeper factor, behind those before. -/
def insertMapSorted (a : L) :
    (r : List L) → Σ m : List L, (o a ⊗ listObj o r ⟶ listObj o m)
  | [] => ⟨[a], 𝟙 _⟩
  | b :: r =>
    if d a < d b then ⟨a :: b :: r, 𝟙 _⟩
    else precomp o (swapFirst false (o a) (o b) (listObj o r))
      (consThen o b (insertMapSorted a r))

/-- A factor put into the list at the end. -/
def insertThen (a : L) {A : D} (s : Σ m : List L, (A ⟶ listObj o m)) :
    Σ m : List L, (o a ⊗ A ⟶ listObj o m) :=
  precomp o (o a ◁ s.2) (insertMapSorted o d a s.1)

theorem insertThen_precomp (a : L) {A B : D} (f : A ⟶ B) (s : Σ m : List L, (B ⟶ listObj o m)) :
    insertThen o d a (precomp o f s) = precomp o (o a ◁ f) (insertThen o d a s) := by
  simp only [insertThen, precomp_precomp, ← MonoidalCategory.whiskerLeft_comp]
  rfl

theorem insertThen_mk (a : L) (r : List L) :
    insertThen o d a ⟨r, 𝟙 _⟩ = insertMapSorted o d a r := by
  rw [insertThen, MonoidalCategory.whiskerLeft_id, precomp_id]

theorem insertThen_consThen_of_lt {a b : L} (h : d a < d b) {A : D}
    (s : Σ m : List L, (A ⟶ listObj o m)) :
    insertThen o d a (consThen o b s) = consThen o a (consThen o b s) := by
  simp only [insertThen, consThen, insertMapSorted, if_pos h]
  exact Sigma.ext rfl (heq_of_eq (Category.comp_id _))

theorem insertThen_consThen_of_not_lt {a b : L} (h : ¬ d a < d b) {A : D}
    (s : Σ m : List L, (A ⟶ listObj o m)) :
    insertThen o d a (consThen o b s) =
      precomp o (swapFirst false (o a) (o b) A) (consThen o b (insertThen o d a s)) := by
  obtain ⟨r, g⟩ := s
  show precomp o (o a ◁ o b ◁ g) (insertMapSorted o d a (b :: r)) =
    precomp o _ (consThen o b (precomp o (o a ◁ g) (insertMapSorted o d a r)))
  rw [insertMapSorted, if_neg h, consThen_precomp, precomp_precomp, precomp_precomp]
  exact congrArg (precomp o · (consThen o b (insertMapSorted o d a r)))
    (swapFirst_naturality false (o a) (o b) g)

/-- The factors of a list brought to the order of their depths. -/
def sortMap : (l : List L) → Σ m : List L, (listObj o l ⟶ listObj o m)
  | [] => ⟨[], 𝟙 _⟩
  | a :: l => insertThen o d a (sortMap l)

instance isIso_insertMapSorted (a : L) : ∀ r : List L, IsIso (insertMapSorted o d a r).2
  | [] => by simp only [insertMapSorted]; infer_instance
  | b :: r => by
    have := isIso_insertMapSorted a r
    by_cases h : d a < d b
    · rw [insertMapSorted, if_pos h]; infer_instance
    · rw [insertMapSorted, if_neg h]
      simp only [precomp, consThen, swapFirst, crossMap, Bool.false_eq_true, if_false]
      infer_instance

instance isIso_sortMap : ∀ l : List L, IsIso (sortMap o d l).2
  | [] => by simp only [sortMap]; infer_instance
  | a :: l => by
    have := isIso_sortMap l
    simp only [sortMap, insertThen, precomp]; infer_instance

/-- Inserting two factors in the other order. -/
theorem insertMapSorted_comm {a b : L} (hab : d a < d b) : ∀ r : List L,
    precomp o (swapFirst true (o a) (o b) (listObj o r))
        (insertThen o d b (insertMapSorted o d a r)) =
      insertThen o d a (insertMapSorted o d b r)
  | [] => by
    have h₁ : ¬ d b < d a := not_lt.2 hab.le
    have e : ∀ x : L, insertMapSorted o d x [] = consThen o x ⟨[], 𝟙 _⟩ := fun x =>
      Sigma.ext rfl (heq_of_eq (MonoidalCategory.whiskerLeft_id _ _).symm)
    rw [e, e, insertThen_consThen_of_lt o d hab, insertThen_consThen_of_not_lt o d h₁,
      precomp_precomp, insertThen_mk, e]
    refine (congrArg (precomp o · _) (swapFirst_comp_not true (o a) (o b) _)).trans ?_
    exact precomp_id o _
  | c :: r => by
    have h₁ : ¬ d b < d a := not_lt.2 hab.le
    have ec : (⟨c :: r, 𝟙 _⟩ : Σ m : List L, (listObj o (c :: r) ⟶ listObj o m)) =
        consThen o c ⟨r, 𝟙 _⟩ :=
      Sigma.ext rfl (heq_of_eq (MonoidalCategory.whiskerLeft_id _ _).symm)
    rw [← insertThen_mk o d a (c :: r), ← insertThen_mk o d b (c :: r), ec]
    by_cases hac : d a < d c
    · rw [insertThen_consThen_of_lt o d hac]
      rw [insertThen_consThen_of_not_lt o d h₁, precomp_precomp]
      refine (congrArg (precomp o · _) (swapFirst_comp_not true (o a) (o b) _)).trans ?_
      rw [precomp_id]
      by_cases hbc : d b < d c
      · simp only [insertThen_consThen_of_lt o d hbc, insertThen_consThen_of_lt o d hab]
      · rw [insertThen_consThen_of_not_lt o d hbc, insertThen_precomp,
          insertThen_consThen_of_lt o d hac, consThen_precomp]
    · have hbc : ¬ d b < d c := fun h => hac (hab.trans h)
      have ih := insertMapSorted_comm hab r
      rw [← insertThen_mk o d a r, ← insertThen_mk o d b r] at ih
      rw [insertThen_consThen_of_not_lt o d hac, insertThen_consThen_of_not_lt o d hbc,
        insertThen_precomp, insertThen_precomp, insertThen_consThen_of_not_lt o d hbc,
        insertThen_consThen_of_not_lt o d hac, precomp_precomp, precomp_precomp, precomp_precomp,
        ← ih, consThen_precomp, precomp_precomp]
      refine congrArg (precomp o · _) ?_
      rw [Category.assoc, Category.assoc]
      exact swapFirst_yang_baxter true false (o a) (o b) (o c) (listObj o r)

/-- **A layered crossing does not change the sorted list.** -/
theorem sortMap_crossAt : ∀ (i : ℕ) (l : List L) (p : Bool),
    IsLayered d [(i, p)] l = true →
      precomp o (crossAt o p i l) (sortMap o d (swapAt i l)) = sortMap o d l
  | 0, a :: b :: r, p, h => by
    simp [IsLayered] at h
    obtain ⟨hne, rfl⟩ := h
    rcases hs : sortMap o d r with ⟨m, g⟩
    have hr : (⟨m, g⟩ : Σ m : List L, (listObj o r ⟶ listObj o m)) =
        precomp o g ⟨m, 𝟙 _⟩ :=
      Sigma.ext rfl (heq_of_eq (Category.comp_id _).symm)
    simp only [swapAt, sortMap, hs, crossAt]
    simp only [hr, insertThen_precomp, precomp_precomp, insertThen_mk]
    rcases lt_or_gt_of_ne hne with hab | hba
    · rw [decide_eq_true hab, ← insertMapSorted_comm o d hab m, precomp_precomp]
      exact congrArg (precomp o · _) (swapFirst_naturality true (o a) (o b) g).symm
    · rw [decide_eq_false (not_lt.2 hba.le), ← insertMapSorted_comm o d hba m, precomp_precomp]
      refine congrArg (precomp o · _) ?_
      rw [← swapFirst_naturality false (o a) (o b) g, Category.assoc]
      exact (congrArg _ (swapFirst_comp_not false (o a) (o b) _)).trans (Category.comp_id _)
  | i + 1, a :: r, p, h => by
    have ih := sortMap_crossAt i r p (by simpa [IsLayered] using h)
    simp only [swapAt, sortMap, crossAt]
    rw [← ih, insertThen_precomp]
  | 0, [], _, h => by simp [IsLayered] at h
  | 0, [_], _, h => by simp [IsLayered] at h
  | _ + 1, [], _, h => by simp [IsLayered] at h

/-- A layered word does not change the sorted list. -/
theorem sortMap_braidMap : ∀ (w : List (ℕ × Bool)) (l : List L), IsLayered d w l = true →
    precomp o (braidMap o w l) (sortMap o d (braidList w l)) = sortMap o d l
  | [], l, _ => Sigma.ext rfl (heq_of_eq (Category.id_comp _))
  | s :: w, l, h => by
    simp only [IsLayered, Bool.and_eq_true] at h
    refine Eq.trans ?_ (sortMap_crossAt o d s.1 l s.2 (by simp [IsLayered, h.1]))
    rw [← sortMap_braidMap w _ h.2]
    exact Sigma.ext rfl (heq_of_eq (Category.assoc _ _ _))

/-- **Layered words with the same end give one morphism.** -/
theorem braidMap_eq_of_isLayered {w w' : List (ℕ × Bool)} {l : List L}
    (h : IsLayered d w l = true) (h' : IsLayered d w' l = true)
    (e : braidList w l = braidList w' l) :
    braidMap o w l ≫ (castIso o e).hom = braidMap o w' l := by
  have key : ∀ (m m' : List L) (f : listObj o l ⟶ listObj o m) (f' : listObj o l ⟶ listObj o m'),
      ∀ hm : m = m', precomp o f (sortMap o d m) = precomp o f' (sortMap o d m') →
        f ≫ (castIso o hm).hom = f' := by
    rintro m _ f f' rfl hf
    simpa [precomp, cancel_mono] using hf
  exact key _ _ _ _ e ((sortMap_braidMap o d w l h).trans (sortMap_braidMap o d w' l h').symm)

end Autonomous
