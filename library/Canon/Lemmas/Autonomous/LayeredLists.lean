/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Autonomous.LayeredExpand

/-!
# The layered reordering of a list

Between two orders of the factors of a list in which the factors of each depth stand in one order
there is one morphism made of layered crossings: the smaller depth always passes in front.  Orders
with the same factors at each depth are always joined in this way.

## Main definitions

* `Autonomous.LayerPath`: two orders joined by a layered word.
* `Autonomous.layerMap`: the morphism between them.

## Main results

* `Autonomous.LayerPath.of_filter_eq`: orders with the same lists at every depth are joined.
* `Autonomous.layerMap_append_left`, `Autonomous.layerMap_append_right`: factors left in place.
* `Autonomous.flatIso_layerMap`: a reordering of blocks of constant depth.
-/

universe v u w w₁

open CategoryTheory MonoidalCategory

noncomputable section

namespace Autonomous

variable {L : Type w} {d : L → ℕ}

/-- Two orders of a list joined by crossings with the smaller depth in front. -/
def LayerPath (d : L → ℕ) (l m : List L) : Prop :=
  ∃ w, IsLayered d w l = true ∧ braidList w l = m

theorem swapAt_append_right : ∀ (i : ℕ) (l r : List L), i + 1 < l.length →
    swapAt i (l ++ r) = swapAt i l ++ r
  | 0, _ :: _ :: _, _, _ => rfl
  | i + 1, a :: l, r, h =>
    congrArg (a :: ·) (swapAt_append_right i l r (Nat.lt_of_succ_lt_succ h))

/-- The first crossing of a layered word is inside the list, and the rest is layered. -/
theorem IsLayered.cons {s : ℕ × Bool} {w : List (ℕ × Bool)} {l : List L}
    (h : IsLayered d (s :: w) l = true) :
    s.1 + 1 < l.length ∧ IsLayered d w (swapAt s.1 l) = true := by
  simp only [IsLayered, Bool.and_eq_true] at h
  refine ⟨?_, h.2⟩
  by_contra hlt
  have hl : (l.drop s.1).length ≤ 1 := by rw [List.length_drop]; omega
  rcases e : l.drop s.1 with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp [e] at h hl

/-- A layered word on a list is one on the list with more factors behind. -/
theorem IsLayered.append_right (r : List L) : ∀ {w : List (ℕ × Bool)} {l : List L},
    IsLayered d w l = true →
      IsLayered d w (l ++ r) = true ∧ braidList w (l ++ r) = braidList w l ++ r
  | [], _, _ => ⟨rfl, rfl⟩
  | s :: w, l, h => by
    obtain ⟨hlt, hw⟩ := IsLayered.cons h
    obtain ⟨h₁, h₂⟩ := IsLayered.append_right r hw
    simp only [IsLayered, Bool.and_eq_true] at h ⊢
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [List.drop_append_of_le_length (by omega)]
      rcases e : l.drop s.1 with _ | ⟨a, _ | ⟨b, r'⟩⟩ <;> simp [e] at h
      simpa using h.1
    · rw [swapAt_append_right _ _ _ hlt]; exact h₁
    · show braidList w (swapAt s.1 (l ++ r)) = _
      rw [swapAt_append_right _ _ _ hlt]; exact h₂

namespace LayerPath

variable {l m n : List L}

theorem refl (l : List L) : LayerPath d l l :=
  ⟨[], rfl, rfl⟩

theorem of_eq (e : l = m) : LayerPath d l m :=
  e ▸ refl l

theorem trans : LayerPath d l m → LayerPath d m n → LayerPath d l n := by
  rintro ⟨w, h, rfl⟩ ⟨w', h', rfl⟩
  exact ⟨w ++ w', by rw [isLayered_append, h, h', Bool.and_self], braidList_append w w' l⟩

theorem cons (x : L) : LayerPath d l m → LayerPath d (x :: l) (x :: m) := by
  rintro ⟨w, h, rfl⟩
  exact ⟨shiftWord w, (isLayered_shiftWord x w l).trans h, braidList_shiftWord x w l⟩

theorem append_left : ∀ (r : List L), LayerPath d l m → LayerPath d (r ++ l) (r ++ m)
  | [], h => h
  | x :: r, h => (append_left r h).cons x

theorem append_right (r : List L) : LayerPath d l m → LayerPath d (l ++ r) (m ++ r) := by
  rintro ⟨w, h, rfl⟩
  exact ⟨w, (IsLayered.append_right r h).1, (IsLayered.append_right r h).2⟩

/-- A factor is pulled to the front past factors of other depths. -/
theorem pull (x : L) (s : List L) : ∀ p : List L, (∀ a ∈ p, d a ≠ d x) →
    LayerPath d (p ++ x :: s) (x :: (p ++ s))
  | [], _ => refl _
  | y :: p, h => by
    refine (cons y (pull x s p fun a ha => h a (List.mem_cons_of_mem y ha))).trans ?_
    exact ⟨[(0, decide (d y < d x))], by simp [IsLayered, h y], rfl⟩

/-- **Two orders with the same factors at each depth, in the same order, are joined.** -/
theorem of_filter_eq : ∀ {l m : List L},
    (∀ i, l.filter (fun a => d a == i) = m.filter (fun a => d a == i)) → LayerPath d l m
  | [], [], _ => refl _
  | a :: l, [], h => by have := h (d a); simp at this
  | l, x :: m, h => by
    have hx := h (d x)
    rw [List.filter_cons_of_pos (by simp), List.filter_eq_cons_iff] at hx
    obtain ⟨p, s, rfl, hp, -, hs⟩ := hx
    have hp' : ∀ a ∈ p, d a ≠ d x := fun a ha => by simpa using hp a ha
    refine (pull x s p hp').trans (cons x (of_filter_eq fun i => ?_))
    by_cases hi : d x = i
    · subst hi
      rw [List.filter_append, List.filter_eq_nil_iff.2 hp, List.nil_append]
      exact hs
    · have := h i
      rwa [List.filter_append, List.filter_cons_of_neg (by simpa using hi),
        List.filter_cons_of_neg (by simpa using hi), ← List.filter_append] at this

end LayerPath

/-! ### The morphism -/

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D] (o : L → D)
  {l m n : List L}

/-- **The layered reordering.** -/
def layerMap (h : LayerPath d l m) : listObj o l ⟶ listObj o m :=
  braidTo o h.choose h.choose_spec.2

/-- It is the braid of every layered word between the two orders. -/
theorem layerMap_eq (h : LayerPath d l m) {w : List (ℕ × Bool)} (hw : IsLayered d w l = true)
    (e : braidList w l = m) : layerMap o h = braidTo o w e :=
  braidTo_congr o d h.choose_spec.1 hw _ e

theorem layerMap_refl (h : LayerPath d l l) : layerMap o h = 𝟙 _ := by
  rw [layerMap_eq o h (w := []) rfl rfl]
  exact Category.comp_id _

/-- Between equal lists it is the transport. -/
theorem layerMap_of_eq (h : LayerPath d l m) (e : l = m) :
    layerMap o h = (castIso o e).hom := by
  subst e
  exact (layerMap_refl o h).trans (by simp)

@[reassoc]
theorem layerMap_trans (h : LayerPath d l m) (h' : LayerPath d m n) (h'' : LayerPath d l n) :
    layerMap o h ≫ layerMap o h' = layerMap o h'' := by
  obtain ⟨w, hw, e⟩ := id h
  obtain ⟨w', hw', e'⟩ := id h'
  have e'' : braidList (w ++ w') l = n := by rw [braidList_append, e, e']
  have hw'' : IsLayered d (w ++ w') l = true := by rw [isLayered_append, hw, e, hw', Bool.and_self]
  rw [layerMap_eq o h hw e, layerMap_eq o h' hw' e', layerMap_eq o h'' hw'' e'',
    braidTo_comp o e e' e'']

theorem layerMap_cons (x : L) (h : LayerPath d l m) (h' : LayerPath d (x :: l) (x :: m)) :
    layerMap o h' = o x ◁ layerMap o h := by
  obtain ⟨w, hw, e⟩ := id h
  subst e
  rw [layerMap_eq o h' ((isLayered_shiftWord x w l).trans hw) (braidList_shiftWord x w l),
    layerMap_eq o h hw rfl]
  have key : ∀ (s : Σ m : List L, (listObj o (x :: l) ⟶ listObj o m))
      (f : listObj o (x :: l) ⟶ listObj o (x :: braidList w l)), s = ⟨_, f⟩ →
      ∀ e : s.1 = x :: braidList w l, s.2 ≫ (castIso o e).hom = f := by
    rintro _ f rfl _; simp
  refine (key _ _ (braidThen_shiftWord o w x l) (braidList_shiftWord x w l)).trans ?_
  simp [braidTo, braidThen]

/-- **Factors left in place in front.** -/
theorem layerMap_append_left : ∀ (r : List L) (h : LayerPath d l m)
    (h' : LayerPath d (r ++ l) (r ++ m)), layerMap o h' = listWhiskerLeft o r (layerMap o h)
  | [], _, _ => rfl
  | x :: r, h, h' =>
    (layerMap_cons o x (h.append_left r) h').trans
      (congrArg (o x ◁ ·) (layerMap_append_left r h (h.append_left r)))

/-- A crossing in front of further factors. -/
theorem crossAt_append_right (p : Bool) : ∀ (i : ℕ) (l r : List L) (h : i + 1 < l.length),
    crossAt o p i (l ++ r) ≫ (castIso o (swapAt_append_right i l r h)).hom =
      (appIso o l r).hom ≫ crossAt o p i l ▷ listObj o r ≫ (appIso o (swapAt i l) r).inv
  | 0, a :: b :: l, r, _ => by
    calc _ = o a ◁ o b ◁ ((appIso o l r).hom ≫ (appIso o l r).inv) ≫
          swapFirst p (o a) (o b) (listObj o (l ++ r)) := by
          rw [Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id,
            Category.id_comp]
          exact Category.comp_id _
      _ = o a ◁ o b ◁ (appIso o l r).hom ≫
          swapFirst p (o a) (o b) (listObj o l ⊗ listObj o r) ≫
            o b ◁ o a ◁ (appIso o l r).inv := by
        rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
          swapFirst_naturality]
      _ = _ := by
        simp only [crossAt, swapFirst, swapAt, appIso_cons_hom, appIso_cons_inv]
        monoidal
  | i + 1, a :: l, r, h => by
    refine (congrArg (_ ≫ ·) (castIso_cons o a
      (swapAt_append_right i l r (Nat.lt_of_succ_lt_succ h)))).trans ?_
    refine ((MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans (congrArg (o a ◁ ·)
      (crossAt_append_right p i l r (Nat.lt_of_succ_lt_succ h)))).trans ?_
    simp only [crossAt, swapAt, appIso_cons_hom, appIso_cons_inv]
    monoidal

/-- **Factors left in place behind.** -/
theorem layerMap_append_right (r : List L) (h : LayerPath d l m)
    (h' : LayerPath d (l ++ r) (m ++ r)) :
    layerMap o h' = (appIso o l r).hom ≫ layerMap o h ▷ listObj o r ≫ (appIso o m r).inv := by
  have key : ∀ (w : List (ℕ × Bool)) (l m : List L), IsLayered d w l = true →
      ∀ (e : braidList w l = m) (e' : braidList w (l ++ r) = m ++ r), braidTo o w e' =
        (appIso o l r).hom ≫ braidTo o w e ▷ listObj o r ≫ (appIso o m r).inv := by
    intro w
    induction w with
    | nil =>
      intro l m _ e e'
      obtain rfl : l = m := e
      show 𝟙 _ ≫ 𝟙 _ = (appIso o l r).hom ≫ (𝟙 _ ≫ 𝟙 _) ▷ _ ≫ (appIso o l r).inv
      simp
    | cons s w ih =>
      intro l m hw e e'
      obtain ⟨hlt, hw'⟩ := IsLayered.cons hw
      have cast : ∀ (u u' : List L) (q : u = u') (x : braidList w u = m ++ r)
          (x' : braidList w u' = m ++ r),
          braidTo o w x = (castIso o q).hom ≫ braidTo o w x' := by
        rintro u _ rfl x x'; simp
      have hs := swapAt_append_right s.1 l r hlt
      calc braidTo o (s :: w) e'
          = crossAt o s.2 s.1 (l ++ r) ≫
              braidTo o w (l := swapAt s.1 (l ++ r)) (m := m ++ r) e' := Category.assoc _ _ _
        _ = (crossAt o s.2 s.1 (l ++ r) ≫ (castIso o hs).hom) ≫
              braidTo o w (m := m ++ r) (hs ▸ e') := by
            rw [Category.assoc, ← cast _ _ hs e' (hs ▸ e')]
        _ = _ := by
            rw [crossAt_append_right o s.2 s.1 l r hlt,
              ih _ m hw' e (hs ▸ e')]
            simp only [Category.assoc, Iso.inv_hom_id_assoc, ← comp_whiskerRight_assoc]
            exact congrArg (fun z => _ ≫ z ▷ _ ≫ _) (Category.assoc _ _ _).symm
  obtain ⟨w, hw, e⟩ := id h
  have e' : braidList w (l ++ r) = m ++ r := by rw [(IsLayered.append_right r hw).2, e]
  rw [layerMap_eq o h' (IsLayered.append_right r hw).1 e', layerMap_eq o h hw e]
  exact key w l m hw e e'

instance isIso_crossMap (p : Bool) (A B : D) : IsIso (crossMap p A B) := by
  cases p <;> simp only [crossMap, if_true, if_false, Bool.false_eq_true] <;> infer_instance

instance isIso_swapFirst (p : Bool) (A B R : D) : IsIso (swapFirst p A B R) := by
  simp only [swapFirst]; infer_instance

/-- A crossing is invertible. -/
instance isIso_crossAt (p : Bool) : ∀ (i : ℕ) (l : List L), IsIso (crossAt o p i l)
  | 0, a :: b :: r => inferInstanceAs (IsIso (swapFirst p (o a) (o b) (listObj o r)))
  | i + 1, a :: r => by
    have := isIso_crossAt p i r
    exact inferInstanceAs (IsIso (o a ◁ crossAt o p i r))
  | 0, [] => inferInstanceAs (IsIso (𝟙 _))
  | 0, [_] => inferInstanceAs (IsIso (𝟙 _))
  | _ + 1, [] => inferInstanceAs (IsIso (𝟙 _))

/-- A word of crossings is invertible. -/
instance isIso_braidMap : ∀ (w : List (ℕ × Bool)) (l : List L), IsIso (braidMap o w l)
  | [], _ => inferInstanceAs (IsIso (𝟙 _))
  | s :: w, l => by
    have := isIso_braidMap w (swapAt s.1 l)
    exact inferInstanceAs (IsIso (crossAt o s.2 s.1 l ≫ braidMap o w (swapAt s.1 l)))

/-- The layered reordering is invertible. -/
instance isIso_layerMap (h : LayerPath d l m) : IsIso (layerMap o h) :=
  inferInstanceAs (IsIso (braidMap o h.choose l ≫ (castIso o h.choose_spec.2).hom))

/-! ### Blocks -/

section Blocks

variable {L₁ : Type w₁} (E : L₁ → List L) (dB : L₁ → ℕ)

/-- **A reordering of blocks of constant depth is that of their factors.** -/
theorem flatIso_layerMap {l m : List L₁} (h : LayerPath dB l m)
    (hE : ∀ x ∈ l, ∀ t ∈ E x, d t = dB x) (h' : LayerPath d (flatMap' E l) (flatMap' E m)) :
    (flatIso o E l).hom ≫ layerMap o h' =
      layerMap (fun x => listObj o (E x)) h ≫ (flatIso o E m).hom := by
  obtain ⟨w, hw, e⟩ := id h
  have e' : braidList (expandWord E w l) (flatMap' E l) = flatMap' E m :=
    (congrArg Sigma.fst (braidMap_expandWord o E w l)).trans (congrArg (flatMap' E) e)
  rw [layerMap_eq o h' (isLayered_expandWord E dB w l hw hE) e', layerMap_eq _ h hw e]
  have key : ∀ (A : D) (s : Σ n : List L, (A ⟶ listObj o n))
      (f : A ⟶ listObj o (flatMap' E m)), s = ⟨_, f⟩ →
      ∀ q : s.1 = flatMap' E m, s.2 ≫ (castIso o q).hom = f := by
    rintro _ _ f rfl _; simp
  subst e
  have := key _ _ _ (braidMap_expandWord o E w l) e'
  simpa [precomp, braidTo, braidThen] using this

end Blocks

end Autonomous

end
