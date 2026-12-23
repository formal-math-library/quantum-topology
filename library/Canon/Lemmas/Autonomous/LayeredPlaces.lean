/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Autonomous.LayeredPairs
import Canon.Lemmas.Autonomous.ListTensorCongr

/-!
# Words of crossings and the places of their factors

A word of crossings acts on a list through the places of the entries, so it commutes with maps of
the entries, and a word that is layered for some depth is layered for every finer one.  The first
crossing of a layered word is between two neighbours.

## Main results

* `Autonomous.braidList_map`: a word commutes with maps of the entries.
* `Autonomous.IsLayered.mono`: finer depths.
* `Autonomous.IsLayered.exists_cons`: the first crossing of a layered word.
* `Autonomous.crossAt_append`: a crossing behind some factors is a passing of one factor.
* `Autonomous.braidTo_map`: a word on labels is the word on what they stand for.
-/

universe v u w w'

open CategoryTheory MonoidalCategory

noncomputable section

namespace Autonomous

variable {L : Type w} {L' : Type*}

/-- An exchange of neighbours behind some entries. -/
theorem swapAt_append : ∀ (l : List L) (a b : L) (r : List L),
    swapAt l.length (l ++ a :: b :: r) = l ++ b :: a :: r
  | [], _, _, _ => rfl
  | x :: l, a, b, r => congrArg (x :: ·) (swapAt_append l a b r)

/-- The entries after an exchange of neighbours. -/
theorem getElem?_exchange : ∀ (l : List L) (a b : L) (r : List L) (i : ℕ),
    (l ++ b :: a :: r)[i]? = (l ++ a :: b :: r)[Equiv.swap l.length (l.length + 1) i]?
  | [], a, b, r, 0 => by simp
  | [], a, b, r, 1 => by simp
  | [], a, b, r, i + 2 => by rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]; simp
  | x :: l, a, b, r, 0 => by rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]; simp
  | x :: l, a, b, r, i + 1 => by
    have h : Equiv.swap (x :: l).length ((x :: l).length + 1) (i + 1) =
        Equiv.swap l.length (l.length + 1) i + 1 := by
      simp only [List.length_cons, Equiv.swap_apply_def, Nat.add_right_cancel_iff]
      split_ifs <;> rfl
    rw [h]
    simpa using getElem?_exchange l a b r i

theorem swapAt_map (f : L → L') : ∀ (i : ℕ) (l : List L),
    swapAt i (l.map f) = (swapAt i l).map f
  | 0, [] => rfl
  | 0, [_] => rfl
  | 0, _ :: _ :: _ => rfl
  | _ + 1, [] => rfl
  | i + 1, a :: r => congrArg (f a :: ·) (swapAt_map f i r)

/-- A word commutes with maps of the entries. -/
theorem braidList_map (f : L → L') : ∀ (w : List (ℕ × Bool)) (l : List L),
    braidList w (l.map f) = (braidList w l).map f
  | [], _ => rfl
  | s :: w, l => by
    show braidList w (swapAt s.1 (l.map f)) = _
    rw [swapAt_map, braidList_map f w]
    rfl

theorem perm_swapAt : ∀ (i : ℕ) (l : List L), (swapAt i l).Perm l
  | 0, [] => .refl _
  | 0, [_] => .refl _
  | 0, a :: b :: r => .swap a b r
  | _ + 1, [] => .refl _
  | i + 1, a :: r => (perm_swapAt i r).cons a

/-- A word permutes the entries. -/
theorem perm_braidList : ∀ (w : List (ℕ × Bool)) (l : List L), (braidList w l).Perm l
  | [], l => .refl l
  | s :: w, l => (perm_braidList w (swapAt s.1 l)).trans (perm_swapAt s.1 l)

@[simp]
theorem length_braidList (w : List (ℕ × Bool)) (l : List L) :
    (braidList w l).length = l.length :=
  (perm_braidList w l).length_eq

/-- **The first crossing of a layered word** is between two neighbours. -/
theorem IsLayered.exists_cons {d : L → ℕ} {s : ℕ × Bool} {w : List (ℕ × Bool)} {l : List L}
    (h : IsLayered d (s :: w) l = true) :
    ∃ (lc : List L) (a b : L) (rc : List L), l = lc ++ a :: b :: rc ∧ lc.length = s.1 ∧
      d a ≠ d b ∧ s.2 = decide (d a < d b) ∧ IsLayered d w (lc ++ b :: a :: rc) = true := by
  simp only [IsLayered, Bool.and_eq_true] at h
  obtain ⟨h₁, h₂⟩ := h
  split at h₁
  · rename_i a b rc e
    have hlen : s.1 + 2 ≤ l.length := by
      have := congrArg List.length e
      simp at this
      omega
    have hl : l = l.take s.1 ++ a :: b :: rc := by rw [← e, List.take_append_drop]
    refine ⟨l.take s.1, a, b, rc, hl, by simp; omega, ?_⟩
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h₁
    refine ⟨h₁.1, h₁.2, ?_⟩
    rw [← swapAt_append (l.take s.1) a b rc, ← hl]
    simpa [Nat.min_eq_left (show s.1 ≤ l.length by omega)] using h₂
  · exact absurd h₁ Bool.false_ne_true

/-- A layered word is layered for a finer depth. -/
theorem IsLayered.mono {d d' : L → ℕ} (hd : ∀ a b, d a < d b → d' a < d' b) :
    ∀ {w : List (ℕ × Bool)} {l : List L}, IsLayered d w l = true → IsLayered d' w l = true
  | [], _, _ => rfl
  | s :: w, l, h => by
    obtain ⟨lc, a, b, rc, rfl, hlen, hne, hs, hw⟩ := IsLayered.exists_cons h
    have hdrop : (lc ++ a :: b :: rc).drop s.1 = a :: b :: rc := by simp [← hlen]
    simp only [IsLayered, hdrop, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    refine ⟨⟨?_, ?_⟩, by rw [← hlen, swapAt_append]; exact IsLayered.mono hd hw⟩
    · rcases lt_or_gt_of_ne hne with hab | hab
      · exact (hd _ _ hab).ne
      · exact (hd _ _ hab).ne'
    · rw [hs]
      rcases lt_or_gt_of_ne hne with hab | hab
      · rw [decide_eq_true hab, decide_eq_true (hd _ _ hab)]
      · rw [decide_eq_false hab.not_gt, decide_eq_false (hd _ _ hab).not_gt]

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D] (o : L → D)

/-- **A crossing behind some factors** is the passing of one factor by its neighbour. -/
theorem crossAt_append (p : Bool) : ∀ (lc : List L) (a b : L) (rc : List L),
    crossAt o p lc.length (lc ++ a :: b :: rc) ≫ (castIso o (swapAt_append lc a b rc)).hom =
      listWhiskerLeft o lc (a := a :: b :: rc) (b := b :: a :: rc) (passMap o p a [b] rc)
  | [], a, b, rc => by
    show swapFirst p (o a) (o b) (listObj o rc) ≫ 𝟙 _ = passMap o p a [b] rc
    rw [passMap_cons, passMap_nil]
    simp [swapFirst]
  | x :: lc, a, b, rc => by
    refine Eq.trans ?_ (congrArg (o x ◁ ·) (crossAt_append p lc a b rc))
    refine Eq.trans ?_ (MonoidalCategory.whiskerLeft_comp _ _ _).symm
    exact congrArg (_ ≫ ·) (castIso_cons o x (swapAt_append lc a b rc))

/-- A word that begins with a crossing of two neighbours. -/
theorem braidTo_cons (p : Bool) (w : List (ℕ × Bool)) {lc : List L} {a b : L} {rc m : List L}
    (h : braidList ((lc.length, p) :: w) (lc ++ a :: b :: rc) = m)
    (h' : braidList w (lc ++ b :: a :: rc) = m) :
    braidTo o ((lc.length, p) :: w) h =
      listWhiskerLeft o lc (a := a :: b :: rc) (b := b :: a :: rc) (passMap o p a [b] rc) ≫
        braidTo o w h' := by
  rw [← crossAt_append]
  have key : ∀ (l l' : List L) (e : l = l') (h₁ : braidList w l = m) (h₂ : braidList w l' = m),
      (castIso o e).hom ≫ braidTo o w h₂ = braidTo o w h₁ := by
    rintro l _ rfl h₁ h₂; simp
  rw [Category.assoc, key _ _ (swapAt_append lc a b rc) h h']
  exact Category.assoc _ _ _

/-- The word of one crossing. -/
theorem braidTo_singleton (p : Bool) {lc : List L} {a b : L} {rc : List L}
    (h : braidList [(lc.length, p)] (lc ++ a :: b :: rc) = lc ++ b :: a :: rc) :
    braidTo o [(lc.length, p)] h =
      listWhiskerLeft o lc (a := a :: b :: rc) (b := b :: a :: rc) (passMap o p a [b] rc) := by
  rw [braidTo_cons o p [] h rfl]
  exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)

/-! ### Labels -/

omit [BraidedCategory D] in
/-- The product of a list of labels is that of what they stand for. -/
theorem listObj_map {L' : Type w'} (o' : L' → D) (f : L → L') (l : List L) :
    listObj (fun x => o' (f x)) l = listObj o' (l.map f) :=
  listObj_eq_of_map_eq (by simp [List.map_map, Function.comp_def])

theorem crossAt_map_heq {L' : Type w'} (o' : L' → D) (f : L → L') (p : Bool) :
    ∀ (i : ℕ) (l : List L),
      HEq (crossAt (fun x => o' (f x)) p i l) (crossAt o' p i (l.map f))
  | 0, [] => .rfl
  | 0, [_] => .rfl
  | 0, a :: b :: r => by
    show HEq (swapFirst p (o' (f a)) (o' (f b)) _) (swapFirst p (o' (f a)) (o' (f b)) _)
    rw [listObj_map o' f r]
  | _ + 1, [] => .rfl
  | i + 1, a :: r =>
    MonoidalCategory.whiskerLeft_heq rfl (listObj_map o' f r)
      ((listObj_map o' f (swapAt i r)).trans (congrArg (listObj o') (swapAt_map f i r).symm))
      (crossAt_map_heq o' f p i r)

theorem braidMap_map_heq {L' : Type w'} (o' : L' → D) (f : L → L') :
    ∀ (w : List (ℕ × Bool)) (l : List L),
      HEq (braidMap (fun x => o' (f x)) w l) (braidMap o' w (l.map f))
  | [], l => by
    show HEq (𝟙 (listObj (fun x => o' (f x)) l)) (𝟙 (listObj o' (l.map f)))
    rw [listObj_map o' f l]
  | s :: w, l => by
    have e := swapAt_map f s.1 l
    have key : ∀ {A A' B B' E E' : D} (_ : A = A') (_ : B = B') (_ : E = E') {g : A ⟶ B}
        {g' : A' ⟶ B'} {k : B ⟶ E} {k' : B' ⟶ E'}, HEq g g' → HEq k k' →
          HEq (g ≫ k) (g' ≫ k') := by
      rintro A _ B _ E _ rfl rfl rfl g g' k k' ⟨⟩ ⟨⟩
      rfl
    have hw := braidMap_map_heq o' f w (swapAt s.1 l)
    rw [← e] at hw
    exact key (listObj_map o' f l) ((listObj_map o' f _).trans (congrArg (listObj o') e.symm))
      ((listObj_map o' f _).trans (congrArg (listObj o') (braidList_map f (s :: w) l).symm))
      (crossAt_map_heq o' f s.2 s.1 l) hw

/-- **A word on labels is the word on what they stand for.** -/
theorem braidTo_map {L' : Type w'} (o' : L' → D) (f : L → L') {w : List (ℕ × Bool)}
    {l m : List L} (h : braidList w l = m) (h' : braidList w (l.map f) = m.map f) :
    braidTo (fun x => o' (f x)) w h = eqToHom (listObj_map o' f l) ≫ braidTo o' w h' ≫
      eqToHom (listObj_map o' f m).symm := by
  subst h
  have key : ∀ {A A' B B' E : D} (eA : A = A') (eB : B = B') (eE : B = E) (eE' : B' = E)
      {g : A ⟶ B} {g' : A' ⟶ B'}, HEq g g' →
        g ≫ eqToHom eE = eqToHom eA ≫ g' ≫ eqToHom eE' := by
    rintro A _ B _ E rfl rfl rfl _ g g' ⟨⟩
    simp
  simp only [braidTo, castIso, eqToIso.hom, Category.assoc, eqToHom_trans]
  exact key _ ((listObj_map o' f _).trans (congrArg (listObj o') (braidList_map f w l).symm)) _ _
    (braidMap_map_heq o' f w l)

end Autonomous

end
