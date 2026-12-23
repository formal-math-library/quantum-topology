/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Autonomous.LayeredBlocks

/-!
# Pairs of neighbouring factors in layered braids

The layered braid between two orders of a list is given by the depths of its factors alone.  A
morphism of two neighbouring factors passes it when no third factor separates the two in either
order and both are on the same side of every factor they pass.

## Main definitions

* `Autonomous.braidTo`: a word of crossings with the list at its end named.
* `Autonomous.sortWord`: the word that brings a list to another order by the depths.
* `Autonomous.pairAct`: a morphism of two neighbouring factors of a list.

## Main results

* `Autonomous.braidTo_congr`: layered words to the same order give one morphism.
* `Autonomous.pairAct_braidTo`: a morphism of a pair passes a braid of the blocks.
-/

universe v u w

open CategoryTheory MonoidalCategory

noncomputable section

namespace Autonomous

variable {L : Type w} {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  (o : L → D)

/-- A word of crossings, with the list at its end named. -/
def braidTo (w : List (ℕ × Bool)) {l m : List L} (h : braidList w l = m) :
    listObj o l ⟶ listObj o m :=
  braidMap o w l ≫ (castIso o h).hom

omit [BraidedCategory D] in
/-- The list after one word and another. -/
theorem braidList_append : ∀ (w w' : List (ℕ × Bool)) (l : List L),
    braidList (w ++ w') l = braidList w' (braidList w l)
  | [], _, _ => rfl
  | _ :: w, w', _ => braidList_append w w' _

/-- One word after another. -/
theorem braidTo_comp {w w' : List (ℕ × Bool)} {l m n : List L} (h : braidList w l = m)
    (h' : braidList w' m = n) (h'' : braidList (w ++ w') l = n) :
    braidTo o w h ≫ braidTo o w' h' = braidTo o (w ++ w') h'' := by
  subst h h'
  have key : ∀ (s : Σ m : List L, (listObj o l ⟶ listObj o m))
      (f : listObj o l ⟶ listObj o (braidList w' (braidList w l))),
      s = ⟨_, f⟩ → ∀ e : s.1 = braidList w' (braidList w l),
        s.2 ≫ (castIso o e).hom = f := by
    rintro _ f rfl _; simp
  have := key _ _ (braidThen_append o w w' l) h''
  simpa [braidTo, braidThen] using this.symm

/-- **Layered words to the same order give one morphism.** -/
theorem braidTo_congr (d : L → ℕ) {w w' : List (ℕ × Bool)} {l m : List L}
    (hw : IsLayered d w l = true) (hw' : IsLayered d w' l = true) (h : braidList w l = m)
    (h' : braidList w' l = m) : braidTo o w h = braidTo o w' h' := by
  rw [braidTo, braidTo, ← braidMap_eq_of_isLayered o d hw hw' (h.trans h'.symm)]
  simp

/-! ### The word of an order -/

variable [DecidableEq L]

/-- The crossings that bring a factor to the front. -/
def pullWord (d : L → ℕ) (x : L) : List L → List (ℕ × Bool)
  | [] => []
  | y :: l => if y = x then [] else shiftWord (pullWord d x l) ++ [(0, decide (d y < d x))]

/-- The word that brings a list to another order, the smaller depth in front. -/
def sortWord (d : L → ℕ) : List L → List L → List (ℕ × Bool)
  | _, [] => []
  | l, x :: m => pullWord d x l ++ shiftWord (sortWord d (l.erase x) m)

/-! ### Pairs -/

/-- The factors of a row with one pair: `none` stands for the two. -/
def pairE (a b : L) : Option L → List L
  | none => [a, b]
  | some x => [x]

variable {a b a' b' : L}

omit [BraidedCategory D] [DecidableEq L] in
/-- A morphism of two neighbouring factors of a row. -/
def pairAct (f : o a ⊗ o b ⟶ o a' ⊗ o b') : (l : List (Option L)) →
    (listObj o (flatMap' (pairE a b) l) ⟶ listObj o (flatMap' (pairE a' b') l))
  | [] => 𝟙 _
  | some x :: l => o x ◁ pairAct f l
  | none :: l => o a ◁ o b ◁ pairAct f l ≫
      (α_ _ _ _).inv ≫ f ▷ listObj o (flatMap' (pairE a' b') l) ≫ (α_ _ _ _).hom

omit [BraidedCategory D] [DecidableEq L] in
/-- A morphism of a pair is that of its two factors whiskered by the factors before them. -/
theorem pairAct_map (f : o a ⊗ o b ⟶ o a' ⊗ o b') (pre post : List L)
    (h : flatMap' (pairE a b) (pre.map some ++ none :: post.map some) = pre ++ a :: b :: post)
    (h' : pre ++ a' :: b' :: post =
      flatMap' (pairE a' b') (pre.map some ++ none :: post.map some)) :
    pairAct o f (pre.map some ++ none :: post.map some) =
      (castIso o h).hom ≫ listWhiskerLeft o pre (a := a :: b :: post) (b := a' :: b' :: post)
          ((α_ (o a) (o b) _).inv ≫ f ▷ listObj o post ≫ (α_ (o a') (o b') _).hom) ≫
        (castIso o h').hom := by
  have hp : ∀ (c c' : L) (l : List L), flatMap' (pairE c c') (l.map some) = l := fun c c' l => by
    induction l with
    | nil => rfl
    | cons x l ih => exact congrArg (x :: ·) ih
  have key : ∀ (l : List L) (e : flatMap' (pairE a b) (l.map some) = l)
      (e' : l = flatMap' (pairE a' b') (l.map some)),
      pairAct o f (l.map some) = (castIso o e).hom ≫ (castIso o e').hom := by
    intro l
    induction l with
    | nil => intro e e'; exact (Category.comp_id _).symm
    | cons x l ih =>
      intro e e'
      exact (congrArg (o x ◁ ·) (ih (hp a b l) (hp a' b' l).symm)).trans
        ((MonoidalCategory.whiskerLeft_comp _ _ _).trans (congrArg₂ (· ≫ ·)
          (castIso_cons o x (hp a b l)).symm (castIso_cons o x (hp a' b' l).symm).symm))
  induction pre with
  | nil =>
    have nat : ∀ {R R' S : D} (i : R ⟶ R') (j : R' ⟶ S),
        o a ◁ o b ◁ (i ≫ j) ≫ (α_ (o a) (o b) S).inv ≫ f ▷ S ≫ (α_ (o a') (o b') S).hom =
          o a ◁ o b ◁ i ≫ ((α_ (o a) (o b) R').inv ≫ f ▷ R' ≫ (α_ (o a') (o b') R').hom) ≫
            o a' ◁ o b' ◁ j := by
      intro R R' S i j
      calc _ = 𝟙 (o a ⊗ o b ⊗ R) ⊗≫ (o a ⊗ o b) ◁ i ⊗≫ ((o a ⊗ o b) ◁ j ≫ f ▷ S) ⊗≫
            𝟙 (o a' ⊗ o b' ⊗ S) := by monoidal
        _ = _ := by rw [whisker_exchange]; monoidal
    have e₀ := (castIso_cons o a (congrArg (b :: ·) (hp a b post))).trans
      (congrArg (o a ◁ ·) (castIso_cons o b (hp a b post)))
    have e₁ := (castIso_cons o a' (congrArg (b' :: ·) (hp a' b' post).symm)).trans
      (congrArg (o a' ◁ ·) (castIso_cons o b' (hp a' b' post).symm))
    exact ((congrArg (fun z => o a ◁ o b ◁ z ≫ _) (key post (hp a b post)
      (hp a' b' post).symm)).trans (nat _ _)).trans
        (congrArg₂ (fun p q => p ≫ _ ≫ q) e₀.symm e₁.symm)
  | cons x pre ih =>
    have e := List.cons.inj h
    have e' := List.cons.inj h'
    exact (congrArg (o x ◁ ·) (ih e.2 e'.2)).trans
      ((MonoidalCategory.whiskerLeft_comp _ _ _).trans (congrArg₂ (· ≫ ·)
        (castIso_cons o x e.2).symm ((MonoidalCategory.whiskerLeft_comp _ _ _).trans
          (congrArg (_ ≫ ·) (castIso_cons o x e'.2).symm))))

omit [DecidableEq L] in
/-- The morphism of the pair, on the pair read as one factor. -/
def pairMap (f : o a ⊗ o b ⟶ o a' ⊗ o b') : ∀ x : Option L,
    listObj o (pairE a b x) ⟶ listObj o (pairE a' b' x)
  | none => (o a ◁ (ρ_ (o b)).hom) ≫ f ≫ o a' ◁ (ρ_ (o b')).inv
  | some _ => 𝟙 _

omit [BraidedCategory D] [DecidableEq L] in
/-- The morphism of a pair, on the row of blocks. -/
theorem pairAct_eq (f : o a ⊗ o b ⟶ o a' ⊗ o b') : ∀ l : List (Option L),
    (flatIso o (pairE a b) l).hom ≫ pairAct o f l =
      mapList (fun x => listObj o (pairE a b x)) (pairMap o f) l ≫
        (flatIso o (pairE a' b') l).hom
  | [] => rfl
  | some x :: l => by
    have aux : ∀ {R R' S S' : D} (i : R ⟶ S) (act : S ⟶ S') (g : R ⟶ R') (i' : R' ⟶ S'),
        i ≫ act = g ≫ i' →
        ((o x ⊗ 𝟙_ D) ◁ i ≫ (α_ (o x) (𝟙_ D) S).hom ≫ o x ◁ (λ_ S).hom) ≫ o x ◁ act =
          (𝟙 (o x ⊗ 𝟙_ D) ⊗ₘ g) ≫ (o x ⊗ 𝟙_ D) ◁ i' ≫ (α_ (o x) (𝟙_ D) S').hom ≫
            o x ◁ (λ_ S').hom := by
      intro R R' S S' i act g i' h
      calc _ = (α_ _ _ _).hom ≫ o x ◁ (λ_ _).hom ≫ o x ◁ (i ≫ act) := by monoidal
        _ = _ := by rw [h]; monoidal
    exact aux _ _ _ _ (pairAct_eq f l)
  | none :: l => by
    have aux : ∀ {R R' S S' : D} (i : R ⟶ S) (act : S ⟶ S') (g : R ⟶ R') (i' : R' ⟶ S'),
        i ≫ act = g ≫ i' →
        ((o a ⊗ o b ⊗ 𝟙_ D) ◁ i ≫ ((α_ (o a) (o b ⊗ 𝟙_ D) S).hom ≫
            o a ◁ ((α_ (o b) (𝟙_ D) S).hom ≫ o b ◁ (λ_ S).hom))) ≫
          (o a ◁ o b ◁ act ≫ (α_ (o a) (o b) S').inv ≫ f ▷ S' ≫ (α_ (o a') (o b') S').hom) =
        ((o a ◁ (ρ_ (o b)).hom ≫ f ≫ o a' ◁ (ρ_ (o b')).inv) ⊗ₘ g) ≫
          (o a' ⊗ o b' ⊗ 𝟙_ D) ◁ i' ≫ ((α_ (o a') (o b' ⊗ 𝟙_ D) S').hom ≫
            o a' ◁ ((α_ (o b') (𝟙_ D) S').hom ≫ o b' ◁ (λ_ S').hom)) := by
      intro R R' S S' i act g i' h
      calc _ = 𝟙 ((o a ⊗ o b ⊗ 𝟙_ D) ⊗ R) ⊗≫ ((o a ⊗ o b) ◁ (i ≫ act) ≫ f ▷ S') ⊗≫
            𝟙 (o a' ⊗ o b' ⊗ S') := by monoidal
        _ = _ := by rw [h, whisker_exchange, tensorHom_def]; monoidal
    exact aux _ _ _ _ (pairAct_eq f l)

omit [DecidableEq L] in
/-- The morphism of a braid of blocks. -/
theorem flatIso_braidTo {L₁ : Type*} (E : L₁ → List L) {w : List (ℕ × Bool)} {l m : List L₁}
    (h : braidList w l = m)
    (h' : braidList (expandWord E w l) (flatMap' E l) = flatMap' E m) :
    (flatIso o E l).hom ≫ braidTo o (expandWord E w l) h' =
      braidTo (fun x => listObj o (E x)) w h ≫ (flatIso o E m).hom := by
  subst h
  have key : ∀ (A : D) (s : Σ n : List L, (A ⟶ listObj o n))
      (f : A ⟶ listObj o (flatMap' E (braidList w l))),
      s = ⟨_, f⟩ → ∀ e : s.1 = flatMap' E (braidList w l), s.2 ≫ (castIso o e).hom = f := by
    rintro _ _ f rfl _; simp
  have := key _ _ _ (braidMap_expandWord o E w l) h'
  simpa [precomp, braidTo, braidThen] using this

omit [DecidableEq L] in
/-- **A morphism of a pair passes a braid of the blocks.** -/
theorem pairAct_braidTo (f : o a ⊗ o b ⟶ o a' ⊗ o b') {w : List (ℕ × Bool)}
    {l m : List (Option L)} (h : braidList w l = m)
    (hE : braidList (expandWord (pairE a b) w l) (flatMap' (pairE a b) l) =
      flatMap' (pairE a b) m)
    (hE' : braidList (expandWord (pairE a' b') w l) (flatMap' (pairE a' b') l) =
      flatMap' (pairE a' b') m) :
    pairAct o f l ≫ braidTo o (expandWord (pairE a' b') w l) hE' =
      braidTo o (expandWord (pairE a b) w l) hE ≫ pairAct o f m := by
  rw [← cancel_epi (flatIso o (pairE a b) l).hom, reassoc_of% pairAct_eq o f l,
    flatIso_braidTo o _ h hE', reassoc_of% flatIso_braidTo o (pairE a b) h hE, pairAct_eq o f m]
  subst h
  simp [braidTo, reassoc_of% braidMap_naturality (fun x => listObj o (pairE a b x)) (pairMap o f)]

/-- A morphism of a pair passes the layered braid to another order. -/
theorem pairAct_sortWord (f : o a ⊗ o b ⟶ o a' ⊗ o b') (d : L → ℕ) (l m : List (Option L))
    (h : braidList (sortWord (fun x => x.elim (d a) d) l m) l = m)
    (hl : IsLayered d (expandWord (pairE a b) (sortWord (fun x => x.elim (d a) d) l m) l)
      (flatMap' (pairE a b) l) = true)
    (hl' : IsLayered d (expandWord (pairE a' b') (sortWord (fun x => x.elim (d a) d) l m) l)
      (flatMap' (pairE a' b') l) = true)
    (hE : braidList (expandWord (pairE a b) (sortWord (fun x => x.elim (d a) d) l m) l)
      (flatMap' (pairE a b) l) = flatMap' (pairE a b) m)
    (hE' : braidList (expandWord (pairE a' b') (sortWord (fun x => x.elim (d a) d) l m) l)
      (flatMap' (pairE a' b') l) = flatMap' (pairE a' b') m)
    (hs : IsLayered d (sortWord d (flatMap' (pairE a b) l) (flatMap' (pairE a b) m))
      (flatMap' (pairE a b) l) = true)
    (hs' : IsLayered d (sortWord d (flatMap' (pairE a' b') l) (flatMap' (pairE a' b') m))
      (flatMap' (pairE a' b') l) = true)
    (e : braidList (sortWord d (flatMap' (pairE a b) l) (flatMap' (pairE a b) m))
      (flatMap' (pairE a b) l) = flatMap' (pairE a b) m)
    (e' : braidList (sortWord d (flatMap' (pairE a' b') l) (flatMap' (pairE a' b') m))
      (flatMap' (pairE a' b') l) = flatMap' (pairE a' b') m) :
    pairAct o f l ≫ braidTo o (sortWord d _ _) e' =
      braidTo o (sortWord d _ _) e ≫ pairAct o f m := by
  rw [braidTo_congr o d hs' hl' e' hE', braidTo_congr o d hs hl e hE,
    pairAct_braidTo o f h hE hE']

end Autonomous

end
