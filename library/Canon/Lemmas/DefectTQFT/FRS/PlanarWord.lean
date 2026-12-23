/-
Connected planar networks of a special Frobenius algebra.
-/
import Canon.Lemmas.DefectTQFT.FRS.FrobeniusNetwork
import Mathlib.Algebra.Ring.Nat

/-!
# Words of planar Frobenius pieces

A planar network in a square whose ends all lie on the top edge is read level by level as a word
in four pieces: a unit, a counit, a comultiplication and a multiplication at a place of the row.
A word has a morphism `1 ⟶ A ⊗ ⋯ ⊗ A` and a count: for every colouring of the top row by two
colours, the number of colourings of the network that are constant on each piece.  The network
is connected with ends exactly when these counts are one on the two constant colourings and zero
elsewhere.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.Step`, `DefectTQFT.FrobeniusNetwork.Word`: pieces and words.
* `DefectTQFT.FrobeniusNetwork.Word.eval`, `DefectTQFT.FrobeniusNetwork.Word.count`.
* `DefectTQFT.FrobeniusNetwork.spider`: the vertex with any number of legs.

## Main results

* `DefectTQFT.FrobeniusNetwork.Word.growing_cases`: a growing word is a spider of its top row or
  counts a mixed colouring.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj

namespace DefectTQFT.FrobeniusNetwork

/-- One piece at a place of a row, from a row of `p` to a row of `q` points. -/
inductive Step : ℕ → ℕ → Type
  | create (n : ℕ) : Step n (n + 1)
  | delete (n : ℕ) : Step (n + 1) n
  | split (n : ℕ) : Step (n + 1) (n + 1 + 1)
  | merge (n : ℕ) : Step (n + 1 + 1) (n + 1)
  | cons {p q : ℕ} (s : Step p q) : Step (p + 1) (q + 1)

/-- The pieces that make a row longer: units and comultiplications. -/
def Step.IsGrowing : ∀ {p q : ℕ}, Step p q → Prop
  | _, _, .create _ => True
  | _, _, .delete _ => False
  | _, _, .split _ => True
  | _, _, .merge _ => False
  | _, _, .cons s => s.IsGrowing

/-- The colourings of a row of `n` points by two colours. -/
def Col : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × Col n

/-- The constant colourings. -/
def constCol (b : Bool) : ∀ n, Col n
  | 0 => ()
  | n + 1 => (b, constCol b n)

/-- The action of a piece on counts of colourings. -/
def Step.count : ∀ {p q : ℕ}, Step p q → (Col p → ℕ) → Col q → ℕ
  | _, _, .create _, f, (_, t) => f t
  | _, _, .delete _, f, t => f (true, t) + f (false, t)
  | _, _, .split _, f, (a, b, t) => if a = b then f (a, t) else 0
  | _, _, .merge _, f, (a, t) => f (a, a, t)
  | _, _, .cons s, f, (a, t) => s.count (fun u => f (a, u)) t

/-- A piece carries the zero count to zero. -/
theorem Step.count_zero : ∀ {p q : ℕ} (s : Step p q) (t : Col q), s.count (fun _ => 0) t = 0
  | _, _, .create _, _ => rfl
  | _, _, .delete _, _ => rfl
  | _, _, .split _, (_, _, _) => ite_self _
  | _, _, .merge _, _ => rfl
  | _, _, .cons s, (_, t) => Step.count_zero s t

/-- A piece is additive on counts. -/
theorem Step.count_add : ∀ {p q : ℕ} (s : Step p q) (f f' : Col p → ℕ) (t : Col q),
    s.count (fun u => f u + f' u) t = s.count f t + s.count f' t
  | _, _, .create _, _, _, _ => rfl
  | _, _, .delete _, _, _, _ => by simp only [Step.count]; omega
  | _, _, .split _, _, _, (a, b, _) => by cases a <;> cases b <;> simp [Step.count]
  | _, _, .merge _, _, _, _ => rfl
  | _, _, .cons s, _, _, (_, t) => Step.count_add s _ _ t

/-- A word of pieces from the empty row. -/
inductive Word : ℕ → Type
  | nil : Word 0
  | snoc {p q : ℕ} (w : Word p) (s : Step p q) : Word q

/-- The counts of colourings of the top row of a word. -/
def Word.count : ∀ {n : ℕ}, Word n → Col n → ℕ
  | _, .nil => fun _ => 1
  | _, .snoc w s => s.count w.count

/-- All pieces of the word make the row longer. -/
def Word.IsGrowing : ∀ {n : ℕ}, Word n → Prop
  | _, .nil => True
  | _, .snoc w s => w.IsGrowing ∧ s.IsGrowing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C)

/-- The tensor powers of `A`, bracketed to the right and ending with the unit. -/
def pow : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => A ⊗ pow n

variable [FrobeniusObj A]

/-- The morphism of a piece. -/
def Step.eval : ∀ {p q : ℕ}, Step p q → (pow A p ⟶ pow A q)
  | _, _, .create n => (λ_ (pow A n)).inv ≫ η[A] ▷ pow A n
  | _, _, .delete n => ε[A] ▷ pow A n ≫ (λ_ (pow A n)).hom
  | _, _, .split n => Δ[A] ▷ pow A n ≫ (α_ A A (pow A n)).hom
  | _, _, .merge n => (α_ A A (pow A n)).inv ≫ μ[A] ▷ pow A n
  | _, _, .cons s => A ◁ s.eval

/-- The morphism of a word. -/
def Word.eval : ∀ {n : ℕ}, Word n → (𝟙_ C ⟶ pow A n)
  | _, .nil => 𝟙 (𝟙_ C)
  | _, .snoc w s => w.eval ≫ s.eval A

/-- The vertex with `n + 1` legs. -/
def spider : ∀ n : ℕ, 𝟙_ C ⟶ pow A (n + 1)
  | 0 => η[A] ≫ (ρ_ A).inv
  | n + 1 => spider n ≫ (Step.split n).eval A

/-- A piece `g` that makes the row longer, followed by one `s` that makes it shorter, is the
identity, or a shorter piece followed by a longer one, or closes a component. -/
inductive Swapped : ∀ {p q r : ℕ}, Step p q → Step q r → Prop
  | cancel {p q : ℕ} {g : Step p q} {s : Step q p}
      (he : g.eval A ≫ s.eval A = 𝟙 (pow A p)) (hc : ∀ f, s.count (g.count f) = f) : Swapped g s
  | swap {p q r q' : ℕ} {g : Step p q} {s : Step q r} (s' : Step p q') (g' : Step q' r)
      (hs : ¬ s'.IsGrowing) (hg : g'.IsGrowing)
      (he : g.eval A ≫ s.eval A = s'.eval A ≫ g'.eval A)
      (hc : ∀ f, s.count (g.count f) = g'.count (s'.count f)) : Swapped g s
  | closed {p q r : ℕ} {g : Step p q} {s : Step q r}
      (hc : ∀ f t, 2 ∣ s.count (g.count f) t) : Swapped g s

/-- A swap of two pieces stays one behind a further strand. -/
theorem Swapped.cons {p q r : ℕ} {g : Step p q} {s : Step q r} (h : Swapped A g s) :
    Swapped A g.cons s.cons := by
  cases h with
  | cancel he hc =>
    refine .cancel ?_ fun f => ?_
    · exact (MonoidalCategory.whiskerLeft_comp A _ _).symm.trans
        ((congrArg (A ◁ ·) he).trans (MonoidalCategory.whiskerLeft_id A _))
    · funext ⟨a, t⟩
      exact congrFun (hc fun u => f (a, u)) t
  | swap s' g' hs hg he hc =>
    refine .swap s'.cons g'.cons hs hg ?_ fun f => ?_
    · exact (MonoidalCategory.whiskerLeft_comp A _ _).symm.trans
        ((congrArg (A ◁ ·) he).trans (MonoidalCategory.whiskerLeft_comp A _ _))
    · funext ⟨a, t⟩
      exact congrFun (hc fun u => f (a, u)) t
  | closed hc => exact .closed fun f ⟨a, t⟩ => hc _ t

variable (h : Δ[A] ≫ μ[A] = 𝟙 A)
include h

/-- A longer piece followed by a shorter one can always be swapped. -/
theorem swapped : ∀ {p q r : ℕ} (g : Step p q) (s : Step q r),
    g.IsGrowing → ¬ s.IsGrowing → Swapped A g s
  | _, _, _, .create _, .delete n, _, _ =>
    .closed fun f t => ⟨f t, (two_mul (f t)).symm⟩
  | _, _, _, .create _, .merge n, _, _ =>
    .cancel (by
      show ((λ_ (A ⊗ pow A n)).inv ≫ η[A] ▷ (A ⊗ pow A n)) ≫
        (α_ A A (pow A n)).inv ≫ μ[A] ▷ pow A n = 𝟙 (A ⊗ pow A n)
      rw [Category.assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight,
        MonObj.one_mul]
      monoidal) fun f => rfl
  | _, _, _, .create _, .cons s, _, hs =>
    .swap s (.create _) hs trivial (by
      show ((λ_ _).inv ≫ η[A] ▷ _) ≫ A ◁ s.eval A = s.eval A ≫ (λ_ _).inv ≫ η[A] ▷ _
      rw [Category.assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc]) fun f => rfl
  | _, _, _, .split n, .delete _, _, _ =>
    .cancel (by
      show (Δ[A] ▷ _ ≫ (α_ A A (pow A _)).hom) ≫ ε[A] ▷ (A ⊗ pow A _) ≫
        (λ_ (A ⊗ pow A _)).hom = 𝟙 (A ⊗ pow A _)
      rw [Category.assoc, ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc,
        ComonObj.counit_comul]
      monoidal) fun f => funext fun ⟨a, t⟩ => by cases a <;> simp [Step.count]
  | _, _, _, .split n, .merge _, _, _ =>
    .cancel (by
      show (Δ[A] ▷ _ ≫ (α_ A A (pow A n)).hom) ≫ (α_ A A (pow A n)).inv ≫ μ[A] ▷ _ =
        𝟙 (A ⊗ pow A n)
      rw [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, h, id_whiskerRight])
      fun f => funext fun ⟨a, t⟩ => if_pos rfl
  | _, _, _, .split _, .cons (.delete n), _, _ =>
    .cancel (by
      show (Δ[A] ▷ pow A n ≫ (α_ A A (pow A n)).hom) ≫
        A ◁ (ε[A] ▷ pow A n ≫ (λ_ (pow A n)).hom) = 𝟙 (A ⊗ pow A n)
      calc _ = (Δ[A] ≫ A ◁ ε[A]) ▷ pow A n ≫ (ρ_ A).hom ▷ pow A n := by monoidal
        _ = _ := by
          rw [ComonObj.comul_counit]
          monoidal) fun f => funext fun ⟨a, t⟩ => by cases a <;> simp [Step.count]
  | _, _, _, .split (n + 1), .cons (.merge _), _, _ =>
    .swap (.merge n) (.split n) id trivial (by
      show (Δ[A] ▷ (A ⊗ pow A n) ≫ (α_ A A (A ⊗ pow A n)).hom) ≫
        A ◁ ((α_ A A (pow A n)).inv ≫ μ[A] ▷ pow A n) =
        ((α_ A A (pow A n)).inv ≫ μ[A] ▷ pow A n) ≫ Δ[A] ▷ pow A n ≫ (α_ A A (pow A n)).hom
      calc _ = 𝟙 _ ⊗≫ (Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ▷ pow A n ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by
          rw [← FrobeniusObj.mul_comul]
          monoidal) fun f => funext fun ⟨a, b, t⟩ => by cases a <;> cases b <;> simp [Step.count]
  | _, _, _, .split _, .cons (.cons s), _, hs =>
    .swap s.cons (.split _) hs trivial (by
      show (Δ[A] ▷ _ ≫ (α_ A A _).hom) ≫ A ◁ (A ◁ s.eval A) =
        A ◁ s.eval A ≫ Δ[A] ▷ _ ≫ (α_ A A _).hom
      rw [whisker_exchange_assoc, Category.assoc, associator_naturality_right])
      fun f => funext fun ⟨a, b, t⟩ => by
        by_cases hab : a = b
        · subst hab
          simp [Step.count]
        · simp only [Step.count, if_neg hab]
          exact Step.count_zero s t
  | _, _, _, .cons g, .delete _, hg, _ =>
    .swap (.delete _) g id hg (by
      show A ◁ g.eval A ≫ ε[A] ▷ _ ≫ (λ_ _).hom = (ε[A] ▷ _ ≫ (λ_ _).hom) ≫ g.eval A
      rw [whisker_exchange_assoc, Category.assoc, leftUnitor_naturality])
      fun f => funext fun t => (Step.count_add g _ _ t).symm
  | _, _, _, .cons (.create n), .merge _, _, _ =>
    .cancel (by
      show A ◁ ((λ_ (pow A n)).inv ≫ η[A] ▷ pow A n) ≫ (α_ A A (pow A n)).inv ≫ μ[A] ▷ pow A n =
        𝟙 (A ⊗ pow A n)
      calc _ = (ρ_ A).inv ▷ pow A n ≫ (A ◁ η[A] ≫ μ[A]) ▷ pow A n := by monoidal
        _ = _ := by
          rw [MonObj.mul_one]
          monoidal) fun f => rfl
  | _, _, _, .cons (.split n), .merge _, _, _ =>
    .swap (.merge n) (.split n) id trivial (by
      show A ◁ (Δ[A] ▷ pow A n ≫ (α_ A A (pow A n)).hom) ≫
        (α_ A A (A ⊗ pow A n)).inv ≫ μ[A] ▷ (A ⊗ pow A n) =
        ((α_ A A (pow A n)).inv ≫ μ[A] ▷ pow A n) ≫ Δ[A] ▷ pow A n ≫ (α_ A A (pow A n)).hom
      calc _ = 𝟙 _ ⊗≫ (A ◁ Δ[A] ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ▷ pow A n ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by
          rw [← FrobeniusObj.mul_comul']
          monoidal) fun f => funext fun ⟨a, b, t⟩ => by cases a <;> cases b <;> simp [Step.count]
  | _, _, _, .cons (.cons g), .merge _, hg, _ =>
    .swap (.merge _) g.cons id hg (by
      show A ◁ (A ◁ g.eval A) ≫ (α_ A A _).inv ≫ μ[A] ▷ _ =
        ((α_ A A _).inv ≫ μ[A] ▷ _) ≫ A ◁ g.eval A
      rw [associator_inv_naturality_right_assoc, whisker_exchange, Category.assoc]) fun f => rfl
  | _, _, _, .cons g, .cons s, hg, hs => (swapped g s hg hs).cons
  | _, _, _, _, .create _, _, hs => absurd trivial hs
  | _, _, _, _, .split _, _, hs => absurd trivial hs
  | _, _, _, .split _, .cons (.create _), _, hs => absurd trivial hs
  | _, _, _, .split _, .cons (.split _), _, hs => absurd trivial hs

omit h in
/-- A piece preserves evenness of counts. -/
theorem Step.two_dvd_count : ∀ {p q : ℕ} (s : Step p q) (f : Col p → ℕ),
    (∀ u, 2 ∣ f u) → ∀ t, 2 ∣ s.count f t
  | _, _, .create _, _, hf, (_, t) => hf t
  | _, _, .delete _, _, hf, t => Nat.dvd_add (hf (true, t)) (hf (false, t))
  | _, _, .split _, _, hf, (a, b, t) => by
    show 2 ∣ if a = b then _ else 0
    split
    · exact hf _
    · exact Nat.dvd_zero 2
  | _, _, .merge _, _, hf, (a, t) => hf (a, a, t)
  | _, _, .cons s, _, hf, (a, t) => s.two_dvd_count _ (fun u => hf (a, u)) t

/-- A growing word followed by a shrinking piece is a growing word, unless it closes a component. -/
theorem exists_growing_of_snoc : ∀ {p r : ℕ} (w : Word p), w.IsGrowing → ∀ s : Step p r,
    ¬ s.IsGrowing → (∃ w' : Word r, w'.IsGrowing ∧ w'.eval A = w.eval A ≫ s.eval A ∧
      w'.count = s.count w.count) ∨ ∀ t, 2 ∣ s.count w.count t
  | _, _, .nil, _, .create _, hs => absurd trivial hs
  | _, _, .snoc w g, hwg, s, hs => by
    obtain ⟨hw, hg⟩ : w.IsGrowing ∧ g.IsGrowing := hwg
    cases swapped A h g s hg hs with
    | cancel he hc =>
      refine Or.inl ⟨w, hw, ?_, (hc w.count).symm⟩
      show w.eval A = (w.eval A ≫ g.eval A) ≫ s.eval A
      rw [Category.assoc, he, Category.comp_id]
    | swap s' g' hs' hg' he hc =>
      rcases exists_growing_of_snoc w hw s' hs' with ⟨w', hw', he', hc'⟩ | heven
      · refine Or.inl ⟨w'.snoc g', ⟨hw', hg'⟩, ?_, ?_⟩
        · show w'.eval A ≫ g'.eval A = (w.eval A ≫ g.eval A) ≫ s.eval A
          rw [he', Category.assoc, Category.assoc, he]
        · show g'.count w'.count = s.count (g.count w.count)
          rw [hc', hc]
      · exact Or.inr fun t => by
          show 2 ∣ s.count (g.count w.count) t
          rw [hc]
          exact g'.two_dvd_count _ heven t
    | closed hc => exact Or.inr (hc w.count)

/-- Every word is a growing one, unless it closes a component. -/
theorem exists_growing : ∀ {n : ℕ} (w : Word n), (∃ w' : Word n, w'.IsGrowing ∧
    w'.eval A = w.eval A ∧ w'.count = w.count) ∨ ∀ t, 2 ∣ w.count t
  | _, .nil => Or.inl ⟨.nil, trivial, rfl, rfl⟩
  | _, .snoc w s => by
    rcases exists_growing w with ⟨w', hw', he, hc⟩ | heven
    · by_cases hs : s.IsGrowing
      · exact Or.inl ⟨w'.snoc s, ⟨hw', hs⟩, by simp [Word.eval, he], by simp [Word.count, hc]⟩
      · rcases exists_growing_of_snoc A h w' hw' s hs with ⟨w'', hw'', he', hc'⟩ | heven
        · exact Or.inl ⟨w'', hw'', by simp [Word.eval, he', he], by simp [Word.count, hc', hc]⟩
        · exact Or.inr fun t => by simpa [Word.count, hc] using heven t
    · exact Or.inr fun t => s.two_dvd_count _ heven t

omit h

/-- The pieces that are comultiplications. -/
def Step.IsSplit : ∀ {p q : ℕ}, Step p q → Prop
  | _, _, .create _ => False
  | _, _, .delete _ => False
  | _, _, .split _ => True
  | _, _, .merge _ => False
  | _, _, .cons s => s.IsSplit

omit [FrobeniusObj A] in
/-- A comultiplication piece adds one point. -/
theorem Step.IsSplit.eq_succ : ∀ {p q : ℕ} {s : Step p q}, s.IsSplit → q = p + 1
  | _, _, .split _, _ => rfl
  | _, _, .cons s, hs => by rw [Step.IsSplit.eq_succ (s := s) hs]

/-- A comultiplication on any leg of a spider gives the spider with one more leg. -/
theorem spider_comp_split : ∀ (n : ℕ) {q : ℕ} (s : Step (n + 1) q), s.IsSplit →
    ∃ e : q = n + 1 + 1, spider A n ≫ s.eval A = spider A (n + 1) ≫ eqToHom (by rw [e]) := by
  intro n
  induction n with
  | zero =>
    intro q s hs
    cases s with
    | split => exact ⟨rfl, by simp [spider]⟩
    | cons s => cases s; simp [Step.IsSplit] at hs
    | _ => simp [Step.IsSplit] at hs
  | succ n ih =>
    intro q s hs
    cases s with
    | split => exact ⟨rfl, by simp [spider]⟩
    | cons s =>
      cases s with
      | split =>
        refine ⟨rfl, ?_⟩
        show (spider A n ≫ Δ[A] ▷ pow A n ≫ (α_ A A (pow A n)).hom) ≫
          A ◁ (Δ[A] ▷ pow A n ≫ (α_ A A (pow A n)).hom) = _
        let f : 𝟙_ C ⟶ A ⊗ pow A n := spider A n
        show (f ≫ Δ[A] ▷ pow A n ≫ (α_ A A (pow A n)).hom) ≫
          A ◁ (Δ[A] ▷ pow A n ≫ (α_ A A (pow A n)).hom) = _
        calc _ = f ⊗≫ (Δ[A] ≫ A ◁ Δ[A]) ▷ pow A n ⊗≫ 𝟙 _ := by monoidal
          _ = f ⊗≫ (Δ[A] ≫ Δ[A] ▷ A ≫ (α_ A A A).hom) ▷ pow A n ⊗≫ 𝟙 _ := by
            rw [ComonObj.comul_assoc]
          _ = (f ≫ Δ[A] ▷ pow A n ≫ (α_ A A (pow A n)).hom) ≫
              Δ[A] ▷ (A ⊗ pow A n) ≫ (α_ A A (A ⊗ pow A n)).hom := by monoidal
          _ = _ := by
            rw [eqToHom_refl, Category.comp_id]
            rfl
      | cons s =>
        obtain rfl := Step.IsSplit.eq_succ (s := s) hs
        obtain ⟨e', he⟩ := ih s.cons hs
        refine ⟨rfl, ?_⟩
        let f : 𝟙_ C ⟶ A ⊗ pow A n := spider A n
        have he' : f ≫ A ◁ s.eval A = spider A (n + 1) := by
          rw [eqToHom_refl, Category.comp_id] at he
          exact he
        show (f ≫ Δ[A] ▷ pow A n ≫ (α_ A A (pow A n)).hom) ≫ A ◁ (A ◁ s.eval A) = _
        rw [Category.assoc, Category.assoc, ← associator_naturality_right,
          ← whisker_exchange_assoc, reassoc_of% he', eqToHom_refl, Category.comp_id]
        rfl
      | _ => simp [Step.IsSplit] at hs
    | _ => simp [Step.IsSplit] at hs

omit [FrobeniusObj A] in
/-- A colouring is constant. -/
def Col.IsConst {n : ℕ} (t : Col n) : Prop :=
  ∃ b, t = constCol b n

omit [FrobeniusObj A] in
/-- A row after a growing piece is not empty. -/
theorem Step.pos_of_isGrowing : ∀ {p q : ℕ} (g : Step p q), g.IsGrowing → 0 < q
  | _, _, .create _, _ => Nat.succ_pos _
  | _, _, .split _, _ => Nat.succ_pos _
  | _, _, .cons _, _ => Nat.succ_pos _

omit [FrobeniusObj A] in
/-- A colouring whose first colour differs from that of the constant rest is mixed. -/
theorem not_isConst_cons {n : ℕ} (hn : 0 < n) {a c : Bool} (hac : a ≠ c) :
    ¬ Col.IsConst (n := n + 1) (a, constCol c n) := by
  rintro ⟨b, hb⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h1 : a = b := congrArg Prod.fst hb
  have h2 : c = b := congrArg Prod.fst (congrArg Prod.snd hb : _)
  exact hac (h1.trans h2.symm)

omit [FrobeniusObj A] in
/-- A growing piece keeps positive counts of constants, carries a positive count of a mixed
colouring to one, and makes one if it is a unit beside other points. -/
theorem Step.growing_count : ∀ {p q : ℕ} (g : Step p q), g.IsGrowing → ∀ f : Col p → ℕ,
    (∀ b, 0 < f (constCol b p) → 0 < g.count f (constCol b q)) ∧
    (∀ t, ¬ Col.IsConst t → 0 < f t → ∃ t', ¬ Col.IsConst t' ∧ 0 < g.count f t') ∧
    (¬ g.IsSplit → 0 < p → ∀ b, 0 < f (constCol b p) →
      ∃ t, ¬ Col.IsConst t ∧ 0 < g.count f t)
  | _, _, .create n, _, f => by
    refine ⟨fun b hf => hf, fun t ht hf => ⟨(true, t), ?_, hf⟩, fun _ hn b hf =>
      ⟨(!b, constCol b n), not_isConst_cons hn (Bool.not_ne_self b), hf⟩⟩
    rintro ⟨b, hb⟩
    exact ht ⟨b, congrArg Prod.snd hb⟩
  | _, _, .split n, _, f => by
    refine ⟨fun b hf => ?_, fun ⟨a, t⟩ ht hf => ⟨(a, a, t), ?_, ?_⟩,
      fun hn => absurd trivial hn⟩
    · simpa [constCol, Step.count] using hf
    · rintro ⟨b, hb⟩
      exact ht ⟨b, congrArg Prod.snd hb⟩
    · simpa [Step.count] using hf
  | _, _, .cons (p := p) (q := q) s, hs, f => by
    refine ⟨fun b hf => (s.growing_count hs _).1 b hf, fun ⟨a, u⟩ ht hf => ?_,
      fun hn _ b hf => ?_⟩
    · by_cases hu : Col.IsConst u
      · obtain ⟨c, rfl⟩ := hu
        refine ⟨(a, constCol c q), not_isConst_cons (Step.pos_of_isGrowing s hs) ?_,
          (s.growing_count hs _).1 c hf⟩
        rintro rfl
        exact ht ⟨a, rfl⟩
      · obtain ⟨u', hu', hf'⟩ := (s.growing_count hs (fun v => f (a, v))).2.1 u hu hf
        exact ⟨(a, u'), fun ⟨c, hc⟩ => hu' ⟨c, congrArg Prod.snd hc⟩, hf'⟩
    · obtain rfl | hp := Nat.eq_zero_or_pos p
      · exact ⟨(b, constCol (!b) q), not_isConst_cons (Step.pos_of_isGrowing s hs)
          (Bool.not_ne_self b).symm, (s.growing_count hs _).1 (!b) hf⟩
      · obtain ⟨u', hu', hf'⟩ := (s.growing_count hs (fun v => f (b, v))).2.2 hn hp b hf
        exact ⟨(b, u'), fun ⟨c, hc⟩ => hu' ⟨c, congrArg Prod.snd hc⟩, hf'⟩

/-- A growing word is a spider or has a positive count of a mixed colouring. -/
theorem Word.growing_cases : ∀ {m : ℕ} (w : Word m), w.IsGrowing →
    (∀ b, 0 < w.count (constCol b m)) ∧
    (m = 0 ∨ (∃ (n : ℕ) (e : m = n + 1), w.eval A = spider A n ≫ eqToHom (by rw [e])) ∨
      ∃ t, ¬ Col.IsConst t ∧ 0 < w.count t)
  | _, .nil, _ => ⟨fun _ => Nat.one_pos, Or.inl rfl⟩
  | _, .snoc (p := p) (q := q) w g, hwg => by
    obtain ⟨hw, hg⟩ : w.IsGrowing ∧ g.IsGrowing := hwg
    obtain ⟨hpos, hcases⟩ := w.growing_cases hw
    obtain ⟨h1, h2, h3⟩ := g.growing_count hg w.count
    refine ⟨fun b => h1 b (hpos b), Or.inr ?_⟩
    rcases hcases with rfl | ⟨n, rfl, he⟩ | ⟨t, ht, hf⟩
    · cases g with
      | create =>
        cases w with
        | nil =>
          refine Or.inl ⟨0, rfl, ?_⟩
          rw [eqToHom_refl, Category.comp_id]
          show 𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).inv ≫ η[A] ▷ 𝟙_ C = η[A] ≫ (ρ_ A).inv
          rw [Category.id_comp, unitors_inv_equal, ← rightUnitor_inv_naturality]
        | snoc w s => exact absurd (Step.pos_of_isGrowing s hw.2) (lt_irrefl 0)
    · by_cases hs : g.IsSplit
      · obtain ⟨e, hse⟩ := spider_comp_split A n g hs
        subst e
        refine Or.inl ⟨n + 1, rfl, ?_⟩
        show w.eval A ≫ g.eval A = _
        rw [he, eqToHom_refl, Category.comp_id, hse]
      · exact Or.inr (h3 hs (Nat.succ_pos n) true (hpos true))
    · exact Or.inr (h2 t ht hf)

end DefectTQFT.FrobeniusNetwork
