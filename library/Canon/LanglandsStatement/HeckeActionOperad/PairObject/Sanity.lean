import Canon.LanglandsStatement.HeckeActionOperad.HeckeMap
import Canon.LanglandsStatement.HeckeActionOperad.PairObject
import Canon.Lemmas.LanglandsStatement.HeckeStackChains.InTurn

/-!
# Tests for two Hecke colours beside the module

In an operation from the pair to bundles with points each colour acts, its labels being sent to
points, or is forgotten, and if both act there are two orders.  Counting these operations tells how
many colours, clusters and labels there are.  The order of the two colours does not matter for the
pair, and each of them may be forgotten.

When both colours act, the chains of modifications are the pairs of a modification at `n + 1` points
and one at `m + 1` points, in the order of the two actions: a fibre product of two Hecke stacks.
-/

namespace LanglandsStatement.HeckeActionOperad.PairObject.Sanity

universe u w

open CategoryTheory InfinityCat

/-- In an operation between pairs the two colours of the output come from different colours of the
input, with at least as many labels. -/
lemma le_of_hom {n m n' m' : ℕ} (f : pairObject.{w} n m ⟶ pairObject n' m') :
    (n' ≤ n ∧ m' ≤ m) ∨ (n' ≤ m ∧ m' ≤ n) := by
  have hk : ∀ b : Fin 2, ((pairObject.{w} n' m').points.colour b).isHecke = true
    | 0 => rfl
    | 1 => rfl
  have hex : ∀ b : Fin 2, ∃ a : Fin 2, f.points.index a = some b := fun b =>
    have ⟨a, h, _⟩ := f.points.exists_eq_label b (hk b) ⟨0, Nat.succ_pos _⟩
    ⟨a, h⟩
  choose s hs using hex
  have hinj : Function.Injective s := fun b b' e =>
    Option.some_injective _ ((hs b).symm.trans (e ▸ hs b'))
  have hle : ∀ b : Fin 2, ((pairObject.{w} n' m').points.colour b).size ≤
      ((pairObject.{w} n m).points.colour (s b)).size := fun b => by
    refine Nat.le_of_succ_le_succ ((Fintype.card_fin _).symm.le.trans
      ((Fintype.card_le_of_surjective (f.points.label (s b) b (hs b)) fun j => ?_).trans
        (Fintype.card_fin _).le))
    obtain ⟨a, h, i, -, hj⟩ := f.points.exists_eq_label b (hk b) j
    obtain ⟨b', rfl⟩ := Finite.surjective_of_injective hinj a
    obtain rfl := Option.some_injective _ ((hs b').symm.trans h)
    exact ⟨i, hj⟩
  have h0 := hle 0
  have h1 := hle 1
  have hne : s 0 ≠ s 1 := fun e => nomatch hinj e
  match hs0 : s 0, hs1 : s 1 with
  | 0, 1 => exact Or.inl ⟨by rw [hs0] at h0; exact h0, by rw [hs1] at h1; exact h1⟩
  | 1, 0 => exact Or.inr ⟨by rw [hs0] at h0; exact h0, by rw [hs1] at h1; exact h1⟩
  | 0, 0 => exact absurd (hs0.trans hs1.symm) hne
  | 1, 1 => exact absurd (hs0.trans hs1.symm) hne

/-- Operations in which the second colour never comes first are equal when they treat the colours
and their labels in the same way. -/
lemma hom_ext {n m : ℕ} {Z : HeckeActionOperad.{w}} {f g : pairObject.{w} n m ⟶ Z}
    (hi : ∀ a : Fin 2, f.points.index a = g.points.index a)
    (hl : ∀ (a : Fin 2) b e e' i, f.points.label a b e i = g.points.label a b e' i)
    (ha : ∀ a : Fin 2, f.act a = g.act a)
    (hf : ¬ f.before (1 : Fin 2) (0 : Fin 2) ∧ ∀ b j, ¬ f.points.before b j (1 : Fin 2) (0 : Fin 2))
    (hg : ¬ g.before (1 : Fin 2) (0 : Fin 2) ∧
      ∀ b j, ¬ g.points.before b j (1 : Fin 2) (0 : Fin 2)) : f = g := by
  have hne : (0 : Fin 2) ≠ 1 := fun e => nomatch e
  have hm : ∀ b j (a : Fin 2), FactorisationOperad.Meets f.points.index f.points.label b j a ↔
      FactorisationOperad.Meets g.points.index g.points.label b j a := fun b j a => and_congr_right'
    ⟨fun ⟨e, i, h⟩ => ⟨(hi a).symm.trans e, i, hl a b e ((hi a).symm.trans e) i ▸ h⟩,
      fun ⟨e, i, h⟩ => ⟨(hi a).trans e, i, (hl a b ((hi a).trans e) e i).symm ▸ h⟩⟩
  have hk : ∀ a : Fin 2, IsActingHecke f.act a ↔ IsActingHecke g.act a := fun a =>
    and_congr_left' (by rw [ha a])
  refine Hom.ext_of (FactorisationOperad.Hom.ext_of (funext hi) hl
      fun b j (a : Fin 2) (a' : Fin 2) => ?_) (funext fun i => Fin.elim0 i) ha
    (funext fun i => Fin.elim0 i) fun (a : Fin 2) (a' : Fin 2) => ?_
  · match a, a' with
    | 0, 0 => exact iff_of_false (f.points.before_irrefl _ _ _) (g.points.before_irrefl _ _ _)
    | 1, 1 => exact iff_of_false (f.points.before_irrefl _ _ _) (g.points.before_irrefl _ _ _)
    | 1, 0 => exact iff_of_false (hf.2 b j) (hg.2 b j)
    | 0, 1 =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨h, h'⟩ := f.points.meets_of_before b j _ _ h
        exact (g.points.before_total b j _ _ ((hm b j 0).1 h) ((hm b j 1).1 h') hne).resolve_right
          (hg.2 b j)
      · obtain ⟨h, h'⟩ := g.points.meets_of_before b j _ _ h
        exact (f.points.before_total b j _ _ ((hm b j 0).2 h) ((hm b j 1).2 h') hne).resolve_right
          (hf.2 b j)
  · match a, a' with
    | 0, 0 => exact iff_of_false (f.before_irrefl _) (g.before_irrefl _)
    | 1, 1 => exact iff_of_false (f.before_irrefl _) (g.before_irrefl _)
    | 1, 0 => exact iff_of_false hf.1 hg.1
    | 0, 1 =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨h, h'⟩ := f.acting_of_before _ _ h
        exact (g.before_total _ _ ((hk 0).1 h) ((hk 1).1 h') hne).resolve_right hg.1
      · obtain ⟨h, h'⟩ := g.acting_of_before _ _ h
        exact (f.before_total _ _ ((hk 0).2 h) ((hk 1).2 h') hne).resolve_right hf.1

/-- The second colour never comes before the first one. -/
abbrev IsInOrder {n m : ℕ} {Z : HeckeActionOperad.{w}} (f : pairObject.{w} n m ⟶ Z) : Prop :=
  ¬ f.before (1 : Fin 2) (0 : Fin 2) ∧ ∀ b j, ¬ f.points.before b j (1 : Fin 2) (0 : Fin 2)

/-- Operations in order are equal when they treat the colours and their labels in the same way. -/
lemma eq_of_isInOrder {n m : ℕ} {Z : HeckeActionOperad.{w}} {f g : pairObject.{w} n m ⟶ Z}
    (hf : IsInOrder f) (hg : IsInOrder g) (hi : ∀ a : Fin 2, f.points.index a = g.points.index a)
    (hl : ∀ (a : Fin 2) b e e' i, f.points.label a b e i = g.points.label a b e' i)
    (ha : ∀ a : Fin 2, f.act a = g.act a) : f = g :=
  hom_ext hi hl ha hf hg

/-- The two colours of a pair exchanged. -/
def exchange (n m : ℕ) : pairObject.{w} n m ⟶ pairObject m n where
  points :=
    { index := fun a : Fin 2 => some (Fin.rev a)
      label := fun (a : Fin 2) (b : Fin 2) h => match a, b, h with
        | 0, 1, _ => id
        | 1, 0, _ => id
      reflects := fun (a : Fin 2) (b : Fin 2) h i i' _ => match a, b, h with
        | 0, 1, _ => trivial
        | 1, 0, _ => trivial
      isHecke_eq_false := fun (a : Fin 2) (b : Fin 2) h hb => match a, b, h, hb with
        | 0, 1, _, h => nomatch h
        | 1, 0, _, h => nomatch h
      exists_eq_label := fun (b : Fin 2) _ j => match b, j with
        | 0, j => ⟨(1 : Fin 2), rfl, j, rfl, rfl⟩
        | 1, j => ⟨(0 : Fin 2), rfl, j, rfl, rfl⟩
      before := fun _ _ _ _ => False
      before_congr := fun _ _ _ _ => rfl
      meets_of_before := fun _ _ _ _ h => h.elim
      acyclic := fun a h =>
        (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.choose_spec.choose_spec
      before_trans := fun _ _ _ _ _ h => h.elim
      before_total := fun b j (a : Fin 2) (a' : Fin 2) ha ha' hne => by
        obtain ⟨-, h, -⟩ := ha
        obtain ⟨-, h', -⟩ := ha'
        exact absurd (Fin.rev_injective (Option.some_injective _ (h.trans h'.symm))) hne }
  scalars := fun i => Fin.elim0 i
  act _ := none
  index_of_act _ h := nomatch h
  cluster_of_act _ h := nomatch h
  label := id
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total _ _ h := nomatch h.1

/-- Exchanging the colours twice changes nothing. -/
lemma exchange_exchange (n m : ℕ) : exchange.{w} n m ≫ exchange m n = 𝟙 _ := by
  have hi : ∀ a : Fin 2, (exchange.{w} n m ≫ exchange m n).points.index a = some a := fun a =>
    congrArg some (Fin.rev_rev a)
  have hb : ∀ f : pairObject.{w} n m ⟶ pairObject n m, (∀ a : Fin 2, f.points.index a = some a) →
      ∀ b j (a a' : Fin 2), ¬ f.points.before b j a a' := fun f hf b j a a' h => by
    obtain ⟨⟨-, e, -⟩, -, e', -⟩ := f.points.meets_of_before b j a a' h
    obtain rfl : a = a' := Option.some_injective _
      ((hf a).symm.trans (e.trans (e'.symm.trans (hf a'))))
    exact f.points.before_irrefl b j a h
  refine Hom.ext_of (FactorisationOperad.Hom.ext_of (funext hi)
      (fun (a : Fin 2) (b : Fin 2) h h' i => ?_) fun b j (a : Fin 2) (a' : Fin 2) =>
        iff_of_false (hb _ hi b j a a') (hb _ (fun _ => rfl) b j a a'))
    (funext fun i => Fin.elim0 i) (fun (a : Fin 2) => ?_) (funext fun i => Fin.elim0 i)
    fun (a : Fin 2) (a' : Fin 2) => ?_
  · obtain rfl : a = b := Option.some_injective _ h'
    match a, i with
    | 0, i =>
      exact FactorisationOperad.Hom.comp_label (exchange n m).points (exchange m n).points
        (a := (0 : Fin 2)) (b := (1 : Fin 2)) (c := (0 : Fin 2)) rfl rfl i
    | 1, i =>
      exact FactorisationOperad.Hom.comp_label (exchange n m).points (exchange m n).points
        (a := (1 : Fin 2)) (b := (0 : Fin 2)) (c := (1 : Fin 2)) rfl rfl i
  · exact Option.not_isSome_iff_eq_none.1 (not_isSome_act _ (hi a))
  · exact iff_of_false (fun h => not_isSome_act _ (hi a) (Hom.acting_of_before _ _ _ h).1.1)
      fun h => h

/-- Pairs are isomorphic exactly when they have the same numbers of labels, in one of the two
orders: the pair does not record which colour comes first. -/
theorem nonempty_iso_iff {n m n' m' : ℕ} :
    Nonempty (pairObject.{w} n m ≅ pairObject n' m') ↔ (n = n' ∧ m = m') ∨ (n = m' ∧ m = n') := by
  constructor
  · rintro ⟨e⟩
    have h := le_of_hom e.hom
    have h' := le_of_hom e.inv
    omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Iso.refl _⟩
    · exact ⟨⟨exchange n m, exchange m n, exchange_exchange n m, exchange_exchange m n⟩⟩

/-- Keep one colour of a tuple. -/
def keep {N : ℕ} (col : Fin N → FactorisationColour.{w}) (a : Fin N) :
    (⟨FinPtd.of N, col⟩ : FactorisationOperad.{w}) ⟶ ⟨FinPtd.of 1, fun _ => col a⟩ where
  index (b : Fin N) := if b = a then some (0 : Fin 1) else none
  label (b : Fin N) _ h := Fin.cast (by rw [show b = a by by_contra e; simp [e] at h])
  reflects (b : Fin N) _ h i i' hi := by
    obtain rfl : b = a := by by_contra e; simp [e] at h
    exact hi
  isHecke_eq_false (b : Fin N) _ h hk := by
    obtain rfl : b = a := by by_contra e; simp [e] at h
    exact hk
  exists_eq_label b hk j :=
    ⟨a, (if_pos rfl).trans (congrArg some (Subsingleton.elim (α := Fin 1) 0 b)), j, hk, rfl⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.choose_spec.choose_spec
  before_trans _ _ _ _ _ h := h.elim
  before_total _ _ (b : Fin N) (b' : Fin N) h h' hne := by
    obtain ⟨-, h, -⟩ := h
    obtain ⟨-, h', -⟩ := h'
    obtain rfl : b = a := by by_contra e; simp [e] at h
    obtain rfl : b' = b := by by_contra e; simp [e] at h'
    exact absurd rfl hne

/-- Keep one colour of a tuple beside the module. -/
def keepColour {N : ℕ} (col : Fin N → FactorisationColour.{w}) (a : Fin N) :
    (⟨⟨FinPtd.of N, col⟩, MarkedFin.of 0, 0⟩ : HeckeActionOperad.{w}) ⟶
      ⟨⟨FinPtd.of 1, fun _ => col a⟩, MarkedFin.of 0, 0⟩ where
  points := keep col a
  scalars := fun i => Fin.elim0 i
  act _ := none
  index_of_act _ h := nomatch h
  cluster_of_act _ h := nomatch h
  label := id
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total _ _ h := nomatch h.1

/-- Forgetting the second colour leaves a Hecke colour with `n + 1` labels, forgetting the first
one with `m + 1` labels. -/
theorem exists_forget (n m : ℕ) :
    (∃ f : pairObject.{w} n m ⟶ heckeObject n, f.points.index (1 : Fin 2) = none ∧
      ∃ h, Function.Bijective (f.points.label (0 : Fin 2) (0 : Fin 1) h)) ∧
    ∃ f : pairObject.{w} n m ⟶ heckeObject m, f.points.index (0 : Fin 2) = none ∧
      ∃ h, Function.Bijective (f.points.label (1 : Fin 2) (0 : Fin 1) h) :=
  ⟨⟨keepColour _ (0 : Fin 2), rfl, rfl, Function.bijective_id⟩,
    keepColour _ (1 : Fin 2), rfl, rfl, Function.bijective_id⟩

/-- Each colour acts by a map of its labels or is forgotten; `r` tells whether the second one acts
before the first. -/
def acting {n m k : ℕ} (x : Option (Fin (n + 1) → Fin k)) (y : Option (Fin (m + 1) → Fin k))
    (r : Bool) : pairObject.{w} n m ⟶ moduleObject k where
  points :=
    { index := fun _ => none
      label := fun _ _ h => nomatch h
      reflects := fun _ _ h => nomatch h
      isHecke_eq_false := fun _ _ h => nomatch h
      exists_eq_label := fun b => Fin.elim0 b
      before := fun b => Fin.elim0 b
      before_congr := fun b => Fin.elim0 b
      meets_of_before := fun b => Fin.elim0 b
      acyclic := fun _ h =>
        (Relation.TransGen.head'_iff.1 h).elim fun _ hs => Fin.elim0 hs.1.choose
      before_trans := fun b => Fin.elim0 b
      before_total := fun b => Fin.elim0 b }
  scalars := fun i => Fin.elim0 i
  act (a : Fin 2) := match a with
    | 0 => x
    | 1 => y
  index_of_act _ _ := rfl
  cluster_of_act (a : Fin 2) _ _ _ := match a with
    | 0 => trivial
    | 1 => trivial
  label := Fin.elim0
  before (a : Fin 2) (a' : Fin 2) := x.isSome ∧ y.isSome ∧ a ≠ a' ∧ (a = 1 ↔ r = true)
  acting_of_before (a : Fin 2) (a' : Fin 2) h := by
    have key : ∀ b : Fin 2, IsActingHecke (X := pairObject.{w} n m) (Y := moduleObject k)
        (fun a : Fin 2 => match a with | 0 => x | 1 => y) b := fun b => match b with
      | 0 => ⟨h.1, rfl⟩
      | 1 => ⟨h.2.1, rfl⟩
    exact ⟨key a, key a'⟩
  before_irrefl _ h := h.2.2.1 rfl
  before_trans (a : Fin 2) (a' : Fin 2) _ h h' := by
    have := h.2.2.2.trans h'.2.2.2.symm
    exact absurd (by omega) h.2.2.1
  before_total (a : Fin 2) (a' : Fin 2) h h' hne := by
    have hs : x.isSome ∧ y.isSome := match a, a', h, h', hne with
      | 0, 1, h, h', _ => ⟨h.1, h'.1⟩
      | 1, 0, h, h', _ => ⟨h'.1, h.1⟩
      | 0, 0, _, _, e => absurd rfl e
      | 1, 1, _, _, e => absurd rfl e
    by_cases e : a = 1 ↔ r = true
    · exact Or.inl ⟨hs.1, hs.2, hne, e⟩
    · refine Or.inr ⟨hs.1, hs.2, hne.symm, ?_⟩
      cases r <;> simp only [iff_true, iff_false, reduceCtorEq] at e ⊢ <;> omega

/-- An operation to bundles with points is given by how each colour acts, if it does, and by which
of them acts first. -/
theorem acting_eq {n m k : ℕ} (f : pairObject.{w} n m ⟶ moduleObject k) {r : Bool}
    (h : f.before (1 : Fin 2) (0 : Fin 2) ↔ r = true) :
    acting (f.act (0 : Fin 2)) (f.act (1 : Fin 2)) r = f := by
  have hk : ∀ a : Fin 2, ((pairObject.{w} n m).points.colour a).isHecke = true
    | 0 => rfl
    | 1 => rfl
  refine Hom.ext_of (FactorisationOperad.Hom.ext_of (funext fun a => ?_) (fun _ b => Fin.elim0 b)
    fun b => Fin.elim0 b) (funext fun i => Fin.elim0 i) (fun (a : Fin 2) => ?_)
    (funext fun i => Fin.elim0 i) fun (a : Fin 2) (a' : Fin 2) => ?_
  · rcases f.points.index a with _ | b
    · rfl
    · exact Fin.elim0 b
  · match a with
    | 0 => rfl
    | 1 => rfl
  · match a, a' with
    | 0, 0 => exact iff_of_false (Hom.before_irrefl _ _) (Hom.before_irrefl _ _)
    | 1, 1 => exact iff_of_false (Hom.before_irrefl _ _) (Hom.before_irrefl _ _)
    | 1, 0 => exact ⟨fun e => h.2 (e.2.2.2.1 rfl), fun e => have i := f.acting_of_before _ _ e
        ⟨i.2.1, i.1.1, (fun e => nomatch e), iff_of_true rfl (h.1 e)⟩⟩
    | 0, 1 =>
      have hne : (0 : Fin 2) ≠ 1 := fun e => nomatch e
      refine ⟨fun e => ?_, fun e => have i := f.acting_of_before _ _ e
        ⟨i.1.1, i.2.1, hne, iff_of_false hne fun hr => ?_⟩⟩
      · exact (f.before_total (0 : Fin 2) (1 : Fin 2) ⟨e.1, rfl⟩ ⟨e.2.1, rfl⟩ hne).resolve_right
          fun e' => hne (e.2.2.2.2 (h.1 e'))
      · exact f.before_irrefl _ (f.before_trans _ _ _ e (h.2 hr))

/-- Each of the two colours acts or is forgotten, and two that act do so in one of two orders. -/
theorem card_hom_moduleObject (n m k : ℕ) :
    Nat.card (pairObject.{w} n m ⟶ moduleObject k) =
      (k ^ (n + 1) + 1) * (k ^ (m + 1) + 1) + k ^ (n + 1) * k ^ (m + 1) := by
  let F : (Option (Fin (n + 1) → Fin k) × Option (Fin (m + 1) → Fin k)) ⊕
      (Fin (n + 1) → Fin k) × (Fin (m + 1) → Fin k) → (pairObject.{w} n m ⟶ moduleObject k) :=
    Sum.elim (fun p => acting p.1 p.2 false) fun p => acting (some p.1) (some p.2) true
  have hF : Function.Bijective F := by
    have h₀ : ∀ {f g : pairObject.{w} n m ⟶ moduleObject k}, f = g →
        f.act (0 : Fin 2) = g.act (0 : Fin 2) ∧ f.act (1 : Fin 2) = g.act (1 : Fin 2) ∧
          (f.before (1 : Fin 2) (0 : Fin 2) → g.before (1 : Fin 2) (0 : Fin 2)) := by
      rintro f _ rfl
      exact ⟨rfl, rfl, id⟩
    constructor
    · rintro (⟨x, y⟩ | ⟨x, y⟩) (⟨x', y'⟩ | ⟨x', y'⟩) h
      · exact congrArg Sum.inl (Prod.ext (h₀ h).1 (h₀ h).2.1)
      · exact nomatch ((h₀ h.symm).2.2 ⟨rfl, rfl, (fun e => nomatch e),
          iff_of_true rfl rfl⟩).2.2.2.1 rfl
      · exact nomatch ((h₀ h).2.2 ⟨rfl, rfl, (fun e => nomatch e),
          iff_of_true rfl rfl⟩).2.2.2.1 rfl
      · exact congrArg Sum.inr (Prod.ext (Option.some_injective _ (h₀ h).1)
          (Option.some_injective _ (h₀ h).2.1))
    · intro f
      by_cases hb : f.before (1 : Fin 2) (0 : Fin 2)
      · obtain ⟨⟨h₁, -⟩, h₀, -⟩ := f.acting_of_before _ _ hb
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h₀
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h₁
        refine ⟨Sum.inr (x, y), ?_⟩
        have := acting_eq f (r := true) (iff_of_true hb rfl)
        rw [hx, hy] at this
        exact this
      · exact ⟨Sum.inl (f.act (0 : Fin 2), f.act (1 : Fin 2)),
          acting_eq f (iff_of_false hb Bool.false_ne_true)⟩
  rw [← Nat.card_eq_of_bijective F hF]
  simp

section Chains

open AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsTheory.Hecke LanglandsSpectral
  SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre HeckeStackChains
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd)

variable {n m p : ℕ} {x : Fin (n + 1) → Fin p} {y : Fin (m + 1) → Fin p}

/-- Both colours act, the second one first if `r` is true. -/
abbrev bothAct (x : Fin (n + 1) → Fin p) (y : Fin (m + 1) → Fin p) (r : Bool) :
    ModuleOperation.{w} :=
  ⟨pairObject n m, moduleObject p, acting (some x) (some y) r⟩

/-- Complementary labels in a larger universe. -/
lemma bijective_down {α β γ : Type} {f : α → γ} {g : β → γ}
    (h : Function.Bijective (Sum.elim f g)) : Function.Bijective
      (Sum.elim (fun i : ULift.{u} α => f i.down) fun i : ULift.{u} β => g i.down) :=
  (Sum.elim_comp_map (f₁ := ULift.down) (g₁ := ULift.down) ▸
    h.comp (ULift.down_bijective.sumMap ULift.down_bijective) :)

/-- No other colour acts. -/
lemma actingInputs_bothAct (r : Bool) :
    ModuleOperation.actingInputs (bothAct.{w} x y r) = {(0 : Fin 2), (1 : Fin 2)} :=
  Set.ext fun (a : Fin 2) => match a with
    | 0 => iff_of_true ⟨rfl, rfl⟩ (Or.inl rfl)
    | 1 => iff_of_true ⟨rfl, rfl⟩ (Or.inr rfl)

variable {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
  [IsSmoothProjectiveCurve X.hom] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The bundle before a modification at `n + 1` points. -/
noncomputable abbrev oldBundle (n : ℕ) := heckeSource X (hopfGroup k H) (ULift.{u} (Fin (n + 1)))

/-- The bundle after a modification at `n + 1` points. -/
noncomputable abbrev newBundle (n : ℕ) := heckeModified X (hopfGroup k H) (ULift.{u} (Fin (n + 1)))

/-- **The chains in which the first colour acts and then the second** are pairs of modifications, at
`n + 1` points and then at `m + 1` others. -/
theorem bothAct_false_chains (h : Function.Bijective (Sum.elim x y)) :
    ∃ F : (curveFibre X (hopfGroup k H) (bothAct x y false)).toBasedCategory ⥤ᵇ
        (fiberProduct (newBundle X H n) (oldBundle X H m)).toBasedCategory,
      F.toFunctor.IsEquivalence ∧
        F.comp ((fiberProductFst _ _).comp (oldBundle X H n)) = cutFunctor (GlobalCut.start _) ∧
        F.comp ((fiberProductSnd _ _).comp (newBundle X H m)) = cutFunctor (finish _) := by
  have hs : IsPairOfSteps (ρ := bothAct.{u + 1} x y false)
      (fun i : ULift.{u} (Fin (n + 1)) => x i.down) fun j : ULift.{u} (Fin (m + 1)) => y j.down :=
    ⟨(0 : Fin 2), (1 : Fin 2), ⟨rfl, rfl, (fun e => nomatch e),
      iff_of_false (fun e => nomatch e) Bool.false_ne_true⟩, actingInputs_bothAct false,
      reaches_iff rfl, reaches_iff rfl⟩
  obtain ⟨F, hF, h₁, h₂, -⟩ := exists_isEquivalence_fiberProduct (X := X) (H := H) hs
    (bijective_down h)
  exact ⟨F, hF, h₁, h₂⟩

/-- **The chains in which the second colour acts and then the first** are pairs of modifications in
the other order. -/
theorem bothAct_true_chains (h : Function.Bijective (Sum.elim y x)) :
    ∃ F : (curveFibre X (hopfGroup k H) (bothAct x y true)).toBasedCategory ⥤ᵇ
        (fiberProduct (newBundle X H m) (oldBundle X H n)).toBasedCategory,
      F.toFunctor.IsEquivalence ∧
        F.comp ((fiberProductFst _ _).comp (oldBundle X H m)) = cutFunctor (GlobalCut.start _) ∧
        F.comp ((fiberProductSnd _ _).comp (newBundle X H n)) = cutFunctor (finish _) := by
  have hs : IsPairOfSteps (ρ := bothAct.{u + 1} x y true)
      (fun j : ULift.{u} (Fin (m + 1)) => y j.down) fun i : ULift.{u} (Fin (n + 1)) => x i.down :=
    ⟨(1 : Fin 2), (0 : Fin 2), ⟨rfl, rfl, (fun e => nomatch e), iff_of_true rfl rfl⟩,
      (actingInputs_bothAct true).trans (Set.pair_comm _ _), reaches_iff rfl, reaches_iff rfl⟩
  obtain ⟨F, hF, h₁, h₂, -⟩ := exists_isEquivalence_fiberProduct (X := X) (H := H) hs
    (bijective_down h)
  exact ⟨F, hF, h₁, h₂⟩

end Chains

end LanglandsStatement.HeckeActionOperad.PairObject.Sanity
