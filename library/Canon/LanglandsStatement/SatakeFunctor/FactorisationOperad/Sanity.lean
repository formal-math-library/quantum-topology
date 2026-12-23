import Canon.LanglandsStatement.SatakeFunctor.FactorisationOperad
import Canon.Lemmas.LanglandsTheory.FactorisationOperad.AssociativePart
import Canon.Lemmas.LanglandsTheory.FactorisationOperad.BaseInputs
import Canon.Lemmas.LanglandsTheory.FactorisationOperad.BaseOutputs
import Canon.Lemmas.LanglandsTheory.FactorisationOperad.ColouredOperad
import Canon.Lemmas.LanglandsTheory.FactorisationOperad.NoNullary
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Order.Extension.Linear
import Mathlib.Data.Fintype.Quotient
import Canon.Lemmas.InfinityCat.NFinOperad

/-!
# Tests for the factorisation operad

Convolution and the exterior product of two Hecke colours with one label each, the restriction
to the disjoint locus, the action of a base colour, the laws between them, and the orders of
composites.  Colours are partitions by surjections; operations into one cluster are the linear
orders of the inputs, with lexicographic composition; a map into a tuple is a family of maps into
its colours.  The maps are those of the category of operators of a coloured operad, and between
Hecke colours with one label those of the associative operad.
-/

namespace LanglandsStatement.FactorisationOperad.Sanity

universe w

open CategoryTheory InfinityCat
open LanglandsTheory.FactorisationOperad
  (ofAssoc ofAssoc_injective exists_ofAssoc_eq ofAssoc_comp colouredOperad homEquiv homEquiv_comp
    tensor)

/-- Two labels in separate clusters. -/
def apart (s : Bool) : FactorisationColour.{w} where
  size := 1
  cluster := ⊥
  isHecke := s

/-- A pair of single labels. -/
def pair (s t : Bool) : FactorisationOperad.{w} where
  index := FinPtd.of 2
  colour := ![.whole 0 s, .whole 0 t]

/-- One colour. -/
def one (c : FactorisationColour.{w}) : FactorisationOperad.{w} where
  index := FinPtd.of 1
  colour _ := c

/-- The map that sends both positions to the only one. -/
def fold : (pair.{w} true true).index ⟶ (one.{w} (.whole 1 true)).index :=
  fun _ => some (0 : Fin 1)

/-- The colour of size zero has one label. -/
theorem label_whole_zero : Subsingleton (FactorisationColour.whole.{w} 0 true).Label :=
  inferInstanceAs (Subsingleton (Fin 1))

/-- The pair has Hecke kind at both positions. -/
theorem pair_isHecke (a : Fin (pair.{w} true true).index.card) :
    ((pair.{w} true true).colour a).isHecke = true := by
  match a with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- Convolution: both inputs meet the one cluster, the first before the second. -/
def merge : pair.{w} true true ⟶ one (.whole 1 true) where
  index _ := some (0 : Fin 1)
  label a _ _ _ := a
  reflects a _ _ i i' _ := by
    match a with
    | ⟨0, _⟩ => trivial
    | ⟨1, _⟩ => trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label b _ j :=
    ⟨j, congrArg some (Subsingleton.elim (0 : Fin 1) b), ⟨0, Nat.succ_pos _⟩, pair_isHecke j, rfl⟩
  before _ _ a a' := a.val < a'.val
  before_congr _ _ _ _ := rfl
  meets_of_before b j a a' _ := by
    have hb := congrArg some (Subsingleton.elim (0 : Fin 1) b)
    exact ⟨⟨pair_isHecke a, hb, ⟨0, Nat.succ_pos _⟩, trivial⟩,
      pair_isHecke a', hb, ⟨0, Nat.succ_pos _⟩, trivial⟩
  acyclic a h := by
    have : ∀ x y, Relation.TransGen (fun a a' => ∃ (_ : Fin 1) (_ : Fin 2), a.val < a'.val) x y →
        (x : Fin 2).val < (y : Fin 2).val := by
      intro x y h
      induction h with
      | single h => obtain ⟨_, _, h⟩ := h; exact h
      | tail _ h ih => obtain ⟨_, _, h⟩ := h; exact ih.trans h
    exact lt_irrefl _ (this a a h)
  before_trans _ _ _ _ _ h h' := lt_trans h h'
  before_total _ _ a a' _ _ h := lt_or_gt_of_ne fun e => h (Fin.ext e)

/-- The exterior product over the locus where the two points differ: no input precedes another. -/
def disjoint : pair.{w} true true ⟶ one (apart true) where
  index _ := some (0 : Fin 1)
  label a _ _ _ := a
  reflects a _ _ i i' _ := by
    match a with
    | ⟨0, _⟩ => trivial
    | ⟨1, _⟩ => trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label b _ j :=
    ⟨j, congrArg some (Subsingleton.elim (0 : Fin 1) b), ⟨0, Nat.succ_pos _⟩, pair_isHecke j, rfl⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
  before_trans _ _ _ _ _ h := h.elim
  before_total b j a a' := by
    rintro ⟨-, h, i, hi⟩ ⟨-, h', i', hi'⟩ hne
    exact absurd (hi.trans hi'.symm) hne

/-- The restriction to the locus where the two points differ. -/
def separate : one.{w} (.whole 1 true) ⟶ one (apart true) where
  index := 𝟙 _
  label _ _ _ i := i
  reflects _ _ _ _ _ _ := trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label b _ j := ⟨b, rfl, j, rfl, rfl⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
  before_trans _ _ _ _ _ h := h.elim
  before_total _ _ a a' _ _ h := absurd (Subsingleton.elim (α := Fin 1) a a') h

/-- Convolution restricted to the locus where the points differ is the exterior product. -/
theorem merge_comp_separate : merge.{w} ≫ separate = disjoint := by
  refine Hom.ext_of rfl (fun a b h h' i => ?_) fun b j a a' => ⟨?_, fun h => h.elim⟩
  · exact compLabel_eq merge separate (b := (0 : Fin 1)) rfl h' i
  · rintro ⟨h₁, h₂, ⟨c, hc, l, -, -, -, h⟩ | ⟨c, c', -, -, h⟩⟩
    · obtain ⟨-, c₁, hb₁, hc₁, i₁, hi₁⟩ := (meets_comp_iff merge separate).1 h₁
      obtain ⟨-, c₂, hb₂, hc₂, i₂, hi₂⟩ := (meets_comp_iff merge separate).1 h₂
      exact Nat.ne_of_lt h (congrArg Fin.val ((hi₁.trans hi₂.symm : a = a')))
    · exact h.elim

/-- The composite of convolution with the restriction is the exterior product. -/
theorem comp_merge_separate : merge.{w}.comp separate = disjoint :=
  merge_comp_separate

/-- The two inputs in the other order. -/
def swap : pair.{w} true true ⟶ pair.{w} true true where
  index := fun a => some (![(1 : Fin 2), 0] a)
  label a b _ _ := by
    match b with
    | ⟨0, _⟩ => exact (0 : Fin 1)
    | ⟨1, _⟩ => exact (0 : Fin 1)
  reflects a b _ i i' _ := by
    match a with
    | ⟨0, _⟩ => trivial
    | ⟨1, _⟩ => trivial
  isHecke_eq_false a b _ h := (Bool.false_ne_true ((h.symm).trans (pair_isHecke b))).elim
  exists_eq_label b _ j := by
    match b with
    | ⟨0, _⟩ => exact ⟨(1 : Fin 2), rfl, (0 : Fin 1), rfl, Subsingleton.elim (α := Fin 1) _ _⟩
    | ⟨1, _⟩ => exact ⟨(0 : Fin 2), rfl, (0 : Fin 1), rfl, Subsingleton.elim (α := Fin 1) _ _⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
  before_trans _ _ _ _ _ h := h.elim
  before_total b _ a a' := by
    rintro ⟨-, h, -⟩ ⟨-, h', -⟩ hne
    refine absurd ?_ hne
    have e := congrArg Fin.val (Option.some_injective _ (h.trans h'.symm))
    match a, a' with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact (Nat.one_ne_zero e).elim
    | ⟨1, _⟩, ⟨0, _⟩ => exact (Nat.zero_ne_one e).elim
    | ⟨1, _⟩, ⟨1, _⟩ => rfl

/-- In a composite with a convolution the inputs compare as the positions over which they lie:
after the exchange the second is before the first, and not the other way round. -/
theorem comp_swap_merge :
    (swap.{w}.comp merge).before (0 : Fin 1) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) ∧
      ¬ (swap.{w}.comp merge).before (0 : Fin 1) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) := by
  refine ⟨⟨?_, ?_, Or.inr ⟨(0 : Fin 2), (1 : Fin 2), rfl, rfl, Nat.one_pos⟩⟩, ?_⟩
  · exact (meets_comp_iff swap merge).2 ⟨rfl, (0 : Fin 2), rfl, rfl, (0 : Fin 1), trivial⟩
  · exact (meets_comp_iff swap merge).2 ⟨rfl, (1 : Fin 2), rfl, rfl, (0 : Fin 1), trivial⟩
  · rintro ⟨-, -, ⟨b, -, i, -, -, -, h⟩ | ⟨b, b', hb, hb', h⟩⟩
    · exact h.elim
    · obtain rfl : (1 : Fin 2) = b := Option.some_injective _ hb
      obtain rfl : (0 : Fin 2) = b' := Option.some_injective _ hb'
      exact Nat.not_lt_zero 1 h

/-- Two inputs can be convolved in either order: the second may come first. -/
theorem exists_second_first :
    ∃ f : Hom (pair.{w} true true) (one (.whole 1 true)),
      f.before (0 : Fin 1) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) :=
  ⟨swap.comp merge, comp_swap_merge.1⟩

/-- Over one intermediate position the inputs of a composite compare as at that position. -/
theorem comp_merge_id :
    (merge.{w}.comp (Hom.id _)).before (0 : Fin 1) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) ∧
      ¬ (merge.{w}.comp (Hom.id _)).before (0 : Fin 1) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) := by
  rw [Hom.comp_id]
  exact ⟨Nat.one_pos, Nat.not_lt_zero 1⟩

/-- The first input is before the second in a convolution, and not the other way round. -/
theorem merge_before :
    merge.{w}.before (0 : Fin 1) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) ∧
      ¬ merge.{w}.before (0 : Fin 1) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) :=
  ⟨(Nat.one_pos : 0 < 1), Nat.not_lt_zero 1⟩

/-- In one cluster the two inputs are ordered by every operation. -/
theorem one_cluster_ordered (f : Hom (pair.{w} true true) (one (.whole 1 true)))
    (hf : ∀ a, f.index a = some (0 : Fin 1)) :
    f.before (0 : Fin 1) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) ∨
      f.before (0 : Fin 1) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) :=
  f.before_total _ _ _ _ ⟨pair_isHecke _, hf _, ⟨0, Nat.succ_pos _⟩, trivial⟩
    ⟨pair_isHecke _, hf _, ⟨0, Nat.succ_pos _⟩, trivial⟩
    fun h => absurd (congrArg Fin.val h) Nat.zero_ne_one

/-- Points that must be disjoint cannot be sent to one cluster of a Hecke colour and back. -/
theorem not_apart_to_whole (f : Hom (one.{w} (apart true)) (one (.whole 1 true)))
    (hf : ∀ a, f.index a = some (0 : Fin 1)) : False := by
  have h := f.reflects (0 : Fin 1) (0 : Fin 1) (hf _) (0 : Fin 2) (1 : Fin 2) trivial
  exact absurd (congrArg Fin.val (h : (0 : Fin 2) = 1)) Nat.zero_ne_one

/-- A base input cannot be the only input of a Hecke output. -/
theorem not_base_to_hecke (f : Hom (one.{w} (.whole 0 false)) (one (.whole 0 true))) : False := by
  obtain ⟨a, _, _, ha, _⟩ := f.exists_eq_label (0 : Fin 1) rfl (0 : Fin 1)
  cases ha

/-- A base input acts on a Hecke input over the same point. -/
def act : pair.{w} false true ⟶ one (.whole 0 true) where
  index _ := some (0 : Fin 1)
  label _ _ _ _ := (0 : Fin 1)
  reflects a _ _ _ _ _ := by
    match a with
    | ⟨0, _⟩ => trivial
    | ⟨1, _⟩ => trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label b _ j := ⟨⟨1, Nat.one_lt_two⟩, congrArg some (Subsingleton.elim (0 : Fin 1) b),
    ⟨0, Nat.succ_pos _⟩, rfl, Subsingleton.elim (α := Fin 1) _ _⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
  before_trans _ _ _ _ _ h := h.elim
  before_total _ _ a a' h h' hne := by
    obtain ⟨h, -⟩ := h
    obtain ⟨h', -⟩ := h'
    match a, a' with
    | ⟨0, _⟩, _ => cases h
    | ⟨1, _⟩, ⟨0, _⟩ => cases h'
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hne

/-- The functor to pointed finite sets remembers the positions. -/
theorem toFinPtd_act : toFinPtd.{w}.map act = act.index := rfl

/-- Three single labels. -/
def triple : FactorisationOperad.{w} where
  index := FinPtd.of 3
  colour _ := .whole 0 true

/-- The colours after the first two of three inputs are convolved. -/
def convolved : FactorisationOperad.{w} where
  index := FinPtd.of 2
  colour := ![.whole 1 true, .whole 0 true]

/-- Both colours of the intermediate tuple have Hecke kind. -/
theorem convolved_isHecke (b : Fin convolved.{w}.index.card) :
    (convolved.{w}.colour b).isHecke = true := by
  match b with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- The first two of three inputs are convolved, the second of them first. -/
def first : triple.{w} ⟶ convolved where
  index := ![some (0 : Fin 2), some (0 : Fin 2), some (1 : Fin 2)]
  label a b h _ := ⟨if a.val = 1 then 1 else 0, by
    match a, b with
    | ⟨0, _⟩, _ => exact Nat.succ_pos _
    | ⟨1, _⟩, ⟨0, _⟩ => exact Nat.one_lt_two
    | ⟨1, _⟩, ⟨1, _⟩ =>
      exact absurd (congrArg Fin.val (Option.some_injective _ h)) Nat.zero_ne_one
    | ⟨2, _⟩, _ => exact Nat.succ_pos _⟩
  reflects _ _ _ _ _ _ := trivial
  isHecke_eq_false _ b _ h := absurd ((convolved_isHecke b).symm.trans h) (by decide)
  exists_eq_label b _ j := by
    match b, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact ⟨(0 : Fin 3), rfl, (0 : Fin 1), rfl, rfl⟩
    | ⟨0, _⟩, ⟨1, _⟩ => exact ⟨(1 : Fin 3), rfl, (0 : Fin 1), rfl, rfl⟩
    | ⟨1, _⟩, ⟨0, _⟩ => exact ⟨(2 : Fin 3), rfl, (0 : Fin 1), rfl, rfl⟩
  before b _ a a' := b.val = 0 ∧ a.val = 1 ∧ a'.val = 0
  before_congr _ _ _ _ := rfl
  meets_of_before b j a a' h := by
    match b, a, a', h with
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, _ =>
      exact ⟨⟨rfl, rfl, (0 : Fin 1), trivial⟩, rfl, rfl, (0 : Fin 1), trivial⟩
  acyclic a h := by
    have key : ∀ x y, Relation.TransGen (fun a a' : Fin triple.{w}.index.card =>
        ∃ (b : Fin convolved.{w}.index.card) (_ : (convolved.{w}.colour b).Label),
          b.val = 0 ∧ a.val = 1 ∧ a'.val = 0) x y → y.val < x.val := by
      intro x y h
      induction h with
      | single h => obtain ⟨_, _, _, h₁, h₂⟩ := h; omega
      | tail _ h ih => obtain ⟨_, _, _, h₁, h₂⟩ := h; omega
    exact lt_irrefl _ (key a a h)
  before_trans _ _ _ _ _ h h' := absurd (h.2.2.symm.trans h'.2.1) Nat.zero_ne_one
  before_total b j a a' h h' hne := by
    obtain ⟨-, ha, -⟩ := h
    obtain ⟨-, ha', -⟩ := h'
    obtain ⟨_ | _ | _ | a, la⟩ := a <;> obtain ⟨_ | _ | _ | a', la'⟩ := a' <;>
      first
      | exact absurd rfl hne
      | exact absurd la (Nat.not_lt.2 (Nat.le_add_left 3 _))
      | exact absurd la' (Nat.not_lt.2 (Nat.le_add_left 3 _))
      | (obtain rfl := Option.some_injective _ ha
         first
         | exact Or.inl ⟨rfl, rfl, rfl⟩
         | exact Or.inr ⟨rfl, rfl, rfl⟩
         | exact absurd (congrArg Fin.val (Option.some_injective _ ha')) Nat.zero_ne_one
         | exact absurd (congrArg Fin.val (Option.some_injective _ ha')) Nat.one_ne_zero)

/-- Then the last input is put before the two convolved ones. -/
def second : convolved.{w} ⟶ one (.whole 2 true) where
  index _ := some (0 : Fin 1)
  label b _ _ i := ⟨(i.val + 2 * b.val) % 3, Nat.mod_lt _ (Nat.succ_pos 2)⟩
  reflects b _ _ _ _ _ := by
    match b with
    | ⟨0, _⟩ => trivial
    | ⟨1, _⟩ => trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label c _ j := by
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) c 0
    match j with
    | ⟨0, _⟩ => exact ⟨(0 : Fin 2), rfl, (0 : Fin 2), rfl, rfl⟩
    | ⟨1, _⟩ => exact ⟨(0 : Fin 2), rfl, (1 : Fin 2), rfl, rfl⟩
    | ⟨2, _⟩ => exact ⟨(1 : Fin 2), rfl, (0 : Fin 1), rfl, rfl⟩
  before _ _ b b' := b.val = 1 ∧ b'.val = 0
  before_congr _ _ _ _ := rfl
  meets_of_before c j b b' _ := by
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) c 0
    exact ⟨⟨convolved_isHecke b, rfl, ⟨0, Nat.succ_pos _⟩, trivial⟩,
      convolved_isHecke b', rfl, ⟨0, Nat.succ_pos _⟩, trivial⟩
  acyclic a h := by
    have key : ∀ x y, Relation.TransGen (fun b b' : Fin convolved.{w}.index.card =>
        ∃ (_ : Fin 1) (_ : Fin 3), b.val = 1 ∧ b'.val = 0) x y → y.val < x.val := by
      intro x y h
      induction h with
      | single h => obtain ⟨_, _, h₁, h₂⟩ := h; omega
      | tail _ h ih => obtain ⟨_, _, h₁, h₂⟩ := h; omega
    exact lt_irrefl _ (key a a h)
  before_trans _ _ _ _ _ h h' := absurd (h.2.symm.trans h'.1) Nat.zero_ne_one
  before_total c j b b' _ _ hne := by
    match b, b' with
    | ⟨1, _⟩, ⟨0, _⟩ => exact Or.inl ⟨rfl, rfl⟩
    | ⟨0, _⟩, ⟨1, _⟩ => exact Or.inr ⟨rfl, rfl⟩
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hne
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hne

/-- In a composite of two steps the orders are substituted: the last input comes before the
second and the second before the first, and the first not before the second. -/
theorem comp_two_steps :
    (Hom.comp first.{w} second).before (0 : Fin 1) (0 : Fin 3) (1 : Fin 3) (0 : Fin 3) ∧
      (Hom.comp first.{w} second).before (0 : Fin 1) (0 : Fin 3) (2 : Fin 3) (1 : Fin 3) ∧
      ¬ (Hom.comp first.{w} second).before (0 : Fin 1) (0 : Fin 3) (0 : Fin 3) (1 : Fin 3) := by
  have hm : ∀ a, Meets (first.{w}.index ≫ second.index) (compLabel first second) (0 : Fin 1)
      (0 : Fin 3) a := fun a => by
    refine ⟨rfl, ?_, (0 : Fin 1), trivial⟩
    match a with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  refine ⟨⟨hm _, hm _,
      Or.inl ⟨(0 : Fin 2), rfl, (0 : Fin 2), rfl, rfl, trivial, rfl, rfl, rfl⟩⟩,
    ⟨hm _, hm _, Or.inr ⟨(1 : Fin 2), (0 : Fin 2), rfl, rfl, rfl, rfl⟩⟩, ?_⟩
  rintro ⟨-, -, ⟨b, _, _, -, -, -, h⟩ | ⟨b, b', hb, -, h⟩⟩
  · exact absurd h.2.1 Nat.zero_ne_one
  · obtain rfl := Option.some_injective _ hb
    exact absurd h.1 Nat.zero_ne_one

/-- A composite keeps the order of different intermediate positions. -/
theorem id_comp_merge_before :
    (Hom.comp (Hom.id _) merge.{w}).before (0 : Fin 1) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) :=
  (Hom.id_comp merge.{w}).symm ▸ merge_before.{w}.1

variable {X Y : FactorisationOperad.{w}}

/-! ### Colours and open loci -/

/-- Each colour is given by a surjection of its labels, whose fibres are the clusters. -/
theorem exists_surjection (c : FactorisationColour.{w}) :
    ∃ (m : ℕ) (φ : c.Label → Fin m), Function.Surjective φ ∧
      ∀ i j, c.cluster i j ↔ φ i = φ j := by
  classical
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient c.cluster)
  exact ⟨m, fun i => e (Quotient.mk c.cluster i), e.surjective.comp Quotient.mk_surjective,
    fun i j => by simp [Quotient.eq]⟩

/-- Two surjections give the same colour exactly when a bijection of their targets relates them. -/
theorem cluster_ker_eq_iff {n m m' : ℕ} (φ : Fin (n + 1) → Fin m) (φ' : Fin (n + 1) → Fin m')
    (hφ : Function.Surjective φ) (hφ' : Function.Surjective φ') (s : Bool) :
    (⟨n, Setoid.ker φ, s⟩ : FactorisationColour.{w}) = ⟨n, Setoid.ker φ', s⟩ ↔
      ∃ e : Fin m ≃ Fin m', ⇑e ∘ φ = φ' := by
  constructor
  · intro h
    injection h with _ hk _
    have hk' : ∀ i j, φ i = φ j ↔ φ' i = φ' j := fun i j => Setoid.ext_iff.1 hk i j
    refine ⟨Equiv.ofBijective (fun x => φ' (hφ x).choose) ⟨fun x y hxy => ?_, fun z => ?_⟩, ?_⟩
    · rw [← (hφ x).choose_spec, ← (hφ y).choose_spec]
      exact (hk' _ _).2 hxy
    · obtain ⟨i, rfl⟩ := hφ' z
      exact ⟨φ i, (hk' _ _).1 (hφ (φ i)).choose_spec⟩
    · funext i
      exact (hk' _ _).1 (hφ (φ i)).choose_spec
  · rintro ⟨e, rfl⟩
    congr 1
    exact Setoid.ext fun i j => by simp [Setoid.ker_def]

/-- The locus of a surjection maps to that of another along `l` exactly when clusters are
reflected; then, for a surjective `l` of labels of Hecke kind, there is one restriction map. -/
theorem restriction_iff (c c' : FactorisationColour.{w}) (hc : c.isHecke = true)
    (hc' : c'.isHecke = true) (l : c.Label → c'.Label) :
    (∃! f : one c ⟶ one c', f.index = 𝟙 _ ∧ ∀ a b h i, f.label a b h i = l i) ↔
      Function.Surjective l ∧ ∀ i i', c'.cluster (l i) (l i') → c.cluster i i' := by
  constructor
  · rintro ⟨f, ⟨hi, hl⟩, -⟩
    have h0 : f.index (0 : Fin 1) = some (0 : Fin 1) := by rw [hi]; rfl
    refine ⟨fun j => ?_, fun i i' h => f.reflects (0 : Fin 1) (0 : Fin 1) h0 i i' ?_⟩
    · obtain ⟨a, h, i, -, e⟩ := f.exists_eq_label (0 : Fin 1) hc' j
      exact ⟨i, (hl a _ h i).symm.trans e⟩
    · exact (hl _ _ h0 i).symm ▸ (hl _ _ h0 i').symm ▸ h
  · rintro ⟨hs, hr⟩
    let f : one c ⟶ one c' :=
      { index := 𝟙 _
        label := fun _ _ _ i => l i
        reflects := fun _ _ _ i i' => hr i i'
        isHecke_eq_false := fun _ _ _ h => absurd (hc'.symm.trans h) (by decide)
        exists_eq_label := fun b _ j => ⟨b, rfl, (hs j).choose, hc, (hs j).choose_spec⟩
        before := fun _ _ _ _ => False
        before_congr := fun _ _ _ _ => rfl
        meets_of_before := fun _ _ _ _ h => h.elim
        acyclic := fun _ h => (Relation.TransGen.head'_iff.1 h).elim fun _ hs =>
          hs.1.elim fun _ ⟨_, h⟩ => h
        before_trans := fun _ _ _ _ _ h => h.elim
        before_total := fun _ _ a a' _ _ h => absurd (Subsingleton.elim (α := Fin 1) a a') h }
    refine ⟨f, ⟨rfl, fun _ _ _ _ => rfl⟩, fun g hg => Hom.ext_of hg.1
      (fun a b h _ i => hg.2 a b h i) fun b j a a' => ⟨fun h => ?_, fun h => h.elim⟩⟩
    obtain rfl : a = a' := Subsingleton.elim (α := Fin 1) a a'
    exact g.before_irrefl b j a h

/-- There is no restriction of one point to two. -/
theorem not_whole_zero_to_one (f : Hom (one.{w} (.whole 0 true)) (one (.whole 1 true))) :
    False := by
  obtain ⟨a, h, i, -, e⟩ := f.exists_eq_label (0 : Fin 1) rfl (0 : Fin 2)
  obtain ⟨a', h', i', -, e'⟩ := f.exists_eq_label (0 : Fin 1) rfl (1 : Fin 2)
  obtain rfl : a = a' := Subsingleton.elim (α := Fin 1) a a'
  obtain rfl : i = i' := Subsingleton.elim (α := Fin 1) i i'
  exact absurd (congrArg Fin.val (e.symm.trans e' : (0 : Fin 2) = 1)) Nat.zero_ne_one

/-! ### Orders -/

/-- The map that a strict linear order of all the positions induces. -/
def ofOrder (index : X.index ⟶ Y.index)
    (label : ∀ a b, index a = some b → (X.colour a).Label → (Y.colour b).Label)
    (hr : ∀ a b h i i', (Y.colour b).cluster (label a b h i) (label a b h i') →
      (X.colour a).cluster i i')
    (hk : ∀ a b, index a = some b → (Y.colour b).isHecke = false →
      (X.colour a).isHecke = false)
    (he : ∀ b, (Y.colour b).isHecke = true → ∀ j, ∃ a h i,
      (X.colour a).isHecke = true ∧ label a b h i = j)
    (r : Fin X.index.card → Fin X.index.card → Prop)
    (hirr : ∀ a, ¬ r a a) (htr : ∀ {a b c}, r a b → r b c → r a c)
    (htot : ∀ a b, a ≠ b → r a b ∨ r b a) : X ⟶ Y where
  index := index
  label := label
  reflects := hr
  isHecke_eq_false := hk
  exists_eq_label := he
  before b j a a' := Meets index label b j a ∧ Meets index label b j a' ∧ r a a'
  before_congr b j j' h := by
    have key : ∀ k k', (Y.colour b).cluster k k' → ∀ a, Meets index label b k a →
        Meets index label b k' a :=
      fun k k' hkk a ⟨ha, h, i, hi⟩ => ⟨ha, h, i, (Y.colour b).cluster.trans hi hkk⟩
    funext a a'
    exact propext ⟨fun ⟨p, q, e⟩ => ⟨key j j' h a p, key j j' h a' q, e⟩,
      fun ⟨p, q, e⟩ => ⟨key j' j ((Y.colour b).cluster.symm h) a p,
        key j' j ((Y.colour b).cluster.symm h) a' q, e⟩⟩
  meets_of_before _ _ _ _ h := ⟨h.1, h.2.1⟩
  acyclic a h := by
    have key : ∀ x y, Relation.TransGen (fun a a' => ∃ b j, Meets index label b j a ∧
        Meets index label b j a' ∧ r a a') x y → r x y := by
      intro x y h
      induction h with
      | single h => obtain ⟨_, _, _, _, h⟩ := h; exact h
      | tail _ h ih => obtain ⟨_, _, _, _, h⟩ := h; exact htr ih h
    exact hirr a (key a a h)
  before_trans _ _ _ _ _ h h' := ⟨h.1, h'.2.1, htr h.2.2 h'.2.2⟩
  before_total _ _ a a' h h' hne := (htot a a' hne).imp (fun e => ⟨h, h', e⟩) fun e => ⟨h', h, e⟩

/-- The orders of a map come from one linear order of all the inputs. -/
theorem exists_linear_extension (f : X ⟶ Y) :
    ∃ r : Fin X.index.card → Fin X.index.card → Prop, IsStrictTotalOrder _ r ∧
      ∀ b j a a', f.before b j a a' ↔
        Meets f.index f.label b j a ∧ Meets f.index f.label b j a' ∧ r a a' := by
  have : IsPartialOrder (Fin X.index.card) (Relation.ReflTransGen f.Precedes) :=
    { refl := fun _ => .refl
      trans := fun _ _ _ => Relation.ReflTransGen.trans
      antisymm := fun a b h h' => by
        rcases Relation.reflTransGen_iff_eq_or_transGen.1 h with rfl | h₁
        · rfl
        · exact absurd (h₁.trans_left h') (f.acyclic a) }
  obtain ⟨s, hs, hle⟩ := extend_partialOrder (Relation.ReflTransGen f.Precedes)
  refine ⟨fun a b => s a b ∧ a ≠ b,
    { trichotomous := fun a b h h' => ?_
      irrefl := fun a h => h.2 rfl
      trans := fun a b c h h' => ⟨_root_.trans_of s h.1 h'.1, fun e => ?_⟩ }, fun b j a a' => ?_⟩
  · by_contra hne
    rcases total_of s a b with hab | hab
    · exact h ⟨hab, hne⟩
    · exact h' ⟨hab, Ne.symm hne⟩
  · subst e; exact h.2 (antisymm_of s h.1 h'.1)
  · constructor
    · intro h
      refine ⟨(f.meets_of_before b j a a' h).1, (f.meets_of_before b j a a' h).2,
        hle _ _ (.single ⟨b, j, h⟩), fun e => ?_⟩
      subst e
      exact f.before_irrefl b j a h
    · rintro ⟨h, h', hs', hne⟩
      refine (f.before_total b j a a' h h' hne).resolve_right fun e => hne ?_
      exact antisymm_of s hs' (hle _ _ (.single ⟨b, j, e⟩))

/-- An operation to one colour sends every input to it, with labels `l` and the order `r`. -/
def HasLabelsAndOrder {c : FactorisationColour.{w}}
    (f : X ⟶ one c) (l : ∀ a, (X.colour a).Label → c.Label)
    (r : Fin X.index.card → Fin X.index.card → Prop) : Prop :=
  (∀ a, f.index a = some (0 : Fin 1)) ∧ (∀ a b h i, f.label a b h i = l a i) ∧
    ∀ b j a a', f.before b j a a' ↔ r a a'

/-- Where the output has one cluster and all inputs go to it and are of Hecke kind, the operations
with given labels are the linear orders of the inputs: each strict total order is that of exactly
one map, as for the convolution of a surjection of the labels in some order. -/
theorem existsUnique_of_order (c : FactorisationColour.{w}) (hc : c.isHecke = true)
    (hw : ∀ i j, c.cluster i j) (hX : ∀ a, (X.colour a).isHecke = true)
    (l : ∀ a, (X.colour a).Label → c.Label)
    (hl : ∀ j, ∃ a i, l a i = j) (hlw : ∀ a i i', (X.colour a).cluster i i')
    (r : Fin X.index.card → Fin X.index.card → Prop) (hr : IsStrictTotalOrder _ r) :
    ∃! f : X ⟶ one c, HasLabelsAndOrder f l r := by
  have hm : ∀ (b : Fin 1) j a,
      Meets (Y := one c) (fun _ => some (0 : Fin 1)) (fun a _ _ => l a) b j a :=
    fun b _ a => ⟨hX a, congrArg some (Subsingleton.elim (0 : Fin 1) b), ⟨0, Nat.succ_pos _⟩,
      hw _ _⟩
  let f : X ⟶ one c := ofOrder (fun _ => some (0 : Fin 1)) (fun a _ _ => l a)
    (fun a _ _ i i' _ => hlw a i i') (fun _ _ _ h => absurd (hc.symm.trans h) (by decide))
    (fun b _ j => ⟨(hl j).choose, congrArg some (Subsingleton.elim (0 : Fin 1) b),
      (hl j).choose_spec.choose, hX _, (hl j).choose_spec.choose_spec⟩)
    r (irrefl_of r) (fun h h' => _root_.trans_of r h h')
    (fun a b h => by
      by_contra hcon
      rw [not_or] at hcon
      exact h (hr.trichotomous a b hcon.1 hcon.2))
  refine ⟨f, ⟨fun _ => rfl, fun _ _ _ _ => rfl,
    fun b j a a' => ⟨fun h => h.2.2, fun h => ⟨hm b j a, hm b j a', h⟩⟩⟩, fun g hg => ?_⟩
  exact Hom.ext_of (funext fun a => hg.1 a) (fun a b h _ i => hg.2.1 a b h i)
    fun b j a a' => (hg.2.2 b j a a').trans
      ⟨fun h => ⟨hm b j a, hm b j a', h⟩, fun h => h.2.2⟩

/-- The tuple of `n` single labels of Hecke kind. -/
def singles (n : ℕ) : FactorisationOperad.{w} where
  index := FinPtd.of n
  colour _ := .whole 0 true

/-- Convolution in a given order: single Hecke inputs whose labels fill one cluster have, for each
linear order, exactly one operation with these labels and this order. -/
theorem existsUnique_convolution {n m : ℕ} (l : Fin n → Fin (m + 1)) (hl : Function.Surjective l)
    (r : Fin n → Fin n → Prop) (hr : IsStrictTotalOrder (Fin n) r) :
    ∃! f : singles.{w} n ⟶ one (.whole m true), (∀ a, f.index a = some (0 : Fin 1)) ∧
      (∀ a b h i, f.label a b h i = l a) ∧ ∀ b j a a', f.before b j a a' ↔ r a a' :=
  existsUnique_of_order (X := singles.{w} n) (.whole m true) rfl (fun _ _ => trivial) (fun _ => rfl)
    (fun a _ => l a) (fun j => ⟨(hl j).choose, ⟨0, Nat.succ_pos _⟩, (hl j).choose_spec⟩)
    (fun _ _ _ => trivial) r hr

/-- A tuple of three colours lies over three positions. -/
theorem toFinPtd_singles_three : (toFinPtd.{w}.obj (singles 3)).card = 3 := rfl

/-- Single labels compose as in the associative operad: lexicographically. -/
theorem comp_before_lex {l m n : ℕ} (f : singles.{w} l ⟶ singles m) (g : singles m ⟶ singles n)
    (c : Fin n) (a a' : Fin l) :
    (f.comp g).before c (0 : Fin 1) a a' ↔ ∃ b b', f.index a = some b ∧ f.index a' = some b' ∧
      g.index b = some c ∧ g.index b' = some c ∧
        (g.before c (0 : Fin 1) b b' ∨ b = b' ∧ f.before b (0 : Fin 1) a a') := by
  constructor
  · rintro ⟨⟨-, hc, -⟩, ⟨-, hc', -⟩, h⟩
    obtain ⟨b, hb, hbc⟩ := exists_of_comp_eq_some hc
    obtain ⟨b', hb', hbc'⟩ := exists_of_comp_eq_some hc'
    refine ⟨b, b', hb, hb', hbc, hbc', ?_⟩
    rcases h with ⟨x, -, i, hx, hx', -, h⟩ | ⟨x, x', hx, hx', h⟩
    · obtain rfl := Option.some_injective _ (hb.symm.trans hx)
      obtain rfl := Option.some_injective _ (hb'.symm.trans hx')
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact Or.inr ⟨rfl, h⟩
    · obtain rfl := Option.some_injective _ (hb.symm.trans hx)
      obtain rfl := Option.some_injective _ (hb'.symm.trans hx')
      exact Or.inl h
  · rintro ⟨b, b', hb, hb', hbc, hbc', h⟩
    refine ⟨⟨rfl, comp_eq_some hb hbc, (0 : Fin 1), trivial⟩,
      ⟨rfl, comp_eq_some hb' hbc', (0 : Fin 1), trivial⟩, ?_⟩
    rcases h with h | ⟨rfl, h⟩
    · exact Or.inr ⟨b, b', hb, hb', h⟩
    · exact Or.inl ⟨b, hbc, (0 : Fin 1), hb, hb', trivial, h⟩

/-- A composite sends a label where the second map sends its image under the first. -/
theorem comp_label {Z : FactorisationOperad.{w}} (f : Hom X Y) (g : Hom Y Z)
    {a : Fin X.index.card} {b : Fin Y.index.card} {c : Fin Z.index.card}
    (hb : f.index a = some b) (hc : g.index b = some c) (h : (f.comp g).index a = some c)
    (i : (X.colour a).Label) :
    (f.comp g).label a c h i = g.label b c hc (f.label a b hb i) :=
  Hom.comp_label f g hb hc i

/-- The maps of `Assoc^⊗` in which no fibre is empty. -/
abbrev AssocHom (m n : ℕ) : Type := {f : Ass.Hom m n // ∀ b, f.fibre b ≠ []}

/-- Between tuples of single labels of Hecke kind the maps are those of `Assoc^⊗` in which no fibre
is empty: the inputs over an output are ordered as in the fibre, and composites are the same. -/
theorem exists_equiv_assoc :
    ∃ e : ∀ m n : ℕ, AssocHom m n ≃ Hom (singles.{w} m) (singles n),
      (∀ m n f a, (e m n f).index a = f.1.toFinPointed.hom.toFun (some a)) ∧
        (∀ m n f b j a a', (e m n f).before b j a a' ↔ [a, a'].Sublist (f.1.fibre b)) ∧
          ∀ l m n (f : AssocHom l m) (g : AssocHom m n) h,
            e l n ⟨Assoc.category.comp f.1 g.1, h⟩ = (e l m f).comp (e m n g) :=
  ⟨fun _ _ => .ofBijective (fun f => ofAssoc f.1 f.2)
      ⟨fun _ _ h => Subtype.ext (ofAssoc_injective h),
        fun f => (exists_ofAssoc_eq f).elim fun g ⟨hg, h⟩ => ⟨⟨g, hg⟩, h⟩⟩,
    fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => Iff.rfl, fun _ _ _ f g h => ofAssoc_comp f.2 g.2 h⟩

/-- Two inputs that share two clusters cannot be ordered one way at one and the other way at the
other. -/
theorem not_opposite_orders
    (f : (⟨FinPtd.of 2, fun _ => apart true⟩ : FactorisationOperad.{w}) ⟶ one (apart true))
    (h : f.before (0 : Fin 1) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2))
    (h' : f.before (0 : Fin 1) (1 : Fin 2) (1 : Fin 2) (0 : Fin 2)) : False :=
  f.acyclic (0 : Fin 2) ((Relation.TransGen.single ⟨_, _, h⟩).tail ⟨_, _, h'⟩)

/-- Only inputs of Hecke kind that go to the cluster are ordered. -/
theorem isHecke_of_before (f : X ⟶ Y) {b : Fin Y.index.card} {j : (Y.colour b).Label}
    {a a' : Fin X.index.card} (h : f.before b j a a') :
    (X.colour a).isHecke = true ∧ (X.colour a').isHecke = true :=
  ⟨(f.meets_of_before b j a a' h).1.1, (f.meets_of_before b j a a' h).2.1⟩

/-! ### The category of operators -/

/-- Every tuple of colours is an object. -/
theorem exists_tuple (n : ℕ) (v : Fin n → FactorisationColour.{w}) :
    ∃ (W : FactorisationOperad.{w}) (h : W.index.card = n),
      ∀ a, W.colour a = v (Fin.cast h a) :=
  ⟨⟨FinPtd.of n, v⟩, rfl, fun _ => rfl⟩

/-- The inert map to the colour at a position. -/
def inert (Y : FactorisationOperad.{w}) (b : Fin Y.index.card) : Y ⟶ one (Y.colour b) where
  index a := if a = b then some (0 : Fin 1) else none
  label a _ h i := Fin.cast (by
    have : a = b := by
      by_contra hne
      simp [hne] at h
    rw [this]
    rfl) i
  reflects a z h i i' hi := by
    obtain rfl : a = b := by
      by_contra hne
      simp [hne] at h
    exact hi
  isHecke_eq_false a z h hk := by
    obtain rfl : a = b := by
      by_contra hne
      simp [hne] at h
    exact hk
  exists_eq_label z hk j := ⟨b, by
    rw [if_pos rfl]
    exact congrArg some (Subsingleton.elim (α := Fin 1) 0 z), j, hk, rfl⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
  before_trans _ _ _ _ _ h := h.elim
  before_total _ _ a a' h h' hne := by
    obtain ⟨-, h, -⟩ := h
    obtain ⟨-, h', -⟩ := h'
    by_cases e : a = b <;> by_cases e' : a' = b <;> simp_all

lemma inert_index_eq_some {Y : FactorisationOperad.{w}} {b a : Fin Y.index.card} {z : Fin 1} :
    (inert Y b).index a = some z ↔ a = b := by
  by_cases h : a = b
  · exact iff_of_true ((if_pos h).trans (congrArg some (Subsingleton.elim (α := Fin 1) 0 z))) h
  · exact iff_of_false (fun e => absurd e (by simp [inert, h])) h

lemma comp_inert_label (f : X ⟶ Y) (b : Fin Y.index.card) (a : Fin X.index.card) (z : Fin 1)
    (h : (f ≫ inert Y b).index a = some z) (hb : f.index a = some b) (i : (X.colour a).Label) :
    (f ≫ inert Y b).label a z h i = f.label a b hb i := by
  refine (compLabel_eq f (inert Y b) hb (inert_index_eq_some.2 rfl) i).trans ?_
  rfl

lemma comp_inert_before (f : X ⟶ Y) (b : Fin Y.index.card) (j : (Y.colour b).Label)
    (a a' : Fin X.index.card) :
    (f ≫ inert Y b).before (0 : Fin 1) j a a' ↔ f.before b j a a' := by
  constructor
  · rintro ⟨-, -, ⟨x, hx, i, -, -, hi, h⟩ | ⟨x, x', -, -, h⟩⟩
    · obtain rfl : x = b := inert_index_eq_some.1 hx
      exact f.before_congr x i j hi ▸ h
    · exact h.elim
  · intro h
    obtain ⟨⟨ha, hab, i, hi⟩, ⟨ha', hab', i', hi'⟩⟩ := f.meets_of_before b j a a' h
    refine ⟨?_, ?_, Or.inl ⟨b, inert_index_eq_some.2 rfl, j, hab, hab', ?_, h⟩⟩
    · exact (meets_comp_iff f (inert Y b)).2 ⟨ha, b, hab, inert_index_eq_some.2 rfl, i, hi⟩
    · exact (meets_comp_iff f (inert Y b)).2 ⟨ha', b, hab', inert_index_eq_some.2 rfl, i', hi'⟩
    · exact (Y.colour b).cluster.refl j

/-- A map is the same as its map of positions and its composites with the inert maps: maps over
given positions into a tuple are the families of maps to its colours. -/
theorem existsUnique_components (X Y : FactorisationOperad.{w}) (α : X.index ⟶ Y.index)
    (g : ∀ b, X ⟶ one (Y.colour b)) (hg : ∀ b, (g b).index = α ≫ (inert Y b).index) :
    ∃! f : X ⟶ Y, f.index = α ∧ ∀ b, f ≫ inert Y b = g b := by
  have hgi : ∀ {a b}, α a = some b → (g b).index a = some (0 : Fin 1) := fun {a b} h => by
    rw [hg]; exact comp_eq_some h (inert_index_eq_some.2 rfl)
  have hαi : ∀ {a b z}, (g b).index a = some z → α a = some b := fun {a b z} h => by
    rw [hg] at h
    obtain ⟨x, hx, hxb⟩ := exists_of_comp_eq_some h
    rwa [inert_index_eq_some.1 hxb] at hx
  let l : ∀ a b, α a = some b → (X.colour a).Label → (Y.colour b).Label :=
    fun a b h => (g b).label a (0 : Fin 1) (hgi h)
  have hm : ∀ {b j a}, Meets α l b j a ↔ Meets (g b).index (g b).label (0 : Fin 1) j a :=
    fun {b j a} => ⟨fun ⟨ha, h, i, hi⟩ => ⟨ha, hgi h, i, hi⟩,
      fun ⟨ha, h, i, hi⟩ => ⟨ha, hαi h, i, hi⟩⟩
  let f : X ⟶ Y :=
    { index := α
      label := l
      reflects := fun a b h => (g b).reflects a (0 : Fin 1) (hgi h)
      isHecke_eq_false := fun a b h => (g b).isHecke_eq_false a (0 : Fin 1) (hgi h)
      exists_eq_label := fun b hk j =>
        let ⟨a, h, i, ha, e⟩ := (g b).exists_eq_label (0 : Fin 1) hk j
        ⟨a, hαi h, i, ha, e⟩
      before := fun b j => (g b).before (0 : Fin 1) j
      before_congr := fun b => (g b).before_congr (0 : Fin 1)
      meets_of_before := fun b j a a' h =>
        ⟨hm.2 ((g b).meets_of_before _ j a a' h).1, hm.2 ((g b).meets_of_before _ j a a' h).2⟩
      acyclic := fun a h => by
        have key : ∀ x y, Relation.TransGen
            (fun a a' => ∃ b, ∃ j : (Y.colour b).Label, (g b).before (0 : Fin 1) j a a') x y →
            ∃ b, α x = some b ∧ α y = some b ∧ Relation.TransGen (g b).Precedes x y := by
          intro x y h
          induction h with
          | single h =>
            obtain ⟨b, j, h⟩ := h
            exact ⟨b, (hm.2 ((g b).meets_of_before _ j _ _ h).1).2.1,
              (hm.2 ((g b).meets_of_before _ j _ _ h).2).2.1, .single ⟨(0 : Fin 1), j, h⟩⟩
          | tail _ h ih =>
            obtain ⟨b, hx, hy, hp⟩ := ih
            obtain ⟨b', j, h⟩ := h
            obtain rfl : b = b' := Option.some_injective _
              (hy.symm.trans (hm.2 ((g b').meets_of_before _ j _ _ h).1).2.1)
            exact ⟨b, hx, (hm.2 ((g b).meets_of_before _ j _ _ h).2).2.1,
              hp.tail ⟨(0 : Fin 1), j, h⟩⟩
        obtain ⟨b, -, -, hp⟩ := key a a h
        exact (g b).acyclic a hp
      before_trans := fun b => (g b).before_trans (0 : Fin 1)
      before_total := fun b j a a' h h' => (g b).before_total _ j a a' (hm.1 h) (hm.1 h') }
  refine ⟨f, ⟨rfl, fun b => Hom.ext_of (hg b).symm (fun a z h h' i => ?_) fun z j a a' => ?_⟩,
    fun f' hf => Hom.ext_of hf.1 (fun a b h h' i => ?_) fun b j a a' => ?_⟩
  · obtain rfl : z = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact comp_inert_label f b a _ h (hαi h') i
  · obtain rfl : z = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact comp_inert_before f b j a a'
  · show f'.label a b h i = (g b).label a (0 : Fin 1) (hgi h') i
    have key : ∀ (φ : X ⟶ one (Y.colour b)) (p : φ.index a = some (0 : Fin 1))
        (ψ : X ⟶ one (Y.colour b)) (q : ψ.index a = some (0 : Fin 1)), φ = ψ →
        φ.label a (0 : Fin 1) p i = ψ.label a (0 : Fin 1) q i := by
      rintro φ p ψ q rfl; rfl
    exact (comp_inert_label f' b a _ (comp_eq_some h (inert_index_eq_some.2 rfl)) h i).symm.trans
      (key _ _ _ _ (hf.2 b))
  · rw [← comp_inert_before f' b j a a', hf.2 b]

/-- Maps out of a tuple over an inert map are the maps out of the colour at that position: a fibre
over `n` positions is the product of `n` fibres over one position. -/
theorem existsUnique_factor_inert (X : FactorisationOperad.{w}) (b : Fin X.index.card)
    (c : FactorisationColour.{w}) (g : X ⟶ one c) (hg : g.index = (inert X b).index) :
    ∃! h : one (X.colour b) ⟶ one c, h.index = 𝟙 _ ∧ inert X b ≫ h = g := by
  have hb : g.index b = some (0 : Fin 1) := by rw [hg]; exact inert_index_eq_some.2 rfl
  have hab : ∀ {a z}, g.index a = some z → a = b := fun {a z} h =>
    inert_index_eq_some.1 (by rwa [hg] at h)
  let h : one (X.colour b) ⟶ one c :=
    { index := 𝟙 _
      label := fun _ z _ => g.label b z
        ((congrArg some (Subsingleton.elim (α := Fin 1) z 0)) ▸ hb)
      reflects := fun _ z _ i i' => g.reflects b z _ i i'
      isHecke_eq_false := fun _ z _ => g.isHecke_eq_false b z
        ((congrArg some (Subsingleton.elim (α := Fin 1) z 0)) ▸ hb)
      exists_eq_label := fun z hk j => by
        obtain ⟨a, h, i, ha, e⟩ := g.exists_eq_label z hk j
        obtain rfl := hab h
        exact ⟨z, rfl, i, ha, e⟩
      before := fun _ _ _ _ => False
      before_congr := fun _ _ _ _ => rfl
      meets_of_before := fun _ _ _ _ h => h.elim
      acyclic := fun _ h => (Relation.TransGen.head'_iff.1 h).elim fun _ hs =>
        hs.1.elim fun _ ⟨_, h⟩ => h
      before_trans := fun _ _ _ _ _ h => h.elim
      before_total := fun _ _ a a' _ _ h => absurd (Subsingleton.elim (α := Fin 1) a a') h }
  have hnone : ∀ z j a a', ¬ g.before z j a a' := fun z j a a' e => by
    obtain ⟨⟨-, p, -⟩, ⟨-, q, -⟩⟩ := g.meets_of_before z j a a' e
    obtain rfl := hab p
    obtain rfl := hab q
    exact g.before_irrefl z j _ e
  refine ⟨h, ⟨rfl, Hom.ext_of ((Category.comp_id _).trans hg.symm) (fun a z p q i => ?_)
    fun z j a a' => ⟨?_, fun e => absurd e (hnone z j a a')⟩⟩, fun k hk => ?_⟩
  · obtain rfl := hab q
    exact compLabel_eq (inert X a) h (inert_index_eq_some.2 rfl : _ = some (0 : Fin 1))
      (congrArg some (Subsingleton.elim (α := Fin 1) 0 z)) i
  · rintro ⟨-, -, ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩⟩ <;> exact e.elim
  · obtain ⟨hki, hkg⟩ := hk
    subst hkg
    refine Hom.ext_of hki (fun y z p q i => ?_) fun z j y y' => ⟨fun e => ?_, fun e => e.elim⟩
    · obtain rfl : y = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact (compLabel_eq (inert X b) k (inert_index_eq_some.2 rfl : _ = some (0 : Fin 1)) p i).symm
    · obtain rfl : y = y' := Subsingleton.elim (α := Fin 1) _ _
      exact (k.before_irrefl z j y e).elim

/-- The maps of tuples of colours and their composites are those of the category of operators of a
coloured operad: a map of positions with one operation over each position of the target. -/
theorem exists_coloredOperad :
    ∃ (O : ColoredOperad.{w, 0}) (c : FactorisationColour.{w} ≃ O.Color)
      (e : ∀ X Y : FactorisationOperad.{w}, Hom X Y ≃
        ((⟨X.index.card, c ∘ X.colour⟩ : ColoredOperad.Tensor O) ⟶ ⟨Y.index.card, c ∘ Y.colour⟩)),
      (∀ X Y f, (e X Y f).base = FinPointed.ofPartial f.index) ∧
        ∀ X Y Z f g, e X Z (f.comp g) = e X Y f ≫ e Y Z g :=
  ⟨colouredOperad, .refl _, fun _ _ => homEquiv, fun _ _ _ => rfl, fun _ _ _ => homEquiv_comp⟩

/-- The functor to pointed finite sets is the projection of the category of operators of a coloured
operad: a tuple lies over its colours, whatever labels and clusters they have. -/
theorem exists_comp_forget_eq :
    ∃ (O : ColoredOperad.{w, 0}) (c : FactorisationColour.{w} ≃ O.Color)
      (F : FactorisationOperad.{w} ⥤ ColoredOperad.Tensor O), F.IsEquivalence ∧
        (∀ X, F.obj X = ⟨X.index.card, c ∘ X.colour⟩) ∧
          F ⋙ ColoredOperad.Tensor.forget = toFinPtd ⋙ FinPtd.toFinPointed := by
  let F : FactorisationOperad.{w} ⥤ ColoredOperad.Tensor colouredOperad.{w} :=
    { obj := tensor
      map := fun f => homEquiv f
      map_id := fun X => by
        obtain ⟨g, hg⟩ := (homEquiv (X := X) (Y := X)).surjective (𝟙 (tensor X))
        have h := homEquiv_comp (Hom.id X) g
        rw [Hom.id_comp, hg, Category.comp_id] at h
        exact h.symm
      map_comp := homEquiv_comp }
  have : F.Full := ⟨fun f => homEquiv.surjective f⟩
  have : F.Faithful := ⟨fun h => homEquiv.injective h⟩
  have : F.EssSurj := ⟨fun X => ⟨⟨FinPtd.of X.len, X.color⟩, ⟨Iso.refl _⟩⟩⟩
  exact ⟨_, .refl _, F, {}, fun _ => rfl, rfl⟩

/-- The functor to pointed finite sets forgets the orders, so it is not faithful. -/
theorem not_faithful : ¬ (toFinPtd.{w}).Faithful := by
  intro hF
  obtain ⟨f, ⟨hf, -, hf'⟩, -⟩ := existsUnique_of_order (X := singles.{w} 2)
    (.whole 0 true) rfl (fun _ _ => trivial) (fun _ => rfl) (fun _ i => i)
    (fun j => ⟨(0 : Fin 2), j, rfl⟩) (fun _ _ _ => trivial) (· < ·) inferInstance
  obtain ⟨g, ⟨hg, -, hg'⟩, -⟩ := existsUnique_of_order (X := singles.{w} 2)
    (.whole 0 true) rfl (fun _ _ => trivial) (fun _ => rfl) (fun _ i => i)
    (fun j => ⟨(0 : Fin 2), j, rfl⟩) (fun _ _ _ => trivial) (· > ·) inferInstance
  have e : f = g := hF.map_injective (funext fun a => (hf a).trans (hg a).symm)
  subst e
  exact absurd ((hg' (0 : Fin 1) (0 : Fin 1) _ _).1
    ((hf' _ _ (0 : Fin 2) (1 : Fin 2)).2 Nat.one_pos)) (Nat.not_lt_zero 1)

/-- The exterior product is the only operation of two labels into two clusters. -/
theorem eq_disjoint (f : pair.{w} true true ⟶ one (apart true))
    (hi : ∀ a, f.index a = some (0 : Fin 1)) (hl : ∀ a b h i, f.label a b h i = a) :
    f = disjoint := by
  refine Hom.ext_of (funext hi) (fun a b h _ i => hl a b h i) fun b j a a' =>
    ⟨fun h => ?_, fun h => h.elim⟩
  obtain ⟨⟨-, p, i, hp⟩, ⟨-, q, i', hq⟩⟩ := f.meets_of_before b j a a' h
  rw [hl] at hp hq
  obtain rfl : a = a' := hp.trans hq.symm
  exact f.before_irrefl b j a h

/-- A position of Hecke kind never restricts to one of base kind: a map to base colours forgets
it, whatever its labels are. -/
theorem index_eq_none_of_hecke_to_base {X Y : FactorisationOperad.{w}}
    (hY : ∀ b, (Y.colour b).isHecke = false) (f : X ⟶ Y) {a : Fin X.index.card}
    (ha : (X.colour a).isHecke = true) : f.index a = none :=
  LanglandsTheory.FactorisationOperad.index_eq_none_of_hecke hY f ha

/-- At an output of base kind no inputs are ordered. -/
theorem not_before_at_base {X Y : FactorisationOperad.{w}} (f : X ⟶ Y) {b : Fin Y.index.card}
    (hb : (Y.colour b).isHecke = false) (j : (Y.colour b).Label) (a a' : Fin X.index.card) :
    ¬ f.before b j a a' :=
  LanglandsTheory.FactorisationOperad.not_before_of_base f hb j a a'

/-- There is no operation without inputs into a colour of Hecke kind: convolution has no unit
among the operations. -/
theorem isEmpty_from_empty {X Y : FactorisationOperad.{w}} (hX : X.index.card = 0)
    (hY : ∃ b, (Y.colour b).isHecke = true) : IsEmpty (Hom X Y) :=
  LanglandsTheory.FactorisationOperad.isEmpty_hom_of_card_eq_zero hX hY

/-- A base input may lie over a Hecke output: sheaves on tuples act on those on Hecke spaces. -/
theorem exists_base_over_hecke :
    ∃ f : Hom (pair.{w} false true) (one (.whole 0 true)), ∀ a, f.index a = some (0 : Fin 1) :=
  LanglandsTheory.FactorisationOperad.exists_base_over_hecke

/-- The labels of a base output need not be reached: points may be forgotten. -/
theorem exists_hom_to_base {Y : FactorisationOperad.{w}}
    (hY : ∀ b, (Y.colour b).isHecke = false) :
    Nonempty (Hom (⟨FinPtd.of 0, Fin.elim0⟩ : FactorisationOperad.{w}) Y) :=
  LanglandsTheory.FactorisationOperad.exists_hom_to_base hY

/-- Inputs of either kind keep separate clusters apart. -/
theorem index_eq_none_of_apart {Y : FactorisationOperad.{w}} (s : Bool)
    (hY : ∀ b i j, (Y.colour b).cluster i j) (f : one (apart s) ⟶ Y) :
    f.index (0 : Fin 1) = none :=
  LanglandsTheory.FactorisationOperad.index_eq_none_of_separated hY f (i := (0 : Fin 2))
    (i' := (1 : Fin 2)) fun h => absurd (h : (0 : Fin 2) = 1) Fin.zero_ne_one

end LanglandsStatement.FactorisationOperad.Sanity
