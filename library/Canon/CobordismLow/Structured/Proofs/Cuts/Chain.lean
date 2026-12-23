import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Equiv.List
import Mathlib.Logic.Relation
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Preorder.Chain

/-!
# Chains of cuts and their atoms

A cut is a closed interval of times with rational ends, and a cut chain is a finite set of cuts
which follow one another as the intervals of a level do: both ends are monotone.  Cuts may
overlap and share ends; only strict nesting is excluded.

Let some cuts be allowed, so that with two allowed cuts the one of least left end may be cut off
at the lesser right end.  Over a finite set of ends, the atom of a cut is the shortest allowed cut
with its left end; atoms form a chain.  The cuts of a chain can be replaced by their atoms one
after the other, in the lexicographic order, each step passing through a chain which holds both.
So a condition on chains which survives such steps allows all chains over the given ends to be
joined to the single chain of atoms.

## Main definitions

* `CobordismLow.Cuts.CutChain`: cut chains, ordered by reverse inclusion.
* `CobordismLow.Cuts.atom OK E c`: the atom of the cut `c` over the ends `E`.
* `CobordismLow.Cuts.IsShrinkable V OK`: the conditions that survive these steps.

## Main results

* `CobordismLow.Cuts.exists_zigzag_const`: over finitely many ends the identity is joined to a
  constant by monotone maps.
-/

namespace CobordismLow.Cuts

/-- A finite chain of closed intervals with rational ends, for the order of both ends. -/
@[ext]
structure CutChain where
  /-- The pairs of ends. -/
  cuts : Finset (ℚ × ℚ)
  lt : ∀ c ∈ cuts, c.1 < c.2
  chain : IsChain (· ≤ ·) (cuts : Set (ℚ × ℚ))

namespace CutChain

/-- Cut chains are ordered by reverse inclusion: `S ≤ S'` when `S` has all cuts of `S'`. -/
instance : PartialOrder CutChain where
  le S S' := S'.cuts ⊆ S.cuts
  le_refl _ := subset_rfl
  le_trans _ _ _ h h' := h'.trans h
  le_antisymm _ _ h h' := CutChain.ext (h'.antisymm h)

/-- There are countably many cut chains. -/
instance : Countable CutChain :=
  Function.Injective.countable (f := CutChain.cuts) fun _ _ h => CutChain.ext h

/-- The ends of the cuts. -/
def ends (S : CutChain) : Finset ℚ :=
  S.cuts.image Prod.fst ∪ S.cuts.image Prod.snd

/-- Both ends of a cut are ends. -/
theorem mem_ends {S : CutChain} {c : ℚ × ℚ} (hc : c ∈ S.cuts) :
    c.1 ∈ S.ends ∧ c.2 ∈ S.ends :=
  ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc),
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc)⟩

/-- A chain over given ends is a set of pairs of them. -/
theorem cuts_subset_product {S : CutChain} {E : Finset ℚ} (h : S.ends ⊆ E) :
    S.cuts ⊆ E ×ˢ E :=
  fun _ hc => Finset.mem_product.2 ⟨h (mem_ends hc).1, h (mem_ends hc).2⟩

/-- A set of pairs of given ends has its ends among them. -/
theorem ends_subset_of_cuts_subset {S : CutChain} {E : Finset ℚ} (h : S.cuts ⊆ E ×ˢ E) :
    S.ends ⊆ E := by
  intro q hq
  rcases Finset.mem_union.1 hq with hq | hq <;> obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hq
  · exact (Finset.mem_product.1 (h hc)).1
  · exact (Finset.mem_product.1 (h hc)).2

end CutChain

section Atom

/-- The allowed cuts admit cutting off: of two allowed cuts, the one with the smaller left end may
be cut off at the smaller right end. -/
def CanCutOff (OK : ℚ × ℚ → Prop) : Prop :=
  ∀ ⦃c d : ℚ × ℚ⦄, OK c → OK d → c.1 < c.2 → d.1 < d.2 → c.1 < d.1 → OK (c.1, min d.2 c.2)

variable {OK : ℚ × ℚ → Prop} {E : Finset ℚ} {c p : ℚ × ℚ}

open Classical in
/-- The atom of a cut over a finite set of ends: the shortest allowed cut with its left end. -/
noncomputable def atom (OK : ℚ × ℚ → Prop) (E : Finset ℚ) (c : ℚ × ℚ) : ℚ × ℚ :=
  (c.1, if h : ({q ∈ E | c.1 < q ∧ OK (c.1, q)}).Nonempty then
    ({q ∈ E | c.1 < q ∧ OK (c.1, q)}).min' h else c.2)

/-- The atom of an allowed cut over its ends is allowed and is the shortest one. -/
theorem atom_snd_spec (hok : OK c) (hc : c.1 < c.2) (hE : c.2 ∈ E) :
    (atom OK E c).2 ∈ E ∧ c.1 < (atom OK E c).2 ∧ OK (atom OK E c) ∧
      ∀ q ∈ E, c.1 < q → OK (c.1, q) → (atom OK E c).2 ≤ q := by
  classical
  have h : ({q ∈ E | c.1 < q ∧ OK (c.1, q)}).Nonempty :=
    ⟨c.2, Finset.mem_filter.2 ⟨hE, hc, hok⟩⟩
  rw [atom, dif_pos h]
  have hm := Finset.mem_filter.1 (({q ∈ E | c.1 < q ∧ OK (c.1, q)}).min'_mem h)
  exact ⟨hm.1, hm.2.1, hm.2.2,
    fun q hq hlt hq' => Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hq, hlt, hq'⟩)⟩

/-- An atom is its own atom. -/
theorem atom_atom (OK : ℚ × ℚ → Prop) (E : Finset ℚ) (c : ℚ × ℚ) :
    atom OK E (atom OK E c) = atom OK E c := by
  classical
  unfold atom
  split <;> rfl

/-- The atom of a cut lies under it. -/
theorem atom_le (hok : OK c) (hc : c.1 < c.2) (hE : c.2 ∈ E) : atom OK E c ≤ c :=
  ⟨le_rfl, (atom_snd_spec hok hc hE).2.2.2 _ hE hc hok⟩

/-- Atoms over the same ends form a chain. -/
theorem atom_le_or_le (hOK : CanCutOff OK) (hco : OK c) (hc : c.1 < c.2) (hcE : c ∈ E ×ˢ E)
    (hpo : OK p) (hp : p.1 < p.2) (hpE : p ∈ E ×ˢ E) :
    atom OK E c ≤ atom OK E p ∨ atom OK E p ≤ atom OK E c := by
  have key : ∀ {c p : ℚ × ℚ}, OK c → c.1 < c.2 → c.2 ∈ E → OK p → p.1 < p.2 → p.2 ∈ E →
      c.1 < p.1 → (atom OK E c).2 ≤ (atom OK E p).2 := by
    intro c p hco hc hc2 hpo hp hp2 h
    obtain ⟨-, -, -, hc₄⟩ := atom_snd_spec hco hc hc2
    obtain ⟨hp₁, hp₂, hp₃, -⟩ := atom_snd_spec hpo hp hp2
    refine (hc₄ (min (atom OK E p).2 c.2) ?_ (lt_min (h.trans hp₂) hc) ?_).trans (min_le_left _ _)
    · rcases min_choice (atom OK E p).2 c.2 with e | e <;> rw [e]
      exacts [hp₁, hc2]
    · exact hOK hco hp₃ hc hp₂ h
  obtain ⟨-, hc2⟩ := Finset.mem_product.1 hcE
  obtain ⟨-, hp2⟩ := Finset.mem_product.1 hpE
  rcases lt_trichotomy c.1 p.1 with h | h | h
  · exact Or.inl ⟨h.le, key hco hc hc2 hpo hp hp2 h⟩
  · obtain ⟨hc₁, hc₂, hc₃, -⟩ := atom_snd_spec hco hc hc2
    obtain ⟨hp₁, hp₂, hp₃, hp₄⟩ := atom_snd_spec hpo hp hp2
    refine Or.inr ⟨h.ge, hp₄ _ hc₁ (h ▸ hc₂) ?_⟩
    rw [← h]
    exact hc₃
  · exact Or.inr ⟨h.le, key hpo hp hp2 hco hc hc2 h⟩

end Atom

/-- A condition on cut chains is shrinkable for a set of allowed cuts when its cuts are allowed,
an allowed interval inside a cut with the same left end may join the cut and may replace it, and
the union of two chains with the condition has it if it is a chain. -/
structure IsShrinkable (V : Set CutChain) (OK : ℚ × ℚ → Prop) : Prop where
  /-- The cuts are allowed. -/
  ok : ∀ S ∈ V, ∀ c ∈ S.cuts, OK c
  /-- The allowed cuts admit cutting off. -/
  cutOff : CanCutOff OK
  /-- An allowed interval inside a cut, with the same left end, may be inserted. -/
  insert : ∀ S ∈ V, ∀ c ∈ S.cuts, ∀ q, c.1 < q → q < c.2 → OK (c.1, q) →
    ∀ T : CutChain, T.cuts = Insert.insert (c.1, q) S.cuts → T ∈ V
  /-- The cut may then be removed. -/
  replace : ∀ S ∈ V, ∀ c ∈ S.cuts, ∀ q, c.1 < q → q < c.2 → OK (c.1, q) →
    ∀ T : CutChain, T.cuts = Insert.insert (c.1, q) (S.cuts.erase c) → T ∈ V
  /-- Unions which are chains keep the condition. -/
  union : ∀ S ∈ V, ∀ S' ∈ V, ∀ T : CutChain, T.cuts = S.cuts ∪ S'.cuts → T ∈ V

variable {V : Set CutChain} {OK : ℚ × ℚ → Prop} {E : Finset ℚ}

/-- The chains with the condition over given ends. -/
abbrev Over (V : Set CutChain) (E : Finset ℚ) : Type := {S : CutChain // S ∈ V ∧ S.ends ⊆ E}

/-- Two monotone maps are comparable when one lies under the other everywhere. -/
def Comparable {α β : Type} [Preorder α] [Preorder β] (f g : α →o β) : Prop := f ≤ g

section Step

variable (hV : IsShrinkable V OK)

include hV in
/-- One step: when all cuts lexicographically before `c` are atoms, the cut `c` and its atom
together, and the atom alone, give chains with the condition. -/
theorem exists_step (S : Over V E) {c : ℚ × ℚ}
    (hlow : ∀ p ∈ S.1.cuts, toLex p < toLex c → atom OK E p = p) :
    ∃ A B : Over V E, A.1.cuts = S.1.cuts ∪ S.1.cuts.image (Function.update id c (atom OK E c)) ∧
      B.1.cuts = S.1.cuts.image (Function.update id c (atom OK E c)) := by
  classical
  obtain ⟨S, hSV, hSE⟩ := S
  dsimp only at hlow ⊢
  have hsub := CutChain.cuts_subset_product hSE
  by_cases hcS : c ∈ S.cuts ∧ atom OK E c ≠ c
  swap
  · have himg : S.cuts.image (Function.update id c (atom OK E c)) = S.cuts := by
      refine (Finset.image_congr fun p hp => ?_).trans Finset.image_id
      rcases eq_or_ne p c with rfl | hne
      · have : atom OK E p = p := by_contra fun h => hcS ⟨hp, h⟩
        rw [Function.update_self, this]; rfl
      · rw [Function.update_of_ne hne]
    exact ⟨⟨S, hSV, hSE⟩, ⟨S, hSV, hSE⟩, by rw [himg, Finset.union_idempotent], himg.symm⟩
  obtain ⟨hc, hne⟩ := hcS
  obtain ⟨hc1, hc2⟩ := Finset.mem_product.1 (hsub hc)
  have hlt := S.lt c hc
  have hco := hV.ok S hSV c hc
  obtain ⟨hq, hq₁, hqo, hq₂⟩ := atom_snd_spec hco hlt hc2
  have hq₃ : (atom OK E c).2 < c.2 :=
    (hq₂ _ hc2 hlt hco).lt_of_ne fun h => hne (Prod.ext rfl h)
  have hcomp : ∀ p ∈ S.cuts, p ≠ c → atom OK E c ≤ p ∨ p ≤ atom OK E c := by
    intro p hp hpc
    rcases S.chain hp hc hpc with h | h
    · have hat := hlow p hp ((Prod.Lex.toLex_mono h).lt_of_ne fun e => hpc (toLex_inj.1 e))
      rw [← hat]
      exact atom_le_or_le hV.cutOff hco hlt (hsub hc) (hV.ok S hSV p hp) (S.lt p hp) (hsub hp)
    · exact Or.inl ((atom_le hco hlt hc2).trans h)
  have hchain : IsChain (· ≤ ·) ((Insert.insert (atom OK E c) S.cuts : Finset (ℚ × ℚ)) :
      Set (ℚ × ℚ)) := by
    rw [Finset.coe_insert]
    refine S.chain.insert fun p hp _ => ?_
    rcases eq_or_ne p c with rfl | h
    · exact Or.inl (atom_le hco hlt hc2)
    · exact hcomp p hp h
  have himg : S.cuts.image (Function.update id c (atom OK E c)) =
      Insert.insert (atom OK E c) (S.cuts.erase c) := by
    conv_lhs => rw [← Finset.insert_erase hc]
    rw [Finset.image_insert, Function.update_self]
    refine congrArg _ ((Finset.image_congr fun p hp => ?_).trans Finset.image_id)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)]
  let T : CutChain := ⟨Insert.insert (atom OK E c) S.cuts, fun p hp => by
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact hq₁
    · exact S.lt p hp, hchain⟩
  have hsub' : Insert.insert (atom OK E c) (S.cuts.erase c) ⊆ T.cuts :=
    Finset.insert_subset_insert _ (Finset.erase_subset _ _)
  let T' : CutChain := ⟨Insert.insert (atom OK E c) (S.cuts.erase c),
    fun p hp => T.lt p (hsub' hp), hchain.mono (Finset.coe_subset.2 hsub')⟩
  have hTE : T.cuts ⊆ E ×ˢ E :=
    Finset.insert_subset (Finset.mem_product.2 ⟨hc1, hq⟩) hsub
  refine ⟨⟨T, hV.insert S hSV c hc _ hq₁ hq₃ hqo T rfl,
      CutChain.ends_subset_of_cuts_subset hTE⟩,
    ⟨T', hV.replace S hSV c hc _ hq₁ hq₃ hqo T' rfl,
      CutChain.ends_subset_of_cuts_subset (hsub'.trans hTE)⟩, ?_, himg.symm⟩
  change Insert.insert (atom OK E c) S.cuts = _
  rw [himg, Finset.union_insert, Finset.union_eq_left.2 (Finset.erase_subset _ _)]

end Step

/-- The cut of a chain over `E` is replaced by its atom if it belongs to `D`. -/
noncomputable def atomsOn (OK : ℚ × ℚ → Prop) (E : Finset ℚ) (D : Finset (ℚ × ℚ)) (p : ℚ × ℚ) :
    ℚ × ℚ :=
  if p ∈ D then atom OK E p else p

section Zigzag

variable (hV : IsShrinkable V OK)

include hV in
/-- Replacing by atoms the cuts in an initial piece of the lexicographic order is joined to the
identity by monotone maps. -/
theorem exists_atomsOn : ∀ D : Finset (ℚ × ℚ),
    (∀ c ∈ D, ∀ p ∈ E ×ˢ E, toLex p < toLex c → p ∈ D) →
    ∃ f : Over V E →o Over V E, Relation.EqvGen Comparable OrderHom.id f ∧
      ∀ S, (f S).1.cuts = S.1.cuts.image (atomsOn OK E D) := by
  classical
  intro D
  induction D using Finset.strongInduction with
  | H D ih =>
  intro hD
  rcases D.eq_empty_or_nonempty with rfl | hne
  · exact ⟨OrderHom.id, Relation.EqvGen.refl _, fun S =>
      ((Finset.image_congr fun p _ => by simp [atomsOn]).trans Finset.image_id).symm⟩
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image D toLex hne
  obtain ⟨f, hf, hfcuts⟩ := ih (D.erase c) (Finset.erase_ssubset hc) fun d hd p hp hlt =>
    Finset.mem_erase.2 ⟨fun e => absurd (hmax d (Finset.mem_of_mem_erase hd))
      (not_le.2 (e ▸ hlt)), hD d (Finset.mem_of_mem_erase hd) p hp hlt⟩
  have hlow : ∀ S : Over V E, ∀ p ∈ (f S).1.cuts, toLex p < toLex c → atom OK E p = p := by
    intro S p hp hlt
    rw [hfcuts] at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    rw [atomsOn] at hlt ⊢
    split_ifs at hlt ⊢ with hqD
    · exact atom_atom OK E q
    · exact absurd (Finset.mem_erase.2 ⟨fun e => hlt.ne (congrArg toLex e),
        hD c hc q (CutChain.cuts_subset_product S.2.2 hq) hlt⟩) hqD
  choose A B hA hB using fun S => exists_step hV (f S) (hlow S)
  have hmonoA : Monotone A := fun S T h => by
    change (A T).1.cuts ⊆ (A S).1.cuts
    rw [hA, hA]
    exact Finset.union_subset_union (f.monotone h) (Finset.image_subset_image (f.monotone h))
  have hmonoB : Monotone B := fun S T h => by
    change (B T).1.cuts ⊆ (B S).1.cuts
    rw [hB, hB]
    exact Finset.image_subset_image (f.monotone h)
  have h₁ : (⟨A, hmonoA⟩ : Over V E →o Over V E) ≤ f := fun S => by
    change (f S).1.cuts ⊆ (A S).1.cuts
    rw [hA]
    exact Finset.subset_union_left
  have h₂ : (⟨A, hmonoA⟩ : Over V E →o Over V E) ≤ ⟨B, hmonoB⟩ := fun S => by
    change (B S).1.cuts ⊆ (A S).1.cuts
    rw [hA, hB]
    exact Finset.subset_union_right
  refine ⟨⟨B, hmonoB⟩, hf.trans _ _ _ (((Relation.EqvGen.rel _ _ h₁).symm).trans _ _ _
    (Relation.EqvGen.rel _ _ h₂)), fun S => ?_⟩
  change (B S).1.cuts = _
  rw [hB, hfcuts, Finset.image_image]
  refine Finset.image_congr fun p _ => ?_
  simp only [Function.comp_apply, atomsOn, Finset.mem_erase]
  by_cases hp : p = c
  · subst hp
    simp [hc]
  · by_cases hpD : p ∈ D
    · simp only [hpD, hp, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      rcases eq_or_ne (atom OK E p) c with e | e
      · rw [e, Function.update_self, ← e, atom_atom]
      · rw [Function.update_of_ne e]; rfl
    · simp [hpD, hp, Function.update_of_ne]

include hV in
/-- A union of chains with the condition whose cuts all are atoms has the condition. -/
theorem exists_union_atoms (F : Finset (Over V E)) (hne : F.Nonempty)
    (hatom : ∀ S ∈ F, ∀ p ∈ S.1.cuts, atom OK E p = p) :
    ∃ A : Over V E, ∀ p, p ∈ A.1.cuts ↔ ∃ S ∈ F, p ∈ S.1.cuts := by
  classical
  induction hne using Finset.Nonempty.cons_induction with
  | singleton S => exact ⟨S, fun p => by simp⟩
  | cons S F hS hne ih =>
    obtain ⟨A, hA⟩ := ih fun T hT => hatom T (Finset.mem_cons_of_mem hT)
    have hAt : ∀ p ∈ S.1.cuts ∪ A.1.cuts,
        (OK p ∧ p.1 < p.2) ∧ p ∈ E ×ˢ E ∧ atom OK E p = p := by
      intro p hp
      rcases Finset.mem_union.1 hp with hp | hp
      · exact ⟨⟨hV.ok _ S.2.1 p hp, S.1.lt p hp⟩, CutChain.cuts_subset_product S.2.2 hp,
          hatom S (Finset.mem_cons_self _ _) p hp⟩
      · obtain ⟨T, hT, hpT⟩ := (hA p).1 hp
        exact ⟨⟨hV.ok _ A.2.1 p hp, A.1.lt p hp⟩, CutChain.cuts_subset_product A.2.2 hp,
          hatom T (Finset.mem_cons_of_mem hT) p hpT⟩
    let T : CutChain := ⟨S.1.cuts ∪ A.1.cuts, fun p hp => (hAt p hp).1.2, fun p hp q hq _ => by
      have h := atom_le_or_le hV.cutOff (hAt p hp).1.1 (hAt p hp).1.2 (hAt p hp).2.1 (hAt q hq).1.1
        (hAt q hq).1.2 (hAt q hq).2.1
      rwa [(hAt p hp).2.2, (hAt q hq).2.2] at h⟩
    refine ⟨⟨T, hV.union _ S.2.1 _ A.2.1 T rfl, CutChain.ends_subset_of_cuts_subset
      fun p hp => (hAt p hp).2.1⟩, fun p => ?_⟩
    simp only [T, Finset.mem_union, Finset.mem_cons, hA]
    aesop

include hV in
/-- Over finitely many ends the identity of the chains with the condition is joined to a constant
by monotone maps. -/
theorem exists_zigzag_const (S₀ : Over V E) :
    Relation.EqvGen Comparable (OrderHom.id : Over V E →o Over V E)
      (OrderHom.const _ S₀) := by
  classical
  obtain ⟨f, hf, hfcuts⟩ := exists_atomsOn hV (E ×ˢ E) fun _ _ p hp _ => hp
  have hatom : ∀ S p, p ∈ (f S).1.cuts → atom OK E p = p := by
    intro S p hp
    rw [hfcuts] at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    rw [atomsOn, if_pos (CutChain.cuts_subset_product S.2.2 hq), atom_atom]
  have hfin : Finite (Over V E) := Finite.of_injective
    (fun S : Over V E =>
      (⟨S.1.cuts, Finset.mem_powerset.2 (CutChain.cuts_subset_product S.2.2)⟩ :
        {F // F ∈ (E ×ˢ E).powerset}))
    fun S T h => Subtype.ext (CutChain.ext (congrArg Subtype.val h))
  have := Fintype.ofFinite (Over V E)
  obtain ⟨A, hA⟩ := exists_union_atoms hV (Finset.univ.image f)
    ((Finset.univ_nonempty_iff.2 ⟨S₀⟩).image f) fun S hS p hp => by
      obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 hS
      exact hatom T p hp
  have hle : OrderHom.const _ A ≤ f := fun S p hp =>
    (hA p).2 ⟨f S, Finset.mem_image_of_mem _ (Finset.mem_univ _), hp⟩
  have hid : Relation.EqvGen Comparable OrderHom.id (OrderHom.const _ A) :=
    hf.trans _ _ _ (Relation.EqvGen.rel _ _ hle).symm
  refine hid.trans _ _ _ ?_
  have key : ∀ {g g' : Over V E →o Over V E}, Relation.EqvGen Comparable g g' →
      Relation.EqvGen (Comparable (α := Over V E)) (OrderHom.const _ (g S₀))
        (OrderHom.const _ (g' S₀)) := by
    intro g g' h
    induction h with
    | rel x y h => exact Relation.EqvGen.rel _ _ fun _ => h S₀
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans _ _ _ ih'
  exact (key hid).symm

end Zigzag

end CobordismLow.Cuts
