/-
Noncrossing spanning trees and the Boolean sublattices they cut out.
-/
import Canon.Lemmas.Combinatorics.NoncrossingRank
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.Option
import Mathlib.Order.Bounds.Basic

/-!
# Noncrossing trees on the points of a circle

A noncrossing forest spans a noncrossing partition, whose rank is its number of edges, and the
subsets of a noncrossing spanning tree span a Boolean sublattice.  A tree can be grown along a
chain of noncrossing partitions, a new edge joining two points that follow each other in a block;
on the way a given adjacent pair can be kept as an edge, and a given point as a leaf.

## Main results

* `NoncrossingPartition.IsForest.rank_ofEdges`, `NoncrossingPartition.edgeSpan_le_iff`: the Boolean
  sublattice.
* `NoncrossingPartition.exists_isTree`: a tree through a chain, grown one edge at a time.
* `NoncrossingPartition.exists_isTree_mem_of_adjacent`: such a tree with a given adjacent pair.
* `NoncrossingPartition.exists_isTree_leaf`: such a tree with a given leaf.
-/

open Finset

namespace NoncrossingPartition

variable {n : ℕ}

instance : Finite (NoncrossingPartition n) :=
  Finite.of_injective (fun p : NoncrossingPartition n => fun x y => p.1 x y) fun _ _ h =>
    Subtype.ext (Setoid.ext fun x y => iff_of_eq (congrFun (congrFun h x) y))

/-- Four points in cyclic order. -/
def Cyclic (a b c d : Fin n) : Prop :=
  (a < b ∧ b < c ∧ c < d) ∨ (b < c ∧ c < d ∧ d < a) ∨ (c < d ∧ d < a ∧ a < b) ∨
    (d < a ∧ a < b ∧ b < c)

/-- The defining condition in every cyclic position. -/
theorem rel_of_cyclic (z : NoncrossingPartition n) {a b c d : Fin n} (h : Cyclic a b c d)
    (hac : z.1 a c) (hbd : z.1 b d) : z.1 a b := by
  rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · exact z.2 a b c d h₁ h₂ h₃ hac hbd
  · exact z.1.trans hac (z.1.symm (z.2 b c d a h₁ h₂ h₃ hbd (z.1.symm hac)))
  · exact z.1.trans hac (z.1.trans (z.2 c d a b h₁ h₂ h₃ (z.1.symm hac) (z.1.symm hbd))
      (z.1.symm hbd))
  · exact z.1.trans (z.1.symm (z.2 d a b c h₁ h₂ h₃ (z.1.symm hbd) hac)) (z.1.symm hbd)

/-- Adjacent points of the circle. -/
def Adjacent (i j : Fin n) : Prop :=
  i ≠ j ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val = 0 ∧ j.val + 1 = n) ∨
    (j.val = 0 ∧ i.val + 1 = n))

/-- Two chords cross when the ends of the second lie on either side of the first. -/
def Crosses (e f : Fin n × Fin n) : Prop :=
  Cyclic e.1 f.1 e.2 f.2 ∨ Cyclic e.1 f.2 e.2 f.1

theorem Cyclic.rotate {a b c d : Fin n} (h : Cyclic a b c d) : Cyclic b c d a := by
  rcases h with h | h | h | h
  exacts [.inr (.inr (.inr h)), .inl h, .inr (.inl h), .inr (.inr (.inl h))]

/-- A point inside a chord and one outside it alternate with its ends. -/
theorem cyclic_of_between {a x b y : Fin n} (hx : a < x ∧ x < b) (hy : y < a ∨ b < y) :
    Cyclic a x b y :=
  hy.elim (fun h => .inr (.inr (.inr ⟨h, hx.1, hx.2⟩))) fun h => .inl ⟨hx.1, hx.2, h⟩

theorem crosses_comm {e f : Fin n × Fin n} (h : Crosses e f) : Crosses f e :=
  h.elim (fun h => .inr h.rotate) fun h => .inl h.rotate.rotate.rotate

theorem not_crosses_self (e : Fin n × Fin n) : ¬ Crosses e e := fun h => by
  rcases h with h | h <;>
    rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;>
    simp only [Fin.lt_def] at h₁ h₂ h₃ <;> omega

/-- The partition into the components of a set of edges. -/
def edgeSpan (T : Finset (Fin n × Fin n)) : Setoid (Fin n) :=
  Relation.EqvGen.setoid fun x y => (x, y) ∈ T

theorem edgeSpan_of_mem {T : Finset (Fin n × Fin n)} {e : Fin n × Fin n} (h : e ∈ T) :
    edgeSpan T e.1 e.2 :=
  .rel _ _ h

theorem edgeSpan_le_iff {T : Finset (Fin n × Fin n)} {s : Setoid (Fin n)} :
    edgeSpan T ≤ s ↔ ∀ e ∈ T, s e.1 e.2 := by
  refine ⟨fun h e he => h (edgeSpan_of_mem he), fun h x y hxy => ?_⟩
  induction hxy with
  | rel x y he => exact h _ he
  | refl x => exact s.refl x
  | symm _ _ _ ih => exact s.symm ih
  | trans _ _ _ _ _ ih ih' => exact s.trans ih ih'

theorem edgeSpan_mono {T T' : Finset (Fin n × Fin n)} (h : T ⊆ T') : edgeSpan T ≤ edgeSpan T' :=
  edgeSpan_le_iff.2 fun _ he => edgeSpan_of_mem (h he)

/-- A path between the two sides of a predicate has an edge between them. -/
theorem exists_edge_of_not_iff {T : Finset (Fin n × Fin n)} (P : Fin n → Prop) {x y : Fin n}
    (h : edgeSpan T x y) (hP : ¬ (P x ↔ P y)) :
    ∃ e ∈ T, edgeSpan T x e.1 ∧ ¬ (P e.1 ↔ P e.2) := by
  induction h with
  | rel x y he => exact ⟨(x, y), he, (edgeSpan T).refl x, hP⟩
  | refl x => exact absurd Iff.rfl hP
  | symm x y hxy ih =>
    obtain ⟨e, he, hx, hP'⟩ := ih fun h' => hP h'.symm
    exact ⟨e, he, (edgeSpan T).trans ((edgeSpan T).symm hxy) hx, hP'⟩
  | trans x y z hxy _ ih ih' =>
    by_cases hy : P x ↔ P y
    · obtain ⟨e, he, hy', hP'⟩ := ih' fun h' => hP (hy.trans h')
      exact ⟨e, he, (edgeSpan T).trans hxy hy', hP'⟩
    · exact ih hy

/-- **The components of noncrossing edges form a noncrossing partition.** -/
theorem isNoncrossing_edgeSpan {T : Finset (Fin n × Fin n)}
    (hT : ∀ e ∈ T, ∀ f ∈ T, ¬ Crosses e f) (a b c d : Fin n) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hac : edgeSpan T a c) (hbd : edgeSpan T b d) : edgeSpan T a b := by
  by_contra hne
  let s := edgeSpan T
  have hda : ¬ s a d := fun h => hne (s.trans h (s.symm hbd))
  obtain ⟨e, he, hae, hsep⟩ := exists_edge_of_not_iff (fun x => b < x ∧ x < d) hac
    (by simp only [Fin.lt_def] at *; omega)
  have hae' : s a e.2 := s.trans hae (edgeSpan_of_mem he)
  obtain ⟨f, hf, hbf, hsep'⟩ := exists_edge_of_not_iff
    (fun x => (e.1 < x ∧ x < e.2) ∨ (e.2 < x ∧ x < e.1)) hbd (by
      have h₁ : e.1 ≠ b := fun h => hne (h ▸ hae)
      have h₂ : e.1 ≠ d := fun h => hda (h ▸ hae)
      have h₃ : e.2 ≠ b := fun h => hne (h ▸ hae')
      have h₄ : e.2 ≠ d := fun h => hda (h ▸ hae')
      simp only [Fin.lt_def, ne_eq, Fin.ext_iff] at *
      omega)
  have hbf' : s b f.2 := s.trans hbf (edgeSpan_of_mem hf)
  have h₁ : f.1 ≠ e.1 := fun h => hne (s.trans hae (s.symm (h ▸ hbf)))
  have h₂ : f.1 ≠ e.2 := fun h => hne (s.trans hae' (s.symm (h ▸ hbf)))
  have h₃ : f.2 ≠ e.1 := fun h => hne (s.trans hae (s.symm (h ▸ hbf')))
  have h₄ : f.2 ≠ e.2 := fun h => hne (s.trans hae' (s.symm (h ▸ hbf')))
  refine hT e he f hf ?_
  have hout : ∀ p q x : Fin n, x ≠ p → x ≠ q → ¬ (p < x ∧ x < q) → p < q → x < p ∨ q < x :=
    fun p q x => by simp only [Fin.lt_def, ne_eq, Fin.ext_iff]; omega
  rcases lt_trichotomy e.1 e.2 with hlt | heq | hgt
  · by_cases hin : e.1 < f.1 ∧ f.1 < e.2
    · refine .inl (cyclic_of_between hin (hout _ _ _ h₃ h₄ (fun h => hsep' ?_) hlt))
      simp only [Fin.lt_def] at *
      omega
    · refine .inr (cyclic_of_between ?_ (hout _ _ _ h₁ h₂ hin hlt))
      simp only [Fin.lt_def] at *
      omega
  · exact absurd (by rw [heq]) hsep
  · by_cases hin : e.2 < f.1 ∧ f.1 < e.1
    · refine .inr (cyclic_of_between hin (hout _ _ _ h₄ h₃ (fun h => hsep' ?_) hgt)).rotate.rotate
      simp only [Fin.lt_def] at *
      omega
    · refine .inl (cyclic_of_between ?_ (hout _ _ _ h₂ h₁ hin hgt)).rotate.rotate
      simp only [Fin.lt_def] at *
      omega

/-- One more edge lowers the number of components by at most one. -/
theorem card_quotient_le_insert (T : Finset (Fin n × Fin n)) (e : Fin n × Fin n) :
    Nat.card (Quotient (edgeSpan T)) ≤ Nat.card (Quotient (edgeSpan (insert e T))) + 1 := by
  classical
  let s := edgeSpan T
  let joined : Setoid (Fin n) :=
    { r := fun x y => s x y ∨ ((s x e.1 ∨ s x e.2) ∧ (s y e.1 ∨ s y e.2))
      iseqv :=
        { refl := fun x => .inl (s.refl x)
          symm := fun h => h.imp s.symm And.symm
          trans := fun h h' => by
            rcases h with h | ⟨hx, hy⟩
            · exact h'.imp (s.trans h) fun h' => ⟨h'.1.imp (s.trans h) (s.trans h), h'.2⟩
            · rcases h' with h' | ⟨-, hz⟩
              · exact .inr ⟨hx, hy.imp (s.trans (s.symm h')) (s.trans (s.symm h'))⟩
              · exact .inr ⟨hx, hz⟩ } }
  have hle : edgeSpan (insert e T) ≤ joined := edgeSpan_le_iff.2 fun f hf => by
    rcases Finset.mem_insert.1 hf with rfl | hf
    · exact .inr ⟨.inl (s.refl _), .inr (s.refl _)⟩
    · exact .inl (edgeSpan_of_mem hf)
  let up : Quotient s → Quotient (edgeSpan (insert e T)) :=
    Quotient.map' id fun _ _ h => edgeSpan_mono (Finset.subset_insert e T) h
  let g : Quotient s → Option (Quotient (edgeSpan (insert e T))) := fun q =>
    if q = Quotient.mk s e.2 then none else some (up q)
  refine (Nat.card_le_card_of_injective g fun q q' => ?_).trans (le_of_eq Finite.card_option)
  induction q using Quotient.inductionOn with | _ x => ?_
  induction q' using Quotient.inductionOn with | _ y => ?_
  intro h
  simp only [g] at h
  split_ifs at h with hx hy hy
  · exact hx.trans hy.symm
  · have hxy : edgeSpan (insert e T) x y := Quotient.exact (Option.some.inj h)
    rcases hle hxy with h' | ⟨h₁, h₂⟩
    · exact Quotient.sound h'
    · exact Quotient.sound (s.trans (h₁.resolve_right fun h' => hx (Quotient.sound h'))
        (s.symm (h₂.resolve_right fun h' => hy (Quotient.sound h'))))

theorem card_quotient_le_union (T D : Finset (Fin n × Fin n)) :
    Nat.card (Quotient (edgeSpan T)) ≤ Nat.card (Quotient (edgeSpan (T ∪ D))) + D.card := by
  classical
  induction D using Finset.induction with
  | empty => simp
  | insert e D he ih =>
    have := card_quotient_le_insert (T ∪ D) e
    rw [Finset.union_insert, Finset.card_insert_of_notMem he]
    omega

theorem card_quotient_edgeSpan_empty : Nat.card (Quotient (edgeSpan (n := n) ∅)) = n := by
  have h : edgeSpan (n := n) ∅ = ⊥ := le_bot_iff.1 (edgeSpan_le_iff.2 (by simp))
  rw [h]
  exact (Nat.card_congr
    { toFun := Quotient.lift id fun _ _ h => h
      invFun := Quotient.mk (⊥ : Setoid (Fin n))
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun _ => rfl }).trans (Nat.card_fin n)

/-- A noncrossing forest: every edge lowers the number of components. -/
structure IsForest (T : Finset (Fin n × Fin n)) : Prop where
  noncrossing : ∀ e ∈ T, ∀ f ∈ T, ¬ Crosses e f
  ne : ∀ e ∈ T, e.1 ≠ e.2
  card_add : T.card + Nat.card (Quotient (edgeSpan T)) = n

/-- A noncrossing spanning tree. -/
structure IsTree (T : Finset (Fin n × Fin n)) : Prop extends IsForest T where
  connected : edgeSpan T = ⊤

theorem isForest_empty : IsForest (n := n) ∅ :=
  ⟨by simp, by simp, by simp [card_quotient_edgeSpan_empty]⟩

/-- The partition spanned by noncrossing edges. -/
def ofEdges (T : Finset (Fin n × Fin n)) (hT : ∀ e ∈ T, ∀ f ∈ T, ¬ Crosses e f) :
    NoncrossingPartition n :=
  ⟨edgeSpan T, isNoncrossing_edgeSpan hT⟩

theorem IsForest.rank_ofEdges {T : Finset (Fin n × Fin n)} (h : IsForest T) :
    (ofEdges T h.noncrossing).rank = T.card := by
  have := (ofEdges T h.noncrossing).rank_add_card
  have := h.card_add
  simp only [ofEdges] at *
  omega

theorem IsForest.insert_edge {T : Finset (Fin n × Fin n)} (h : IsForest T) {e : Fin n × Fin n}
    (he : ¬ edgeSpan T e.1 e.2) (hc : ∀ f ∈ T, ¬ Crosses e f) : IsForest (insert e T) := by
  classical
  have hne : e.1 ≠ e.2 := fun h' => he (h' ▸ (edgeSpan T).refl _)
  have hcross : ∀ f ∈ insert e T, ∀ g ∈ insert e T, ¬ Crosses f g := by
    intro f hf g hg
    rcases Finset.mem_insert.1 hf with h₁ | hf <;> rcases Finset.mem_insert.1 hg with h₂ | hg
    · rw [h₁, h₂]
      exact not_crosses_self e
    · exact h₁ ▸ hc g hg
    · exact fun h' => hc f hf (crosses_comm (h₂ ▸ h'))
    · exact h.noncrossing f hf g hg
  have hmem : e ∉ T := fun hm => he (edgeSpan_of_mem hm)
  refine ⟨hcross, fun f hf => (Finset.mem_insert.1 hf).elim (fun h' => h' ▸ hne) (h.ne f), ?_⟩
  have h₁ := card_quotient_le_insert T e
  have h₂ : Nat.card (Quotient (edgeSpan (Insert.insert e T))) <
      Nat.card (Quotient (edgeSpan T)) := by
    have hlt : ofEdges T h.noncrossing < ofEdges _ hcross :=
      lt_of_le_not_ge (edgeSpan_mono (Finset.subset_insert e T)) fun h' =>
        he (h' (edgeSpan_of_mem (Finset.mem_insert_self e T)))
    have := strictMono_rank hlt
    have := (ofEdges T h.noncrossing).rank_add_card
    have := (ofEdges _ hcross).rank_add_card
    simp only [ofEdges] at *
    omega
  have := h.card_add
  rw [Finset.card_insert_of_notMem hmem]
  omega

theorem IsForest.mono {T B : Finset (Fin n × Fin n)} (h : IsForest T) (hB : B ⊆ T) :
    IsForest B := by
  classical
  refine ⟨fun e he f hf => h.noncrossing e (hB he) f (hB hf), fun e he => h.ne e (hB he), ?_⟩
  have h₁ := card_quotient_le_union B (T \ B)
  have h₂ := card_quotient_le_union ∅ B
  rw [Finset.union_sdiff_of_subset hB, Finset.card_sdiff_of_subset hB] at h₁
  rw [Finset.empty_union, card_quotient_edgeSpan_empty] at h₂
  have := h.card_add
  have := Finset.card_le_card hB
  omega

/-- In a forest the span determines the edges. -/
theorem IsForest.edgeSpan_le_edgeSpan_iff {T B B' : Finset (Fin n × Fin n)} (h : IsForest T)
    (hB : B ⊆ T) (hB' : B' ⊆ T) : edgeSpan B ≤ edgeSpan B' ↔ B ⊆ B' := by
  classical
  refine ⟨fun hle => fun e he => ?_, edgeSpan_mono⟩
  by_contra hne
  have heq : edgeSpan (Insert.insert e B') = edgeSpan B' :=
    le_antisymm (edgeSpan_le_iff.2 fun f hf => (Finset.mem_insert.1 hf).elim
      (fun h' => h' ▸ hle (edgeSpan_of_mem he)) edgeSpan_of_mem)
      (edgeSpan_mono (Finset.subset_insert e B'))
  have h₁ := (h.mono hB').card_add
  have h₂ := (h.mono (Finset.insert_subset (hB he) hB')).card_add
  rw [heq, Finset.card_insert_of_notMem hne] at h₂
  omega

theorem IsTree.card_add_one {T : Finset (Fin n × Fin n)} (h : IsTree T) (hn : 0 < n) :
    T.card + 1 = n := by
  have h₁ : Nat.card (Quotient (edgeSpan T)) = 1 := by
    rw [h.connected, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun q q' => Quotient.inductionOn₂ q q' fun x y => Quotient.sound trivial⟩,
      ⟨Quotient.mk _ ⟨0, hn⟩⟩⟩
  have := h.card_add
  omega

/-- Two points of a block that follow each other, counted from `i`, cross no edge inside the
partition; so a block in several components has such an edge between two of them. -/
theorem exists_edge (z : NoncrossingPartition n) {F : Finset (Fin n × Fin n)}
    (hF : edgeSpan F ≤ z.1) (i : Fin n) (Q : Fin n → Prop) (hQ : ∀ p, p ≠ i → Q p) {x₀ y₀ : Fin n}
    (hz : z.1 x₀ y₀) (hne : ¬ edgeSpan F x₀ y₀) (hx₀ : Q x₀) (hy₀ : Q y₀) :
    ∃ x y, z.1 x y ∧ ¬ edgeSpan F x y ∧ Q x ∧ Q y ∧ ∀ f ∈ F, ¬ Crosses (x, y) f := by
  classical
  let ord : Fin n → ℕ := fun x => if i.val ≤ x.val then x.val - i.val else x.val + n - i.val
  have hord : ∀ x, ord x = if i.val ≤ x.val then x.val - i.val else x.val + n - i.val :=
    fun _ => rfl
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p =>
    z.1 p.1 p.2 ∧ ¬ edgeSpan F p.1 p.2 ∧ Q p.1 ∧ Q p.2 ∧ ord p.1 < ord p.2
  have hmemS : ∀ p q, z.1 p q → ¬ edgeSpan F p q → Q p → Q q → ord p < ord q → (p, q) ∈ S :=
    fun p q h₁ h₂ h₃ h₄ h₅ => Finset.mem_filter.2 ⟨Finset.mem_univ _, h₁, h₂, h₃, h₄, h₅⟩
  have hS : S.Nonempty := by
    have hne' : x₀ ≠ y₀ := fun h => hne (h ▸ (edgeSpan F).refl _)
    have := x₀.isLt
    have := y₀.isLt
    have := i.isLt
    rcases lt_trichotomy (ord x₀) (ord y₀) with h | h | h
    · exact ⟨_, hmemS _ _ hz hne hx₀ hy₀ h⟩
    · refine absurd (Fin.ext ?_) hne'
      simp only [hord] at h
      split_ifs at h <;> omega
    · exact ⟨_, hmemS _ _ (z.1.symm hz) (fun h' => hne ((edgeSpan F).symm h')) hy₀ hx₀ h⟩
  obtain ⟨⟨x, y⟩, hm, hmin⟩ := S.exists_min_image (fun p => ord p.2 - ord p.1) hS
  obtain ⟨-, hxy, hxy', hQx, hQy, hlt⟩ := Finset.mem_filter.1 hm
  refine ⟨x, y, hxy, hxy', hQx, hQy, fun f hf hcross => ?_⟩
  have hf' : z.1 f.1 f.2 := hF (edgeSpan_of_mem hf)
  have hin : z.1 x f.1 ∧ z.1 x f.2 := by
    rcases hcross with h | h
    · have := z.rel_of_cyclic h hxy hf'
      exact ⟨this, z.1.trans this hf'⟩
    · have := z.rel_of_cyclic h hxy (z.1.symm hf')
      exact ⟨z.1.trans this (z.1.symm hf'), this⟩
  obtain ⟨p, hp, hxp, hpy⟩ : ∃ p, z.1 x p ∧ ord x < ord p ∧ ord p < ord y := by
    have : (ord x < ord f.1 ∧ ord f.1 < ord y) ∨ (ord x < ord f.2 ∧ ord f.2 < ord y) := by
      have := x.isLt
      have := y.isLt
      have := f.1.isLt
      have := f.2.isLt
      simp only [Crosses, Cyclic, Fin.lt_def] at hcross
      simp only [hord] at hlt ⊢
      split_ifs at hlt ⊢ <;> omega
    rcases this with h | h
    exacts [⟨_, hin.1, h⟩, ⟨_, hin.2, h⟩]
  have hQp : Q p := hQ p fun h => by
    rw [h, hord i, if_pos le_rfl] at hxp
    omega
  by_cases hc : edgeSpan F x p
  · have h := hmin (p, y) (hmemS p y (z.1.trans (z.1.symm hp) hxy)
      (fun h' => hxy' ((edgeSpan F).trans hc h')) hQp hQy hpy)
    simp only at h
    omega
  · have h := hmin (x, p) (hmemS x p hp hc hQx hQp hxp)
    simp only at h
    omega

/-- A forest inside a partition grows to one that spans it, keeping a property that an edge can
always keep. -/
theorem IsForest.exists_extend {P : Finset (Fin n × Fin n) → Prop}
    (step : ∀ (F : Finset (Fin n × Fin n)) (z : NoncrossingPartition n), IsForest F → P F →
      edgeSpan F ≤ z.1 → edgeSpan F ≠ z.1 → ∃ e : Fin n × Fin n,
        z.1 e.1 e.2 ∧ ¬ edgeSpan F e.1 e.2 ∧ (∀ f ∈ F, ¬ Crosses e f) ∧ P (Insert.insert e F))
    (z : NoncrossingPartition n) {F : Finset (Fin n × Fin n)} (hF : IsForest F) (hP : P F)
    (hle : edgeSpan F ≤ z.1) :
    ∃ T, F ⊆ T ∧ IsForest T ∧ P T ∧ edgeSpan T = z.1 := by
  classical
  induction hk : n - F.card using Nat.strong_induction_on generalizing F with | _ k ih => ?_
  by_cases heq : edgeSpan F = z.1
  · exact ⟨F, subset_rfl, hF, hP, heq⟩
  obtain ⟨e, he, hne, hc, hP'⟩ := step F z hF hP hle heq
  have hG := hF.insert_edge hne hc
  have hcard : (Insert.insert e F).card = F.card + 1 :=
    Finset.card_insert_of_notMem fun h => hne (edgeSpan_of_mem h)
  have := hG.card_add
  obtain ⟨T, hFT, h⟩ := ih (n - (Insert.insert e F).card) (by omega) hG hP'
    (edgeSpan_le_iff.2 fun f hf => (Finset.mem_insert.1 hf).elim (fun h => h ▸ he)
      fun hf => hle (edgeSpan_of_mem hf)) rfl
  exact ⟨T, (Finset.subset_insert e F).trans hFT, h⟩

/-- **A noncrossing tree through a chain.** -/
theorem exists_isTree {P : Finset (Fin n × Fin n) → Prop} (hP : P ∅)
    (step : ∀ (F : Finset (Fin n × Fin n)) (z : NoncrossingPartition n), IsForest F → P F →
      edgeSpan F ≤ z.1 → edgeSpan F ≠ z.1 → ∃ e : Fin n × Fin n,
        z.1 e.1 e.2 ∧ ¬ edgeSpan F e.1 e.2 ∧ (∀ f ∈ F, ¬ Crosses e f) ∧ P (Insert.insert e F))
    {C : Set (NoncrossingPartition n)} (hC : IsChain (· ≤ ·) C) :
    ∃ T, IsTree T ∧ P T ∧ ∀ z ∈ C, ∃ B ⊆ T, edgeSpan B = z.1 := by
  classical
  have main : ∀ s : Finset (NoncrossingPartition n),
      IsChain (· ≤ ·) (s : Set (NoncrossingPartition n)) →
        ∃ F, IsForest F ∧ P F ∧ (∀ z ∈ s, ∃ B ⊆ F, edgeSpan B = z.1) ∧
          ∀ b : NoncrossingPartition n, (∀ z ∈ s, z ≤ b) → edgeSpan F ≤ b.1 := by
    intro s hs
    induction hk : s.card generalizing s with
    | zero =>
      rw [Finset.card_eq_zero] at hk
      subst hk
      exact ⟨∅, isForest_empty, hP, by simp, fun b _ => edgeSpan_le_iff.2 (by simp)⟩
    | succ k ih =>
      obtain ⟨m, hm, hmax⟩ := s.exists_max_image rank (Finset.card_pos.1 (by omega))
      have htop : ∀ z ∈ s, z ≤ m := fun z hz => by
        rcases eq_or_ne z m with rfl | hne
        · exact le_rfl
        · rcases hs hz hm hne with h | h
          · exact h
          · exact absurd (hmax z hz) (strictMono_rank (lt_of_le_of_ne h hne.symm)).not_ge
      obtain ⟨F, hF, hPF, hB, hub⟩ := ih (s.erase m)
        (hs.mono (Finset.coe_subset.2 (Finset.erase_subset m s)))
        (by rw [Finset.card_erase_of_mem hm]; omega)
      obtain ⟨T, hFT, hT, hPT, heq⟩ := hF.exists_extend step m hPF
        (hub m fun z hz => htop z (Finset.mem_of_mem_erase hz))
      refine ⟨T, hT, hPT, fun z hz => ?_, fun b hb => heq ▸ hb m hm⟩
      rcases eq_or_ne z m with rfl | hne
      · exact ⟨T, subset_rfl, heq⟩
      · obtain ⟨B, hB', he⟩ := hB z (Finset.mem_erase.2 ⟨hne, hz⟩)
        exact ⟨B, hB'.trans hFT, he⟩
  obtain ⟨F, hF, hPF, hB, -⟩ := main C.toFinite.toFinset (by rwa [Set.Finite.coe_toFinset])
  obtain ⟨T, hFT, hT, hPT, heq⟩ := hF.exists_extend step (indiscrete n) hPF le_top
  refine ⟨T, ⟨hT, heq⟩, hPT, fun z hz => ?_⟩
  obtain ⟨B, hB', he⟩ := hB z (C.toFinite.mem_toFinset.2 hz)
  exact ⟨B, hB'.trans hFT, he⟩

/-- **A tree through a chain with a given adjacent pair as an edge.** -/
theorem exists_isTree_mem_of_adjacent {i j : Fin n} (hij : Adjacent i j)
    {C : Set (NoncrossingPartition n)} (hC : IsChain (· ≤ ·) C) :
    ∃ T, IsTree T ∧ (i, j) ∈ T ∧ ∀ z ∈ C, ∃ B ⊆ T, edgeSpan B = z.1 := by
  classical
  suffices step : ∀ (F : Finset (Fin n × Fin n)) (z : NoncrossingPartition n), IsForest F →
      (edgeSpan F i j → (i, j) ∈ F) → edgeSpan F ≤ z.1 → edgeSpan F ≠ z.1 → ∃ e : Fin n × Fin n,
        z.1 e.1 e.2 ∧ ¬ edgeSpan F e.1 e.2 ∧ (∀ f ∈ F, ¬ Crosses e f) ∧
          (edgeSpan (insert e F) i j → (i, j) ∈ insert e F) by
    obtain ⟨T, hT, hP, hB⟩ := exists_isTree (P := fun F => edgeSpan F i j → (i, j) ∈ F)
      (fun h => absurd ((edgeSpan_le_iff.2 (by simp) : edgeSpan ∅ ≤ ⊥) h) hij.1) step hC
    exact ⟨T, hT, hP (hT.connected ▸ trivial), hB⟩
  intro F z hF hP hle hne
  by_cases hzij : z.1 i j ∧ ¬ edgeSpan F i j
  · refine ⟨(i, j), hzij.1, hzij.2, fun f _ h => ?_, fun _ => Finset.mem_insert_self _ _⟩
    obtain ⟨-, hadj⟩ := hij
    have := f.1.isLt
    have := f.2.isLt
    simp only [Crosses, Cyclic, Fin.lt_def] at h
    omega
  · obtain ⟨x₀, y₀, hz, hne'⟩ : ∃ x₀ y₀, z.1 x₀ y₀ ∧ ¬ edgeSpan F x₀ y₀ := by
      by_contra h
      push Not at h
      exact hne (le_antisymm hle fun x y hxy => h x y hxy)
    obtain ⟨x, y, hxy, hxy', -, -, hc⟩ :=
      exists_edge z hle i (fun _ => True) (fun _ _ => trivial) hz hne' trivial trivial
    refine ⟨(x, y), hxy, hxy', hc, fun h => Finset.mem_insert_of_mem (hP ?_)⟩
    push Not at hzij
    exact hzij ((edgeSpan_le_iff.2 fun f hf => (Finset.mem_insert.1 hf).elim (fun h => h ▸ hxy)
      fun hf => hle (edgeSpan_of_mem hf)) h)

/-- **A tree through a chain with a given leaf.** -/
theorem exists_isTree_leaf (i : Fin n) {C : Set (NoncrossingPartition n)}
    (hC : IsChain (· ≤ ·) C) :
    ∃ T, IsTree T ∧ (T.filter fun e => e.1 = i ∨ e.2 = i).card ≤ 1 ∧
      ∀ z ∈ C, ∃ B ⊆ T, edgeSpan B = z.1 := by
  classical
  refine exists_isTree (P := fun F => (F.filter fun e => e.1 = i ∨ e.2 = i).card ≤ 1)
    (by simp) (fun F z hF hP hle hne => ?_) hC
  obtain ⟨x₀, y₀, hz, hne'⟩ : ∃ x₀ y₀, z.1 x₀ y₀ ∧ ¬ edgeSpan F x₀ y₀ := by
    by_contra h
    push Not at h
    exact hne (le_antisymm hle fun x y hxy => h x y hxy)
  rcases (F.filter fun e => e.1 = i ∨ e.2 = i).eq_empty_or_nonempty with he | ⟨g, hg⟩
  · obtain ⟨x, y, hxy, hxy', -, -, hc⟩ :=
      exists_edge z hle i (fun _ => True) (fun _ _ => trivial) hz hne' trivial trivial
    refine ⟨(x, y), hxy, hxy', hc, ?_⟩
    rw [Finset.filter_insert]
    split_ifs <;> simp [he]
  · obtain ⟨hgF, hgi⟩ := Finset.mem_filter.1 hg
    obtain ⟨k, hki, hk⟩ : ∃ k, k ≠ i ∧ edgeSpan F i k := by
      rcases hgi with rfl | rfl
      exacts [⟨g.2, (hF.ne g hgF).symm, edgeSpan_of_mem hgF⟩,
        ⟨g.1, hF.ne g hgF, (edgeSpan F).symm (edgeSpan_of_mem hgF)⟩]
    obtain ⟨x₁, y₁, hx₁, hy₁, hz₁, hne₁⟩ :
        ∃ x₁ y₁, x₁ ≠ i ∧ y₁ ≠ i ∧ z.1 x₁ y₁ ∧ ¬ edgeSpan F x₁ y₁ := by
      by_cases hx : x₀ = i
      · subst hx
        exact ⟨k, y₀, hki, fun h => hne' (h ▸ (edgeSpan F).refl _),
          z.1.trans (z.1.symm (hle hk)) hz, fun h => hne' ((edgeSpan F).trans hk h)⟩
      by_cases hy : y₀ = i
      · subst hy
        exact ⟨x₀, k, hx, hki, z.1.trans hz (hle hk),
          fun h => hne' ((edgeSpan F).trans h ((edgeSpan F).symm hk))⟩
      exact ⟨x₀, y₀, hx, hy, hz, hne'⟩
    obtain ⟨x, y, hxy, hxy', hxi, hyi, hc⟩ :=
      exists_edge z hle i (· ≠ i) (fun _ h => h) hz₁ hne₁ hx₁ hy₁
    refine ⟨(x, y), hxy, hxy', hc, ?_⟩
    rw [Finset.filter_insert, if_neg (by simp [hxi, hyi])]
    exact hP

end NoncrossingPartition
