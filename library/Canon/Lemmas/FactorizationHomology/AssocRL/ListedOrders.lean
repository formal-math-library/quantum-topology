/-
Linear orders of a finite type as lists of its elements.
-/
import Canon.Lemmas.FactorizationHomology.AssocRL.Operad
import Mathlib.Data.Fintype.Sort
import Mathlib.Order.Lattice

/-!
# Multimorphisms of `AssocRL` as linear orders

A linear order of a finite type is the list of its elements in increasing order.  So the
multimorphisms of `AssocRL`, which are given by lists, are linear orders.

## Main definitions and results

* `ComparisonTheorems.IntervalAlgebra.AssocRL.Listing.equiv`: the linear orders of a finite type are the
  lists in which every element occurs once.
* `ComparisonTheorems.IntervalAlgebra.AssocRL.Operators.activeEquiv`: the multimorphisms from a colouring
  to a colour as linear orders.
* `ComparisonTheorems.IntervalAlgebra.AssocRL.Operators.idxOf_fibre_comp_lt_iff`: the fibres of a
  composite are ordered lexicographically.
-/

universe w

open CategoryTheory

namespace ComparisonTheorems.IntervalAlgebra.AssocRL

/-- A linear order of all elements but at most one extends uniquely to a linear order of all
elements in which the other element is the least one. -/
theorem existsUnique_linearOrder_least {I S : Type*} [LinearOrder S] {φ : S → I}
    (hφ : Function.Injective φ) (h : (Set.range φ)ᶜ.Subsingleton) :
    ∃! o : LinearOrder I, (∀ i ∉ Set.range φ, ∀ j, o.le i j) ∧ ∀ a b, o.le (φ a) (φ b) ↔ a ≤ b := by
  classical
  let g : I → WithBot S := Function.partialInv φ
  have hg : ∀ (a : S) i, g i = a ↔ φ a = i := hφ.isPartialInv
  have hb : ∀ i ∉ Set.range φ, g i = ⊥ := fun i hi =>
    Option.eq_none_iff_forall_ne_some.2 fun a ha => hi ⟨a, (hg a i).1 ha⟩
  have hinj : Function.Injective g := fun i j hij => by
    by_cases hi : i ∈ Set.range φ
    · obtain ⟨a, rfl⟩ := hi
      exact (hg a j).1 (hij.symm.trans ((hg a _).2 rfl))
    · by_cases hj : j ∈ Set.range φ
      · obtain ⟨a, rfl⟩ := hj
        exact ((hg a i).1 (hij.trans ((hg a _).2 rfl))).symm
      · exact h hi hj
  refine ⟨LinearOrder.lift' g hinj, ⟨fun i hi j => ?_, fun a b => ?_⟩, fun o ⟨h₁, h₂⟩ => ?_⟩
  · change g i ≤ g j
    rw [hb i hi]
    exact bot_le
  · change g _ ≤ g _ ↔ _
    rw [(hg a _).2 rfl, (hg b _).2 rfl, WithBot.coe_le_coe]
  · refine LinearOrder.ext fun i j => ?_
    change _ ↔ g i ≤ g j
    by_cases hi : i ∈ Set.range φ
    · obtain ⟨a, rfl⟩ := hi
      by_cases hj : j ∈ Set.range φ
      · obtain ⟨b, rfl⟩ := hj
        rw [(hg a _).2 rfl, (hg b _).2 rfl, WithBot.coe_le_coe]
        exact h₂ a b
      · rw [(hg a _).2 rfl, hb j hj]
        exact iff_of_false (fun h' => hj (o.le_antisymm _ _ h' (h₁ j hj _) ▸ ⟨a, rfl⟩))
          (WithBot.not_coe_le_bot a)
    · rw [hb i hi]
      exact iff_of_true (h₁ i hi j) bot_le

/-- A linear order of all elements but at most one extends uniquely to a linear order of all
elements in which the other element is the greatest one. -/
theorem existsUnique_linearOrder_greatest {I S : Type*} [LinearOrder S] {φ : S → I}
    (hφ : Function.Injective φ) (h : (Set.range φ)ᶜ.Subsingleton) :
    ∃! o : LinearOrder I, (∀ i ∉ Set.range φ, ∀ j, o.le j i) ∧ ∀ a b, o.le (φ a) (φ b) ↔ a ≤ b := by
  obtain ⟨o, ⟨h₁, h₂⟩, h₃⟩ := existsUnique_linearOrder_least (S := Sᵒᵈ) hφ h
  refine ⟨@OrderDual.instLinearOrder I o, ⟨h₁, fun a b => h₂ b a⟩, fun o' ⟨h₁', h₂'⟩ => ?_⟩
  have := h₃ (@OrderDual.instLinearOrder I o') ⟨h₁', fun a b => h₂' b a⟩
  exact LinearOrder.ext fun i j => (congrArg (fun o : LinearOrder I => o.le j i) this).to_iff

/-- In a list without repetition every element is listed after those before it. -/
theorem pairwise_idxOf_lt {I : Type*} [DecidableEq I] {l : List I} (h : l.Nodup) :
    l.Pairwise fun i j => l.idxOf i < l.idxOf j := by
  refine List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_
  rwa [h.idxOf_getElem, h.idxOf_getElem]

/-- An element is related to those listed after it. -/
theorem rel_of_idxOf_lt {I : Type*} [DecidableEq I] {l : List I} {r : I → I → Prop}
    (h : l.Pairwise r) {i j : I} (hj : j ∈ l) (hij : l.idxOf i < l.idxOf j) : r i j := by
  have hj' := List.idxOf_lt_length_iff.2 hj
  have := List.pairwise_iff_getElem.1 h _ _ (hij.trans hj') hj' hij
  rwa [List.getElem_idxOf, List.getElem_idxOf] at this

/-- The lists of elements of a type in which every element occurs once. -/
abbrev Listing (I : Type*) : Type _ :=
  {l : List I // l.Nodup ∧ ∀ i, i ∈ l}

namespace Listing

variable {I : Type*}

/-- The linear order in which the elements are listed. -/
abbrev order [DecidableEq I] (l : Listing I) : LinearOrder I :=
  LinearOrder.lift' (fun i => l.1.idxOf i) fun i _ h => (List.idxOf_inj (l.2.2 i)).1 h

/-- The elements in increasing order. -/
def ofOrder (I : Type*) [Fintype I] [LinearOrder I] : Listing I :=
  ⟨Finset.univ.sort (· ≤ ·), Finset.sort_nodup _ _,
    fun i => (Finset.mem_sort _).2 (Finset.mem_univ i)⟩

/-- The list of a linear order is increasing. -/
theorem pairwise_ofOrder [Fintype I] [LinearOrder I] : (ofOrder I).1.Pairwise (· ≤ ·) :=
  Finset.pairwise_sort _ _

/-- A list is increasing for the linear order that it defines. -/
theorem pairwise_order [DecidableEq I] (l : Listing I) : l.1.Pairwise l.order.le :=
  (pairwise_idxOf_lt l.2.1).imp fun h => (show l.1.idxOf _ ≤ l.1.idxOf _ from h.le)

/-- The linear order of the increasing list of the elements is the given one. -/
theorem order_ofOrder [Fintype I] [o : LinearOrder I] : (ofOrder I).order = o := by
  have key : ∀ i j, (ofOrder I).order.le i j → i ≤ j := fun i j h => by
    rcases lt_or_eq_of_le (show List.idxOf i _ ≤ List.idxOf j _ from h) with h | h
    · exact rel_of_idxOf_lt pairwise_ofOrder ((ofOrder I).2.2 j) h
    · exact ((List.idxOf_inj ((ofOrder I).2.2 i)).1 h).le
  refine LinearOrder.ext fun i j => ⟨key i j, fun h => ?_⟩
  rcases (ofOrder I).order.le_total i j with h' | h'
  · exact h'
  · exact le_antisymm h (key j i h') ▸ (ofOrder I).order.le_refl i

/-- The increasing list for the linear order that a list defines is this list. -/
theorem ofOrder_order [Fintype I] [DecidableEq I] (l : Listing I) : @ofOrder I _ l.order = l :=
  Subtype.ext (List.Perm.eq_of_pairwise (le := l.order.le)
    (fun i j _ _ h h' => l.order.le_antisymm i j h h') (@pairwise_ofOrder I _ l.order)
    l.pairwise_order ((List.perm_ext_iff_of_nodup (@ofOrder I _ l.order).2.1 l.2.1).2 fun i =>
      ⟨fun _ => l.2.2 i, fun _ => (@ofOrder I _ l.order).2.2 i⟩))

/-- The linear orders of a finite type are the lists in which every element occurs once. -/
def equiv (I : Type*) [Fintype I] [DecidableEq I] : Listing I ≃ LinearOrder I where
  toFun l := l.order
  invFun o := @ofOrder I _ o
  left_inv := ofOrder_order
  right_inv o := by convert @order_ofOrder I _ o

/-- The first element of the list is the least one. -/
theorem head?_eq_some_iff [DecidableEq I] (l : Listing I) (i : I) :
    l.1.head? = some i ↔ ∀ j, l.order.le i j := by
  obtain ⟨l, hl, hm⟩ := l
  rcases l with _ | ⟨k, l⟩
  · exact absurd (hm i) List.not_mem_nil
  · change some k = some i ↔ ∀ j, (k :: l).idxOf i ≤ (k :: l).idxOf j
    refine ⟨fun h j => ?_, fun h => congrArg some ((List.idxOf_inj (hm k)).1 ?_)⟩
    · rw [Option.some.inj h, List.idxOf_cons_self]
      exact Nat.zero_le _
    · have := h k
      rw [List.idxOf_cons_self] at this ⊢
      exact (Nat.le_zero.1 this).symm

/-- The last element of the list is the greatest one. -/
theorem getLast?_eq_some_iff [DecidableEq I] (l : Listing I) (i : I) :
    l.1.getLast? = some i ↔ ∀ j, l.order.le j i := by
  obtain ⟨l, hl, hm⟩ := l
  rcases l.eq_nil_or_concat' with rfl | ⟨l, k, rfl⟩
  · exact absurd (hm i) List.not_mem_nil
  · have hk : k ∉ l := fun h => List.disjoint_of_nodup_append hl h (List.mem_singleton_self k)
    have hi : (l ++ [k]).idxOf k = l.length := by
      rw [List.idxOf_append_of_notMem hk, List.idxOf_cons_self, Nat.add_zero]
    have hle : ∀ j, (l ++ [k]).idxOf j ≤ l.length := fun j => by
      have := List.idxOf_lt_length_iff.2 (hm j)
      rw [List.length_append, List.length_singleton] at this
      exact Nat.lt_succ_iff.1 this
    rw [List.getLast?_concat]
    change some k = some i ↔ ∀ j, (l ++ [k]).idxOf j ≤ (l ++ [k]).idxOf i
    refine ⟨fun h j => ?_, fun h => congrArg some ((List.idxOf_inj (hm k)).1 ?_)⟩
    · rw [← Option.some.inj h, hi]
      exact hle j
    · exact le_antisymm (h k) ((hle i).trans_eq hi.symm)

/-- The conditions on a multimorphism, for the linear order that a list gives. -/
theorem isMultimorphism_iff [DecidableEq I] (l : Listing I) {σ : I → Colour} {c : Colour} :
    IsMultimorphism σ l.1 c ↔ ∀ i, (σ i = .M ∨ σ i = c) ∧ (σ i = .L → ∀ j, l.order.le i j) ∧
      (σ i = .R → ∀ j, l.order.le j i) := by
  refine forall_congr' fun i => ?_
  rw [head?_eq_some_iff, getLast?_eq_some_iff]
  exact ⟨fun h => h (l.2.2 i), fun h _ => h⟩

end Listing

namespace Operators

/-- The morphisms to one colour that send no point to the base point are the linear orders of their
source that are multimorphisms. -/
def activeEquiv {n : ℕ} (σ : Fin n → Colour) (c : Colour) :
    {f : of.{w} σ ⟶ of ![c] // ∀ i, f.map i = some 0} ≃
      {l : Listing (Fin n) // IsMultimorphism σ l.1 c} where
  toFun f := ⟨⟨f.1.fibre 0, f.1.nodup_fibre _, fun i => f.1.mem_fibre.2 (f.2 i)⟩,
    f.1.isMultimorphism 0⟩
  invFun l := ⟨⟨(fun _ => some 0, fun _ => l.1.1), Fin.forall_fin_one.2
    ⟨l.1.2.1, fun i => iff_of_true (l.1.2.2 i) rfl, l.2⟩⟩, fun _ => rfl⟩
  left_inv _ := Subtype.ext (hom_ext_fibre (funext (Fin.forall_fin_one.2 rfl)))
  right_inv _ := rfl

variable {X Y Z : Operators.{w}}

/-- Morphisms compose by concatenation of linear orders: in a fibre of a composite, one element
comes before another if its image comes before the image of the other, or if the images are equal
and it comes before the other in the fibre over this image. -/
theorem idxOf_fibre_comp_lt_iff (f : X ⟶ Y) (g : Y ⟶ Z) {i i' : Fin X.card} {j j' : Fin Y.card}
    {k : Fin Z.card} (hi : i ∈ f.fibre j) (hi' : i' ∈ f.fibre j') (hj : j ∈ g.fibre k)
    (hj' : j' ∈ g.fibre k) : ((f ≫ g).fibre k).idxOf i < ((f ≫ g).fibre k).idxOf i' ↔
      (g.fibre k).idxOf j < (g.fibre k).idxOf j' ∨
        j = j' ∧ (f.fibre j).idxOf i < (f.fibre j).idxOf i' := by
  have hf : ∀ {a b c}, a ∈ f.fibre b → a ∈ f.fibre c → b = c := fun hb hc =>
    Option.some.inj ((f.mem_fibre.1 hb).symm.trans (f.mem_fibre.1 hc))
  have key : ((f ≫ g).fibre k).Pairwise fun a a' => ∀ b b', a ∈ f.fibre b → a' ∈ f.fibre b' →
      (g.fibre k).idxOf b < (g.fibre k).idxOf b' ∨
        b = b' ∧ (f.fibre b).idxOf a < (f.fibre b).idxOf a' := by
    refine List.pairwise_flatMap.2 ⟨fun b _ => ?_, ?_⟩
    · refine (pairwise_idxOf_lt (f.nodup_fibre b)).imp_of_mem fun ha ha' h c c' hc hc' => ?_
      obtain rfl := hf ha hc
      exact .inr ⟨hf ha' hc', h⟩
    · refine (pairwise_idxOf_lt (g.nodup_fibre k)).imp fun h a ha a' ha' c c' hc hc' => .inl ?_
      rwa [← hf ha hc, ← hf ha' hc']
  have hm : ∀ {a b}, a ∈ f.fibre b → b ∈ g.fibre k → a ∈ (f ≫ g).fibre k := fun h h' =>
    List.mem_flatMap.2 ⟨_, h', h⟩
  refine ⟨fun h => rel_of_idxOf_lt key (hm hi' hj') h j j' hi hi', fun h => ?_⟩
  by_contra h'
  rcases (not_lt.1 h').lt_or_eq with h' | h'
  · have h'' := rel_of_idxOf_lt key (hm hi hj) h' j' j hi' hi
    obtain h | ⟨rfl, h⟩ := h
    · exact h''.elim h.not_gt fun h'' => (h''.1 ▸ h).false
    · exact h''.elim (lt_irrefl _) fun h'' => h.not_gt h''.2
  · obtain rfl := (List.idxOf_inj (hm hi' hj')).1 h'
    obtain rfl := hf hi hi'
    simp at h

end Operators

end ComparisonTheorems.IntervalAlgebra.AssocRL
