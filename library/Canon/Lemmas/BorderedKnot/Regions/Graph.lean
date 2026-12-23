/-
The parts of a finite graph and the orientation towards roots.
-/
import Canon.Lemmas.BorderedKnot.Regions.Incidence
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Logic.Relation

/-!
# Parts and roots of a finite graph

A connected part of a finite graph has at most one vertex more than edges, and no more vertices
than edges if it carries a cycle.  If every vertex of a graph is joined to a root and there are no
more edges than vertices that are not roots, the edges can be given to their ends so that every
vertex other than a root gets exactly one and the roots none.

## Main results

* `BorderedKnot.Regions.card_part_le`, `BorderedKnot.Regions.card_part_le_of_cycle`: the parts.
* `BorderedKnot.Regions.exists_toRoots`: the orientation.
-/

namespace BorderedKnot.Regions

open Module Finset

variable {E V C : Type*} [Fintype E] [Fintype V] [DecidableEq V] {tail head : E → V} {ψ : V → C}
  [DecidableEq C]

/-- The edges and vertices of one part, and the dimension of its cycles. -/
theorem card_part_add_finrank_le (hψ : ∀ e, ψ (tail e) = ψ (head e))
    (hloc : ∀ g ∈ LinearMap.ker (coboundary tail head), ∀ v v', ψ v = ψ v' → g v = g v')
    (r : C) :
    Fintype.card {v // ψ v = r} + finrank ℚ (LinearMap.ker
        (divergence (fun e : {e // ψ (head e) = r} => (⟨tail e, (hψ e).trans e.2⟩ : {v // ψ v = r}))
          fun e => ⟨head e, e.2⟩)) ≤
      Fintype.card {e // ψ (head e) = r} + 1 := by
  rw [Nat.add_comm, finrank_ker_divergence, Nat.add_comm _ 1, add_le_add_iff_right]
  rcases isEmpty_or_nonempty {v // ψ v = r} with hV | ⟨⟨v₀⟩⟩
  · rw [Module.finrank_zero_of_subsingleton]
    exact zero_le_one
  refine finrank_le_one_of_forall_eq_zero v₀ fun g hg h₀ => ?_
  have hG : (fun v => if h : ψ v = r then g ⟨v, h⟩ else 0) ∈
      LinearMap.ker (coboundary tail head) := by
    rw [LinearMap.mem_ker]
    funext e
    rw [coboundary_apply, Pi.zero_apply, sub_eq_zero]
    by_cases he : ψ (head e) = r
    · rw [dif_pos he, dif_pos ((hψ e).trans he)]
      have h₁ := congrFun (LinearMap.mem_ker.1 hg) ⟨e, he⟩
      rw [coboundary_apply, Pi.zero_apply, sub_eq_zero] at h₁
      exact h₁
    · rw [dif_neg he, dif_neg fun h => he ((hψ e).symm.trans h)]
  funext v
  have h₁ := hloc _ hG v.1 v₀.1 (v.2.trans v₀.2.symm)
  rw [dif_pos v.2, dif_pos v₀.2, Subtype.coe_eta, Subtype.coe_eta, h₀] at h₁
  exact h₁

/-- **A connected part has at most one vertex more than edges.** -/
theorem card_part_le (hψ : ∀ e, ψ (tail e) = ψ (head e))
    (hloc : ∀ g ∈ LinearMap.ker (coboundary tail head), ∀ v v', ψ v = ψ v' → g v = g v')
    (r : C) :
    Fintype.card {v // ψ v = r} ≤ Fintype.card {e // ψ (head e) = r} + 1 :=
  (Nat.le_add_right _ _).trans (card_part_add_finrank_le hψ hloc r)

/-- **A connected part with a cycle has no more vertices than edges.** -/
theorem card_part_le_of_cycle (hψ : ∀ e, ψ (tail e) = ψ (head e))
    (hloc : ∀ g ∈ LinearMap.ker (coboundary tail head), ∀ v v', ψ v = ψ v' → g v = g v')
    (r : C) {y : E → ℚ} (hy : divergence tail head y = 0) {e₀ : E} (he₀ : ψ (head e₀) = r)
    (hy₀ : y e₀ ≠ 0) :
    Fintype.card {v // ψ v = r} ≤ Fintype.card {e // ψ (head e) = r} := by
  have hle := card_part_add_finrank_le hψ hloc r
  suffices h : 1 ≤ finrank ℚ (LinearMap.ker
      (divergence (fun e : {e // ψ (head e) = r} => (⟨tail e, (hψ e).trans e.2⟩ : {v // ψ v = r}))
        fun e => ⟨head e, e.2⟩)) by omega
  set P := LinearMap.ker
    (divergence (fun e : {e // ψ (head e) = r} => (⟨tail e, (hψ e).trans e.2⟩ : {v // ψ v = r}))
      fun e => ⟨head e, e.2⟩) with hP
  have hmem : (fun e : {e // ψ (head e) = r} => y e) ∈ P := by
    rw [hP, LinearMap.mem_ker]
    funext v
    have h₁ := congrFun hy v.1
    rw [divergence_apply, Pi.zero_apply] at h₁
    rw [divergence_apply, Pi.zero_apply]
    refine Eq.trans ?_ h₁
    have key : ∀ f : E → V, (∀ e, f e = v.1 → ψ (head e) = r) → (∀ e, ψ (head e) = r → ψ (f e) = r) →
        (∑ e : {e // ψ (head e) = r}, if f e = v.1 then y e else 0) =
          ∑ e, if f e = v.1 then y e else 0 := by
      intro f h₂ _
      rw [← sum_subtype (univ.filter fun e => ψ (head e) = r) (fun e => by simp)
        fun e => if f e = v.1 then y e else 0, sum_filter]
      refine sum_congr rfl fun e _ => ?_
      by_cases hf : f e = v.1
      · simp [hf, h₂ e hf]
      · simp [hf]
    rw [← key tail (fun e h => (hψ e).symm.trans (h ▸ v.2)) (fun e h => (hψ e).trans h),
      ← key head (fun e h => h ▸ v.2) (fun _ h => h)]
    simp only [Subtype.ext_iff]
  have hne : (⟨_, hmem⟩ : P) ≠ 0 := fun h =>
    hy₀ (congrFun (congrArg Subtype.val h) ⟨e₀, he₀⟩)
  exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, hne⟩

/-- Two vertices joined by an edge of the set. -/
def Joined (tail head : E → V) (P : E → Prop) (a b : V) : Prop :=
  ∃ e, P e ∧ ((tail e = a ∧ head e = b) ∨ (head e = a ∧ tail e = b))

omit [Fintype E] [Fintype V] [DecidableEq V] in
/-- Joining is symmetric. -/
theorem Joined.symm {P : E → Prop} {a b : V} (h : Joined tail head P a b) :
    Joined tail head P b a := by
  obtain ⟨e, hP, h⟩ := h
  exact ⟨e, hP, h.symm.imp (fun h => ⟨h.2, h.1⟩) fun h => ⟨h.2, h.1⟩⟩

open Classical in
/-- **The orientation towards the roots.**  Among the edges in `P`, let every vertex be joined to
a root, and let the edges be at most as many as the other vertices.  Then every edge can be given
to its tail or its head so that a vertex gets exactly one edge if it is no root, and none if it
is. -/
theorem exists_toRoots (P : E → Prop) (root : V → Prop)
    (hreach : ∀ v, ∃ r, root r ∧ Relation.ReflTransGen (Joined tail head P) r v)
    (hcard : (univ.filter P).card + (univ.filter root).card ≤ Fintype.card V) :
    ∃ toTail : E → Bool, ∀ v,
      (univ.filter fun e => P e ∧ tail e = v ∧ toTail e = true).card +
          (univ.filter fun e => P e ∧ head e = v ∧ toTail e = false).card =
        if root v then 0 else 1 := by
  set W : ℕ → Set V := fun n => Nat.rec {v | root v}
    (fun _ s => s ∪ {v | ∃ u ∈ s, Joined tail head P u v}) n with hW
  have hmem : ∀ v, ∃ n, v ∈ W n := by
    intro v
    obtain ⟨r, hr, h⟩ := hreach v
    induction h with
    | refl => exact ⟨0, hr⟩
    | tail _ hj ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, Or.inr ⟨_, hn, hj⟩⟩
  let d : V → ℕ := fun v => Nat.find (hmem v)
  have hd : ∀ v n, v ∈ W n → d v ≤ n := fun v n h => Nat.find_min' (hmem v) h
  have hd₀ : ∀ v, d v ∈ Set.Iic 0 ↔ root v := fun v => by
    constructor
    · intro h
      have := Nat.find_spec (hmem v)
      rw [show Nat.find (hmem v) = 0 from Nat.le_zero.1 h] at this
      exact this
    · exact fun h => hd v 0 h
  have hparent : ∀ v : {v // ¬root v}, ∃ e, P e ∧
      ((tail e = v.1 ∧ d (head e) < d v.1) ∨ (head e = v.1 ∧ d (tail e) < d v.1)) := by
    intro v
    obtain ⟨n, hn⟩ : ∃ n, d v.1 = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h =>
      v.2 ((hd₀ v.1).1 (le_of_eq h))
    have := Nat.find_spec (hmem v.1)
    rw [show Nat.find (hmem v.1) = n + 1 from hn] at this
    rcases this with h | ⟨u, hu, e, he, h⟩
    · have := hd v.1 n h
      omega
    · have hlt : d u < d v.1 := by
        have := hd u n hu
        omega
      refine ⟨e, he, ?_⟩
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inr ⟨h₂, h₁ ▸ hlt⟩
      · exact Or.inl ⟨h₂, h₁ ▸ hlt⟩
  choose par hP hpar using hparent
  let f : {v // ¬root v} → {e // P e} := fun v => ⟨par v, hP v⟩
  have hinj : Function.Injective f := by
    intro v v' h
    have he : par v = par v' := congrArg Subtype.val h
    have h₁ := hpar v
    have h₂ := hpar v'
    rw [← he] at h₂
    refine Subtype.ext ?_
    rcases h₁ with ⟨a₁, b₁⟩ | ⟨a₁, b₁⟩ <;> rcases h₂ with ⟨a₂, b₂⟩ | ⟨a₂, b₂⟩
    · exact a₁.symm.trans a₂
    · rw [a₂] at b₁; rw [a₁] at b₂; omega
    · rw [a₂] at b₁; rw [a₁] at b₂; omega
    · exact a₁.symm.trans a₂
  have hbij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj,
      le_antisymm (Fintype.card_le_of_injective f hinj) ?_⟩
    rw [Fintype.card_subtype_compl, Fintype.card_subtype, Fintype.card_subtype]
    exact Nat.le_sub_of_add_le hcard
  refine ⟨fun e => decide (∃ v : {v // ¬root v}, par v = e ∧ tail e = v.1 ∧ d (head e) < d v.1),
    fun v => ?_⟩
  -- the edges given to a vertex are its parent edge
  have hA : ∀ e u, P e → (tail e = u ∧ (∃ v : {v // ¬root v}, par v = e ∧ tail e = v.1 ∧
      d (head e) < d v.1) ∨ head e = u ∧ ¬∃ v : {v // ¬root v}, par v = e ∧ tail e = v.1 ∧
        d (head e) < d v.1) → ∃ h : ¬root u, par ⟨u, h⟩ = e := by
    intro e u he h
    obtain ⟨v', hv'⟩ := hbij.2 ⟨e, he⟩
    have hv' : par v' = e := congrArg Subtype.val hv'
    rcases h with ⟨ht, v'', h₁, h₂, -⟩ | ⟨hh, hno⟩
    · exact ⟨(h₂.symm.trans ht) ▸ v''.2,
        (congrArg par (Subtype.ext (ht.symm.trans h₂))).trans h₁⟩
    · have h₁ := hpar v'
      rw [hv'] at h₁
      rcases h₁ with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
      · exact absurd ⟨v', hv', h₁, h₂⟩ hno
      · exact ⟨(h₁.symm.trans hh) ▸ v'.2,
          (congrArg par (Subtype.ext (hh.symm.trans h₁))).trans hv'⟩
  rw [← card_union_of_disjoint (disjoint_filter.2 fun e _ h₁ h₂ =>
    absurd (h₁.2.2.symm.trans h₂.2.2) (by decide))]
  by_cases hv : root v
  · rw [if_pos hv, card_eq_zero, eq_empty_iff_forall_notMem]
    intro e he
    simp only [mem_union, mem_filter, decide_eq_true_eq, decide_eq_false_iff_not] at he
    rcases he with ⟨-, h₁, h₂⟩ | ⟨-, h₁, h₂⟩
    · obtain ⟨h, -⟩ := hA e v h₁ (Or.inl h₂)
      exact h hv
    · obtain ⟨h, -⟩ := hA e v h₁ (Or.inr h₂)
      exact h hv
  · rw [if_neg hv, card_eq_one]
    refine ⟨par ⟨v, hv⟩, ext fun e => ?_⟩
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton, decide_eq_true_eq,
      decide_eq_false_iff_not]
    constructor
    · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
      · obtain ⟨_, h⟩ := hA e v h₁ (Or.inl h₂)
        exact h.symm
      · obtain ⟨_, h⟩ := hA e v h₁ (Or.inr h₂)
        exact h.symm
    · rintro rfl
      rcases hpar ⟨v, hv⟩ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨hP _, h₁, ⟨v, hv⟩, rfl, h₁, h₂⟩
      · refine Or.inr ⟨hP _, h₁, ?_⟩
        rintro ⟨v', hv', h₃, h₄⟩
        obtain rfl : v' = ⟨v, hv⟩ := hinj (Subtype.ext hv')
        dsimp only at h₃ h₄
        rw [h₁] at h₄
        rw [h₃] at h₂
        omega

end BorderedKnot.Regions
