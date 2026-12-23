/-
Contracting an edge of a triangulated sphere.
-/
import Canon.Bridge.Proofs.SimplicialComplex.SphereFan.OrientedSphere

/-!
# Contraction of an edge

An edge whose ends have just two common neighbours, with no triangle pair closing a tetrahedron,
may be contracted: the two triangles at the edge go, the other triangles are relabelled, and
what remains is an oriented sphere again.

## Main definitions

* `Canon.TriangleSurface.merge`, `Canon.TriangleSurface.contractEdge`,
  `Canon.TriangleSurface.contractPos`: the relabelling, the triangles, their orientation.

## Main results

* `Canon.TriangleSurface.IsContractible.isOrientedSphere`.
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [DecidableEq α]

/-- The relabelling that sends `v` to `u`. -/
def merge (u v : α) : α → α := fun x => if x = v then u else x

/-- The triangles away from the edge `uv`, relabelled. -/
def contractEdge (T : Finset (Finset α)) (u v : α) : Finset (Finset α) :=
  (T.filter fun t => ¬({u, v} : Finset α) ⊆ t).image (image (merge u v))

/-- The positive orders of the relabelled triangles. -/
def contractPos (T : Finset (Finset α)) (pos : α → α → α → Prop) (u v : α) (x y z : α) : Prop :=
  ∃ x₀ y₀ z₀, ({x₀, y₀, z₀} : Finset α) ∈ T ∧ ¬({u, v} : Finset α) ⊆ {x₀, y₀, z₀} ∧
    merge u v x₀ = x ∧ merge u v y₀ = y ∧ merge u v z₀ = z ∧ pos x₀ y₀ z₀

/-- The edge `uv` with its triangles `uva`, `uvb` may be contracted. -/
structure IsContractible (T : Finset (Finset α)) (pos : α → α → α → Prop) (u v a b : α) : Prop
    extends IsOrientedSphere T pos where
  mem_left : ({u, v, a} : Finset α) ∈ T
  mem_right : ({u, v, b} : Finset α) ∈ T
  ne' : a ≠ b
  common : ∀ q, ({u, q} : Finset α) ∈ edges T → ({v, q} : Finset α) ∈ edges T → q = a ∨ q = b
  not_tetrahedron : ¬(({u, a, b} : Finset α) ∈ T ∧ ({v, a, b} : Finset α) ∈ T)

theorem merge_of_ne {u v x : α} (hx : x ≠ v) : merge u v x = x := if_neg hx

theorem merge_self (u v : α) : merge u v v = u := if_pos rfl

/-- Two points with one label are equal or the ends of the edge. -/
theorem eq_or_of_merge_eq {u v x y : α} (h : merge u v x = merge u v y) :
    x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  unfold merge at h
  by_cases h1 : x = v <;> by_cases h2 : y = v <;> simp [h1, h2] at h ⊢ <;> grind

/-- The image of a set without `v` is itself. -/
theorem image_merge_of_notMem {u v : α} {s : Finset α} (hv : v ∉ s) : s.image (merge u v) = s :=
  (image_congr fun x hx => merge_of_ne (u := u) fun (e : x = v) => hv (e ▸ hx)).trans image_id

/-- The image of a set with `v`. -/
theorem image_merge_of_mem {u v : α} {s : Finset α} (hv : v ∈ s) :
    s.image (merge u v) = insert u (s.erase v) := by
  conv_lhs => rw [← insert_erase hv]
  rw [image_insert, merge_self, image_merge_of_notMem (notMem_erase v s)]

/-- Membership among the relabelled triangles. -/
theorem mem_contractEdge {T : Finset (Finset α)} {u v : α} {t' : Finset α} : t' ∈ contractEdge T u v ↔
    ∃ t ∈ T, ¬({u, v} : Finset α) ⊆ t ∧ t.image (merge u v) = t' := by
  simp only [contractEdge, mem_image, mem_filter, and_assoc]

namespace IsContractible

variable {T : Finset (Finset α)} {pos : α → α → α → Prop} {u v a b : α}
  (h : IsContractible T pos u v a b)
include h

theorem ne_ends : u ≠ v := (h.ne h.mem_left).1

theorem card_uv : ({u, v} : Finset α).card = 2 := card_pair h.ne_ends

/-- A triangle at both ends is one of the two at the edge. -/
theorem eq_of_subset {t : Finset α} (ht : t ∈ T) (huv : ({u, v} : Finset α) ⊆ t) :
    t = {u, v, a} ∨ t = {u, v, b} := by
  refine h.eq_or_eq h.card_uv h.mem_left h.mem_right (fun e => ?_) (by simp [insert_subset_iff])
    (by simp [insert_subset_iff]) ht huv
  obtain ⟨-, hva, hua⟩ := h.ne h.mem_left
  have : a ∈ ({u, v, b} : Finset α) := e ▸ by simp
  simp [hua.symm, hva.symm, h.ne'] at this

/-- A triangle at both ends is `uvx` with `x` one of `a`, `b`. -/
theorem exists_of_subset {t : Finset α} (ht : t ∈ T) (huv : ({u, v} : Finset α) ⊆ t) :
    ∃ x, (x = a ∨ x = b) ∧ t = {u, v, x} := by
  rcases h.eq_of_subset ht huv with e | e
  exacts [⟨a, .inl rfl, e⟩, ⟨b, .inr rfl, e⟩]

/-- The labels of a triangle off the edge are distinct. -/
theorem injOn {t : Finset α} (ht : ¬({u, v} : Finset α) ⊆ t) :
    Set.InjOn (merge u v) (t : Set α) := by
  intro x hx y hy hxy
  rcases eq_or_of_merge_eq hxy with e | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact e
  · exact absurd (insert_subset hx (singleton_subset_iff.2 hy)) ht
  · exact absurd (insert_subset hy (singleton_subset_iff.2 hx)) ht

/-- Relabelling separates the triangles off the edge. -/
theorem image_inj {s t : Finset α} (hs : s ∈ T) (ht : t ∈ T) (hs0 : ¬({u, v} : Finset α) ⊆ s)
    (ht0 : ¬({u, v} : Finset α) ⊆ t) (he : s.image (merge u v) = t.image (merge u v)) : s = t := by
  have key : ∀ {s t : Finset α}, s ∈ T → t ∈ T → ¬({u, v} : Finset α) ⊆ t → v ∈ t → v ∉ s →
      s.image (merge u v) = t.image (merge u v) → False := by
    intro s t hs ht ht0 hvt hvs he
    rw [image_merge_of_notMem hvs, image_merge_of_mem hvt] at he
    obtain ⟨x, y, hxy, hpair⟩ := card_eq_two.1
      (show (t.erase v).card = 2 by rw [card_erase_of_mem hvt, h.card_eq t ht])
    have hut : u ∉ t := fun hu => ht0 (insert_subset hu (singleton_subset_iff.2 hvt))
    have hm : ∀ z ∈ t.erase v, z = a ∨ z = b := by
      intro z hz
      obtain ⟨hzv, hzt⟩ := mem_erase.1 hz
      refine h.common z (mem_edges_of_subset hs (card_pair fun e => hut (e ▸ hzt)) ?_)
        (mem_edges_of_subset ht (card_pair hzv.symm) (by simp [insert_subset_iff, hvt, hzt]))
      rw [he]
      simp [insert_subset_iff, hz]
    have hab : t.erase v = {a, b} := eq_of_subset_of_card_le (fun z hz => by simpa using hm z hz)
      (by rw [card_pair h.ne', hpair, card_pair hxy])
    exact h.not_tetrahedron ⟨by rwa [he, hab] at hs, by rwa [← hab, insert_erase hvt]⟩
  by_cases hvs : v ∈ s <;> by_cases hvt : v ∈ t
  · rw [image_merge_of_mem hvs, image_merge_of_mem hvt] at he
    have hus : u ∉ s.erase v := fun hu =>
      hs0 (insert_subset (mem_of_mem_erase hu) (singleton_subset_iff.2 hvs))
    have hut : u ∉ t.erase v := fun hu =>
      ht0 (insert_subset (mem_of_mem_erase hu) (singleton_subset_iff.2 hvt))
    rw [← insert_erase hvs, ← insert_erase hvt, ← erase_insert hus, he, erase_insert hut]
  · exact (key ht hs hs0 hvs hvt he.symm).elim
  · exact (key hs ht ht0 hvt hvs he).elim
  · rwa [image_merge_of_notMem hvs, image_merge_of_notMem hvt] at he

/-- Every triangle has its labels in a relabelled one. -/
theorem exists_image_subset {p : Finset α} (hp : p ∈ T) :
    ∃ t' ∈ contractEdge T u v, p.image (merge u v) ⊆ t' := by
  by_cases hp0 : ({u, v} : Finset α) ⊆ p
  swap
  · exact ⟨_, mem_contractEdge.2 ⟨p, hp, hp0, rfl⟩, subset_rfl⟩
  obtain ⟨x, hx, rfl⟩ := h.exists_of_subset hp hp0
  obtain ⟨-, hvx, hux⟩ := h.ne hp
  obtain ⟨t, ht, hne, hsub⟩ := h.exists_other (card_pair hvx) hp (by simp)
  have ht0 : ¬({u, v} : Finset α) ⊆ t := fun hh => hne
    (eq_of_subset_of_card_le (insert_subset (hh (mem_insert_self u _)) hsub)
      (by rw [h.card_eq t ht, h.card_eq _ hp])).symm
  refine ⟨_, mem_contractEdge.2 ⟨t, ht, ht0, rfl⟩, ?_⟩
  simp only [image_insert, image_singleton, merge_self, merge_of_ne h.ne_ends,
    insert_subset_iff, singleton_subset_iff]
  exact ⟨mem_image.2 ⟨v, hsub (by simp), merge_self u v⟩,
    mem_image.2 ⟨v, hsub (by simp), merge_self u v⟩,
    mem_image_of_mem _ (hsub (by simp))⟩

/-- An edge other than the contracted one keeps two labels. -/
theorem card_image_edge {e : Finset α} (he : e.card = 2) (hne : e ≠ {u, v}) :
    (e.image (merge u v)).card = 2 := by
  rw [card_image_of_injOn (h.injOn fun hh => hne
    (eq_of_subset_of_card_le hh (by rw [he, h.card_uv])).symm), he]

/-- The triangles over an edge of the contraction: those at its one lift, or the outer two at
`ua`, `va` or at `ub`, `vb`. -/
theorem filter_contract {e' : Finset α} (he' : e' ∈ edges (contractEdge T u v)) :
    (∃ e ∈ edges T, e ≠ {u, v} ∧ e ≠ {v, a} ∧ e ≠ {v, b} ∧ e.image (merge u v) = e' ∧
      (T.filter fun t => ¬({u, v} : Finset α) ⊆ t ∧ e' ⊆ t.image (merge u v)) =
        T.filter (e ⊆ ·)) ∨
    ∃ x p q, (x = a ∨ x = b) ∧ e' = {u, x} ∧ p ≠ q ∧ ({u, v, x} : Finset α) ∈ T ∧
      T.filter ({u, x} ⊆ ·) = {{u, v, x}, p} ∧ T.filter ({v, x} ⊆ ·) = {{u, v, x}, q} ∧
      ({u, v, x} : Finset α) ≠ p ∧ ({u, v, x} : Finset α) ≠ q ∧
      (T.filter fun t => ¬({u, v} : Finset α) ⊆ t ∧ e' ⊆ t.image (merge u v)) = {p, q} := by
  classical
  obtain ⟨hc', t', ht', het'⟩ := mem_edges.1 he'
  obtain ⟨t, ht, ht0, rfl⟩ := mem_contractEdge.1 ht'
  obtain ⟨-, hva, hua⟩ := h.ne h.mem_left
  obtain ⟨-, hvb, hub⟩ := h.ne h.mem_right
  by_cases hue : u ∈ e'
  swap
  · -- the edge avoids the merged vertex
    left
    have hve : v ∉ e' := fun hv => by
      obtain ⟨y, -, hy⟩ := mem_image.1 (het' hv)
      unfold merge at hy
      split_ifs at hy with h1
      exacts [h.ne_ends hy, h1 hy]
    have hiff : ∀ s : Finset α, e' ⊆ s.image (merge u v) ↔ e' ⊆ s := by
      refine fun s => ⟨fun hs z hz => ?_, fun hs z hz => mem_image.2 ⟨z, hs hz,
        merge_of_ne fun e => hve (e ▸ hz)⟩⟩
      obtain ⟨y, hy, hyz⟩ := mem_image.1 (hs hz)
      rcases eq_or_ne y v with rfl | hne
      · rw [merge_self] at hyz
        exact absurd (hyz ▸ hz) hue
      · rwa [← hyz, merge_of_ne hne]
    refine ⟨e', mem_edges_of_subset ht hc' ((hiff t).1 het'), fun e => hue (by simp [e]),
      fun e => hve (by simp [e]), fun e => hve (by simp [e]), image_merge_of_notMem hve, ?_⟩
    refine filter_congr fun s hs => ⟨fun hh => (hiff s).1 hh.2, fun hh => ⟨fun huv => ?_,
      (hiff s).2 hh⟩⟩
    have hd : Disjoint ({u, v} : Finset α) e' := by simp [hue, hve]
    have := card_le_card (union_subset huv hh)
    rw [card_union_of_disjoint hd, h.card_uv, hc', h.card_eq s hs] at this
    omega
  obtain ⟨x, hxu, hx⟩ := exists_eq_insert (singleton_subset_iff.2 hue)
    (by rw [hc', card_singleton])
  rw [mem_singleton] at hxu
  rw [Finset.pair_comm x u] at hx
  subst hx
  have hxv : x ≠ v := fun e => by
    obtain ⟨y, -, hy⟩ := mem_image.1 (het' (show x ∈ ({u, x} : Finset α) by simp))
    rw [e] at hy
    unfold merge at hy
    split_ifs at hy with h1
    exacts [h.ne_ends hy, h1 hy]
  have hiff : ∀ s : Finset α, ({u, x} : Finset α) ⊆ s.image (merge u v) ↔
      ({u, x} : Finset α) ⊆ s ∨ ({v, x} : Finset α) ⊆ s := by
    intro s
    simp only [insert_subset_iff, singleton_subset_iff, mem_image]
    constructor
    · rintro ⟨⟨y, hy, hyu⟩, z, hz, hzx⟩
      have hzv : z ≠ v := fun e => hxu (by rw [← hzx, e, merge_self])
      rw [merge_of_ne hzv] at hzx
      subst hzx
      rcases eq_or_ne y v with rfl | hne
      · exact .inr ⟨hy, hz⟩
      · rw [merge_of_ne hne] at hyu
        exact .inl ⟨hyu ▸ hy, hz⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨u, h1, merge_of_ne h.ne_ends⟩, x, h2, merge_of_ne hxv⟩
      · exact ⟨⟨v, h1, merge_self u v⟩, x, h2, merge_of_ne hxv⟩
  by_cases hxab : x = a ∨ x = b
  · right
    have hT : ({u, v, x} : Finset α) ∈ T := by
      rcases hxab with rfl | rfl
      exacts [h.mem_left, h.mem_right]
    obtain ⟨p, hp, hpne, hpsub⟩ := h.exists_other (card_pair (Ne.symm hxu)) hT
      (show ({u, x} : Finset α) ⊆ {u, v, x} by simp [insert_subset_iff])
    obtain ⟨q, hq, hqne, hqsub⟩ := h.exists_other (card_pair (Ne.symm hxv)) hT
      (show ({v, x} : Finset α) ⊆ {u, v, x} by simp)
    have hfull : ∀ s ∈ T, u ∈ s → v ∈ s → x ∈ s → s = {u, v, x} := fun s hs h1 h2 h3 =>
      (eq_of_subset_of_card_le (by simp [insert_subset_iff, h1, h2, h3])
        (by rw [h.card_eq s hs, h.card_eq _ hT])).symm
    have hpq : p ≠ q := fun e => hpne (hfull p hp (hpsub (by simp)) (e ▸ hqsub (by simp))
      (hpsub (by simp)))
    have hu1 := h.filter_eq_pair (card_pair (Ne.symm hxu)) hT hp hpne.symm
      (by simp [insert_subset_iff]) hpsub
    have hv1 := h.filter_eq_pair (card_pair (Ne.symm hxv)) hT hq hqne.symm
      (by simp) hqsub
    refine ⟨x, p, q, hxab, rfl, hpq, hT, hu1, hv1, hpne.symm, hqne.symm, ?_⟩
    ext s
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hs, hs0, hsub⟩
      rcases (hiff s).1 hsub with hh | hh
      · have : s ∈ T.filter ({u, x} ⊆ ·) := mem_filter.2 ⟨hs, hh⟩
        rw [hu1, mem_insert, mem_singleton] at this
        exact this.elim (fun e => absurd (by simp [e, insert_subset_iff]) hs0) .inl
      · have : s ∈ T.filter ({v, x} ⊆ ·) := mem_filter.2 ⟨hs, hh⟩
        rw [hv1, mem_insert, mem_singleton] at this
        exact this.elim (fun e => absurd (by simp [e, insert_subset_iff]) hs0) .inr
    · rintro (rfl | rfl)
      · exact ⟨hp, fun hh => hpne (hfull _ hp (hpsub (by simp)) (hh (by simp)) (hpsub (by simp))),
          (hiff _).2 (.inl hpsub)⟩
      · exact ⟨hq, fun hh => hqne (hfull _ hq (hh (by simp)) (hqsub (by simp)) (hqsub (by simp))),
          (hiff _).2 (.inr hqsub)⟩
  · -- only one lift is an edge
    left
    rw [not_or] at hxab
    have hnot : ∀ s ∈ T, ({u, v} : Finset α) ⊆ s → x ∉ s := by
      intro s hs huv hxs
      obtain ⟨y, hy, rfl⟩ := h.exists_of_subset hs huv
      simp only [mem_insert, mem_singleton, hxu, hxv, false_or] at hxs
      rcases hy with rfl | rfl <;> simp [hxs] at hxab
    have hone : ¬(({u, x} : Finset α) ∈ edges T ∧ ({v, x} : Finset α) ∈ edges T) :=
      fun hh => (h.common x hh.1 hh.2).elim hxab.1 hxab.2
    have hfilter : ∀ z w, ({z, w} : Finset α) = {u, v} → ({z, x} : Finset α) ∈ edges T →
        (T.filter fun s => ¬({u, v} : Finset α) ⊆ s ∧ ({u, x} : Finset α) ⊆ s.image (merge u v)) =
          T.filter ({z, x} ⊆ ·) := by
      intro z w hzw hz
      have hzuv : z = u ∨ z = v := by
        have : z ∈ ({u, v} : Finset α) := hzw ▸ mem_insert_self z _
        simpa using this
      refine filter_congr fun s hs => ?_
      constructor
      · rintro ⟨-, hsub⟩
        rcases (hiff s).1 hsub with hh | hh <;> rcases hzuv with rfl | rfl
        · exact hh
        · exact absurd ⟨mem_edges_of_subset hs (card_pair (Ne.symm hxu)) hh, hz⟩ hone
        · exact absurd ⟨hz, mem_edges_of_subset hs (card_pair (Ne.symm hxv)) hh⟩ hone
        · exact hh
      · intro hh
        refine ⟨fun huv => hnot s hs huv (hh (by simp)), (hiff s).2 ?_⟩
        rcases hzuv with rfl | rfl
        exacts [.inl hh, .inr hh]
    rcases (hiff t).1 het' with hh | hh
    · have hE := mem_edges_of_subset ht (card_pair (Ne.symm hxu)) hh
      refine ⟨_, hE, ?_, ?_, ?_, image_merge_of_notMem (by simp [h.ne_ends.symm, hxv.symm]),
        hfilter u v rfl hE⟩ <;>
      · intro e
        have : x ∈ ({u, x} : Finset α) := by simp
        rw [e] at this
        simp [hxu, hxv, hxab.1, hxab.2] at this
    · have hE := mem_edges_of_subset ht (card_pair (Ne.symm hxv)) hh
      refine ⟨_, hE, ?_, ?_, ?_, by simp [merge_self, merge_of_ne hxv],
        hfilter v u (Finset.pair_comm v u) hE⟩ <;>
      · intro e
        have : x ∈ ({v, x} : Finset α) := by simp
        rw [e] at this
        simp [hxu, hxv, hxab.1, hxab.2] at this

omit h in
/-- The coboundary downstairs of a sum of triangles upstairs. -/
theorem coboundary_contract (R : Finset α → ZMod 2) (e' : Finset α) :
    coboundary (contractEdge T u v)
        (fun t' => ∑ t ∈ T with ¬({u, v} : Finset α) ⊆ t ∧ t.image (merge u v) = t', R t) e' =
      ∑ t ∈ T.filter (fun t => ¬({u, v} : Finset α) ⊆ t ∧ e' ⊆ t.image (merge u v)), R t := by
  rw [coboundary, ← sum_biUnion]
  · refine sum_congr ?_ fun _ _ => rfl
    ext t
    simp only [mem_biUnion, mem_filter, mem_contractEdge]
    constructor
    · rintro ⟨t', ⟨-, hsub⟩, ht, ht0, rfl⟩
      exact ⟨ht, ht0, hsub⟩
    · rintro ⟨ht, ht0, hsub⟩
      exact ⟨_, ⟨⟨t, ht, ht0, rfl⟩, hsub⟩, ht, ht0, rfl⟩
  · intro s _ t _ hst
    rw [Function.onFun, Finset.disjoint_left]
    intro r hr hr'
    exact hst ((mem_filter.1 hr).2.2.symm.trans (mem_filter.1 hr').2.2)

/-- An edge of the contraction is in two of its triangles. -/
theorem degree_contract {e' : Finset α} (he' : e' ∈ edges (contractEdge T u v)) :
    degree (contractEdge T u v) e' = 2 := by
  have hcard : degree (contractEdge T u v) e' =
      (T.filter fun t => ¬({u, v} : Finset α) ⊆ t ∧ e' ⊆ t.image (merge u v)).card := by
    rw [degree, contractEdge, filter_image, card_image_of_injOn, filter_filter]
    intro s hs t ht hst
    simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hs ht
    exact h.image_inj hs.1.1 ht.1.1 hs.1.2 ht.1.2 hst
  rw [hcard]
  rcases h.filter_contract he' with ⟨e, he, -, -, -, -, hf⟩ | ⟨x, p, q, -, -, hpq, -, -, -, -, -, hf⟩
  · rw [hf]
    exact h.degree_eq he
  · rw [hf, card_pair hpq]

/-- Triangles joined across edges other than the contracted one give joined triangles. -/
theorem reflTransGen_image {P P' : Finset α → Prop}
    (hP : ∀ e ∈ edges T, P e → e ≠ {u, v} ∧ P' (e.image (merge u v))) (φ : Finset α → Finset α)
    (hφ : ∀ p ∈ T, φ p ∈ contractEdge T u v ∧ p.image (merge u v) ⊆ φ p) {s t : Finset α}
    (hst : Relation.ReflTransGen (Adj T P) s t) :
    Relation.ReflTransGen (Adj (contractEdge T u v) P') (φ s) (φ t) := by
  induction hst with
  | refl => exact .refl
  | @tail p q _ hpq ih =>
    obtain ⟨hp, hq, e, he, hPe, hep, heq⟩ := hpq
    obtain ⟨hne, hP'⟩ := hP e he hPe
    have h1 := (image_subset_image hep).trans (hφ p hp).2
    exact ih.tail ⟨(hφ p hp).1, (hφ q hq).1, _,
      mem_edges_of_subset (hφ p hp).1 (h.card_image_edge (mem_edges.1 he).1 hne) h1, hP', h1,
      (image_subset_image heq).trans (hφ q hq).2⟩

/-- The contraction is a surface. -/
theorem isSurface_contract :
    IsSurface (contractEdge T u v) ∧ IsConnected (contractEdge T u v) := by
  classical
  have hcard : ∀ t' ∈ contractEdge T u v, t'.card = 3 := fun t' ht' => by
    obtain ⟨t, ht, ht0, rfl⟩ := mem_contractEdge.1 ht'
    rw [card_image_of_injOn (h.injOn ht0), h.card_eq t ht]
  choose! φ hφ using fun p (hp : p ∈ T) => h.exists_image_subset hp
  have hφ0 : ∀ t ∈ T, ¬({u, v} : Finset α) ⊆ t → φ t = t.image (merge u v) := fun t ht ht0 =>
    (eq_of_subset_of_card_le (hφ t ht).2 (by rw [hcard _ (hφ t ht).1, card_image_of_injOn
      (h.injOn ht0), h.card_eq t ht])).symm
  refine ⟨⟨hcard, fun e he => (h.degree_contract he).le, fun w s' hs' hws t' ht' hwt => ?_⟩,
    ⟨?_, fun s' hs' t' ht' => ?_⟩⟩
  · obtain ⟨s, hs, hs0, rfl⟩ := mem_contractEdge.1 hs'
    obtain ⟨t, ht, ht0, rfl⟩ := mem_contractEdge.1 ht'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hws
    obtain ⟨y, hy, hxy⟩ := mem_image.1 hwt
    have star : ∀ z : α, merge u v z = merge u v x → ∀ p ∈ T, z ∈ p → ∀ q ∈ T, z ∈ q →
        Relation.ReflTransGen (Adj (contractEdge T u v) (merge u v x ∈ ·)) (φ p) (φ q) :=
      fun z hz p hp hzp q hq hzq => h.reflTransGen_image
        (fun e _ he => ⟨he.2, hz ▸ mem_image_of_mem _ he.1⟩) φ hφ
        (h.reflTransGen_avoiding hp hzp hq hzq _)
    rw [← hφ0 s hs hs0, ← hφ0 t ht ht0]
    rcases eq_or_of_merge_eq hxy with rfl | hends
    · exact star y rfl s hs hx t ht hy
    · have hx' : x ∈ ({u, v, a} : Finset α) ∧ y ∈ ({u, v, a} : Finset α) := by
        rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      exact (star x rfl s hs hx _ h.mem_left hx'.1).trans
        (star y hxy _ h.mem_left hx'.2 t ht hy)
  · exact ⟨_, (hφ _ h.mem_left).1⟩
  · obtain ⟨s, hs, hs0, rfl⟩ := mem_contractEdge.1 hs'
    obtain ⟨t, ht, ht0, rfl⟩ := mem_contractEdge.1 ht'
    rw [← hφ0 s hs hs0, ← hφ0 t ht ht0]
    exact h.reflTransGen_image (fun e _ he => ⟨he, trivial⟩) φ hφ
      (h.reflTransGen_avoiding' hs ht _)

/-- Every cycle of the contraction bounds. -/
theorem isAcyclic_contract : IsAcyclic (contractEdge T u v) := by
  classical
  intro c hc
  obtain ⟨-, hva, hua⟩ := h.ne h.mem_left
  obtain ⟨-, hvb, hub⟩ := h.ne h.mem_right
  set U := ((edges T).erase {u, v} \ {{v, a}, {v, b}}) with hU
  set κ := ∑ e ∈ U with u ∈ e, c (e.image (merge u v))
  let c₀ : Finset α → ZMod 2 := fun e =>
    if e = {u, v} then κ else if e ∈ U then c (e.image (merge u v)) else 0
  have hUmem : ∀ {e}, e ∈ U ↔ e ∈ edges T ∧ e ≠ {u, v} ∧ e ≠ {v, a} ∧ e ≠ {v, b} := fun {e} => by
    simp [hU]; tauto
  have hsum : ∀ x, edgeSum (edges T) c₀ x = (if x ∈ ({u, v} : Finset α) then κ else 0) +
      ∑ e ∈ U with x ∈ e, c (e.image (merge u v)) := by
    intro x
    have huvE : ({u, v} : Finset α) ∈ edges T :=
      mem_edges_of_subset h.mem_left h.card_uv (by simp [insert_subset_iff])
    rw [edgeSum, sum_filter, ← add_sum_erase _ _ huvE]
    refine congrArg₂ _ (by simp [c₀]) ?_
    rw [sum_filter, ← sum_subset (show U ⊆ (edges T).erase {u, v} from sdiff_subset)
      fun e he hn => by simp [c₀, (mem_erase.1 he).1, hn]]
    exact sum_congr rfl fun e he => by simp [c₀, (hUmem.1 he).2.1, he]
  have hinjU : Set.InjOn (image (merge u v)) (U : Set (Finset α)) := by
    intro e he f hf hef
    obtain ⟨heE, heuv, heva, hevb⟩ := hUmem.1 he
    obtain ⟨hfE, hfuv, hfva, hfvb⟩ := hUmem.1 hf
    have key : ∀ {e f : Finset α}, e ∈ edges T → f ∈ edges T → e ≠ {u, v} → e ≠ {v, a} →
        e ≠ {v, b} → v ∈ e → v ∉ f → e.image (merge u v) = f.image (merge u v) → False := by
      intro e f heE hfE h1 h2 h3 hve hvf hef
      obtain ⟨x, hxv, rfl⟩ := exists_eq_insert (singleton_subset_iff.2 hve)
        (by rw [(mem_edges.1 heE).1, card_singleton])
      rw [mem_singleton] at hxv
      rw [image_merge_of_notMem hvf, image_insert, image_singleton, merge_self,
        merge_of_ne hxv, Finset.pair_comm x u] at hef
      rw [Finset.pair_comm x v] at heE h2 h3
      rcases h.common x (hef ▸ hfE) heE with rfl | rfl
      exacts [h2 rfl, h3 rfl]
    by_cases hve : v ∈ e <;> by_cases hvf : v ∈ f
    · rw [image_merge_of_mem hve, image_merge_of_mem hvf] at hef
      have hue : u ∉ e.erase v := fun hu => heuv (eq_of_subset_of_card_le
        (insert_subset (mem_of_mem_erase hu) (singleton_subset_iff.2 hve))
        (by rw [(mem_edges.1 heE).1, h.card_uv])).symm
      have huf : u ∉ f.erase v := fun hu => hfuv (eq_of_subset_of_card_le
        (insert_subset (mem_of_mem_erase hu) (singleton_subset_iff.2 hvf))
        (by rw [(mem_edges.1 hfE).1, h.card_uv])).symm
      rw [← insert_erase hve, ← insert_erase hvf, ← erase_insert hue, hef, erase_insert huf]
    · exact (key heE hfE heuv heva hevb hve hvf hef).elim
    · exact (key hfE heE hfuv hfva hfvb hvf hve hef.symm).elim
    · rwa [image_merge_of_notMem hve, image_merge_of_notMem hvf] at hef
  have himU : U.image (image (merge u v)) = edges (contractEdge T u v) := by
    ext e'
    simp only [mem_image]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨heE, hne, -⟩ := hUmem.1 he
      obtain ⟨hc2, t, ht, het⟩ := mem_edges.1 heE
      obtain ⟨t', ht', hsub⟩ := h.exists_image_subset ht
      exact mem_edges_of_subset ht' (h.card_image_edge hc2 hne)
        ((image_subset_image het).trans hsub)
    · intro he'
      rcases h.filter_contract he' with ⟨e, he, h1, h2, h3, h4, -⟩ |
        ⟨x, p, q, hx, rfl, -, hT, -⟩
      · exact ⟨e, hUmem.2 ⟨he, h1, h2, h3⟩, h4⟩
      · obtain ⟨-, hvx, hux⟩ := h.ne hT
        refine ⟨{u, x}, hUmem.2 ⟨mem_edges_of_subset hT (card_pair hux)
          (by simp [insert_subset_iff]), ?_, ?_, ?_⟩,
          image_merge_of_notMem (by simp [h.ne_ends.symm, hvx])⟩
        · intro e
          have : x ∈ ({u, v} : Finset α) := e ▸ by simp
          simp [hux.symm, hvx.symm] at this
        · intro e
          have : u ∈ ({v, a} : Finset α) := e ▸ by simp
          simp [h.ne_ends, hua] at this
        · intro e
          have : u ∈ ({v, b} : Finset α) := e ▸ by simp
          simp [h.ne_ends, hub] at this
  have hdown : ∀ w, edgeSum (edges (contractEdge T u v)) c w =
      ∑ e ∈ U with w ∈ e.image (merge u v), c (e.image (merge u v)) := fun w => by
    rw [edgeSum, ← himU, filter_image, sum_image (hinjU.mono (filter_subset _ _))]
  have hcycle : ∀ x, edgeSum (edges T) c₀ x = 0 := by
    intro x
    rw [hsum]
    by_cases hxu : x = u
    · subst hxu
      simp [κ, CharTwo.add_self_eq_zero]
    by_cases hxv : x = v
    · subst hxv
      rw [if_pos (by simp), ← sum_union]
      · rw [← hc u, hdown]
        refine sum_congr ?_ fun _ _ => rfl
        ext e
        simp only [mem_union, mem_filter, mem_image]
        constructor
        · rintro (⟨he, hh⟩ | ⟨he, hh⟩)
          · exact ⟨he, u, hh, merge_of_ne h.ne_ends⟩
          · exact ⟨he, _, hh, merge_self u x⟩
        · rintro ⟨he, y, hy, hyu⟩
          rcases eq_or_ne y x with rfl | hne
          · exact .inr ⟨he, hy⟩
          · rw [merge_of_ne hne] at hyu
            exact .inl ⟨he, hyu ▸ hy⟩
      · rw [Finset.disjoint_left]
        intro e he he'
        obtain ⟨heU, hue⟩ := mem_filter.1 he
        exact (hUmem.1 heU).2.1 (eq_of_subset_of_card_le
          (insert_subset hue (singleton_subset_iff.2 (mem_filter.1 he').2))
          (by rw [(mem_edges.1 (hUmem.1 heU).1).1, h.card_uv])).symm
    rw [if_neg (by simp [hxu, hxv]), zero_add, ← hc x, hdown]
    refine sum_congr (filter_congr fun e he => ?_) fun _ _ => rfl
    refine ⟨fun hxe => mem_image.2 ⟨x, hxe, merge_of_ne hxv⟩, fun hxe => ?_⟩
    obtain ⟨y, hy, hyx⟩ := mem_image.1 hxe
    rcases eq_or_ne y v with rfl | hne
    · exact absurd (by rw [← hyx, merge_self]) hxu
    · rwa [← hyx, merge_of_ne hne]
  obtain ⟨R, hR⟩ := h.acyclic c₀ hcycle
  refine ⟨_, fun e' he' => (coboundary_contract R e').trans ?_⟩
  rcases h.filter_contract he' with ⟨e, he, h1, h2, h3, rfl, hf⟩ |
    ⟨x, p, q, hx, rfl, hpq, hT, hu1, hv1, hnp, hnq, hf⟩
  · rw [hf, show ∑ t ∈ T.filter (e ⊆ ·), R t = coboundary T R e from rfl, hR e he]
    simp [c₀, h1, hUmem.2 ⟨he, h1, h2, h3⟩]
  · obtain ⟨-, hvx, hux⟩ := h.ne hT
    have hA := hR _ (mem_edges_of_subset hT (card_pair hux) (by simp [insert_subset_iff]))
    have hB := hR _ (mem_edges_of_subset hT (card_pair hvx) (by simp))
    rw [coboundary, hu1, sum_pair hnp] at hA
    rw [coboundary, hv1, sum_pair hnq] at hB
    rw [hf, sum_pair hpq, show R p + R q =
      (R {u, v, x} + R p) + (R {u, v, x} + R q) by
        rw [add_add_add_comm, CharTwo.add_self_eq_zero, zero_add], hA, hB]
    have n1 : ({u, x} : Finset α) ≠ {u, v} := fun e => by
      have : x ∈ ({u, v} : Finset α) := e ▸ by simp
      simp [hux.symm, hvx.symm] at this
    have n2 : ({v, x} : Finset α) ≠ {u, v} := fun e => by
      have : x ∈ ({u, v} : Finset α) := e ▸ by simp
      simp [hux.symm, hvx.symm] at this
    have hUx : ({u, x} : Finset α) ∈ U := hUmem.2
      ⟨mem_edges_of_subset hT (card_pair hux) (by simp [insert_subset_iff]), n1,
        fun e => by
          have : u ∈ ({v, a} : Finset α) := e ▸ by simp
          simp [h.ne_ends, hua] at this,
        fun e => by
          have : u ∈ ({v, b} : Finset α) := e ▸ by simp
          simp [h.ne_ends, hub] at this⟩
    have hVx : ({v, x} : Finset α) ∉ U := fun hh => by
      rcases hx with rfl | rfl
      exacts [(hUmem.1 hh).2.2.1 rfl, (hUmem.1 hh).2.2.2 rfl]
    simp only [c₀, if_neg n1, if_neg n2, if_pos hUx, if_neg hVx, add_zero]
    rw [image_merge_of_notMem (by simp [h.ne_ends.symm, hvx])]

/-- On a relabelled triangle the orientation is that of the triangle. -/
theorem contractPos_iff {x y z : α} (ht : ({x, y, z} : Finset α) ∈ T)
    (ht0 : ¬({u, v} : Finset α) ⊆ {x, y, z}) :
    contractPos T pos u v (merge u v x) (merge u v y) (merge u v z) ↔ pos x y z := by
  refine ⟨?_, fun hp => ⟨x, y, z, ht, ht0, rfl, rfl, rfl, hp⟩⟩
  rintro ⟨x₀, y₀, z₀, hs, hs0, hx, hy, hz, hp⟩
  have heq := h.image_inj hs ht hs0 ht0 (by simp [hx, hy, hz])
  have hinj := h.injOn ht0
  have m1 : x₀ ∈ ({x, y, z} : Finset α) := heq ▸ by simp
  have m2 : y₀ ∈ ({x, y, z} : Finset α) := heq ▸ by simp
  have m3 : z₀ ∈ ({x, y, z} : Finset α) := heq ▸ by simp
  obtain rfl := hinj m1 (by simp) hx
  obtain rfl := hinj m2 (by simp) hy
  obtain rfl := hinj m3 (by simp) hz
  exact hp

/-- A listing of a relabelled triangle lifts. -/
theorem exists_lift {x' y' z' : α} (ht' : ({x', y', z'} : Finset α) ∈ contractEdge T u v) :
    ∃ x y z, ({x, y, z} : Finset α) ∈ T ∧ ¬({u, v} : Finset α) ⊆ {x, y, z} ∧
      merge u v x = x' ∧ merge u v y = y' ∧ merge u v z = z' := by
  obtain ⟨t, ht, ht0, he⟩ := mem_contractEdge.1 ht'
  obtain ⟨x, hx, hx'⟩ := mem_image.1 (show x' ∈ t.image (merge u v) from he ▸ by simp)
  obtain ⟨y, hy, hy'⟩ := mem_image.1 (show y' ∈ t.image (merge u v) from he ▸ by simp)
  obtain ⟨z, hz, hz'⟩ := mem_image.1 (show z' ∈ t.image (merge u v) from he ▸ by simp)
  have hcard : ({x', y', z'} : Finset α).card = 3 := by
    rw [← he, card_image_of_injOn (h.injOn ht0), h.card_eq t ht]
  have hsub : ({x, y, z} : Finset α) ⊆ t := by simp [insert_subset_iff, hx, hy, hz]
  have heq : ({x, y, z} : Finset α) = t := eq_of_subset_of_card_le hsub (by
    rw [h.card_eq t ht, ← hcard, ← hx', ← hy', ← hz']
    simpa using card_image_le (f := merge u v) (s := ({x, y, z} : Finset α)))
  exact ⟨x, y, z, heq ▸ ht, heq ▸ ht0, hx', hy', hz'⟩

/-- The orientation of the contraction is coherent. -/
theorem isCoherent_contract : IsCoherent (contractEdge T u v) (contractPos T pos u v) where
  rotate x' y' z' ht' := by
    obtain ⟨x, y, z, ht, ht0, rfl, rfl, rfl⟩ := h.exists_lift ht'
    have hrot : ({y, z, x} : Finset α) = {x, y, z} := by ext; simp; tauto
    rw [h.contractPos_iff ht ht0, h.contractPos_iff (hrot ▸ ht) (hrot ▸ ht0)]
    exact h.coherent.rotate x y z ht
  swap x' y' z' ht' := by
    obtain ⟨x, y, z, ht, ht0, rfl, rfl, rfl⟩ := h.exists_lift ht'
    have hsw : ({y, x, z} : Finset α) = {x, y, z} := Finset.insert_comm _ _ _
    rw [h.contractPos_iff ht ht0, h.contractPos_iff (hsw ▸ ht) (hsw ▸ ht0)]
    exact h.coherent.swap x y z ht
  opposite x' y' z' w' ht' hs' hne := by
    obtain ⟨x, y, z, ht, ht0, rfl, rfl, rfl⟩ := h.exists_lift ht'
    obtain ⟨x₂, y₂, w, hs, hs0, hx, hy, rfl⟩ := h.exists_lift hs'
    rw [h.contractPos_iff ht ht0, ← hx, ← hy, h.contractPos_iff hs hs0]
    have hzw : z ≠ w := fun e => hne (e ▸ rfl)
    -- the lifts of the first vertex are `u` and `v`
    have main : ∀ {y z w : α}, ({u, y, z} : Finset α) ∈ T → ({v, y, w} : Finset α) ∈ T →
        ¬({u, v} : Finset α) ⊆ {u, y, z} → ¬({u, v} : Finset α) ⊆ {v, y, w} →
        (pos u y z ↔ ¬ pos v y w) := by
      intro y z w ht hs ht0 hs0
      obtain ⟨huy, -, -⟩ := h.ne ht
      obtain ⟨hvy, -, -⟩ := h.ne hs
      have hm : ({u, v, y} : Finset α) ∈ T := by
        rcases h.common y (mem_edges_of_subset ht (card_pair huy) (by simp [insert_subset_iff]))
          (mem_edges_of_subset hs (card_pair hvy) (by simp [insert_subset_iff])) with rfl | rfl
        exacts [h.mem_left, h.mem_right]
      have r1 : ({u, y, v} : Finset α) = {u, v, y} := by ext; simp; tauto
      have r2 : ({v, y, u} : Finset α) = {u, v, y} := by ext; simp; tauto
      have r3 : ({v, u, y} : Finset α) = {u, v, y} := Finset.insert_comm _ _ _
      have rot : ∀ {p q r : α}, ({p, q, r} : Finset α) ∈ T → (pos p q r ↔ pos q r p) := by
        intro p q r hpqr
        have e1 : ({q, r, p} : Finset α) = {p, q, r} := by ext; simp; tauto
        have e2 : ({r, p, q} : Finset α) = {p, q, r} := by ext; simp; tauto
        exact ⟨h.coherent.rotate p q r hpqr, fun hh => h.coherent.rotate r p q (e2 ▸ hpqr)
          (h.coherent.rotate q r p (e1 ▸ hpqr) hh)⟩
      have o1 := h.coherent.opposite u y z v ht (r1 ▸ hm) fun e => ht0 (by simp [e, insert_subset_iff])
      have o2 := h.coherent.opposite v y w u hs (r2 ▸ hm) fun e => hs0 (by simp [e, insert_subset_iff])
      have e1 : pos u y v ↔ pos v u y := (rot (r3 ▸ hm)).symm
      have e2 : pos v y u ↔ pos u v y := (rot hm).symm
      rw [o1, e1, h.coherent.swap u v y hm, not_not, o2, e2, not_not]
    have swap' : ∀ {p q r : α}, ({p, q, r} : Finset α) ∈ T → (pos p q r ↔ ¬ pos q p r) :=
      fun {p q r} hpqr => by rw [h.coherent.swap p q r hpqr, not_not]
    rcases eq_or_of_merge_eq hx with rfl | hxs
    · rcases eq_or_of_merge_eq hy with rfl | hys
      · exact h.coherent.opposite _ _ _ _ ht hs hzw
      have hxu : x₂ ∈ ({x₂, y₂, w} : Finset α) := by simp
      rw [swap' ht, swap' hs, not_not]
      rcases hys with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> subst e1 e2
      · rw [Finset.insert_comm] at ht hs ht0 hs0
        have := main hs ht hs0 ht0
        tauto
      · rw [Finset.insert_comm] at ht hs ht0 hs0
        rw [main ht hs ht0 hs0, not_not]
    · have hyy : y₂ = y := by
        rcases eq_or_of_merge_eq hy with e | hys
        · exact e
        exfalso
        obtain ⟨hxy, -, -⟩ := h.ne ht
        rcases hxs with ⟨-, e1⟩ | ⟨-, e1⟩ <;> rcases hys with ⟨-, e2⟩ | ⟨-, e2⟩
        · exact hxy (e1.trans e2.symm)
        · exact ht0 (by simp [e1, e2, insert_subset_iff])
        · exact ht0 (by simp [e1, e2, insert_subset_iff])
        · exact hxy (e1.trans e2.symm)
      subst hyy
      rcases hxs with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> subst e1 e2
      · exact iff_not_comm.1 (main hs ht hs0 ht0)
      · exact main ht hs ht0 hs0

/-- The contraction is an oriented sphere. -/
theorem isOrientedSphere :
    IsOrientedSphere (contractEdge T u v) (contractPos T pos u v) where
  toIsSurface := h.isSurface_contract.1
  connected := h.isSurface_contract.2
  boundary_eq := filter_eq_empty_iff.2 fun e he hd => by
    rw [h.degree_contract he] at hd; omega
  acyclic := h.isAcyclic_contract
  coherent := h.isCoherent_contract

/-- The contraction has fewer triangles. -/
theorem card_lt : (contractEdge T u v).card < T.card :=
  card_image_le.trans_lt (card_lt_card (filter_ssubset.2 ⟨_, h.mem_left,
    not_not.2 (by simp [insert_subset_iff])⟩))

end IsContractible

end Canon.TriangleSurface
