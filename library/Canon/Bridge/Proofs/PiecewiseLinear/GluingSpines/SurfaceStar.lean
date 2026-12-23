/-
The star of a vertex in a surface of triangles.
-/
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Euler

/-!
# Stars in surfaces of triangles

The triangles of a surface at a vertex form a disc: the sides opposite the vertex are free and
correspond to the triangles, the other sides to the vertices at the far ends.

## Main results

* `Canon.TriangleSurface.IsSurface.isDisc_star`: the disc.
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)} {u : α}

/-- The triangles of a surface at one of its vertices form a disc. -/
theorem IsSurface.isDisc_star (h : IsSurface T) (hu : u ∈ vertices T) :
    IsDisc (T.filter (u ∈ ·)) := by
  set S := T.filter (u ∈ ·)
  obtain ⟨t₀, ht₀, hut₀⟩ := mem_vertices.1 hu
  have ht₀S : t₀ ∈ S := mem_filter.2 ⟨ht₀, hut₀⟩
  have hpair : ∀ {w t}, t ∈ S → w ∈ t → w ≠ u → ({u, w} : Finset α) ∈ edges S :=
    fun {w t} ht hw hne => mem_edges.2 ⟨card_pair hne.symm, t, ht,
      insert_subset (mem_filter.1 ht).2 (singleton_subset_iff.2 hw)⟩
  have hjoin : ∀ s ∈ S, ∀ t ∈ S, Relation.ReflTransGen (Adj S (u ∈ ·)) s t := by
    intro s hs t ht
    obtain ⟨hsT, hus⟩ := mem_filter.1 hs
    obtain ⟨htT, hut⟩ := mem_filter.1 ht
    refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _
      (h.star_connected u s hsT hus t htT hut)
    obtain ⟨ha, hb, e, he, hue, hea, heb⟩ := hab
    exact ⟨mem_filter.2 ⟨ha, hea hue⟩, mem_filter.2 ⟨hb, heb hue⟩, e,
      mem_edges.2 ⟨(mem_edges.1 he).1, a, mem_filter.2 ⟨ha, hea hue⟩, hea⟩, hue, hea, heb⟩
  -- the sides opposite the vertex
  have hopp : ∀ {t}, t ∈ S → ∀ {s}, s ∈ S → t.erase u ⊆ s → s = t := fun {t} ht {s} hs hts =>
    (eq_of_subset_of_card_le
      (fun x hx => by
        rcases eq_or_ne x u with rfl | hne
        exacts [(mem_filter.1 hs).2, hts (mem_erase.2 ⟨hne, hx⟩)])
      (by rw [h.card_eq s (mem_filter.1 hs).1, h.card_eq t (mem_filter.1 ht).1])).symm
  have herase : ∀ {t}, t ∈ S → t.erase u ∈ edges S ∧ degree S (t.erase u) = 1 := fun {t} ht =>
    ⟨mem_edges.2 ⟨by rw [card_erase_of_mem (mem_filter.1 ht).2, h.card_eq t (mem_filter.1 ht).1],
      t, ht, erase_subset u t⟩, card_eq_one.2 ⟨t, eq_singleton_iff_unique_mem.2
        ⟨mem_filter.2 ⟨ht, erase_subset u t⟩, fun s hs =>
          hopp ht (mem_filter.1 hs).1 (mem_filter.1 hs).2⟩⟩⟩
  refine ⟨⟨fun t ht => h.card_eq t (mem_filter.1 ht).1, fun e he => ?_,
    fun v s hs hvs t ht hvt => ?_⟩, ⟨⟨t₀, ht₀S⟩, fun s hs t ht => ?_⟩,
    ⟨t₀.erase u, mem_filter.2 (herase ht₀S)⟩, ?_⟩
  · obtain ⟨hc, t, ht, het⟩ := mem_edges.1 he
    exact (card_le_card (filter_subset_filter _ (filter_subset _ T))).trans
      (h.degree_le e (mem_edges.2 ⟨hc, t, (mem_filter.1 ht).1, het⟩))
  · rcases eq_or_ne v u with rfl | hne
    · exact hjoin s hs t ht
    · exact .single ⟨hs, ht, {u, v}, hpair hs hvs hne, by simp,
        insert_subset (mem_filter.1 hs).2 (singleton_subset_iff.2 hvs),
        insert_subset (mem_filter.1 ht).2 (singleton_subset_iff.2 hvt)⟩
  · exact Relation.ReflTransGen.mono (fun a b ⟨ha, hb, e, he, _, hea, heb⟩ =>
      ⟨ha, hb, e, he, trivial, hea, heb⟩) _ _ (hjoin s hs t ht)
  -- the count
  set N := (vertices S).erase u
  have huS : u ∈ vertices S := mem_vertices.2 ⟨t₀, ht₀S, hut₀⟩
  have hedges : edges S = N.image (fun w => ({u, w} : Finset α)) ∪ S.image (·.erase u) := by
    ext e
    constructor
    · intro he
      obtain ⟨hc, t, ht, het⟩ := mem_edges.1 he
      by_cases hue : u ∈ e
      · obtain ⟨w, hw⟩ := card_eq_one.1 (show (e.erase u).card = 1 by
          rw [card_erase_of_mem hue, hc])
        have hwe : w ∈ e.erase u := hw ▸ mem_singleton_self w
        refine mem_union_left _ (mem_image.2 ⟨w, mem_erase.2 ⟨(mem_erase.1 hwe).1,
          mem_vertices.2 ⟨t, ht, het (mem_erase.1 hwe).2⟩⟩, ?_⟩)
        rw [← insert_erase hue, hw]
      · refine mem_union_right _ (mem_image.2 ⟨t, ht, (eq_of_subset_of_card_le
          (fun x hx => mem_erase.2 ⟨fun hxu : x = u => hue (hxu ▸ hx), het hx⟩) ?_).symm⟩)
        rw [hc, card_erase_of_mem (mem_filter.1 ht).2, h.card_eq t (mem_filter.1 ht).1]
    · intro he
      rcases mem_union.1 he with he | he
      · obtain ⟨w, hw, rfl⟩ := mem_image.1 he
        obtain ⟨t, ht, hwt⟩ := mem_vertices.1 (mem_erase.1 hw).2
        exact hpair ht hwt (mem_erase.1 hw).1
      · obtain ⟨t, ht, rfl⟩ := mem_image.1 he
        exact (herase ht).1
  have hd : Disjoint (N.image fun w => ({u, w} : Finset α)) (S.image (·.erase u)) := by
    refine disjoint_left.2 fun e he he' => ?_
    obtain ⟨w, -, rfl⟩ := mem_image.1 he
    obtain ⟨t, -, ht⟩ := mem_image.1 he'
    exact notMem_erase u t (ht.symm.subset (mem_insert_self u {w}))
  have hN : (edges S).card = N.card + S.card := by
    rw [hedges, card_union_of_disjoint hd, card_image_of_injOn, card_image_of_injOn]
    · exact fun t ht s hs hts => (hopp ht hs
        (hts.subset.trans (erase_subset u s))).symm
    · intro w hw x _ hwx
      have : w ∈ ({u, x} : Finset α) := hwx.subset (by simp)
      simpa [(mem_erase.1 hw).1] using this
  rw [eulerChar, hN, ← card_erase_add_one huS]
  push_cast
  ring

end Canon.TriangleSurface
