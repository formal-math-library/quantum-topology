import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Acyclic
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.PuncturedSphere
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Regions
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.StarConnected

/-!
# Discs in a sphere

A closed connected surface of Euler characteristic two is acyclic, and in an acyclic closed
surface a proper connected part is a disc when the other triangles are joined across edges
which are not in it.

## Main results

* `Canon.TriangleSurface.IsSurface.isAcyclic_of_eulerChar_eq_two`
* `Canon.TriangleSurface.isDisc_of_connected_sides`
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [DecidableEq α] {S D : Finset (Finset α)}

/-- A closed connected surface of Euler characteristic two is acyclic. -/
theorem IsSurface.isAcyclic_of_eulerChar_eq_two (hS : IsSurface S) (hconn : IsConnected S)
    (hS0 : boundary S = ∅) (hχ : eulerChar S = 2) : IsAcyclic S := by
  classical
  obtain ⟨t, ht⟩ := hconn.1
  set S' := S.erase t
  have htwo : ∀ e ∈ edges S, degree S e = 2 := fun e he =>
    degree_eq_two hS.degree_le (mem_sdiff.2 ⟨he, by simp [hS0]⟩)
  have hedges : edges S' = edges S := by
    refine subset_antisymm (edges_mono (erase_subset t S)) fun e he => ?_
    obtain ⟨u, hu, hut⟩ := exists_mem_ne (s := S.filter (e ⊆ ·))
      (by rw [← degree, htwo e he]; norm_num) t
    exact mem_edges.2 ⟨(mem_edges.1 he).1, u, mem_erase.2 ⟨hut, (mem_filter.1 hu).1⟩,
      (mem_filter.1 hu).2⟩
  have hverts : vertices S' = vertices S := by
    refine subset_antisymm (vertices_mono (erase_subset t S)) fun v hv => ?_
    obtain ⟨u, hu, hvu⟩ := mem_vertices.1 hv
    obtain ⟨w, hw, hwv⟩ := exists_mem_ne (s := u) (by rw [hS.card_eq u hu]; norm_num) v
    have he : ({v, w} : Finset α) ∈ edges S' := hedges ▸ mem_edges.2
      ⟨card_pair hwv.symm, u, hu, by simp [insert_subset_iff, hvu, hw]⟩
    obtain ⟨-, r, hr, her⟩ := mem_edges.1 he
    exact mem_vertices.2 ⟨r, hr, her (mem_insert_self v _)⟩
  obtain ⟨e, het, hec⟩ := exists_subset_card_eq (s := t) (n := 2) (by rw [hS.card_eq t ht]; omega)
  have heS : e ∈ edges S := mem_edges.2 ⟨hec, t, ht, het⟩
  have hb : (boundary S').Nonempty := ⟨e, mem_boundary.2 ⟨hedges ▸ heS, by
    rw [degree, filter_erase, card_erase_of_mem (mem_filter.2 ⟨ht, het⟩), ← degree, htwo e heS]⟩⟩
  have hne : S'.Nonempty := by
    obtain ⟨-, u, hu, -⟩ := mem_edges.1 (boundary_subset_edges hb.choose_spec)
    exact ⟨u, hu⟩
  have hle : ∀ d ∈ edges S', degree S' d ≤ 2 := fun d hd =>
    (card_le_card (filter_subset_filter _ (erase_subset t S))).trans
      (hS.degree_le d (hedges ▸ hd))
  have hac : IsAcyclic S' := (isAcyclic_iff_eulerChar_eq_one
    (fun u hu => hS.card_eq u (mem_of_mem_erase hu)) hle (hS.isConnected_erase hconn hS0 ht hne)
    hb).2 (by
      rw [eulerChar, hedges, hverts, card_erase_of_mem ht]
      rw [eulerChar] at hχ
      have := card_pos.2 ⟨t, ht⟩
      omega)
  intro c hc
  obtain ⟨R, hR⟩ := hac c fun v => by rw [← hc v, hedges]
  refine ⟨fun u => if u ∈ S' then R u else 0, fun d hd => ?_⟩
  rw [← hR d (hedges.symm ▸ hd), coboundary, coboundary,
    ← sum_subset (filter_subset_filter _ (erase_subset t S)) fun u hu hu' => by
      rw [if_neg fun h => hu' (mem_filter.2 ⟨h, (mem_filter.1 hu).2⟩)]]
  exact sum_congr rfl fun u hu => if_pos (mem_filter.1 hu).1

/-- In an acyclic connected closed surface a connected part which is not all of it is a disc, the
other triangles being joined across edges which are not in it. -/
theorem isDisc_of_connected_sides (hS : IsSurface S) (hS0 : boundary S = ∅) (hac : IsAcyclic S)
    (hconn : IsConnected S) (hDS : D ⊆ S) (hD : IsConnected D) (hout : ∃ t ∈ S, t ∉ D)
    (hrest : ∀ t ∈ S, t ∉ D → ∀ u ∈ S, u ∉ D →
      Relation.ReflTransGen (Adj S (· ∉ edges D)) t u) : IsDisc D := by
  classical
  have h3 : ∀ t ∈ D, t.card = 3 := fun t ht => hS.card_eq t (hDS ht)
  have hle : ∀ e ∈ edges D, degree D e ≤ 2 := fun e he =>
    (card_le_card (filter_subset_filter _ hDS)).trans (hS.degree_le e (edges_mono hDS he))
  -- a step out of the part crosses its rim
  obtain ⟨b₀, hb₀S, hb₀⟩ := hout
  have hne : (boundary D).Nonempty := by
    by_contra hne
    obtain ⟨t₀, ht₀⟩ := hD.1
    have := hconn.2 t₀ (hDS ht₀) b₀ hb₀S
    refine hb₀ ?_
    clear hrest hb₀ hb₀S
    induction this with
    | refl => exact ht₀
    | @tail p q _ hpq ih =>
      obtain ⟨-, hq, f, hf, -, hfp, hfq⟩ := hpq
      have hfD : f ∈ edges D := mem_edges.2 ⟨(mem_edges.1 hf).1, p, ih, hfp⟩
      have h2 := degree_eq_two hle (mem_sdiff.2 ⟨hfD, fun h => hne ⟨f, h⟩⟩)
      rw [degree] at h2
      have heq : D.filter (f ⊆ ·) = S.filter (f ⊆ ·) := eq_of_subset_of_card_le
        (filter_subset_filter _ hDS) (h2 ▸ hS.degree_le f hf)
      exact (mem_filter.1 (heq.symm ▸ mem_filter.2 ⟨hq, hfq⟩)).1
  refine isDisc_of_eulerChar_eq_one h3 hle hD hne
    ((isAcyclic_iff_eulerChar_eq_one h3 hle hD hne).1 fun c hc => ?_)
  let c' : Finset α → ZMod 2 := fun f => if f ∈ edges D then c f else 0
  obtain ⟨R, hR⟩ := hac c' fun v => by
    rw [← hc v, edgeSum, edgeSum, sum_filter, sum_filter,
      ← sum_subset (edges_mono hDS) fun f _ hf => by simp [c', hf]]
    exact sum_congr rfl fun f hf => by simp [c', hf]
  have hconst : ∀ t ∈ S, t ∉ D → R t = R b₀ := fun t ht htD => by
    have := hrest b₀ hb₀S hb₀ t ht htD
    clear ht htD
    induction this with
    | refl => rfl
    | @tail p q _ hpq ih =>
      obtain ⟨hp, hq, f, hf, hfD, hfp, hfq⟩ := hpq
      rcases eq_or_ne p q with rfl | hne
      · exact ih
      have h0 := hR f hf
      simp only [c', hfD, if_false, coboundary] at h0
      rw [show S.filter (f ⊆ ·) = {p, q} from (eq_of_subset_of_card_le
          (by simp [insert_subset_iff, hp, hq, hfp, hfq])
          (by rw [card_pair hne]; exact hS.degree_le f hf)).symm,
        sum_pair hne, CharTwo.add_eq_zero] at h0
      rw [← h0, ih]
  refine ⟨fun t => R t + R b₀, fun f hf => ?_⟩
  have hfS := edges_mono hDS hf
  have hc' : coboundary S (fun t => R t + R b₀) f = c f := by
    rw [coboundary, sum_add_distrib, sum_const, ← degree,
      degree_eq_two hS.degree_le (mem_sdiff.2 ⟨hfS, by simp [hS0]⟩), two_nsmul,
      CharTwo.add_self_eq_zero, add_zero, ← coboundary, hR f hfS]
    exact if_pos hf
  rw [← hc']
  exact sum_subset (filter_subset_filter _ hDS) fun t ht ht' => by
    obtain ⟨htS, hft⟩ := mem_filter.1 ht
    rw [hconst t htS fun h => ht' (mem_filter.2 ⟨h, hft⟩), CharTwo.add_self_eq_zero]

end Canon.TriangleSurface
