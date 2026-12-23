/-
The rule of the words of a spine on a collapsed surface.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Words
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.GraphEnds

/-!
# Words of a spine

The edges of a collapsed surface carry words in the edges that stay, and on every triangle the
word of the free edge is those of the other two in a row.  Of the longest words take that of the
triangle of greatest rank: both its parts are shorter and not empty.

## Main definitions

* `LowDimensionalTopology.Tower.edgeCount`, `LowDimensionalTopology.Tower.IsSpineWords`.

## Main results

* `LowDimensionalTopology.Tower.IsSpineWords.exists_splitPoint`: the triangle to divide.
-/

open Set Finset Canon Canon.TriangleSurface FreeGroup

noncomputable section

namespace LowDimensionalTopology.Tower

section State

variable {V κ : Type*} [DecidableEq V] [DecidableEq κ]

/-- The letters `i` in the words at an edge, read both ways. -/
def edgeCount (wd : V → V → List (κ × Bool)) (i : κ) (e : Finset V) : ℕ :=
  ∑ x ∈ e, ∑ y ∈ e, (wd x y).countP fun l => decide (l.1 = i)

/-- Words for the values `ψ` on a surface with a free edge in every triangle, whose word is those
of the other two in a row; only free edges have more than one letter; the vertices hang on `V₀` by
empty edges and each letter of `I` has two ends on the boundary. -/
structure IsSpineWords (S : Finset (Finset V)) (ψ : V → V → FreeGroup κ) (I : Finset κ)
    (V₀ : Finset V) (wd : V → V → List (κ × Bool)) (free : Finset V → Finset V)
    (rank : Finset V → ℕ) : Prop where
  diag : ∀ x, wd x x = []
  symm : ∀ x y, wd y x = invRev (wd x y)
  value : ∀ t ∈ S, ∀ x ∈ t, ∀ y ∈ t, FreeGroup.mk (wd x y) = ψ x y
  letters : ∀ t ∈ S, ∀ x ∈ t, ∀ y ∈ t, ∀ l ∈ wd x y, l.1 ∈ I
  free_spec : ∀ u ∈ S, ∃ x y z, u = {x, y, z} ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ free u = {x, y} ∧
    wd x y = wd x z ++ wd z y
  rank_lt : ∀ u ∈ S, ∀ v ∈ S, v ≠ u → free u ⊆ v → rank v < rank u
  long : ∀ e ∈ edges S, ∀ x ∈ e, ∀ y ∈ e, 2 ≤ (wd x y).length → ∃ u ∈ S, free u = e
  linked : ∀ x ∈ TriangleSurface.vertices S, ∃ v ∈ V₀, Relation.ReflTransGen
    (EdgeLinked ((edges S).filter fun e => ∀ a ∈ e, ∀ b ∈ e, wd a b = [])) x v
  ends : ∀ i ∈ I, ∑ e ∈ boundary S, edgeCount wd i e = 4

/-- The letters of a word backwards. -/
theorem countP_invRev (L : List (κ × Bool)) (i : κ) :
    (invRev L).countP (fun l => decide (l.1 = i)) = L.countP fun l => decide (l.1 = i) := by
  simp [invRev, List.countP_map, Function.comp_def]

variable {S : Finset (Finset V)} {ψ : V → V → FreeGroup κ} {I : Finset κ} {V₀ : Finset V}
  {wd : V → V → List (κ × Bool)} {free : Finset V → Finset V} {rank : Finset V → ℕ} {a b c p : V}
  {s : Finset V}

/-- The letters at an edge from one end. -/
theorem edgeCount_pair (hd : ∀ x, wd x x = []) (hs : ∀ x y, wd y x = invRev (wd x y)) (i : κ)
    (hab : a ≠ b) :
    edgeCount wd i {a, b} = 2 * (wd a b).countP fun l => decide (l.1 = i) := by
  rw [edgeCount, Finset.sum_pair hab, Finset.sum_pair hab, Finset.sum_pair hab, hd, hd, hs a b,
    countP_invRev]
  simp [two_mul]

/-- The word of a free edge is those of the other two. -/
theorem IsSpineWords.word_eq (h : IsSpineWords S ψ I V₀ wd free rank) (hs : s ∈ S)
    (hab : a ≠ b) (hfree : free s = {a, b}) (hc : c ∈ s) (hca : c ≠ a) (hcb : c ≠ b) :
    s = {a, b, c} ∧ wd a b = wd a c ++ wd c b := by
  obtain ⟨x, y, z, hu, hxy, hxz, hyz, hf, hw⟩ := h.free_spec s hs
  rw [hfree] at hf
  have ha : a ∈ ({x, y} : Finset V) := hf ▸ by simp
  have hb : b ∈ ({x, y} : Finset V) := hf ▸ by simp
  rw [hu] at hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · obtain rfl : c = z := by simpa [hca, hcb] using hc
    exact ⟨hu, hw⟩
  · obtain rfl : c = z := by simpa [hca, hcb] using hc
    refine ⟨hu.trans (Finset.insert_comm _ _ _), ?_⟩
    rw [h.symm b a, hw, invRev_append, ← h.symm c a, ← h.symm b c]
  · exact absurd rfl hab

/-- **The edge to be split**: of the longest, that of the triangle of greatest rank, named so
that the free edge of the other triangle is at its first end. -/
theorem IsSpineWords.exists_splitPoint (h : IsSpineWords S ψ I V₀ wd free rank)
    (hS : IsSurface S) {M : ℕ} (hM : 2 ≤ M)
    (hex : ∃ e ∈ edges S, ∃ x ∈ e, ∃ y ∈ e, (wd x y).length = M) :
    ∃ s ∈ S, ∃ a b c, a ≠ b ∧ c ≠ a ∧ c ≠ b ∧ s = {a, b, c} ∧ free s = {a, b} ∧
      wd a b = wd a c ++ wd c b ∧ (wd a b).length = M ∧ wd a c ≠ [] ∧ wd c b ≠ [] ∧
      ∀ t ∈ S, t ≠ s → {a, b} ⊆ t → ∃ d, d ≠ a ∧ d ≠ b ∧ d ∉ s ∧ t = {a, b, d} ∧
        free t = {a, d} ∧ wd a d = wd a b ++ wd b d ∧ rank t < rank s := by
  classical
  obtain ⟨e₀, he₀, x₀, hx₀, y₀, hy₀, hl₀⟩ := hex
  obtain ⟨u₀, hu₀, hf₀⟩ := h.long e₀ he₀ x₀ hx₀ y₀ hy₀ (by omega)
  obtain ⟨s, hs, hmax⟩ := exists_max_image
    (S.filter fun u => ∃ x ∈ free u, ∃ y ∈ free u, (wd x y).length = M) rank
    ⟨u₀, Finset.mem_filter.2 ⟨hu₀, x₀, hf₀ ▸ hx₀, y₀, hf₀ ▸ hy₀, hl₀⟩⟩
  obtain ⟨hs, x, hx, y, hy, hlen⟩ := Finset.mem_filter.1 hs
  have hxy : x ≠ y := by
    rintro rfl
    rw [h.diag] at hlen
    simp at hlen
    omega
  obtain ⟨x', y', c, hu, hne, hxc, hyc, hf, -⟩ := h.free_spec s hs
  have hfs : free s ⊆ s := by rw [hf, hu]; simp [Finset.insert_subset_iff]
  have hfxy : free s = {x, y} :=
    (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hx, hy])
      (by rw [hf, Finset.card_pair hne, Finset.card_pair hxy])).symm
  -- name the ends
  obtain ⟨a, b, hab, hfree, hlen, hor⟩ : ∃ a b, a ≠ b ∧ free s = {a, b} ∧
      (wd a b).length = M ∧ ∀ t ∈ S, t ≠ s → {a, b} ⊆ t → a ∈ free t := by
    by_cases ht : ∃ t ∈ S, t ≠ s ∧ {x, y} ⊆ t ∧ x ∉ free t
    swap
    · exact ⟨x, y, hxy, hfxy, hlen, fun t ht' hts hsub =>
        not_not.1 fun hn => ht ⟨t, ht', hts, hsub, hn⟩⟩
    obtain ⟨t, htS, hts, hsub, hxt⟩ := ht
    refine ⟨y, x, hxy.symm, hfxy.trans (Finset.pair_comm _ _), ?_, fun u hu' hus hsub' => ?_⟩
    · rw [h.symm x y, invRev_length, hlen]
    · obtain rfl : u = t := by
        by_contra hut
        rw [Finset.pair_comm] at hsub'
        have h3 : ({s, t, u} : Finset (Finset V)) ⊆ S.filter ({x, y} ⊆ ·) :=
          Finset.insert_subset (Finset.mem_filter.2 ⟨hs, hfxy ▸ hfs⟩) (Finset.insert_subset
            (Finset.mem_filter.2 ⟨htS, hsub⟩) (Finset.singleton_subset_iff.2
              (Finset.mem_filter.2 ⟨hu', hsub'⟩)))
        have := (Finset.card_le_card h3).trans (hS.degree_le _ (TriangleSurface.mem_edges.2
          ⟨Finset.card_pair hxy, t, htS, hsub⟩))
        rw [Finset.card_eq_three.2 ⟨s, t, u, hts.symm, hus.symm, Ne.symm hut, rfl⟩] at this
        omega
      obtain ⟨p, q, r, he, hpq, hpr, hqr, hf, -⟩ := h.free_spec u hu'
      have hxu : x ∈ u := hsub (by simp)
      have hyu : y ∈ u := hsub (by simp)
      rw [he] at hxu hyu
      rw [hf] at hxt ⊢
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxu hyu hxt ⊢
      grind
  have hc : c ≠ a ∧ c ≠ b := by
    have : ∀ v ∈ free s, c ≠ v := fun v hv e => by
      rw [hf] at hv
      simp [← e, hxc.symm, hyc.symm] at hv
    exact ⟨this a (by simp [hfree]), this b (by simp [hfree])⟩
  obtain ⟨hseq, hw⟩ := h.word_eq hs hab hfree (hu ▸ by simp) hc.1 hc.2
  have hedge : ∀ {v w : V}, v ∈ s → w ∈ s → v ≠ w → ({v, w} : Finset V) ∈ edges S :=
    fun hv hw hne => TriangleSurface.mem_edges.2
      ⟨Finset.card_pair hne, s, hs, by simp [Finset.insert_subset_iff, hv, hw]⟩
  -- a part as long as the whole would be free later
  have hpart : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → (wd v w).length = M → free s = {v, w} := by
    intro v hv w hw hne hvw
    obtain ⟨u, hu, hfu⟩ := h.long _ (hedge hv hw hne) v (by simp) w (by simp) (by omega)
    by_cases hus : u = s
    · exact hus ▸ hfu
    · have := h.rank_lt u hu s hs (Ne.symm hus)
        (hfu ▸ by simp [Finset.insert_subset_iff, hv, hw])
      have := hmax u (Finset.mem_filter.2 ⟨hu, v, by simp [hfu], w, by simp [hfu], hvw⟩)
      omega
  have hac : wd a c ≠ [] := fun e => by
    have h1 := hpart c (hseq ▸ by simp) b (hseq ▸ by simp) hc.2 (by
      rw [← hlen, hw, e, List.nil_append])
    have : c ∈ free s := by simp [h1]
    simp [hfree, hc.1, hc.2] at this
  have hcb : wd c b ≠ [] := fun e => by
    have h1 := hpart a (hseq ▸ by simp) c (hseq ▸ by simp) hc.1.symm (by
      rw [← hlen, hw, e, List.append_nil])
    have : c ∈ free s := by simp [h1]
    simp [hfree, hc.1, hc.2] at this
  refine ⟨s, hs, a, b, c, hab, hc.1, hc.2, hseq, hfree, hw, hlen, hac, hcb,
    fun t ht hts hsub => ?_⟩
  obtain ⟨p, q, r, he, hpq, hpr, hqr, hf, -⟩ := h.free_spec t ht
  have hta : a ∈ free t := hor t ht hts hsub
  have hlt : rank t < rank s := h.rank_lt s hs t ht hts (by rw [hfree]; exact hsub)
  have hbt : b ∉ free t := fun hbt => by
    have hfs : free t = {a, b} := (Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, hta, hbt])
      (by rw [hf, Finset.card_pair hpq, Finset.card_pair hab])).symm
    have := h.rank_lt t ht s hs (Ne.symm hts) (by rw [hfs, hseq]; simp [Finset.insert_subset_iff])
    omega
  obtain ⟨d, hda, hdf⟩ : ∃ d, d ≠ a ∧ free t = {a, d} := by
    rw [hf] at hta ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hta
    rcases hta with rfl | rfl
    exacts [⟨q, hpq.symm, rfl⟩, ⟨p, hpq, Finset.pair_comm _ _⟩]
  have hdb : d ≠ b := fun e => hbt (by simp [hdf, e])
  obtain ⟨ht', hwd⟩ := h.word_eq ht hda.symm hdf (hsub (by simp : b ∈ _)) hab.symm hdb.symm
  rw [show ({a, d, b} : Finset V) = {a, b, d} by rw [Finset.pair_comm d b]] at ht'
  refine ⟨d, hda, hdb, fun hds => hts ?_, ht', hdf, hwd, hlt⟩
  rw [ht']
  exact Finset.eq_of_subset_of_card_le
    (Finset.insert_subset (hseq ▸ by simp) (Finset.insert_subset (hseq ▸ by simp)
      (Finset.singleton_subset_iff.2 hds))) (by
      rw [hS.card_eq s hs, Finset.card_eq_three.2 ⟨a, b, d, hab, hda.symm, hdb.symm, rfl⟩])


end State

end LowDimensionalTopology.Tower
