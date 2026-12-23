/-
The regions left by drawn edges.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Drawing.Basic
import Mathlib.Topology.Connected.Basic

/-!
# Regions of a drawing

Open cells that are closed upwards among the simplices and downwards up to the drawn web form one
region if they are connected.  So a triangle with drawn sides is a region, and two triangles on a
common side that is not drawn, with that side, are one region with four sides.

## Main results

* `FinePattern.Drawing.connectedComponentIn_diff`: the criterion.
* `FinePattern.Drawing.connectedComponentIn_triangle`,
  `FinePattern.Drawing.connectedComponentIn_square`: the two kinds of region.
-/

universe u

noncomputable section

open Set Topology

namespace FinePattern

namespace Drawing

variable {V : Type u} {W : Type*} [TopologicalSpace W] {K : Set (Finset V)} (D : Drawing K W)

/-- The open cells of a set of simplices. -/
def openCells (S : Set (Finset V)) : Set W := ⋃ s ∈ S, D.openCell s

theorem openCells_singleton (t : Finset V) : D.openCells {t} = D.openCell t := by
  simp [openCells]

/-- The closure of some open cells is the union of the closed ones. -/
theorem closure_openCells [T2Space W] (h : D.LocallyFiniteCells) {S : Set (Finset V)}
    (hS : S ⊆ simplices K) : closure (D.openCells S) = ⋃ t ∈ S, D.cell t := by
  refine (closure_minimal (iUnion₂_mono fun t _ => D.openCell_subset t)
    (h.isClosed_biUnion hS)).antisymm (iUnion₂_subset fun t ht => ?_)
  exact (D.cell_subset_closure_openCell (hS ht)).trans
    (closure_mono (subset_biUnion_of_mem (u := D.openCell) ht))

variable {S : Set (Finset V)} {B w Z : Set W}

/-- The frontier of a region of open cells is in the web. -/
theorem closure_openCells_diff [T2Space W] (h : D.LocallyFiniteCells) (hS : S ⊆ simplices K)
    (hdown : ∀ t ∈ S, ∀ s ⊆ t, s.Nonempty → s ∈ S ∨ D.openCell s ⊆ w) :
    closure (D.openCells S) \ D.openCells S ⊆ w := by
  rw [D.closure_openCells h hS]
  rintro z ⟨hz, hn⟩
  obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 hz
  obtain ⟨s, hst, hzs⟩ := D.exists_openCell hzt
  refine (hdown t ht s hst (Finset.nonempty_iff_ne_empty.2 fun e => ?_)).elim
    (fun hs => absurd (mem_biUnion hs hzs) hn) fun hw => hw hzs
  obtain ⟨x, hx, -⟩ := hzs
  simp [e, openWeights, weights] at hx

/-- **Open cells that make a region.** -/
theorem connectedComponentIn_diff [T2Space W] (h : D.LocallyFiniteCells) (hB : D.support ⊆ B)
    (hcover : B ⊆ D.support ∪ Z) (hZ : IsClosed Z) (hS : S ⊆ simplices K)
    (hOZ : ∀ s ∈ S, Disjoint (D.openCell s) Z) (hOw : ∀ s ∈ S, Disjoint (D.openCell s) w)
    (hdown : ∀ t ∈ S, ∀ s ⊆ t, s.Nonempty → s ∈ S ∨ D.openCell s ⊆ w)
    (hup : ∀ s ∈ S, ∀ t ∈ simplices K, s ⊆ t → t ∈ S)
    (hconn : IsPreconnected (D.openCells S)) {x : W} (hx : x ∈ D.openCells S) :
    connectedComponentIn (B \ w) x = D.openCells S := by
  have hsub : D.openCells S ⊆ B \ w := fun z hz => by
    obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 hz
    exact ⟨hB (D.cell_subset_support (hS hs) (D.openCell_subset s hzs)),
      (hOw s hs).notMem_of_mem_left hzs⟩
  refine (hconn.subset_connectedComponentIn hx hsub).antisymm' fun z hz => ?_
  let T : Set W := Z ∪ ⋃ t ∈ simplices K \ S, D.cell t
  have hT : IsClosed T := hZ.union (h.isClosed_biUnion sdiff_subset)
  have hdisj : Disjoint (D.openCells S) T := disjoint_left.2 fun y hy hyT => by
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
    rcases hyT with hyZ | hyc
    · exact (hOZ s hs).notMem_of_mem_left hys hyZ
    · obtain ⟨t, ⟨ht, htS⟩, hyt⟩ := mem_iUnion₂.1 hyc
      exact htS (hup s hs t ht (D.subset_of_openCell_inter_cell (hS hs) ht hys hyt))
  have hcl : ∀ y ∈ B \ w, y ∈ closure (D.openCells S) → y ∈ D.openCells S := fun y hy hyc =>
    by_contra fun hn => hy.2 (D.closure_openCells_diff h hS hdown ⟨hyc, hn⟩)
  have hcov : B \ w ⊆ closure (D.openCells S) ∪ T := fun y hy => by
    rcases hcover hy.1 with hys | hyZ
    · rw [D.support_eq] at hys
      obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hys
      by_cases htS : t ∈ S
      · exact .inl (D.closure_openCells h hS ▸ mem_biUnion htS hyt)
      · exact .inr (.inr (mem_biUnion ⟨ht, htS⟩ hyt))
    · exact .inr (.inl hyZ)
  have hC := connectedComponentIn_subset (B \ w) x
  by_contra hn
  obtain ⟨y, hy, hy₁, hy₂⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
    _ _ isClosed_closure hT (hC.trans hcov)
    ⟨x, mem_connectedComponentIn (hsub hx), subset_closure hx⟩
    ⟨z, hz, (hcov (hC hz)).resolve_left fun hzc => hn (hcl z (hC hz) hzc)⟩
  exact hdisj.notMem_of_mem_left (hcl y (hC hy) hy₁) hy₂

/-- A triangle with drawn sides is a region. -/
theorem connectedComponentIn_triangle [T2Space W] (h : D.LocallyFiniteCells)
    (hcard : ∀ t ∈ simplices K, t.card ≤ 3) (hB : D.support ⊆ B) (hcover : B ⊆ D.support ∪ Z)
    (hZ : IsClosed Z) {t : Finset V} (ht : t ∈ simplices K) (h3 : t.card = 3)
    (htZ : Disjoint (D.openCell t) Z) (htw : Disjoint (D.openCell t) w)
    (hsides : ∀ s ⊆ t, s.Nonempty → s ≠ t → D.openCell s ⊆ w) {x : W} (hx : x ∈ D.openCell t) :
    connectedComponentIn (B \ w) x = D.openCell t := by
  rw [← D.openCells_singleton t] at hx ⊢
  refine D.connectedComponentIn_diff h hB hcover hZ (singleton_subset_iff.2 ht)
    (by simpa) (by simpa) ?_ ?_ ?_ hx
  · rintro u hu s hs hne
    obtain rfl : u = t := hu
    by_cases e : s = u
    · exact .inl e
    · exact .inr (hsides s hs hne e)
  · rintro _ rfl u hu hsu
    exact (Finset.eq_of_subset_of_card_le hsu ((hcard u hu).trans h3.ge)).symm
  · rw [D.openCells_singleton]
    exact D.isPreconnected_openCell ht

/-- Two triangles and their common side are connected. -/
theorem isPreconnected_openCells_pair {e t t' : Finset V}
    (ht : t ∈ simplices K) (ht' : t' ∈ simplices K) (het : e ⊆ t) (het' : e ⊆ t')
    (hne : (D.openCell e).Nonempty) : IsPreconnected (D.openCells {t, t', e}) := by
  have half : ∀ {u}, u ∈ simplices K → e ⊆ u → IsPreconnected (D.openCell u ∪ D.openCell e) :=
    fun {u} hu heu => (D.isPreconnected_openCell hu).subset_closure subset_union_left
      (union_subset subset_closure (((D.openCell_subset e).trans (D.cell_mono heu)).trans
        (D.cell_subset_closure_openCell hu)))
  obtain ⟨z, hz⟩ := hne
  convert (half ht het).union z (.inr hz) (.inr hz) (half ht' het') using 1
  ext w
  simp [openCells]
  tauto

/-- **Two triangles on a side that is not drawn are one region.** -/
theorem connectedComponentIn_square [T2Space W] (h : D.LocallyFiniteCells)
    (hcard : ∀ t ∈ simplices K, t.card ≤ 3) (hB : D.support ⊆ B) (hcover : B ⊆ D.support ∪ Z)
    (hZ : IsClosed Z) {e t t' : Finset V} (he : e ∈ simplices K) (ht : t ∈ simplices K)
    (ht' : t' ∈ simplices K) (he2 : e.card = 2) (h3 : t.card = 3) (h3' : t'.card = 3)
    (het : e ⊆ t) (het' : e ⊆ t') (honly : ∀ u ∈ simplices K, e ⊆ u → u = e ∨ u = t ∨ u = t')
    (hOZ : ∀ s ∈ ({t, t', e} : Set (Finset V)), Disjoint (D.openCell s) Z)
    (hOw : ∀ s ∈ ({t, t', e} : Set (Finset V)), Disjoint (D.openCell s) w)
    (hsides : ∀ s, (s ⊆ t ∨ s ⊆ t') → s.Nonempty → s ≠ t → s ≠ t' → s ≠ e → D.openCell s ⊆ w)
    (hne : (D.openCell e).Nonempty) {x : W} (hx : x ∈ D.openCells {t, t', e}) :
    connectedComponentIn (B \ w) x = D.openCells {t, t', e} := by
  have hS : ({t, t', e} : Set (Finset V)) ⊆ simplices K := by simp [insert_subset_iff, *]
  refine D.connectedComponentIn_diff h hB hcover hZ hS hOZ hOw ?_ ?_
    (D.isPreconnected_openCells_pair ht ht' het het' hne) hx
  · rintro u hu s hsu hs0
    by_cases hmem : s ∈ ({t, t', e} : Set (Finset V))
    · exact .inl hmem
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hmem
    refine .inr (hsides s ?_ hs0 hmem.1 hmem.2.1 hmem.2.2)
    rcases hu with rfl | rfl | rfl
    · exact .inl hsu
    · exact .inr hsu
    · exact .inl (hsu.trans het)
  · rintro s (rfl | rfl | rfl) u hu hsu
    · exact .inl (Finset.eq_of_subset_of_card_le hsu ((hcard u hu).trans h3.ge)).symm
    · exact .inr (.inl (Finset.eq_of_subset_of_card_le hsu ((hcard u hu).trans h3'.ge)).symm)
    · rcases honly u hu hsu with rfl | rfl | rfl <;> simp

end Drawing

end FinePattern

end
