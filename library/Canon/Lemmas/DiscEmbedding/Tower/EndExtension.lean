/-
Embeddings of an open dense part extended over its ends.
-/
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Extending an embedding over null pieces

An infinite tower is compactified by its ends: beyond every storey it falls into finitely many
pieces, and their diameters tend to zero.  Let `X` be a compact metric space, `E` a closed set
with dense complement, and `A n` finitely many sets covering a neighbourhood of `E` at each level
`n`.  A continuous injection of the complement of `E` which sends the pieces into compact sets
`C n`, disjoint at each level and of diameters tending to zero, extends to an embedding of `X`;
`E` goes into the intersection of the levels, and onto it if no piece is empty.

## Main results

* `DiscEmbedding.exists_isClosedEmbedding_extension`: the extension is a closed embedding.
-/

open Set Filter Function Metric Topology

namespace DiscEmbedding

variable {X M : Type*} [MetricSpace X] [MetricSpace M] {ι : ℕ → Type*}

/-- The position of a point of `E` in the target: it lies in every piece `C n i` whose partner
`A n i` is a neighbourhood of the point. -/
theorem exists_mem_forall_of_null {E : Set X} (hdense : Dense Eᶜ) {A : ∀ n, ι n → Set X}
    {C : ∀ n, ι n → Set M} {e : X → M} {x : X} (hA : ∀ n, ∃ i, x ∈ interior (A n i))
    (hC : ∀ n i, IsCompact (C n i)) (he : ∀ n i, MapsTo e (interior (A n i) \ E) (C n i)) :
    ∃ z, ∀ n i, x ∈ interior (A n i) → z ∈ C n i := by
  have : NeBot (𝓝[Eᶜ] x) := mem_closure_iff_nhdsWithin_neBot.1 (hdense x)
  obtain ⟨i₀, hi₀⟩ := hA 0
  have key : ∀ n i, x ∈ interior (A n i) → C n i ∈ Filter.map e (𝓝[Eᶜ] x) := fun n i hi =>
    mem_map.2 (mem_of_superset
      (inter_mem_nhdsWithin Eᶜ (isOpen_interior.mem_nhds hi))
      fun y hy => he n i ⟨hy.2, hy.1⟩)
  obtain ⟨z, -, hz⟩ := (hC 0 i₀).exists_clusterPt (le_principal_iff.2 (key 0 i₀ hi₀))
  exact ⟨z, fun n i hi => (hC n i).isClosed.closure_eq ▸ hz.mem_closure_of_mem _ (key n i hi)⟩

/-- **Extension over the ends.**  An injective continuous map of the complement of `E` which
respects pieces of diameters tending to zero extends to a closed embedding of the whole space,
carrying `E` into the common part of the levels of pieces, and onto it if no piece of the source
has empty interior. -/
theorem exists_isClosedEmbedding_extension [CompactSpace X] {E : Set X} (hE : IsClosed E)
    (hdense : Dense Eᶜ) (A : ∀ n, ι n → Set X) (C : ∀ n, ι n → Set M)
    (hEA : ∀ n, E ⊆ ⋃ i, interior (A n i)) (hC : ∀ n i, IsCompact (C n i))
    (hAnull : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ i, diam (A n i) < ε)
    (hCnull : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ i, diam (C n i) < ε)
    (hdisj : ∀ n, Pairwise (Disjoint on C n)) {e : X → M} (hec : ContinuousOn e Eᶜ)
    (hei : InjOn e Eᶜ) (he : ∀ n i, MapsTo e (interior (A n i) \ E) (C n i))
    (hout : ∀ x ∉ E, ∃ n, ∀ i, e x ∉ C n i) :
    ∃ g : X → M, IsClosedEmbedding g ∧ EqOn g e Eᶜ ∧ MapsTo g E (⋂ n, ⋃ i, C n i) ∧
      ((∀ n i, (interior (A n i)).Nonempty) → g '' E = ⋂ n, ⋃ i, C n i) := by
  classical
  have hmem : ∀ x ∈ E, ∀ n, ∃ i, x ∈ interior (A n i) := fun x hx n => mem_iUnion.1 (hEA n hx)
  choose z hz using fun x : E =>
    exists_mem_forall_of_null hdense (hmem x x.2) hC he
  let g : X → M := fun x => if h : x ∈ E then z ⟨x, h⟩ else e x
  have hgE : ∀ x ∈ E, ∀ n i, x ∈ interior (A n i) → g x ∈ C n i := fun x hx n i hi => by
    simpa [g, hx] using hz ⟨x, hx⟩ n i hi
  have hge : ∀ x ∉ E, g x = e x := fun x hx => dif_neg hx
  have hpiece : ∀ n i, MapsTo g (interior (A n i)) (C n i) := fun n i x hx => by
    by_cases h : x ∈ E
    · exact hgE x h n i hx
    · exact hge x h ▸ he n i ⟨hx, h⟩
  have hmaps : MapsTo g E (⋂ n, ⋃ i, C n i) := fun x hx => mem_iInter.2 fun n =>
    mem_iUnion.2 ((hmem x hx n).imp fun i hi => hgE x hx n i hi)
  have hcont : Continuous g := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ E
    · rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨n, hn⟩ := (hCnull ε hε).exists
      obtain ⟨i, hi⟩ := hmem x hx n
      filter_upwards [isOpen_interior.mem_nhds hi] with y hy
      exact (dist_le_diam_of_mem (hC n i).isBounded (hpiece n i hy) (hpiece n i hi)).trans_lt (hn i)
    · exact ((hec.congr hge).continuousAt (hE.isOpen_compl.mem_nhds hx))
  have hinj : Function.Injective g := by
    intro x y hxy
    by_cases hx : x ∈ E <;> by_cases hy : y ∈ E
    · refine eq_of_forall_dist_le fun ε hε => ?_
      obtain ⟨n, hn⟩ := (hAnull ε hε).exists
      obtain ⟨i, hi⟩ := hmem x hx n
      obtain ⟨j, hj⟩ := hmem y hy n
      obtain rfl : i = j := by
        by_contra h
        exact disjoint_left.1 (hdisj n h) (hpiece n i hi) (hxy ▸ hpiece n j hj)
      exact (dist_le_diam_of_mem isBounded_of_compactSpace (interior_subset hi)
        (interior_subset hj)).trans (hn i).le
    · obtain ⟨n, hn⟩ := hout y hy
      obtain ⟨i, hi⟩ := hmem x hx n
      exact (hn i (hge y hy ▸ hxy ▸ hpiece n i hi)).elim
    · obtain ⟨n, hn⟩ := hout x hx
      obtain ⟨i, hi⟩ := hmem y hy n
      exact (hn i (hge x hx ▸ hxy.symm ▸ hpiece n i hi)).elim
    · exact hei hx hy ((hge x hx).symm.trans (hxy.trans (hge y hy)))
  refine ⟨g, hcont.isClosedEmbedding hinj, fun x hx => hge x hx, hmaps, fun hne => ?_⟩
  refine hmaps.image_subset.antisymm fun w hw => ?_
  have hw' : w ∈ range g := by
    rw [← (isCompact_range hcont).isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := (hCnull ε hε).exists
    obtain ⟨i, hi⟩ := mem_iUnion.1 (mem_iInter.1 hw n)
    obtain ⟨x, hx⟩ := hne n i
    exact ⟨g x, mem_range_self x,
      (dist_le_diam_of_mem (hC n i).isBounded hi (hpiece n i hx)).trans_lt (hn i)⟩
  obtain ⟨x, rfl⟩ := hw'
  refine ⟨x, by_contra fun hx => ?_, rfl⟩
  obtain ⟨n, hn⟩ := hout x hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 (mem_iInter.1 hw n)
  exact hn i (hge x hx ▸ hi)

end DiscEmbedding
