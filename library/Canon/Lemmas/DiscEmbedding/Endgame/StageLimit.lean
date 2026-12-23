/-
The limit of finite stages: an embedded design together with the open gaps between its sheets.
-/
import Canon.Lemmas.DiscEmbedding.Tower.EndExtension

/-!
# Gaps of a design in the limit of finite stages

The skyscraper side of the endgame is given stage by stage. A stage consists of the part of the
design off finitely many small regions, and of open sets, one for each hole, which together with
that part fill what lies outside the regions. Passing to the limit extends the map of the design
over the ends, and the increasing unions of the open sets become gaps: open, disjoint, covering
what the design leaves out, with frontier in the image of the boundary of their hole, and null.

## Main results

* `DiscEmbedding.exists_embedding_and_gaps`: the limit of the stages.
-/

open Set Filter Function Metric Topology

namespace DiscEmbedding

variable {D X : Type*} [MetricSpace D] [MetricSpace X] {ι : ℕ → Type*} {κ : Type*}

/-- The finite stages of a design in `X`: a map `toFun` of the design `D` off its ends `ends`,
pieces `upper` of the design above the regions `region` of `X`, and at each stage an open set
`gapAt` for every hole `k`, whose boundary in the design is `rim k`. -/
structure GapStages (ι : ℕ → Type*) (κ D X : Type*) [MetricSpace D] [MetricSpace X] where
  /-- The ends of the design. -/
  ends : Set D
  /-- The map of the design, off the ends. -/
  toFun : D → X
  /-- The design above a region. -/
  upper : ∀ n, ι n → Set D
  /-- The regions of a stage. -/
  region : ∀ n, ι n → Set X
  /-- The boundary of a hole in the design. -/
  rim : κ → Set D
  /-- The part of a gap that a stage knows. -/
  gapAt : ℕ → κ → Set X
  isClosed_ends : IsClosed ends
  dense_compl_ends : Dense endsᶜ
  ends_subset : ∀ n, ends ⊆ ⋃ i, interior (upper n i)
  interior_upper : ∀ n i, (interior (upper n i)).Nonempty
  upper_null : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ i, diam (upper n i) < ε
  region_null : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ i, diam (region n i) < ε
  isCompact_region : ∀ n i, IsCompact (region n i)
  disjoint_region : ∀ n, Pairwise (Disjoint on region n)
  nested_region : ∀ n i, region (n + 1) i ⊆ interior (⋃ j, region n j)
  continuousOn_toFun : ContinuousOn toFun endsᶜ
  injOn_toFun : InjOn toFun endsᶜ
  mapsTo_toFun : ∀ n i, MapsTo toFun (interior (upper n i) \ ends) (region n i)
  exists_notMem_region : ∀ x ∉ ends, ∃ n, ∀ i, toFun x ∉ region n i
  isClosed_rim : ∀ k, IsClosed (rim k)
  isOpen_gapAt : ∀ n k, IsOpen (gapAt n k)
  disjoint_gapAt : ∀ n, Pairwise (Disjoint on gapAt n)
  gapAt_mono : ∀ n k, gapAt n k ⊆ gapAt (n + 1) k
  gapAt_stable : ∀ n k, gapAt (n + 1) k \ ⋃ i, region n i ⊆ gapAt n k
  gapAt_avoid : ∀ n k, Disjoint (gapAt n k) (⋃ i, region n i)
  gapAt_toFun : ∀ n k, Disjoint (gapAt n k) (toFun '' endsᶜ)
  cover : ∀ n x, (∀ i, x ∉ region n i) → x ∈ toFun '' endsᶜ ∨ ∃ k, x ∈ gapAt n k
  frontier_gapAt : ∀ n k, frontier (gapAt n k) ⊆ toFun '' (rim k \ ends) ∪ ⋃ i, region n i
  meets_rim : ∀ n i m k, (gapAt m k ∩ region n i).Nonempty → (upper n i ∩ rim k).Nonempty
  inside : ∀ n, ∀ᶠ k in cofinite, ∀ m, ∃ i, gapAt m k ⊆ region n i

namespace GapStages

variable (S : GapStages ι κ D X)

/-- A gap: everything that the stages know of it. -/
def gap (k : κ) : Set X := ⋃ n, S.gapAt n k

theorem monotone_gapAt (k : κ) : Monotone fun n => S.gapAt n k :=
  monotone_nat_of_le_succ fun n => S.gapAt_mono n k

theorem isOpen_gap (k : κ) : IsOpen (S.gap k) := isOpen_iUnion fun n => S.isOpen_gapAt n k

theorem pairwise_disjoint_gap : Pairwise (Disjoint on S.gap) := fun k l h => by
  rw [Function.onFun, disjoint_left]
  intro x hk hl
  obtain ⟨m, hm⟩ := mem_iUnion.1 hk
  obtain ⟨n, hn⟩ := mem_iUnion.1 hl
  exact disjoint_left.1 (S.disjoint_gapAt (max m n) h)
    (S.monotone_gapAt k (le_max_left m n) hm) (S.monotone_gapAt l (le_max_right m n) hn)

/-- The regions decrease with the stage. -/
theorem iUnion_region_subset {n m : ℕ} (h : n ≤ m) : ⋃ i, S.region m i ⊆ ⋃ i, S.region n i := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact (iUnion_subset fun i =>
      (S.nested_region _ i).trans interior_subset).trans ih

/-- Outside the regions of a stage a gap is already complete. -/
theorem gap_diff_subset (n : ℕ) (k : κ) : S.gap k \ ⋃ i, S.region n i ⊆ S.gapAt n k := by
  rintro x ⟨hx, hxn⟩
  obtain ⟨m, hm⟩ := mem_iUnion.1 hx
  have key : ∀ d, x ∈ S.gapAt (n + d) k → x ∈ S.gapAt n k := by
    intro d
    induction d with
    | zero => exact id
    | succ d ih => exact fun h => ih (S.gapAt_stable (n + d) k
        ⟨h, fun h' => hxn (S.iUnion_region_subset (Nat.le_add_right n d) h')⟩)
  exact key m (S.monotone_gapAt k (Nat.le_add_left m n) hm)

/-- A point of a gap is eventually outside the regions. -/
theorem gap_disjoint_regions (k : κ) : Disjoint (S.gap k) (⋂ n, ⋃ i, S.region n i) :=
  disjoint_left.2 fun _ hx hx' => by
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    exact disjoint_left.1 (S.gapAt_avoid n k) hn (mem_iInter.1 hx' n)

/-- An end of the design which is a limit of a gap lies on the rim of its hole. -/
theorem mem_rim_of_mem_closure [CompactSpace D] [∀ n, Finite (ι n)] {g : D → X}
    (hgE : ∀ n i, MapsTo g (interior (S.upper n i)) (S.region n i))
    {z : D} (hz : z ∈ S.ends) {k : κ} (hzk : g z ∈ closure (S.gap k)) : z ∈ S.rim k := by
  rw [← (S.isClosed_rim k).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := (S.upper_null ε hε).exists
  obtain ⟨i, hi⟩ := mem_iUnion.1 (S.ends_subset n hz)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (S.ends_subset (n + 1) hz)
  have hU : IsOpen (interior (⋃ l, S.region n l) \ ⋃ l ∈ ({i}ᶜ : Set (ι n)), S.region n l) :=
    isOpen_interior.sdiff ((toFinite _).isClosed_biUnion fun l _ =>
      (S.isCompact_region n l).isClosed)
  have hzU : g z ∈ interior (⋃ l, S.region n l) \ ⋃ l ∈ ({i}ᶜ : Set (ι n)), S.region n l := by
    refine ⟨S.nested_region n j (hgE (n + 1) j hj), fun h => ?_⟩
    obtain ⟨l, hl, hl'⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (S.disjoint_region n hl) hl' (hgE n i hi)
  obtain ⟨y, ⟨hy, hy'⟩, hyk⟩ := _root_.mem_closure_iff.1 hzk _ hU hzU
  obtain ⟨l, hl⟩ := mem_iUnion.1 (interior_subset hy)
  obtain rfl : l = i := by_contra fun h => hy' (mem_iUnion₂.2 ⟨l, h, hl⟩)
  obtain ⟨m, hm⟩ := mem_iUnion.1 hyk
  obtain ⟨w, hw, hwk⟩ := S.meets_rim n l m k ⟨y, hm, hl⟩
  exact ⟨w, hwk, (dist_le_diam_of_mem isBounded_of_compactSpace (interior_subset hi) hw).trans_lt
    (hn l)⟩

/-- The gaps form a null family. -/
theorem finite_big_gap {δ : ℝ} (hδ : 0 < δ) : {k | δ ≤ diam (S.gap k)}.Finite := by
  obtain ⟨n, hn⟩ := (S.region_null δ hδ).exists
  refine (eventually_cofinite.1 (S.inside n)).subset fun k hk hin => ?_
  have key : ∀ x ∈ S.gap k, ∃ i, x ∈ S.region n i := fun x hx => by
    obtain ⟨m, hm⟩ := mem_iUnion.1 hx
    exact (hin m).imp fun i hi => hi hm
  rcases (S.gap k).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [mem_ofPred_eq, h, diam_empty] at hk
    linarith
  obtain ⟨i, hi⟩ := key x hx
  have hsub : S.gap k ⊆ S.region n i := fun y hy => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 hx
    obtain ⟨b, hb⟩ := mem_iUnion.1 hy
    obtain ⟨l, hl⟩ := hin (max a b)
    obtain rfl : l = i := by_contra fun h => disjoint_left.1 (S.disjoint_region n h)
      (hl (S.monotone_gapAt k (le_max_left a b) ha)) hi
    exact hl (S.monotone_gapAt k (le_max_right a b) hb)
  exact absurd hk (not_le.2
    ((diam_mono hsub (S.isCompact_region n i).isBounded).trans_lt (hn i)))

end GapStages

/-- **The limit of the stages.** The map of the design extends over the ends to an embedding, and
the gaps are open, pairwise disjoint, cover exactly what the design leaves out, have their
frontier on the image of the rim of their hole, and form a null family. -/
theorem exists_embedding_and_gaps [CompactSpace D] [∀ n, Finite (ι n)]
    (S : GapStages ι κ D X) :
    ∃ g : D → X, IsClosedEmbedding g ∧ EqOn g S.toFun S.endsᶜ ∧
      g '' S.ends = ⋂ n, ⋃ i, S.region n i ∧
      (∀ k, IsOpen (S.gap k)) ∧ Pairwise (Disjoint on S.gap) ∧
      (∀ k, Disjoint (S.gap k) (range g)) ∧ (∀ x ∉ range g, ∃ k, x ∈ S.gap k) ∧
      (∀ k, frontier (S.gap k) ⊆ g '' S.rim k) ∧
      ∀ δ > (0 : ℝ), {k | δ ≤ diam (S.gap k)}.Finite := by
  obtain ⟨g, hg, hge, hgE, honto⟩ := exists_isClosedEmbedding_extension S.isClosed_ends
    S.dense_compl_ends S.upper S.region S.ends_subset S.isCompact_region S.upper_null S.region_null
    S.disjoint_region S.continuousOn_toFun S.injOn_toFun S.mapsTo_toFun S.exists_notMem_region
  have hends : g '' S.ends = ⋂ n, ⋃ i, S.region n i := honto S.interior_upper
  have hmaps : ∀ n i, MapsTo g (interior (S.upper n i)) (S.region n i) := fun n i x hx => by
    by_cases hxE : x ∈ S.ends
    · have hc : x ∈ closure (interior (S.upper n i) ∩ S.endsᶜ) :=
        isOpen_interior.inter_closure ⟨hx, S.dense_compl_ends x⟩
      refine (S.isCompact_region n i).isClosed.closure_subset_iff.2 ?_
        (mem_closure_image hg.continuous.continuousAt hc)
      rintro _ ⟨y, hy, rfl⟩
      rw [hge hy.2]
      exact S.mapsTo_toFun n i hy
    · rw [hge hxE]
      exact S.mapsTo_toFun n i ⟨hx, hxE⟩
  have hrange : ∀ k, Disjoint (S.gap k) (range g) := fun k => disjoint_left.2 fun x hx => by
    rintro ⟨z, rfl⟩
    by_cases hz : z ∈ S.ends
    · exact disjoint_left.1 (S.gap_disjoint_regions k) hx (hends ▸ mem_image_of_mem g hz)
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      rw [hge hz] at hn
      exact disjoint_left.1 (S.gapAt_toFun n k) hn (mem_image_of_mem _ hz)
  refine ⟨g, hg, hge, hends, S.isOpen_gap, S.pairwise_disjoint_gap, hrange, fun x hx => ?_,
    fun k x hx => ?_, fun δ hδ => S.finite_big_gap hδ⟩
  · by_cases h : ∀ n, ∃ i, x ∈ S.region n i
    · refine absurd ?_ hx
      obtain ⟨z, -, hz⟩ : x ∈ g '' S.ends :=
        hends ▸ mem_iInter.2 fun n => mem_iUnion.2 (h n)
      exact ⟨z, hz⟩
    · push Not at h
      obtain ⟨n, hn⟩ := h
      rcases S.cover n x hn with ⟨z, hz, rfl⟩ | ⟨k, hk⟩
      · exact absurd ⟨z, hge hz⟩ hx
      · exact ⟨k, mem_iUnion.2 ⟨n, hk⟩⟩
  · have hxc : x ∈ closure (S.gap k) := frontier_subset_closure hx
    by_cases h : ∀ n, ∃ i, x ∈ S.region n i
    · obtain ⟨z, hz, rfl⟩ : x ∈ g '' S.ends :=
        hends ▸ mem_iInter.2 fun n => mem_iUnion.2 (h n)
      exact ⟨z, S.mem_rim_of_mem_closure hmaps hz hxc, rfl⟩
    · push Not at h
      obtain ⟨n, hn⟩ := h
      have hC : IsClosed (⋃ i, S.region n i) :=
        isClosed_iUnion_of_finite fun i => (S.isCompact_region n i).isClosed
      have hxn : x ∉ ⋃ i, S.region n i := by simpa using hn
      have hcl : x ∈ closure (S.gapAt n k) := by
        rw [_root_.mem_closure_iff] at hxc ⊢
        intro U hU hxU
        obtain ⟨y, ⟨hyU, hyC⟩, hy⟩ := hxc _ (hU.inter hC.isOpen_compl) ⟨hxU, hxn⟩
        exact ⟨y, hyU, S.gap_diff_subset n k ⟨hy, hyC⟩⟩
      have hout : x ∉ S.gapAt n k := fun h' => by
        rw [(S.isOpen_gap k).frontier_eq] at hx
        exact hx.2 (mem_iUnion.2 ⟨n, h'⟩)
      rcases S.frontier_gapAt n k (by
        rw [(S.isOpen_gapAt n k).frontier_eq]; exact ⟨hcl, hout⟩) with ⟨z, hz, rfl⟩ | h'
      · exact ⟨z, hz.1, hge hz.2⟩
      · exact absurd h' hxn

end DiscEmbedding
