import Canon.Lemmas.BordismPresentation.StringNet.Closed.Agreement
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Square
import Canon.Lemmas.BordismPresentation.StringNet.Words.Slide

/-!
# Strands and runs of a graph in a disc

A strand with at most one bend keeps its description in smaller pieces and in every graph that
agrees with its graph off its ends, and its value is the coevaluation of the colour of either of
its ends.  A run is an open segment along which the graph runs with a given colour.

## Main definitions

* `BordismPresentation.StringNets.IsStrand`: the data of the rule for strands.
* `BordismPresentation.StringNets.IsRun`: an open segment of the graph.

## Main results

* `BordismPresentation.StringNets.IsStrand.hasValue_cup`: the value.
* `BordismPresentation.StringNets.IsStrand.restrictFirst`, `restrictSecond`,
  `IsStrand.transfer`: smaller pieces and other graphs.
* `BordismPresentation.StringNets.IsRun.of_isStar_out`, `IsRun.of_isStar_in`, `IsRun.transfer`.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- In the piece `Q` the graph is one strand coloured `X`, from `p` through `m` to `q`. -/
structure IsStrand (G : GraphData C S) (h : ℂ → S) (Q : Set ℂ) (p m q : ℂ) (X : C) : Prop where
  mem_interior : m ∈ interior Q
  start_mem : p ∈ frontier Q
  stop_mem : q ∈ frontier Q
  exists_edge : ∃ (e : Fin G.numEdges) (φ χ : ℝ → ℝ), G.colour e = X ∧ φ 1 = χ 0 ∧
    StrictMonoOn φ (Icc 0 1) ∧ ContinuousOn φ (Icc 0 1) ∧ MapsTo φ (Icc 0 1) (Icc 0 1) ∧
    StrictMonoOn χ (Icc 0 1) ∧ ContinuousOn χ (Icc 0 1) ∧ MapsTo χ (Icc 0 1) (Icc 0 1) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, G.edge e (φ t) = h ((1 - t : ℝ) * p + (t : ℝ) * m) ∧
      G.edge e (χ t) = h ((1 - t : ℝ) * m + (t : ℝ) * q)
  support_subset : G.support ∩ h '' Q ⊆ h '' (segment ℝ p m ∪ segment ℝ m q)
  disjoint_vertex : Disjoint (range G.vertex) (h '' Q)

/-- The graph runs along the open segment from `p` to `q` with the colour `X`. -/
def IsRun (G : GraphData C S) (h : ℂ → S) (p q : ℂ) (X : C) : Prop :=
  ∀ s u : ℝ, 0 < s → s < u → u < 1 → ∃ (e : Fin G.numEdges) (φ : ℝ → ℝ), G.colour e = X ∧
    StrictMonoOn φ (Icc s u) ∧ ContinuousOn φ (Icc s u) ∧ MapsTo φ (Icc s u) (Icc 0 1) ∧
      ∀ t ∈ Icc s u, G.edge e (φ t) = h ((1 - t : ℝ) * p + (t : ℝ) * q)

section Line

/-- A combination of two combinations on one line. -/
theorem combination_combination (p q : ℂ) (a b t : ℝ) :
    ((1 - t : ℝ) : ℂ) * (((1 - a : ℝ) : ℂ) * p + (a : ℂ) * q) +
        (t : ℂ) * (((1 - b : ℝ) : ℂ) * p + (b : ℂ) * q) =
      ((1 - ((1 - t) * a + t * b) : ℝ) : ℂ) * p + (((1 - t) * a + t * b : ℝ) : ℂ) * q := by
  push_cast
  ring

/-- An increasing affine reparametrisation of the unit interval. -/
theorem lineTime_spec {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    MapsTo (fun t : ℝ => (1 - t) * a + t * b) (Icc 0 1) (Icc 0 1) ∧
      StrictMono (fun t : ℝ => (1 - t) * a + t * b) :=
  ⟨fun t ht => ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩,
    fun x y hxy => by simp only; nlinarith⟩

end Line

variable {G : GraphData C S} {h : ℂ → S} {Q Q' : Set ℂ} {p m q : ℂ} {X : C}

/-- The segments of a strand are in the piece. -/
theorem IsStrand.segments_subset (hs : IsStrand G h Q p m q X) (hQ : IsPiece Q) :
    segment ℝ p m ∪ segment ℝ m q ⊆ Q :=
  union_subset (segment_symm ℝ m p ▸ hQ.segment_subset hs.mem_interior hs.start_mem)
    (hQ.segment_subset hs.mem_interior hs.stop_mem)

/-- **A straight part of the first segment of a strand.** -/
theorem IsStrand.restrictFirst (hs : IsStrand G h Q p m q X) (hQ : IsPiece Q)
    (hinj : InjOn h unitSquare) (hsub : Q' ⊆ Q) {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (hc : c ≤ 1) {p' m' q' : ℂ}
    (hp : p' = ((1 - a : ℝ) : ℂ) * p + (a : ℂ) * m)
    (hm : m' = ((1 - b : ℝ) : ℂ) * p + (b : ℂ) * m)
    (hq : q' = ((1 - c : ℝ) : ℂ) * p + (c : ℂ) * m) (hmi : m' ∈ interior Q')
    (hpf : p' ∈ frontier Q') (hqf : q' ∈ frontier Q')
    (hin : (segment ℝ p m ∪ segment ℝ m q) ∩ Q' ⊆ segment ℝ p' m' ∪ segment ℝ m' q') :
    IsStrand G h Q' p' m' q' X := by
  obtain ⟨e, φ, χ, hX, hj, h1, h2, h3, h4, h5, h6, hon⟩ := hs.exists_edge
  obtain ⟨hA, hAm⟩ := lineTime_spec ha hab (hbc.le.trans hc)
  obtain ⟨hB, hBm⟩ := lineTime_spec (ha.trans hab.le) hbc hc
  refine ⟨hmi, hpf, hqf, ⟨e, fun t => φ ((1 - t) * a + t * b),
    fun t => φ ((1 - t) * b + t * c), hX, by simp,
    h1.comp (hAm.strictMonoOn _) hA, h2.comp (by fun_prop) hA, h3.comp hA,
    h1.comp (hBm.strictMonoOn _) hB, h2.comp (by fun_prop) hB, h3.comp hB, fun t ht => ?_⟩, ?_,
    hs.disjoint_vertex.mono_right (image_mono hsub)⟩
  · subst hp hm hq
    exact ⟨(hon _ (hA ht)).1.trans (congrArg h (combination_combination p m a b t).symm),
      (hon _ (hB ht)).1.trans (congrArg h (combination_combination p m b c t).symm)⟩
  · rintro x ⟨hx, y, hy, rfl⟩
    obtain ⟨y', hy', e'⟩ := hs.support_subset ⟨hx, y, hsub hy, rfl⟩
    obtain rfl : y' = y :=
      hinj (hQ.subset (hs.segments_subset hQ hy')) (hQ.subset (hsub hy)) e'
    exact mem_image_of_mem h (hin ⟨hy', hy⟩)

/-- **A straight part of the second segment of a strand.** -/
theorem IsStrand.restrictSecond (hs : IsStrand G h Q p m q X) (hQ : IsPiece Q)
    (hinj : InjOn h unitSquare) (hsub : Q' ⊆ Q) {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (hc : c ≤ 1) {p' m' q' : ℂ}
    (hp : p' = ((1 - a : ℝ) : ℂ) * m + (a : ℂ) * q)
    (hm : m' = ((1 - b : ℝ) : ℂ) * m + (b : ℂ) * q)
    (hq : q' = ((1 - c : ℝ) : ℂ) * m + (c : ℂ) * q) (hmi : m' ∈ interior Q')
    (hpf : p' ∈ frontier Q') (hqf : q' ∈ frontier Q')
    (hin : (segment ℝ p m ∪ segment ℝ m q) ∩ Q' ⊆ segment ℝ p' m' ∪ segment ℝ m' q') :
    IsStrand G h Q' p' m' q' X := by
  obtain ⟨e, φ, χ, hX, hj, h1, h2, h3, h4, h5, h6, hon⟩ := hs.exists_edge
  obtain ⟨hA, hAm⟩ := lineTime_spec ha hab (hbc.le.trans hc)
  obtain ⟨hB, hBm⟩ := lineTime_spec (ha.trans hab.le) hbc hc
  refine ⟨hmi, hpf, hqf, ⟨e, fun t => χ ((1 - t) * a + t * b),
    fun t => χ ((1 - t) * b + t * c), hX, by simp,
    h4.comp (hAm.strictMonoOn _) hA, h5.comp (by fun_prop) hA, h6.comp hA,
    h4.comp (hBm.strictMonoOn _) hB, h5.comp (by fun_prop) hB, h6.comp hB, fun t ht => ?_⟩, ?_,
    hs.disjoint_vertex.mono_right (image_mono hsub)⟩
  · subst hp hm hq
    exact ⟨(hon _ (hA ht)).2.trans (congrArg h (combination_combination m q a b t).symm),
      (hon _ (hB ht)).2.trans (congrArg h (combination_combination m q b c t).symm)⟩
  · rintro x ⟨hx, y, hy, rfl⟩
    obtain ⟨y', hy', e'⟩ := hs.support_subset ⟨hx, y, hsub hy, rfl⟩
    obtain rfl : y' = y :=
      hinj (hQ.subset (hs.segments_subset hQ hy')) (hQ.subset (hsub hy)) e'
    exact mem_image_of_mem h (hin ⟨hy', hy⟩)

/-- **A straight part of the segment of a strand before the bend**, for a strand of either
direction between `y` and `z`. -/
theorem IsStrand.restrictBefore {d : Bool} {y z : ℂ}
    (hs : IsStrand G h Q (cond d y z) m (cond d z y) X) (hQ : IsPiece Q)
    (hinj : InjOn h unitSquare) (hsub : Q' ⊆ Q) {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (hc : c ≤ 1) {p' m' q' : ℂ}
    (hp : p' = ((1 - a : ℝ) : ℂ) * y + (a : ℂ) * m)
    (hm : m' = ((1 - b : ℝ) : ℂ) * y + (b : ℂ) * m)
    (hq : q' = ((1 - c : ℝ) : ℂ) * y + (c : ℂ) * m) (hmi : m' ∈ interior Q')
    (hpf : p' ∈ frontier Q') (hqf : q' ∈ frontier Q')
    (hin : (segment ℝ y m ∪ segment ℝ m z) ∩ Q' ⊆ segment ℝ p' m' ∪ segment ℝ m' q') :
    IsStrand G h Q' (cond d p' q') m' (cond d q' p') X := by
  cases d
  · refine hs.restrictSecond hQ hinj hsub (a := 1 - c) (b := 1 - b) (c := 1 - a) (by linarith)
      (by linarith) (by linarith) (by linarith) ?_ ?_ ?_ hmi hqf hpf ?_
    · subst hq; push_cast; simp; ring
    · subst hm; push_cast; simp; ring
    · subst hp; push_cast; simp; ring
    · simp only [cond_false, segment_symm ℝ z m, segment_symm ℝ m y, segment_symm ℝ q' m',
        segment_symm ℝ m' p']
      rwa [union_comm, union_comm (segment ℝ m' q')]
  · exact hs.restrictFirst hQ hinj hsub ha hab hbc hc hp hm hq hmi hpf hqf hin

/-- **A straight part of the segment of a strand after the bend**, for a strand of either
direction between `y` and `z`. -/
theorem IsStrand.restrictAfter {d : Bool} {y z : ℂ}
    (hs : IsStrand G h Q (cond d y z) m (cond d z y) X) (hQ : IsPiece Q)
    (hinj : InjOn h unitSquare) (hsub : Q' ⊆ Q) {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (hc : c ≤ 1) {p' m' q' : ℂ}
    (hp : p' = ((1 - a : ℝ) : ℂ) * m + (a : ℂ) * z)
    (hm : m' = ((1 - b : ℝ) : ℂ) * m + (b : ℂ) * z)
    (hq : q' = ((1 - c : ℝ) : ℂ) * m + (c : ℂ) * z) (hmi : m' ∈ interior Q')
    (hpf : p' ∈ frontier Q') (hqf : q' ∈ frontier Q')
    (hin : (segment ℝ y m ∪ segment ℝ m z) ∩ Q' ⊆ segment ℝ p' m' ∪ segment ℝ m' q') :
    IsStrand G h Q' (cond d p' q') m' (cond d q' p') X := by
  cases d
  · refine hs.restrictFirst hQ hinj hsub (a := 1 - c) (b := 1 - b) (c := 1 - a) (by linarith)
      (by linarith) (by linarith) (by linarith) ?_ ?_ ?_ hmi hqf hpf ?_
    · subst hq; push_cast; simp; ring
    · subst hm; push_cast; simp; ring
    · subst hp; push_cast; simp; ring
    · simp only [cond_false, segment_symm ℝ z m, segment_symm ℝ m y, segment_symm ℝ q' m',
        segment_symm ℝ m' p']
      rwa [union_comm, union_comm (segment ℝ m' q')]
  · exact hs.restrictSecond hQ hinj hsub ha hab hbc hc hp hm hq hmi hpf hqf hin

/-- Runs on the parts of a run. -/
theorem IsRun.sub (hr : IsRun G h p q X) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {p' q' : ℂ} (hp : p' = ((1 - a : ℝ) : ℂ) * p + (a : ℂ) * q)
    (hq : q' = ((1 - b : ℝ) : ℂ) * p + (b : ℂ) * q) : IsRun G h p' q' X := by
  intro s u hs hsu hu
  obtain ⟨-, hTm⟩ := lineTime_spec ha hab hb
  obtain ⟨e, φ, hX, hm, hc, hI, hon⟩ := hr ((1 - s) * a + s * b) ((1 - u) * a + u * b)
    (by nlinarith) (hTm hsu) (by nlinarith)
  have hT : MapsTo (fun t : ℝ => (1 - t) * a + t * b) (Icc s u)
      (Icc ((1 - s) * a + s * b) ((1 - u) * a + u * b)) := fun t ht =>
    ⟨hTm.monotone ht.1, hTm.monotone ht.2⟩
  refine ⟨e, φ ∘ fun t => (1 - t) * a + t * b, hX, hm.comp (hTm.strictMonoOn _) hT,
    hc.comp (by fun_prop) hT, hI.comp hT, fun t ht => (hon _ (hT ht)).trans ?_⟩
  subst hp hq
  exact congrArg h (combination_combination p q a b t).symm

/-- A leg of a star whose half-edge starts at the vertex is a run away from it. -/
theorem IsRun.of_isStar_out {v : Fin G.numVertices} {m z : ℂ} {l : List ℂ}
    (hs : G.IsStar h Q v m l) {i : ℕ} (hz : l[i]? = some z)
    (hX : (G.ends v)[i]? = some (X, true)) : IsRun G h m z X := by
  obtain ⟨-, -, -, -, hlegs, -, -⟩ := hs
  obtain ⟨⟨e, d⟩, ha, hcol⟩ : ∃ a, (G.halfEdges v)[i]? = some a ∧
      (G.colour a.1, a.2) = (X, true) := by
    simpa [GraphData.ends, List.getElem?_map, Option.map_eq_some_iff] using hX
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcol
  obtain ⟨ψ, -, hm, hc, hI, hon⟩ := hlegs i _ z ha hz
  intro s u hs _ hu
  have hsub : Icc s u ⊆ Icc 0 1 := Icc_subset_Icc hs.le hu.le
  exact ⟨e, ψ, rfl, hm.mono hsub, hc.mono hsub, hI.mono_left hsub, fun t ht => hon t (hsub ht)⟩

/-- A leg of a star whose half-edge stops at the vertex is a run towards it. -/
theorem IsRun.of_isStar_in {v : Fin G.numVertices} {m z : ℂ} {l : List ℂ}
    (hs : G.IsStar h Q v m l) {i : ℕ} (hz : l[i]? = some z)
    (hX : (G.ends v)[i]? = some (X, false)) : IsRun G h z m X := by
  obtain ⟨-, -, -, -, hlegs, -, -⟩ := hs
  obtain ⟨⟨e, d⟩, ha, hcol⟩ : ∃ a, (G.halfEdges v)[i]? = some a ∧
      (G.colour a.1, a.2) = (X, false) := by
    simpa [GraphData.ends, List.getElem?_map, Option.map_eq_some_iff] using hX
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcol
  obtain ⟨ψ, -, hm, hc, hI, hon⟩ := hlegs i _ z ha hz
  intro s u hs _ hu
  have hT : MapsTo (fun t : ℝ => 1 - t) (Icc s u) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨e, fun t => 1 - ψ (1 - t), rfl, fun x hx y hy hxy => ?_,
    continuousOn_const.sub (hc.comp (by fun_prop) hT),
    fun t ht => ⟨sub_nonneg.2 (hI (hT ht)).2, sub_le_self _ (hI (hT ht)).1⟩, fun t ht => ?_⟩
  · have := hm (hT hy) (hT hx) (sub_lt_sub_left hxy 1)
    linarith
  · refine ((hon _ (hT ht)).trans ?_)
    refine congrArg h ?_
    push_cast
    ring

/-- **A run in a graph that agrees outside a set off the open segment.** -/
theorem IsRun.transfer (hr : IsRun G h p q X) {G' : GraphData C S} {K : Set S}
    (ho : G.OccursOutside G' K)
    (hK : ∀ t ∈ Ioo (0 : ℝ) 1, h ((1 - t : ℝ) * p + (t : ℝ) * q) ∉ K) : IsRun G' h p q X := by
  intro s u hs hsu hu
  obtain ⟨e, φ, rfl, hm, hc, hI, hon⟩ := hr s u hs hsu hu
  have hsI := left_mem_Icc.2 hsu.le
  have huI := right_mem_Icc.2 hsu.le
  obtain ⟨e', ψ, hcol, hm', hc', hI', hon'⟩ := ho.1 e (φ s) (hI hsI) (φ u) (hI huI)
    (hm hsI huI hsu) fun r hr hrK => by
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hsu.le hc hr
      exact hK t ⟨hs.trans_le ht.1, ht.2.trans_lt hu⟩ (hon t ht ▸ hrK)
  have hφ : MapsTo φ (Icc s u) (Icc (φ s) (φ u)) := fun t ht =>
    ⟨hm.monotoneOn hsI ht ht.1, hm.monotoneOn ht huI ht.2⟩
  exact ⟨e', ψ ∘ φ, hcol, hm'.comp hm hφ, hc'.comp hc hφ, hI'.comp hφ,
    fun t ht => (hon' _ (hφ ht)).trans (hon t ht)⟩

section Graph

variable [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}

/-- **A strand in a graph that agrees off the open strand.** -/
theorem IsStrand.transfer (G : ColouredGraph C σ U) (G' : ColouredGraph C σ U')
    (hs : IsStrand G.toGraphData h Q p m q X) (hQ : IsPiece Q) {K : Set S}
    (ho : G.OccursOutside G'.toGraphData K)
    (hK : ∀ z ∈ segment ℝ p m ∪ segment ℝ m q, z ≠ p → z ≠ q → h z ∉ K)
    (hsupp : G'.support ∩ h '' Q ⊆ h '' (segment ℝ p m ∪ segment ℝ m q))
    (hvert : Disjoint (range G'.vertex) (h '' Q)) :
    IsStrand G'.toGraphData h Q p m q X := by
  obtain ⟨e, φ, χ, rfl, hj, h1, h2, h3, h4, h5, h6, hon⟩ := hs.exists_edge
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hab : φ 0 < χ 1 := (h1 hI0 hI1 one_pos).trans (hj ▸ h4 hI0 hI1 one_pos)
  have hat : ∀ r ∈ Icc (φ 0) (χ 1),
      ∃ z ∈ segment ℝ p m ∪ segment ℝ m q, G.edge e r = h z := by
    intro r hr
    rcases le_total r (φ 1) with hle | hle
    · obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc zero_le_one h2 ⟨hr.1, hle⟩
      exact ⟨_, .inl (mem_segment_iff_exists.2 ⟨t, ht, rfl⟩), (hon t ht).1⟩
    · obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc zero_le_one h5 ⟨hj ▸ hle, hr.2⟩
      exact ⟨_, .inr (mem_segment_iff_exists.2 ⟨t, ht, rfl⟩), (hon t ht).2⟩
  have hedge : ∀ r ∈ Icc (φ 0) (χ 1), G.edge e r ∈ h '' Q := fun r hr => by
    obtain ⟨z, hz, e'⟩ := hat r hr
    exact e' ▸ mem_image_of_mem h (hs.segments_subset hQ hz)
  have hIoo : ∀ r ∈ Icc (φ 0) (χ 1), r ∈ Ioo (0 : ℝ) 1 := fun r hr =>
    mem_Ioo_of_edge_eq G ⟨(h3 hI0).1.trans hr.1, hr.2.trans (h6 hI1).2⟩ rfl fun w hw =>
      disjoint_left.1 hs.disjoint_vertex ⟨w, hw⟩ (hedge r hr)
  obtain ⟨e', ψ, hcol, hm, hc, hI, hψ⟩ := isTraced_of_interior G G' (h3 hI0).1 (h6 hI1).2 hab
    (fun r hr hv => disjoint_left.1 hvert hv (hedge r (Ioo_subset_Icc_self hr)))
    fun r u hr hru hu => ho.1 e r ⟨(h3 hI0).1.trans hr.le, (hru.trans hu).le.trans (h6 hI1).2⟩ u
      ⟨((h3 hI0).1.trans hr.le).trans hru.le, hu.le.trans (h6 hI1).2⟩ hru fun t ht htK => by
        have ht' : t ∈ Icc (φ 0) (χ 1) := ⟨hr.le.trans ht.1, ht.2.trans hu.le⟩
        obtain ⟨z, hz, e'⟩ := hat t ht'
        refine hK z hz ?_ ?_ (e' ▸ htK) <;> rintro rfl
        · have e0 : G.edge e (φ 0) = h z := by simpa using (hon 0 hI0).1
          exact (hr.trans_le ht.1).ne ((G.edge_injOn e) (hIoo _ (left_mem_Icc.2 hab.le))
            (hIoo t ht') (e0.trans e'.symm))
        · have e1 : G.edge e (χ 1) = h z := by simpa using (hon 1 hI1).2
          exact (ht.2.trans_lt hu).ne' ((G.edge_injOn e) (hIoo _ (right_mem_Icc.2 hab.le))
            (hIoo t ht') (e1.trans e'.symm))
  have hφ : MapsTo φ (Icc 0 1) (Icc (φ 0) (χ 1)) := fun t ht =>
    ⟨h1.monotoneOn hI0 ht ht.1,
      ((h1.monotoneOn ht hI1 ht.2).trans_eq hj).trans (h4 hI0 hI1 one_pos).le⟩
  have hχ : MapsTo χ (Icc 0 1) (Icc (φ 0) (χ 1)) := fun t ht =>
    ⟨((h1 hI0 hI1 one_pos).le.trans_eq hj).trans (h4.monotoneOn hI0 ht ht.1),
      h4.monotoneOn ht hI1 ht.2⟩
  exact ⟨hs.mem_interior, hs.start_mem, hs.stop_mem, ⟨e', ψ ∘ φ, ψ ∘ χ, hcol, congrArg ψ hj,
    hm.comp h1 hφ, hc.comp h2 hφ, hI.comp hφ, hm.comp h4 hχ, hc.comp h5 hχ, hI.comp hχ,
    fun t ht => ⟨(hψ _ (hφ ht)).trans (hon t ht).1, (hψ _ (hχ ht)).trans (hon t ht).2⟩⟩,
    hsupp, hvert⟩

end Graph

section Value

variable [PivotalCategoryB C]

/-- The coevaluation of a strand is the parallel strand at either of its ends. -/
theorem turnOn_eq_cup (X : C) :
    (turnOn (X, true) : 𝟙_ C ⟶ lineObj [(X, true), (X, false)]) =
      linePairing.cup [(X, false)] := by
  rw [cup_singleton, ← turnOn_opposite (X, false) rfl]
  exact (Category.comp_id _).symm

/-- The value of a strand. -/
theorem IsStrand.hasValue (hs : IsStrand G h Q p m q X) :
    HasValue G h Q [⟨q, (X, true)⟩, ⟨p, (X, false)⟩] (linePairing.cup [(X, false)]) := by
  obtain ⟨e, φ, χ, rfl, hj, h1, h2, h3, h4, h5, h6, hon⟩ := hs.exists_edge
  exact turnOn_eq_cup (G.colour e) ▸ HasValue.strand e p m q φ χ hs.mem_interior hs.start_mem
    hs.stop_mem hj h1 h2 h3 h4 h5 h6 hon hs.support_subset hs.disjoint_vertex

/-- Parallel strands of one letter on the legs in the other order. -/
theorem hasValue_cup_swap {y z : ℂ}
    (hv : HasValue G h Q [⟨z, (X, true)⟩, ⟨y, (X, false)⟩] (linePairing.cup [(X, false)])) :
    HasValue G h Q [⟨y, (X, false)⟩, ⟨z, (X, true)⟩] (linePairing.cup [(X, true)]) := by
  have h2 := hasValue_turn (G := G) (h := h) (Q := Q) (U := [⟨z, (X, true)⟩])
    (V := [⟨y, (X, false)⟩]) (a := [(X, true)]) (b := [(X, false)]) rfl rfl
    (x := linePairing.cup [(X, false)]) (by
      erw [Category.comp_id]
      exact hv)
  refine Eq.mp ?_ h2
  congr 1
  have key := linePairing.idv_flip (X, false) (L := [(X, false)] ++ [(X, true)]) rfl rfl rfl
  refine (congrArg (fun x => CategoryStruct.comp x (castLine _)) key).trans ?_
  simp [castLine]
  exact Category.comp_id _

/-- **The value of a strand at either end**: it runs to `z` when `a` is a positive sign and from
`z` when it is negative, and the leg at `z` is `a`. -/
theorem IsStrand.hasValue_cup {y z : ℂ} {a : C × Bool}
    (hs : IsStrand G h Q (cond a.2 y z) m (cond a.2 z y) a.1) :
    HasValue G h Q [⟨y, opposite a⟩, ⟨z, a⟩] (linePairing.cup [a]) := by
  obtain ⟨Y, d⟩ := a
  cases d
  · exact hs.hasValue
  · exact hasValue_cup_swap hs.hasValue

end Value

end BordismPresentation.StringNets
