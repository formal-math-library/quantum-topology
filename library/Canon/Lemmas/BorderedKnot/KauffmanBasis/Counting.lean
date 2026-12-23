/-
The corners of a family in the regions of a marked sliced diagram.
-/
import Canon.Lemmas.BorderedKnot.KauffmanBasis.Families
import Canon.Lemmas.BorderedKnot.Regions.Graph

/-!
# Counting in a region

In a region the loads of the slab regions add up to the number of its intervals between the rows,
and in a family every slab region receives one.  So the corners of a full family lie one in each
region away from the marked edge: they form a Kauffman state.

## Main results

* `BorderedKnot.MarkedSlicedDiagram.sum_rowLoad_region`: the loads in a region.
* `BorderedKnot.MarkedSlicedDiagram.IsFullFamily.isKauffmanState`: the corners are a state.
-/

namespace BorderedKnot.MarkedSlicedDiagram

open Diagram BorderedKnot.Regions BorderedKnot.StateSum Finset

variable (D : MarkedSlicedDiagram)

/-- The unbounded region. -/
def outerRegion : D.Region := D.regionOf (0, 0)

/-- The region above the global minimum. -/
def innerRegion : D.Region := D.regionOf (D.word.length - 1, 1)

/-- The leftmost and the rightmost interval of a line lie in the unbounded region. -/
theorem regionOf_outer {j : ℕ} (hj : j ≤ D.word.length) :
    D.regionOf (j, 0) = D.outerRegion ∧
      D.regionOf (j, lineCount D.word j) = D.outerRegion := by
  induction j with
  | zero => rw [lineCount_zero D.isRowDiagram]; exact ⟨rfl, rfl⟩
  | succ j ih =>
    obtain ⟨h₁, h₂⟩ := ih (by omega)
    obtain ⟨⟨t₀, b₀⟩, hR⟩ := node_outer D.isRowDiagram (show j < D.word.length by omega)
    exact ⟨(regionOf_eq_of_node_eq (by omega) (Nat.zero_le _) (Nat.zero_le _)
        (t₀.trans b₀.symm)).symm.trans h₁,
      (regionOf_eq_of_node_eq (by omega) le_rfl le_rfl hR).symm.trans h₂⟩

/-- The region of a number of a slab, for the numbers of its regions. -/
noncomputable def slabRegion (j n : ℕ) : D.Region :=
  if h : j < D.word.length ∧ n < slabCount D.word j then D.nodeRegion ⟨⟨j, h.1⟩, ⟨n, h.2⟩⟩
  else D.outerRegion

/-- The region of a slab region by its numbers. -/
theorem slabRegion_eq (v : Node D.word) : D.slabRegion v.1.val v.2.val = D.nodeRegion v :=
  dif_pos ⟨v.1.isLt, v.2.isLt⟩

/-- The intervals on both sides of a slab region lie in its region. -/
theorem slabRegion_node {j : ℕ} (hj : j < D.word.length) (a : ℕ) :
    (a ≤ lineCount D.word j →
      D.slabRegion j (topNode (piece D.word j) (place D.word j) a) = D.regionOf (j, a)) ∧
      (a ≤ lineCount D.word (j + 1) →
        D.slabRegion j (botNode (piece D.word j) (place D.word j) a) = D.regionOf (j + 1, a)) := by
  obtain ⟨k₁, k₂⟩ := node_lt_slabCount D.isRowDiagram hj a
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · rw [slabRegion, dif_pos ⟨hj, k₁ ha⟩, ← D.regionOf_top hj ha rfl]
  · rw [slabRegion, dif_pos ⟨hj, k₂ ha⟩, ← D.regionOf_bot hj ha rfl]

open Classical in
/-- The numbers of free and of occupied intervals of a line in a region. -/
noncomputable def lineCard (r : D.Region) (j : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  ((range (lineCount D.word j + 1)).filter fun a => D.regionOf (j, a) = r ∧ P a).card

open Classical in
/-- The fibres of a line over the slab regions of one region. -/
theorem sum_fibre_region {m N : ℕ} {f : ℕ → ℕ} {R : ℕ → D.Region} {S : ℕ → D.Region}
    (hf : ∀ a ≤ m, f a < N) (hR : ∀ a ≤ m, S (f a) = R a) (r : D.Region) (P : ℕ → Prop)
    [DecidablePred P] :
    (∑ n ∈ range N, if S n = r then ((range (m + 1)).filter fun a => f a = n ∧ P a).card else 0) =
      ((range (m + 1)).filter fun a => R a = r ∧ P a).card := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := range N) fun a ha =>
    mem_range.2 (hf a (Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 ha).1)))]
  refine sum_congr rfl fun n _ => ?_
  rw [filter_filter]
  split_ifs with h
  · refine congrArg card (filter_congr fun a ha => ?_)
    have ha := Nat.lt_succ_iff.1 (mem_range.1 ha)
    exact ⟨fun k => ⟨⟨(hR a ha).symm.trans (by rw [k.1, h]), k.2⟩, k.1⟩, fun k => ⟨k.2, k.1.2⟩⟩
  · refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun a ha k => h ?_)).symm
    rw [← k.2, hR a (Nat.lt_succ_iff.1 (mem_range.1 ha)), k.1.1]

open Classical in
/-- The loads of one slab in a region. -/
theorem sum_rowLoad_slab (x : ℕ → Finset ℕ) (r : D.Region) {j : ℕ} (hj : j < D.word.length) :
    (∑ n ∈ range (slabCount D.word j),
      if D.slabRegion j n = r then rowLoad D.word x j n else 0) =
      D.lineCard r j (· ∉ x j) + D.lineCard r (j + 1) (· ∈ x (j + 1)) := by
  have hk := node_lt_slabCount D.isRowDiagram hj
  unfold lineCard lineCount
  rw [← D.sum_fibre_region (fun a ha => (hk a).1 ha) (fun a ha => (D.slabRegion_node hj a).1 ha)
      r (· ∉ x j),
    ← D.sum_fibre_region (fun a ha => (hk a).2 ha) (fun a ha => (D.slabRegion_node hj a).2 ha)
      r (· ∈ x (j + 1)), ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  unfold rowLoad load
  split_ifs <;> rfl

open Classical in
/-- The intervals between the rows in a region. -/
noncomputable def regionEdges (r : D.Region) : ℕ :=
  Fintype.card {e : Edge D.word // D.nodeRegion (lowerEnd D.isRowDiagram e) = r}

open Classical in
/-- The intervals between the rows in a region, line by line. -/
theorem regionEdges_eq (r : D.Region) :
    D.regionEdges r = ∑ i ∈ range (D.word.length - 1), D.lineCard r (i + 1) fun _ => True := by
  rw [regionEdges, Fintype.card_subtype, card_filter, Fintype.sum_sigma,
    ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [lineCard, card_filter, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun a _ => ?_
  simp only [and_true]
  rw [show D.nodeRegion (lowerEnd D.isRowDiagram ⟨i, a⟩) = D.regionOf (i.val + 1, a.val)
    from (D.regionOf_top (show i.val + 1 < D.word.length by omega)
      (Nat.le_of_lt_succ a.isLt) rfl).symm]

open Classical in
/-- **The loads in a region** of states that are free at both ends. -/
theorem sum_rowLoad_region {x : ℕ → Finset ℕ} (h₀ : x 0 = ∅) (h₁ : x D.word.length = ∅)
    (r : D.Region) :
    (∑ v : Node D.word, if D.nodeRegion v = r then rowLoad D.word x v.1.val v.2.val else 0) =
      D.regionEdges r + if D.outerRegion = r then 1 else 0 := by
  have hsplit : (∑ v : Node D.word,
      if D.nodeRegion v = r then rowLoad D.word x v.1.val v.2.val else 0) =
      ∑ j ∈ range D.word.length,
        (D.lineCard r j (· ∉ x j) + D.lineCard r (j + 1) (· ∈ x (j + 1))) := by
    rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ => ?_
    rw [← D.sum_rowLoad_slab x r j.isLt, ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun n _ => by rw [← D.slabRegion_eq ⟨j, n⟩]
  have hline : ∀ i, D.lineCard r i (· ∈ x i) + D.lineCard r i (· ∉ x i) =
      D.lineCard r i fun _ => True := fun i => by
    unfold lineCard
    rw [← card_union_of_disjoint (disjoint_filter.2 fun a _ k₁ k₂ => k₂.2 k₁.2), ← filter_or]
    refine congrArg card (filter_congr fun a _ => ?_)
    tauto
  obtain ⟨L, hL⟩ : ∃ L, D.word.length = L + 1 :=
    ⟨D.word.length - 1, by have := D.isRowDiagram.two_le; omega⟩
  have hends : D.lineCard r 0 (· ∉ x 0) = (if D.outerRegion = r then 1 else 0) ∧
      D.lineCard r (L + 1) (· ∈ x (L + 1)) = 0 := by
    constructor
    · rw [lineCard, lineCount_zero D.isRowDiagram, h₀]
      by_cases h : D.outerRegion = r
      · simp [h, show D.regionOf (0, 0) = r from h, filter_singleton]
      · simp [h, show D.regionOf (0, 0) ≠ r from h, filter_singleton]
    · rw [lineCard, ← hL, h₁]
      simp
  rw [hsplit, regionEdges_eq, hL, Nat.add_sub_cancel, sum_add_distrib, sum_range_succ', hends.1,
    sum_range_succ, hends.2, ← sum_congr rfl fun i _ => hline (i + 1), sum_add_distrib]
  omega

/-- The region of a corner. -/
theorem cornerRegion_eq {j : ℕ} (hj : j < D.word.length) (hc : (piece D.word j).isCross = true)
    (c : Corner) : D.cornerRegion j c = D.slabRegion j (cornerNode (place D.word j) c) := by
  obtain ⟨r, h⟩ := D.isRowDiagram.shape hj
  have ht : lineCount D.word j = _ := h.top
  have hb : lineCount D.word (j + 1) = _ := h.bottom
  have hn : ∀ a, topNode (piece D.word j) (place D.word j) a =
      (if a ≤ place D.word j + 1 then a else a + 1) ∧
      botNode (piece D.word j) (place D.word j) a =
        (if a ≤ place D.word j then a else a + 1) := fun a => by
    revert hc
    cases piece D.word j <;> simp [Elementary.isCross, topNode, botNode]
  have he : (turnPiece (Sliced.layer D.word j)).ends true = 2 ∧
      (turnPiece (Sliced.layer D.word j)).ends false = 2 := by
    revert hc
    unfold piece
    cases turnPiece (Sliced.layer D.word j) <;> simp [Elementary.isCross, Elementary.ends]
  rw [he.1] at ht
  rw [he.2] at hb
  have hp : place D.word j = turnAt (Sliced.layer D.word j) := rfl
  cases c <;> simp only [cornerRegion, pieceIndex_eq_turnAt, ← hp, Nat.add_sub_cancel, cornerNode]
  · rw [← (D.slabRegion_node hj _).1 (by omega), (hn _).1, if_pos le_rfl]
  · rw [← (D.slabRegion_node hj _).2 (by omega), (hn _).2, if_neg (by omega)]
  · rw [← (D.slabRegion_node hj _).1 (by omega), (hn _).1, if_pos (by omega)]
  · rw [← (D.slabRegion_node hj _).1 (by omega), (hn _).1, if_neg (by omega)]

/-- The row of a crossing by its number. -/
theorem getD_crossingRows_crossIndex {j : ℕ} (hj : j < D.word.length)
    (hc : (piece D.word j).isCross = true) :
    D.crossIndex j < D.numCrossings ∧ D.crossingRows.getD (D.crossIndex j) 0 = j := by
  obtain ⟨r, hr⟩ : ∃ r, D.word.length = j + 1 + r := ⟨D.word.length - (j + 1), by omega⟩
  have hk : (pieceKind (Sliced.layer D.word j)).isCross = true := by rwa [pieceKind_layer]
  have hsplit : D.crossingRows = ((List.range j).filter fun i =>
      (pieceKind (Sliced.layer D.word i)).isCross) ++ j ::
        ((List.range r).map (j + 1 + ·)).filter fun i =>
          (pieceKind (Sliced.layer D.word i)).isCross := by
    rw [crossingRows, hr, List.range_add, List.filter_append, List.range_succ, List.filter_append]
    simp [hk]
  constructor
  · rw [numCrossings, hsplit, List.length_append, List.length_cons, crossIndex]
    omega
  · rw [hsplit, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [crossIndex]),
      crossIndex, Nat.sub_self]
    rfl

/-- The crossing rows and their numbers. -/
theorem crossingRows_getD {i : ℕ} (hi : i < D.numCrossings) :
    D.crossingRows.getD i 0 < D.word.length ∧
      (piece D.word (D.crossingRows.getD i 0)).isCross = true ∧
      D.crossIndex (D.crossingRows.getD i 0) = i := by
  have hi' : i < D.crossingRows.length := hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  have hmem : D.crossingRows[i] < D.word.length ∧
      (piece D.word D.crossingRows[i]).isCross = true := by
    obtain ⟨h₁, h₂⟩ := List.mem_filter.1 (List.getElem_mem hi')
    exact ⟨List.mem_range.1 h₁, by rw [← pieceKind_layer]; exact h₂⟩
  refine ⟨hmem.1, hmem.2, ?_⟩
  obtain ⟨h₁, h₂⟩ := D.getD_crossingRows_crossIndex hmem.1 hmem.2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show _ < D.crossingRows.length from h₁),
    Option.getD_some] at h₂
  exact (List.Nodup.getElem_inj_iff (show D.crossingRows.Nodup from
    List.nodup_range.filter _)).1 h₂

open Classical in
/-- The corners chosen in a region, slab by slab. -/
theorem sum_cornerInd_region (q : List Corner) (r : D.Region) :
    (∑ v : Node D.word, if D.nodeRegion v = r then D.cornerInd q v.1.val v.2.val else 0) =
      (univ.filter fun i : Fin D.numCrossings =>
        D.cornerRegion (D.crossingRows.getD i.val 0) (q.getD i.val .north) = r).card := by
  have hslab : ∀ j : Fin D.word.length, (∑ n : Fin (slabCount D.word j.val),
      if D.nodeRegion ⟨j, n⟩ = r then D.cornerInd q j.val n.val else 0) =
      if (piece D.word j.val).isCross = true ∧ D.cornerRegion j.val (D.cornerAt q j.val) = r
        then 1 else 0 := by
    intro j
    by_cases hc : (piece D.word j.val).isCross = true
    · have hlt : cornerNode (place D.word j.val) (D.cornerAt q j.val) < slabCount D.word j.val := by
        obtain ⟨s, h⟩ := D.isRowDiagram.shape j.isLt
        rw [slabCount_eq h, show place D.word j.val = turnAt (Sliced.layer D.word j.val) from rfl]
        revert hc
        unfold piece
        cases turnPiece (Sliced.layer D.word j.val) <;> cases D.cornerAt q j.val <;>
          simp [Elementary.isCross, nodeCount, cornerNode] <;> omega
      rw [sum_eq_single ⟨_, hlt⟩]
      · rw [D.cornerRegion_eq j.isLt hc, slabRegion, dif_pos ⟨j.isLt, hlt⟩]
        simp [cornerInd, hc]
      · intro n _ hn
        rw [show D.cornerInd q j.val n.val = 0 from if_neg fun k => hn (Fin.ext k.2), ite_self]
      · simp
    · simp [cornerInd, hc]
  rw [Fintype.sum_sigma, sum_congr rfl fun j _ => hslab j, ← card_filter]
  symm
  refine card_bij (fun i _ => (⟨D.crossingRows.getD i.val 0,
    (D.crossingRows_getD i.isLt).1⟩ : Fin D.word.length)) ?_ ?_ ?_
  · intro i hi
    obtain ⟨-, hc, hidx⟩ := D.crossingRows_getD i.isLt
    refine mem_filter.2 ⟨mem_univ _, hc, ?_⟩
    exact (congrArg (fun k => D.cornerRegion (D.crossingRows.getD i.val 0) (q.getD k .north))
      hidx).trans (mem_filter.1 hi).2
  · intro i _ i' _ h
    have h' := congrArg (fun k : Fin D.word.length => D.crossIndex k.val) h
    rw [(D.crossingRows_getD i.isLt).2.2, (D.crossingRows_getD i'.isLt).2.2] at h'
    exact Fin.ext h'
  · intro j hj
    obtain ⟨-, hc, hr⟩ := mem_filter.1 hj
    obtain ⟨h₁, h₂⟩ := D.getD_crossingRows_crossIndex j.isLt hc
    refine ⟨⟨_, h₁⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, Fin.ext h₂⟩
    rw [h₂]
    exact hr

open Classical in
/-- A region has at most one slab region more than intervals, the unbounded one no more. -/
theorem card_region_le (r : D.Region) :
    (univ.filter fun v => D.nodeRegion v = r).card + (if D.outerRegion = r then 1 else 0) ≤
      D.regionEdges r + 1 := by
  have hd := D.isRowDiagram
  have hloc : ∀ g ∈ LinearMap.ker (coboundary (upperEnd hd) (lowerEnd hd)),
      ∀ v v', D.nodeRegion v = D.nodeRegion v' → g v = g v' :=
    fun g hg v v' h => D.eq_of_nodeRegion_eq hg h
  rw [← Fintype.card_subtype]
  split_ifs with h
  · have hlen := hd.two_le
    let e₀ : Edge D.word := ⟨⟨0, by omega⟩, ⟨0, Nat.succ_pos _⟩⟩
    have he₀ : D.nodeRegion (lowerEnd hd e₀) = r :=
      (D.regionOf_top (show 1 < D.word.length by omega) (Nat.zero_le _) rfl).symm.trans
        ((D.regionOf_outer (show 1 ≤ D.word.length by omega)).1.trans h)
    have hy : outerCycle D.word e₀ ≠ 0 := by
      simp [outerCycle, e₀, show simpleEnds (Sliced.layer D.word 1) true = 2 from (first_row hd).2.2]
    have := card_part_le_of_cycle D.nodeRegion_upperEnd hloc r (divergence_outerCycle hd) he₀ hy
    unfold regionEdges
    omega
  · exact card_part_le D.nodeRegion_upperEnd hloc r

variable {D}

open Classical in
/-- The corners of a full family in a region, with the region above the minimum. -/
theorem IsFullFamily.card_corners {q : List Corner} {x : ℕ → Finset ℕ}
    (hx : D.IsFullFamily q x) (r : D.Region) :
    (univ.filter fun i : Fin D.numCrossings =>
        D.cornerRegion (D.crossingRows.getD i.val 0) (q.getD i.val .north) = r).card +
      D.regionEdges r + (if D.innerRegion = r then 1 else 0) =
      (univ.filter fun v => D.nodeRegion v = r).card := by
  have hd := D.isRowDiagram
  have hlen := hd.two_le
  have hlast : D.word.length - 1 < D.word.length := by omega
  obtain ⟨hpiece, hplace, hm⟩ := last_row hd
  have hcount := slabCount_last (D := D)
  let v₀ : Node D.word := ⟨⟨_, hlast⟩, ⟨0, by dsimp only; omega⟩⟩
  let v₁ : Node D.word := ⟨⟨_, hlast⟩, ⟨1, by dsimp only; omega⟩⟩
  have hv₀ : D.nodeRegion v₀ = D.outerRegion := by
    rw [← D.regionOf_top hlast (Nat.zero_le _) (n := v₀.2) (by rw [hpiece, hplace]; rfl)]
    exact (D.regionOf_outer hlast.le).1
  have hv₁ : D.nodeRegion v₁ = D.innerRegion :=
    (D.regionOf_top hlast (by omega) (n := v₁.2) (by rw [hpiece, hplace]; rfl)).symm
  have hpoint : ∀ v : Node D.word,
      (if D.nodeRegion v = r then rowLoad D.word x v.1.val v.2.val else 0) +
        (if D.nodeRegion v = r then D.cornerInd q v.1.val v.2.val else 0) +
        (if v = v₁ then (if D.innerRegion = r then 1 else 0) else 0) =
      (if D.nodeRegion v = r then 1 else 0) +
        if v = v₀ then (if D.outerRegion = r then 1 else 0) else 0 := by
    intro v
    obtain ⟨⟨j, hj⟩, ⟨n, hn⟩⟩ := v
    rcases Nat.lt_or_ge j (D.word.length - 1) with hlt | hge
    · have hne : ∀ u : Node D.word, u.1.val = D.word.length - 1 →
          (⟨⟨j, hj⟩, ⟨n, hn⟩⟩ : Node D.word) ≠ u := fun u hu e => by
        have := congrArg (fun u : Node D.word => u.1.val) e
        simp only at this
        omega
      rw [if_neg (hne v₁ rfl), if_neg (hne v₀ rfl)]
      split_ifs <;> simp [hx.family.load_eq hlt hj hn]
    · obtain rfl : j = D.word.length - 1 := by omega
      have hcorner : D.cornerInd q (D.word.length - 1) n = 0 := by
        simp [cornerInd, hpiece, Elementary.isCross]
      dsimp only at hn ⊢
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
      · rw [if_neg (show (v₀ : Node D.word) ≠ v₁ by simp [v₀, v₁]), if_pos rfl, hcorner,
          hx.load_last.1, ← hv₀]
        split_ifs <;> rfl
      · rw [if_neg (show (v₁ : Node D.word) ≠ v₀ by simp [v₀, v₁]), if_pos rfl, hcorner,
          hx.load_last.2, ← hv₁]
        split_ifs <;> rfl
  have h := sum_congr (s₁ := (univ : Finset (Node D.word))) rfl fun v _ => hpoint v
  simp only [sum_add_distrib] at h
  rw [D.sum_rowLoad_region hx.family.start hx.finish r, D.sum_cornerInd_region q r, sum_ite_eq',
    sum_ite_eq', ← card_filter] at h
  simp only [mem_univ, if_true] at h
  omega

/-- The crossings above the last row are all the crossings. -/
theorem crossIndex_last : D.crossIndex (D.word.length - 1) = D.numCrossings := by
  have := D.isRowDiagram.two_le
  rw [crossIndex, numCrossings, crossingRows]
  conv_rhs => rw [show D.word.length = D.word.length - 1 + 1 by omega, List.range_succ,
    List.filter_append]
  simp [pieceKind_layer, (last_row D.isRowDiagram).1, Elementary.isCross]

open Classical in
/-- **The corners of a full family form a Kauffman state.** -/
theorem IsFullFamily.isKauffmanState {q : List Corner} {x : ℕ → Finset ℕ}
    (hx : D.IsFullFamily q x) : D.IsKauffmanState q := by
  set ρ : Fin D.numCrossings → D.Region := fun i =>
    D.cornerRegion (D.crossingRows.getD i.val 0) (q.getD i.val .north) with hρ
  have hbound : ∀ r, (univ.filter fun i => ρ i = r).card +
      (if D.innerRegion = r then 1 else 0) + (if D.outerRegion = r then 1 else 0) ≤ 1 := fun r => by
    have h₁ : (univ.filter fun i => ρ i = r).card + D.regionEdges r +
        (if D.innerRegion = r then 1 else 0) = (univ.filter fun v => D.nodeRegion v = r).card :=
      hx.card_corners r
    have h₂ := D.card_region_le r
    omega
  have hnot : ∀ i, ρ i ∉ D.markedRegions := by
    intro i hi
    have h := hbound (ρ i)
    have : 1 ≤ (univ.filter fun i' => ρ i' = ρ i).card := card_pos.2 ⟨i, by simp⟩
    rcases hi with hi | hi
    · rw [if_pos (hi.symm ▸ rfl : D.outerRegion = ρ i)] at h
      omega
    · rw [if_pos (Eq.symm hi : D.innerRegion = ρ i)] at h
      omega
  let f : Fin D.numCrossings → {r : D.Region // r ∉ D.markedRegions} := fun i => ⟨ρ i, hnot i⟩
  have hinj : Function.Injective f := fun i i' h => by
    have hρ' : ρ i = ρ i' := congrArg Subtype.val h
    by_contra hne
    have hb := hbound (ρ i)
    have : 2 ≤ (univ.filter fun k => ρ k = ρ i).card := by
      rw [← card_pair hne]
      exact card_le_card fun k hk => by
        rcases mem_insert.1 hk with rfl | hk
        · simp
        · simp [mem_singleton.1 hk, hρ']
    omega
  have := Fintype.ofFinite D.Region
  have hcard : Fintype.card {r : D.Region // r ∉ D.markedRegions} = D.numCrossings := by
    rw [← Nat.card_eq_fintype_card, show {r : D.Region // r ∉ D.markedRegions} =
      ↥(D.markedRegionsᶜ) from rfl, Nat.card_coe_set_eq, Set.ncard_compl, D.nat_card_region,
      D.ncard_markedRegions, Nat.add_sub_cancel]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by rw [hcard, Fintype.card_fin]⟩
  refine ⟨hx.family.length.trans crossIndex_last, hnot, fun r hr => ?_⟩
  obtain ⟨i, hi⟩ := hbij.2 ⟨r, hr⟩
  exact ⟨i, congrArg Subtype.val hi, fun i' hi' => hinj ((Subtype.ext hi').trans hi.symm)⟩

end BorderedKnot.MarkedSlicedDiagram
