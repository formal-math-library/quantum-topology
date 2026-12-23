/-
The states of the lines of a Kauffman state.
-/
import Canon.Lemmas.BorderedKnot.KauffmanBasis.Counting

/-!
# A family for every Kauffman state

Take away the outermost intervals of the lines.  With the outer slab regions, the corners and the
slab region above the minimum as roots, every slab region is joined to a root and there are no
more intervals than other slab regions; the orientation towards the roots gives the states of the
lines.

## Main results

* `BorderedKnot.MarkedSlicedDiagram.lineCount_pos`: every line between two rows meets the knot.
* `BorderedKnot.MarkedSlicedDiagram.exists_isFullFamily`: the family of a Kauffman state.
-/

namespace BorderedKnot.MarkedSlicedDiagram

open Diagram BorderedKnot.Regions BorderedKnot.StateSum Finset

variable (D : MarkedSlicedDiagram)

/-- Every line between two rows meets the knot. -/
theorem lineCount_pos {i : ℕ} (h₁ : 1 ≤ i) (hi : i < D.word.length) :
    0 < lineCount D.word i := by
  classical
  by_contra hzero
  have hd := D.isRowDiagram
  have h0 : lineCount D.word i = 0 := by omega
  -- the part above the line of the cycle around the diagram is a cycle
  set y : Edge D.word → ℚ := fun e => if e.1.val + 1 < i then outerCycle D.word e else 0 with hy
  have hzeroLine : ∀ e : Edge D.word, e.1.val + 1 = i → outerCycle D.word e = 0 := by
    intro e he
    have ha := e.2.isLt
    have hm : simpleEnds (Sliced.layer D.word (e.1.val + 1)) true = 0 := by rw [he]; exact h0
    simp [outerCycle, show e.2.val = 0 by omega, hm]
  have hdiv : divergence (upperEnd hd) (lowerEnd hd) y = 0 := by
    funext v
    have h := congrFun (divergence_outerCycle hd) v
    rw [divergence_apply, Pi.zero_apply] at h ⊢
    have key : ∀ f : Edge D.word → Node D.word, (f = upperEnd hd ∨ f = lowerEnd hd) →
        ∀ e, f e = v → y e = if v.1.val < i then outerCycle D.word e else 0 := by
      intro f hf e he
      have hpos : v.1.val = e.1.val ∨ v.1.val = e.1.val + 1 := by
        rcases hf with rfl | rfl
        · exact Or.inl (he ▸ rfl)
        · exact Or.inr (he ▸ rfl)
      by_cases hei : e.1.val + 1 = i
      · simp [hy, hei, hzeroLine e hei]
      · simp only [hy]
        refine if_congr ?_ rfl rfl
        omega
    have hsum : ∀ f : Edge D.word → Node D.word, (f = upperEnd hd ∨ f = lowerEnd hd) →
        (∑ e, if f e = v then y e else 0) =
          if v.1.val < i then ∑ e, (if f e = v then outerCycle D.word e else 0) else 0 := by
      intro f hf
      have hterm : ∀ e, (if f e = v then y e else 0) = if v.1.val < i then
          (if f e = v then outerCycle D.word e else 0) else 0 := fun e => by
        by_cases he : f e = v
        · rw [if_pos he, key f hf e he, if_pos he]
        · rw [if_neg he, if_neg he, ite_self]
      rw [sum_congr rfl fun e _ => hterm e]
      split_ifs
      · rfl
      · exact sum_const_zero
    rw [hsum _ (Or.inl rfl), hsum _ (Or.inr rfl)]
    split_ifs with hlt
    · exact h
    · simp
  have hlen := hd.two_le
  have h1i : 1 < i := by
    rcases Nat.lt_or_ge 1 i with h | h
    · exact h
    · obtain rfl : i = 1 := by omega
      have := (first_row hd).2.2
      omega
  have hzero' := eq_zero_of_divergence_eq_zero hd D.sameCycle_stepPerm
    (y := outerCycle D.word - y) (by rw [map_sub, divergence_outerCycle hd, hdiv, sub_zero])
    (by simp [hy, show 0 + 1 < i from h1i])
  have hm : lineCount D.word (D.word.length - 1) = 2 := (last_row hd).2.2
  have := congrFun hzero' ⟨⟨D.word.length - 2, by omega⟩, ⟨0, Nat.succ_pos _⟩⟩
  simp [hy, outerCycle, show ¬D.word.length - 2 + 1 < i by omega,
    show simpleEnds (Sliced.layer D.word (D.word.length - 2 + 1)) true = 2 by
      rw [show D.word.length - 2 + 1 = D.word.length - 1 by omega]; exact hm] at this

/-- The region of the rightmost intervals of a slab. -/
def rightNode (j : ℕ) : ℕ := topNode (piece D.word j) (place D.word j) (lineCount D.word j)

/-- Between the first and the last slab the outer regions of a slab differ. -/
theorem rightNode_ne_zero {j : ℕ} (h₁ : 1 ≤ j) (hj : j + 1 < D.word.length) :
    D.rightNode j ≠ 0 := by
  have ht := D.lineCount_pos h₁ (by omega)
  have hb := D.lineCount_pos (show 1 ≤ j + 1 by omega) hj
  obtain ⟨q, h⟩ := D.isRowDiagram.shape (show j < D.word.length by omega)
  have k₁ : lineCount D.word j = _ := h.top
  have k₂ : lineCount D.word (j + 1) = _ := h.bottom
  have hne := h.ne_id
  unfold rightNode piece place
  revert k₁ k₂ hne
  generalize turnPiece (Sliced.layer D.word j) = e
  cases e <;> simp only [ne_eq, not_true, false_implies, implies_true, topNode, turnNode,
    plainNode, Elementary.ends] <;>
    intro k₁ k₂ _ <;> rw [k₁] <;> split_ifs <;> first | omega | simp

/-- The first slab has one outer region. -/
theorem rightNode_zero : D.rightNode 0 = 0 := by
  rw [rightNode, lineCount_zero D.isRowDiagram, (first_row D.isRowDiagram).1]
  rfl

/-- The last slab has one outer region. -/
theorem rightNode_last : D.rightNode (D.word.length - 1) = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := last_row D.isRowDiagram
  rw [rightNode, h₁, h₂, h₃]
  rfl

/-- An outer slab region. -/
def IsOuterNode (v : Node D.word) : Prop := v.2.val = 0 ∨ v.2.val = D.rightNode v.1.val

/-- The slab region of a chosen corner. -/
def IsCornerNode (q : List Corner) (v : Node D.word) : Prop :=
  D.cornerInd q v.1.val v.2.val = 1

/-- An interval that is neither leftmost nor rightmost. -/
def IsKept (e : Edge D.word) : Prop :=
  e.2.val ≠ 0 ∧ e.2.val ≠ lineCount D.word (e.1.val + 1)

/-- Outer slab regions lie in the unbounded region. -/
theorem nodeRegion_of_isOuterNode {v : Node D.word} (hv : D.IsOuterNode v) :
    D.nodeRegion v = D.outerRegion := by
  obtain ⟨h₁, h₂⟩ := D.regionOf_outer v.1.isLt.le
  rcases hv with hv | hv
  · rw [← h₁]
    exact (D.regionOf_top v.1.isLt (Nat.zero_le _)
      ((node_outer D.isRowDiagram v.1.isLt).1.1.trans hv.symm)).symm
  · rw [← h₂]
    exact (D.regionOf_top v.1.isLt le_rfl hv.symm).symm

variable {D}

/-- The regions of the chosen corners of a Kauffman state are not marked. -/
theorem IsKauffmanState.nodeRegion_notMem {q : List Corner} (hq : D.IsKauffmanState q)
    {v : Node D.word} (hv : D.IsCornerNode q v) : D.nodeRegion v ∉ D.markedRegions := by
  unfold IsCornerNode cornerInd at hv
  split_ifs at hv with h
  obtain ⟨hc, hn⟩ := h
  obtain ⟨h₁, h₂⟩ := D.getD_crossingRows_crossIndex v.1.isLt hc
  have := hq.2.1 ⟨_, h₁⟩
  rw [h₂] at this
  rw [← D.slabRegion_eq v, hn, ← D.cornerRegion_eq v.1.isLt hc]
  exact this

/-- Every region holds a root. -/
theorem IsKauffmanState.exists_root {q : List Corner} (hq : D.IsKauffmanState q) (r : D.Region) :
    ∃ v : Node D.word, (D.IsOuterNode v ∨ D.IsCornerNode q v ∨
      (v.1.val = D.word.length - 1 ∧ v.2.val = 1)) ∧ D.nodeRegion v = r := by
  have hd := D.isRowDiagram
  have hlen := hd.two_le
  by_cases hr : r ∈ D.markedRegions
  · rcases hr with rfl | rfl
    · refine ⟨⟨⟨0, by omega⟩, ⟨0, lt_of_le_of_lt (Nat.zero_le _)
        ((node_lt_slabCount hd (by omega) 0).1 (Nat.zero_le _))⟩⟩, Or.inl (Or.inl rfl), ?_⟩
      exact D.nodeRegion_of_isOuterNode (Or.inl rfl)
    · obtain ⟨h₁, h₂, h₃⟩ := last_row hd
      refine ⟨⟨⟨D.word.length - 1, by omega⟩, ⟨1, by rw [slabCount_last]; omega⟩⟩,
        Or.inr (Or.inr ⟨rfl, rfl⟩), ?_⟩
      exact (D.regionOf_top (show D.word.length - 1 < D.word.length by omega) (by omega)
        (by rw [h₁, h₂]; rfl)).symm
  · obtain ⟨i, hi, -⟩ := hq.2.2 r hr
    obtain ⟨hlt, hc, hidx⟩ := D.crossingRows_getD i.isLt
    rw [D.cornerRegion_eq hlt hc, slabRegion] at hi
    by_cases h : D.crossingRows.getD i.val 0 < D.word.length ∧
        cornerNode (place D.word (D.crossingRows.getD i.val 0)) (q.getD i.val .north) <
          slabCount D.word (D.crossingRows.getD i.val 0)
    · rw [dif_pos h] at hi
      refine ⟨_, Or.inr (Or.inl (if_pos ⟨hc, ?_⟩)), hi⟩
      change cornerNode _ _ = cornerNode _ (q.getD (D.crossIndex _) .north)
      rw [hidx]
    · rw [dif_neg h] at hi
      exact absurd (hi ▸ Or.inl rfl) hr

open Classical in
/-- The intervals inside and the roots are no more than the slab regions. -/
theorem card_kept_add_card_root (q : List Corner) :
    (univ.filter D.IsKept).card + (univ.filter fun v : Node D.word => D.IsOuterNode v ∨
      D.IsCornerNode q v ∨ (v.1.val = D.word.length - 1 ∧ v.2.val = 1)).card ≤
        Fintype.card (Node D.word) := by
  have hd := D.isRowDiagram
  have hlen := hd.two_le
  have hlast : lineCount D.word (D.word.length - 1) = 2 := (last_row hd).2.2
  -- an outer slab region gives one of the removed intervals
  let f : Node D.word → Edge D.word := fun v =>
    if h : v.1.val = 0 then
      ⟨⟨D.word.length - 2, by omega⟩, Fin.last _⟩
    else
      ⟨⟨v.1.val - 1, by have := v.1.isLt; omega⟩, if v.2.val = 0 then 0 else Fin.last _⟩
  have hf₁ : ∀ v, ¬D.IsKept (f v) := by
    intro v hk
    by_cases h : v.1.val = 0
    · rw [show f v = ⟨⟨D.word.length - 2, by omega⟩, Fin.last _⟩ from dif_pos h] at hk
      exact hk.2 rfl
    · rw [show f v = ⟨⟨v.1.val - 1, by have := v.1.isLt; omega⟩,
        if v.2.val = 0 then 0 else Fin.last _⟩ from dif_neg h] at hk
      by_cases h' : v.2.val = 0
      · exact hk.1 (show (ite (v.2.val = 0) _ _ : Fin _).val = 0 by rw [if_pos h']; rfl)
      · exact hk.2 (show (ite (v.2.val = 0) _ _ : Fin _).val = _ by rw [if_neg h']; rfl)
  have hf₂ : Set.InjOn f (univ.filter D.IsOuterNode : Finset (Node D.word)) := by
    rintro ⟨⟨j, hj⟩, ⟨n, hn⟩⟩ hv ⟨⟨j', hj'⟩, ⟨n', hn'⟩⟩ hv' h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, IsOuterNode] at hv hv'
    have h₁ := congrArg (fun e : Edge D.word => e.1.val) h
    have h₂ := congrArg (fun e : Edge D.word => e.2.val) h
    unfold f at h₁ h₂
    dsimp only at h₁ h₂ hv hv'
    rcases Nat.eq_zero_or_pos j with rfl | hjp <;> rcases Nat.eq_zero_or_pos j' with rfl | hjp'
    · rw [D.rightNode_zero, or_self] at hv hv'
      subst hv hv'
      rfl
    · rw [dif_pos rfl, dif_neg (by omega)] at h₁ h₂
      dsimp only at h₁ h₂
      obtain rfl : j' = D.word.length - 1 := by omega
      rw [D.rightNode_last, or_self] at hv'
      subst hv'
      rw [if_pos rfl] at h₂
      simp only [Fin.val_last, Fin.val_zero,
        show D.word.length - 2 + 1 = D.word.length - 1 by omega] at h₂
      change lineCount D.word _ = 0 at h₂
      omega
    · rw [dif_neg (by omega), dif_pos rfl] at h₁ h₂
      dsimp only at h₁ h₂
      obtain rfl : j = D.word.length - 1 := by omega
      rw [D.rightNode_last, or_self] at hv
      subst hv
      rw [if_pos rfl] at h₂
      simp only [Fin.val_last, Fin.val_zero,
        show D.word.length - 2 + 1 = D.word.length - 1 by omega] at h₂
      change 0 = lineCount D.word _ at h₂
      omega
    · rw [dif_neg (by omega), dif_neg (by omega)] at h₁ h₂
      dsimp only at h₁ h₂
      obtain rfl : j = j' := by omega
      have hpos := D.lineCount_pos hjp (show j < D.word.length by omega)
      have : n = n' := by
        split_ifs at h₂ with k k' k'
        · omega
        · simp only [Fin.val_last, Fin.val_zero, show j - 1 + 1 = j by omega] at h₂
          change 0 = lineCount D.word j at h₂
          omega
        · simp only [Fin.val_last, Fin.val_zero, show j - 1 + 1 = j by omega] at h₂
          change lineCount D.word j = 0 at h₂
          omega
        · omega
      subst this
      rfl
  have hO : (univ.filter D.IsOuterNode).card ≤ (univ.filter fun e => ¬D.IsKept e).card :=
    card_le_card_of_injOn f (fun v _ => by simp [hf₁ v]) hf₂
  have hC : (univ.filter (D.IsCornerNode q)).card ≤ (crossRows D.word).card := by
    refine card_le_card_of_injOn (fun v => v.1.val) (fun v hv => ?_) fun v hv v' hv' h => ?_
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, IsCornerNode, cornerInd] at hv
      split_ifs at hv with h
      exact mem_coe.2 (mem_filter.2 ⟨mem_range.2 v.1.isLt, h.1⟩)
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, IsCornerNode, cornerInd]
        at hv hv'
      split_ifs at hv hv' with k k'
      obtain ⟨⟨j, hj⟩, ⟨n, hn⟩⟩ := v
      obtain ⟨⟨j', hj'⟩, ⟨n', hn'⟩⟩ := v'
      dsimp only at h k k'
      subst h
      obtain rfl : n = n' := k.2.trans k'.2.symm
      rfl
  have hI : (univ.filter fun v : Node D.word =>
      v.1.val = D.word.length - 1 ∧ v.2.val = 1).card ≤ 1 := by
    refine card_le_one.2 fun v hv v' hv' => ?_
    simp only [mem_filter, mem_univ, true_and] at hv hv'
    obtain ⟨⟨j, hj⟩, ⟨n, hn⟩⟩ := v
    obtain ⟨⟨j', hj'⟩, ⟨n', hn'⟩⟩ := v'
    dsimp only at hv hv'
    obtain ⟨rfl, rfl⟩ := hv
    obtain ⟨rfl, rfl⟩ := hv'
    rfl
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Edge D.word))) D.IsKept
  have hN := card_node hd
  simp only [filter_or, card_univ] at hsplit ⊢
  have h₁ := card_union_le (univ.filter D.IsOuterNode) ((univ.filter (D.IsCornerNode q)) ∪
    univ.filter fun v : Node D.word => v.1.val = D.word.length - 1 ∧ v.2.val = 1)
  have h₂ := card_union_le (univ.filter (D.IsCornerNode q))
    (univ.filter fun v : Node D.word => v.1.val = D.word.length - 1 ∧ v.2.val = 1)
  omega

open Classical in
/-- Every slab region is joined to a root by intervals inside. -/
theorem IsKauffmanState.reach {q : List Corner} (hq : D.IsKauffmanState q) (v : Node D.word) :
    ∃ r, (D.IsOuterNode r ∨ D.IsCornerNode q r ∨
        (r.1.val = D.word.length - 1 ∧ r.2.val = 1)) ∧
      Relation.ReflTransGen
        (Joined (upperEnd D.isRowDiagram) (lowerEnd D.isRowDiagram) D.IsKept) r v := by
  have hd := D.isRowDiagram
  set J := Joined (upperEnd hd) (lowerEnd hd) D.IsKept
  set Reach : Node D.word → Prop := fun v => ∃ r, (D.IsOuterNode r ∨ D.IsCornerNode q r ∨
    (r.1.val = D.word.length - 1 ∧ r.2.val = 1)) ∧ Relation.ReflTransGen J r v with hR
  have hedge : ∀ e, Reach (upperEnd hd e) ↔ Reach (lowerEnd hd e) := by
    intro e
    by_cases he : D.IsKept e
    · exact ⟨fun ⟨r, h₁, h₂⟩ => ⟨r, h₁, h₂.tail ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩⟩,
        fun ⟨r, h₁, h₂⟩ => ⟨r, h₁, h₂.tail ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩⟩⟩
    · obtain ⟨⟨i, hi⟩, a⟩ := e
      obtain ⟨⟨t₀, -⟩, -⟩ := node_outer hd (show i + 1 < D.word.length by omega)
      obtain ⟨⟨-, b₀⟩, hR'⟩ := node_outer hd (show i < D.word.length by omega)
      have ha : a.val = 0 ∨ a.val = lineCount D.word (i + 1) := by
        by_contra h
        exact he ⟨fun k => h (Or.inl k), fun k => h (Or.inr k)⟩
      have h₁ : D.IsOuterNode (upperEnd hd ⟨⟨i, hi⟩, a⟩) := by
        rcases ha with ha | ha
        · exact Or.inl (show botNode _ _ a.val = 0 by rw [ha]; exact b₀)
        · exact Or.inr (show botNode _ _ a.val = D.rightNode i by rw [ha, rightNode, hR'])
      have h₂ : D.IsOuterNode (lowerEnd hd ⟨⟨i, hi⟩, a⟩) := by
        rcases ha with ha | ha
        · exact Or.inl (show topNode _ _ a.val = 0 by rw [ha]; exact t₀)
        · exact Or.inr (show topNode _ _ a.val = D.rightNode (i + 1) by rw [ha, rightNode])
      exact iff_of_true ⟨_, Or.inl h₁, .refl⟩ ⟨_, Or.inl h₂, .refl⟩
  have hg : (fun v => if Reach v then (1 : ℚ) else 0) ∈
      LinearMap.ker (coboundary (upperEnd hd) (lowerEnd hd)) := by
    rw [LinearMap.mem_ker]
    funext e
    rw [coboundary_apply, Pi.zero_apply, sub_eq_zero]
    exact if_congr (hedge e) rfl rfl
  obtain ⟨u, hu, hur⟩ := hq.exists_root (D.nodeRegion v)
  have h := D.eq_of_nodeRegion_eq hg hur
  simp only [show Reach u from ⟨u, hu, .refl⟩, if_true] at h
  by_contra hv
  rw [if_neg (show ¬Reach v from hv)] at h
  exact one_ne_zero h

open Classical in
/-- **Every Kauffman state comes from a family of states.** -/
theorem exists_isFullFamily {q : List Corner} (hq : D.IsKauffmanState q) :
    ∃ x, D.IsFullFamily q x := by
  have hd := D.isRowDiagram
  have hlen := hd.two_le
  obtain ⟨toTail, ht⟩ := exists_toRoots (tail := upperEnd hd) (head := lowerEnd hd) D.IsKept
    (fun v => D.IsOuterNode v ∨ D.IsCornerNode q v ∨
      (v.1.val = D.word.length - 1 ∧ v.2.val = 1)) hq.reach (by convert card_kept_add_card_root q)
  let x : ℕ → Finset ℕ := fun j => (range (lineCount D.word j + 1)).filter fun a =>
    ∃ e : Edge D.word, e.1.val + 1 = j ∧ e.2.val = a ∧ D.IsKept e ∧ toTail e = true
  have hedge : ∀ e : Edge D.word, e.2.val ∈ x (e.1.val + 1) ↔ D.IsKept e ∧ toTail e = true := by
    intro e
    refine ⟨fun h => ?_, fun h => mem_filter.2 ⟨mem_range.2 e.2.isLt, e, rfl, rfl, h⟩⟩
    obtain ⟨-, e', h₁, h₂, h₃⟩ := mem_filter.1 h
    obtain rfl : e' = e := by
      obtain ⟨⟨i, hi⟩, ⟨a, ha⟩⟩ := e
      obtain ⟨⟨i', hi'⟩, ⟨a', ha'⟩⟩ := e'
      dsimp only at h₁ h₂
      obtain rfl : i' = i := by omega
      subst h₂
      rfl
    exact h₃
  have hstart : x 0 = ∅ := filter_eq_empty_iff.2 fun a _ ⟨e, h, _⟩ => by omega
  have hfinish : x D.word.length = ∅ :=
    filter_eq_empty_iff.2 fun a _ ⟨e, h, _⟩ => by have := e.1.isLt; omega
  refine ⟨x, ⟨hstart, fun i _ => filter_subset _ _, hq.1.trans crossIndex_last.symm, ?_⟩, ?_,
    hfinish⟩
  · intro j hj
    have hjw : j < D.word.length := by omega
    refine (D.rowGood_iff hjw (filter_subset _ _) (filter_subset _ _)).2 fun n hn => ?_
    set v : Node D.word := ⟨⟨j, hjw⟩, ⟨n, hn⟩⟩ with hv
    -- the occupied intervals below
    have hA : ((range (lineCount D.word (j + 1) + 1)).filter fun a =>
        botNode (piece D.word j) (place D.word j) a = n ∧ a ∈ x (j + 1)).card =
        (univ.filter fun e => D.IsKept e ∧ upperEnd hd e = v ∧ toTail e = true).card := by
      refine (card_bij (fun e _ => e.2.val) (fun e he => ?_) (fun e he e' he' h => ?_)
        fun a ha => ?_).symm
      · obtain ⟨h₁, h₂, h₃⟩ := (mem_filter.1 he).2
        have hj' : e.1.val = j := congrArg (fun u : Node D.word => u.1.val) h₂
        have hn' : botNode (piece D.word e.1.val) (place D.word e.1.val) e.2.val = n :=
          congrArg (fun u : Node D.word => u.2.val) h₂
        subst hj'
        exact mem_filter.2 ⟨mem_range.2 e.2.isLt, hn', (hedge e).2 ⟨h₁, h₃⟩⟩
      · have h₁ : e.1.val = j :=
          congrArg (fun u : Node D.word => u.1.val) (mem_filter.1 he).2.2.1
        have h₂ : e'.1.val = j :=
          congrArg (fun u : Node D.word => u.1.val) (mem_filter.1 he').2.2.1
        obtain ⟨⟨i, hi⟩, ⟨a, ha⟩⟩ := e
        obtain ⟨⟨i', hi'⟩, ⟨a', ha'⟩⟩ := e'
        dsimp only at h h₁ h₂
        subst h₁ h₂ h
        rfl
      · obtain ⟨ha, hb, hx⟩ := mem_filter.1 ha
        let e : Edge D.word := ⟨⟨j, by omega⟩, ⟨a, mem_range.1 ha⟩⟩
        have := (hedge e).1 hx
        refine ⟨e, mem_filter.2 ⟨mem_univ _, this.1, ?_, this.2⟩, rfl⟩
        rw [hv]
        simp only [upperEnd, e, hb]
    -- the free intervals above, without the outer ones
    have hB : ((range (lineCount D.word j + 1)).filter fun a =>
        topNode (piece D.word j) (place D.word j) a = n ∧
          ((a ≠ 0 ∧ a ≠ lineCount D.word j) ∧ a ∉ x j)).card =
        (univ.filter fun e => D.IsKept e ∧ lowerEnd hd e = v ∧ toTail e = false).card := by
      refine (card_bij (fun e _ => e.2.val) (fun e he => ?_) (fun e he e' he' h => ?_)
        fun a ha => ?_).symm
      · obtain ⟨h₁, h₂, h₃⟩ := (mem_filter.1 he).2
        have hj' : e.1.val + 1 = j := congrArg (fun u : Node D.word => u.1.val) h₂
        have hn' : topNode (piece D.word (e.1.val + 1)) (place D.word (e.1.val + 1)) e.2.val = n :=
          congrArg (fun u : Node D.word => u.2.val) h₂
        subst hj'
        exact mem_filter.2 ⟨mem_range.2 e.2.isLt, hn', h₁,
          fun h => absurd ((hedge e).1 h).2 (by simp [h₃])⟩
      · have h₁ : e.1.val + 1 = j :=
          congrArg (fun u : Node D.word => u.1.val) (mem_filter.1 he).2.2.1
        have h₂ : e'.1.val + 1 = j :=
          congrArg (fun u : Node D.word => u.1.val) (mem_filter.1 he').2.2.1
        obtain ⟨⟨i, hi⟩, ⟨a, ha⟩⟩ := e
        obtain ⟨⟨i', hi'⟩, ⟨a', ha'⟩⟩ := e'
        dsimp only at h h₁ h₂
        obtain rfl : i = i' := by omega
        subst h
        rfl
      · obtain ⟨ha, hb, hin, hx⟩ := mem_filter.1 ha
        have hlt := mem_range.1 ha
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by
          rcases Nat.eq_zero_or_pos j with rfl | h
          · have := lineCount_zero hd
            omega
          · omega⟩
        let e : Edge D.word := ⟨⟨i, by omega⟩, ⟨a, hlt⟩⟩
        refine ⟨e, mem_filter.2 ⟨mem_univ _, hin, ?_, ?_⟩, rfl⟩
        · rw [hv]
          simp only [lowerEnd, e, hb]
        · exact Bool.eq_false_iff.2 fun h => hx ((hedge e).2 ⟨hin, h⟩)
    -- the outer ones
    have hO : ((range (lineCount D.word j + 1)).filter fun a =>
        topNode (piece D.word j) (place D.word j) a = n ∧
          (¬(a ≠ 0 ∧ a ≠ lineCount D.word j) ∧ a ∉ x j)).card =
        if D.IsOuterNode v then 1 else 0 := by
      have hfree : ∀ a, ¬(a ≠ 0 ∧ a ≠ lineCount D.word j) → a ∉ x j := by
        intro a ha hx
        obtain ⟨-, e, h₁, h₂, h₃, -⟩ := mem_filter.1 hx
        subst h₁ h₂
        exact ha h₃
      obtain ⟨⟨t₀, -⟩, -⟩ := node_outer hd hjw
      have hR : D.IsOuterNode v ↔ n = 0 ∨ n = D.rightNode j := Iff.rfl
      rw [if_congr hR rfl rfl]
      have hne : j = 0 ∧ lineCount D.word j = 0 ∨ D.rightNode j ≠ 0 := by
        rcases Nat.eq_zero_or_pos j with rfl | h
        · exact Or.inl ⟨rfl, lineCount_zero hd⟩
        · exact Or.inr (D.rightNode_ne_zero h (by omega))
      split_ifs with hn0
      · refine card_eq_one.2 ⟨if n = 0 then 0 else lineCount D.word j, ext fun a => ?_⟩
        simp only [mem_filter, mem_range, mem_singleton]
        constructor
        · rintro ⟨-, h₁, h₂, -⟩
          rcases (show a = 0 ∨ a = lineCount D.word j by omega) with rfl | rfl
          · rw [if_pos (h₁.symm.trans t₀)]
          · by_cases h0 : n = 0
            · rw [if_pos h0]
              rcases hne with ⟨rfl, h⟩ | h
              · exact h
              · exact absurd (h₁.trans h0) h
            · rw [if_neg h0]
        · rintro rfl
          refine ⟨by split_ifs <;> omega, ?_, by split_ifs <;> simp,
            hfree _ (by split_ifs <;> simp)⟩
          split_ifs with h0
          · rw [t₀, h0]
          · exact (hn0.resolve_left h0).symm
      · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun a _ ⟨h₁, h₂, _⟩ => hn0 ?_)
        rcases (show a = 0 ∨ a = lineCount D.word j by omega) with rfl | rfl
        · exact Or.inl (h₁.symm.trans t₀)
        · exact Or.inr h₁.symm
    -- the free intervals above
    have hsplit := card_filter_add_card_filter_not
      (s := (range (lineCount D.word j + 1)).filter fun a =>
        topNode (piece D.word j) (place D.word j) a = n ∧ a ∉ x j)
      (fun a => a ≠ 0 ∧ a ≠ lineCount D.word j)
    rw [filter_filter, filter_filter] at hsplit
    have k₁ : ((range (lineCount D.word j + 1)).filter fun a =>
        (topNode (piece D.word j) (place D.word j) a = n ∧ a ∉ x j) ∧
          (a ≠ 0 ∧ a ≠ lineCount D.word j)).card = _ :=
      (congrArg card (filter_congr fun a _ => by tauto)).trans hB
    have k₂ : ((range (lineCount D.word j + 1)).filter fun a =>
        (topNode (piece D.word j) (place D.word j) a = n ∧ a ∉ x j) ∧
          ¬(a ≠ 0 ∧ a ≠ lineCount D.word j)).card = _ :=
      (congrArg card (filter_congr fun a _ => by tauto)).trans hO
    have key := ht v
    have hnotlast : ¬(v.1.val = D.word.length - 1 ∧ v.2.val = 1) := fun h => by
      have : j = D.word.length - 1 := h.1
      omega
    have hdisj : D.IsOuterNode v → ¬D.IsCornerNode q v := fun h₁ h₂ =>
      hq.nodeRegion_notMem h₂ (Or.inl (D.nodeRegion_of_isOuterNode h₁))
    have hind : D.cornerInd q j n = if D.IsCornerNode q v then 1 else 0 := by
      unfold IsCornerNode cornerInd
      dsimp only [v]
      split_ifs <;> simp_all
    rw [hind]
    unfold rowLoad load
    simp only [hnotlast, or_false] at key
    rw [show simpleEnds (Sliced.layer D.word j) true = lineCount D.word j from rfl,
      show simpleEnds (Sliced.layer D.word (j + 1)) true = lineCount D.word (j + 1) from rfl]
    by_cases hO' : D.IsOuterNode v
    · rw [if_neg (hdisj hO')]
      rw [if_pos hO'] at k₂
      rw [if_pos (Or.inl hO')] at key
      omega
    · rw [if_neg hO'] at k₂
      by_cases hC' : D.IsCornerNode q v
      · rw [if_pos hC']
        rw [if_pos (Or.inr hC')] at key
        omega
      · rw [if_neg hC']
        rw [if_neg (by tauto)] at key
        omega
  · -- the marked interval
    obtain ⟨hp, hpl, hm⟩ := last_row hd
    refine ext fun a => ⟨fun ha => ?_, fun ha => ?_⟩
    · obtain ⟨hr, e, h₁, h₂, ⟨h₃, h₄⟩, -⟩ := mem_filter.1 ha
      rw [(congrArg (lineCount D.word) h₁).trans hm] at h₄
      rw [hm, mem_range] at hr
      rw [mem_singleton]
      omega
    · obtain rfl := mem_singleton.1 ha
      let e : Edge D.word := ⟨⟨D.word.length - 2, by omega⟩, ⟨1, by
        dsimp only
        rw [show D.word.length - 2 + 1 = D.word.length - 1 by omega]
        change 1 < lineCount D.word (D.word.length - 1) + 1
        omega⟩⟩
      have hkept : D.IsKept e := ⟨Nat.one_ne_zero, by
        change (1 : ℕ) ≠ lineCount D.word (D.word.length - 2 + 1)
        rw [show D.word.length - 2 + 1 = D.word.length - 1 by omega, hm]
        omega⟩
      have htail : toTail e = true := by
        by_contra h
        have hroot := ht (lowerEnd hd e)
        rw [if_pos (Or.inr (Or.inr ⟨show D.word.length - 2 + 1 = D.word.length - 1 by omega, by
          change topNode (piece D.word (D.word.length - 2 + 1))
            (place D.word (D.word.length - 2 + 1)) 1 = 1
          rw [show D.word.length - 2 + 1 = D.word.length - 1 by omega, hp, hpl]
          rfl⟩))] at hroot
        have hmem : e ∈ univ.filter fun e' => D.IsKept e' ∧ lowerEnd hd e' = lowerEnd hd e ∧
            toTail e' = false :=
          mem_filter.2 ⟨mem_univ e, hkept, rfl, (Bool.eq_false_iff.2 h : toTail e = false)⟩
        have := card_pos.2 ⟨e, hmem⟩
        omega
      have := (hedge e).2 ⟨hkept, htail⟩
      exact (congrArg (fun k => 1 ∈ x k)
        (show D.word.length - 2 + 1 = D.word.length - 1 by omega)).mp this

end BorderedKnot.MarkedSlicedDiagram
