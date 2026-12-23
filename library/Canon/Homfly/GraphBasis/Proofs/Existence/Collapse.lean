/-
The map that collapses the coupons to the vertices of the lifted core.
-/
import Canon.Homfly.GraphBasis.Proofs.Existence.Boxes
import Canon.Homfly.GraphBasis.Proofs.Existence.Squash

/-!
# The collapse of the coupons

One map of space, the identity outside small boxes at the vertices and on the surface of the
handlebody, collapses the rectangles at the vertices to the vertices and fixes, as a set, the
rest of the lifted core.

## Main definitions

* `SkeinStructure.GraphBasis.collapse`: the map.
* `SkeinStructure.GraphBasis.spineSet`: the lifted core with the rectangles.

## Main results

* `SkeinStructure.GraphBasis.collapse_mem_liftedCore_iff`.
-/

open Set

noncomputable section

namespace SkeinStructure.GraphBasis

variable (G n : ℕ)

/-- The collapse at the vertex `i`. -/
def collapseAt (i : ℕ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ofBoxCoord G n i (squash (boxSize G n) (boxHeight G n) (boxCoord G n i p))

/-- The collapse at all vertices. -/
def collapse (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  p + ∑ i ∈ Finset.range (lastNode G n + 1), (collapseAt G n i p - p)

/-- The open box at the vertex `i` outside which the collapse at it is the identity. -/
def nodeBox (i : ℕ) : Set (ℝ × ℝ × ℝ) :=
  boxCoord G n i ⁻¹' squashBox (boxSize G n) (boxHeight G n)

/-- The rectangle at the vertex `i`. -/
def nodeRectangle (i : ℕ) : Set (ℝ × ℝ × ℝ) :=
  boxCoord G n i ⁻¹' rectangle (boxSize G n) (boxHeight G n)

/-- The lifted core with the rectangles. -/
def spineSet : Set (ℝ × ℝ × ℝ) :=
  liftedCore G n ∪ ⋃ i ∈ Finset.range (lastNode G n + 1), nodeRectangle G n i

/-- The collapse is continuous. -/
theorem continuous_collapse : Continuous (collapse G n) :=
  continuous_id.add (continuous_finsetSum _ fun i _ =>
    (((continuous_ofBoxCoord G n i).comp
      ((continuous_squash _ _).comp (continuous_boxCoord G n i)))).sub continuous_id)

/-- Outside its box the collapse at a vertex is the identity. -/
theorem collapseAt_eq_self {i : ℕ} {p : ℝ × ℝ × ℝ} (hp : p ∉ nodeBox G n i) :
    collapseAt G n i p = p := by
  rw [collapseAt, squash_eq_self (boxSize_pos G n) (boxHeight_pos G n) hp, ofBoxCoord_boxCoord]

/-- The box at a vertex lies in its window. -/
theorem abs_sub_lt_of_mem_nodeBox {i : ℕ} {p : ℝ × ℝ × ℝ} (hp : p ∈ nodeBox G n i) :
    |p.1 - node n i| < 2 * boxSize G n := by
  rw [← fst_boxCoord G n i p]; exact hp.1

/-- The boxes at two vertices are disjoint. -/
theorem eq_of_mem_nodeBoxes {i l : ℕ} {p : ℝ × ℝ × ℝ} (hi : p ∈ nodeBox G n i)
    (hl : p ∈ nodeBox G n l) : i = l :=
  eq_of_mem_windows G n (abs_sub_lt_of_mem_nodeBox G n hi).le
    (abs_sub_lt_of_mem_nodeBox G n hl).le

/-- In the box at a vertex the collapse is that at the vertex. -/
theorem collapse_eq_collapseAt {i : ℕ} (hi : i ≤ lastNode G n) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ nodeBox G n i) : collapse G n p = collapseAt G n i p := by
  rw [collapse, Finset.sum_eq_single_of_mem i (Finset.mem_range.2 (by omega)) fun l _ hl =>
    sub_eq_zero.2 (collapseAt_eq_self G n fun h => hl (eq_of_mem_nodeBoxes G n h hp)),
    add_sub_cancel]

/-- Outside all boxes the collapse is the identity. -/
theorem collapse_eq_self {p : ℝ × ℝ × ℝ} (hp : ∀ i ≤ lastNode G n, p ∉ nodeBox G n i) :
    collapse G n p = p := by
  rw [collapse, Finset.sum_eq_zero fun i hi => sub_eq_zero.2
    (collapseAt_eq_self G n (hp i (by simpa [Nat.lt_succ_iff] using hi))), add_zero]

/-- In the coordinates at a vertex the collapse is the squash. -/
theorem boxCoord_collapse {i : ℕ} (hi : i ≤ lastNode G n) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ nodeBox G n i) :
    boxCoord G n i (collapse G n p) =
      squash (boxSize G n) (boxHeight G n) (boxCoord G n i p) := by
  rw [collapse_eq_collapseAt G n hi hp, collapseAt, boxCoord_ofBoxCoord]

/-- The collapse keeps each box and its outside. -/
theorem collapse_mem_nodeBox_iff {i : ℕ} {p : ℝ × ℝ × ℝ} :
    collapse G n p ∈ nodeBox G n i ↔ p ∈ nodeBox G n i := by
  by_cases h : ∃ l ≤ lastNode G n, p ∈ nodeBox G n l
  · obtain ⟨l, hl, hp⟩ := h
    have hq : collapse G n p ∈ nodeBox G n l := by
      show boxCoord G n l _ ∈ squashBox _ _
      rw [boxCoord_collapse G n hl hp, squash_mem_box_iff (boxSize_pos G n) (boxHeight_pos G n)]
      exact hp
    constructor
    · intro h
      rwa [eq_of_mem_nodeBoxes G n h hq]
    · intro h
      rwa [eq_of_mem_nodeBoxes G n h hp]
  · push Not at h
    rw [collapse_eq_self G n h]

/-- The boxes lie over the flat part, inside the handlebody. -/
theorem nodeBox_subset {i : ℕ} (hi : i ≤ lastNode G n) {p : ℝ × ℝ × ℝ} (hp : p ∈ nodeBox G n i) :
    (p.1, p.2.1) ∈ Model.flat G ∧ |p.2.2| < sheetHeight G := by
  have ha := abs_le.1 (abs_sub_lt_of_mem_nodeBox G n hp).le
  have hη := boxSize_pos G n
  have := boxSize_le G n
  have := boxSize_le_sheetHeight G n
  have := boxHeight_le G n
  have hH := sheetHeight_pos G
  obtain ⟨-, hd2, hd3⟩ := hp
  have hyz : |p.2.1 + 3 / 2| < boxSize G n ∧ |p.2.2| < sheetHeight G := by
    unfold boxCoord at hd2 hd3
    split_ifs at hd2 hd3 with h
    · exact ⟨hd3, hd2.trans_le (by linarith)⟩
    · simp only at hd2 hd3
      refine ⟨by linarith, ?_⟩
      have ht : |tilt G * (p.2.1 + 3 / 2)| ≤ sheetHeight G / 20 := by
        rw [abs_mul, abs_of_pos (tilt_pos G)]
        exact (mul_le_mul_of_nonneg_left (show |p.2.1 + 3 / 2| ≤ 1 by linarith)
          (tilt_pos G).le).trans_eq (mul_one _)
      have := abs_sub_abs_le_abs_sub p.2.2 (tilt G * (p.2.1 + 3 / 2))
      linarith
  refine ⟨(mem_flat_iff G).2 ⟨?_, fun j hj => ?_⟩, hyz.2⟩
  · have h1 : p.1 ^ 2 ≤ (3 * (G : ℝ) + 141 / 100) ^ 2 := by
      refine sq_le_sq' ?_ ?_
      · linarith [node_zero_le n i, Nat.cast_nonneg (α := ℝ) G]
      · linarith [(strictMono_node n).monotone hi, node_lastNode_le G n]
    have hy := abs_le.1 hyz.1.le
    show p.1 ^ 2 + p.2.1 ^ 2 < _
    rcases G with _ | G
    · have : node n i ≤ 3 / 4 := (node_right n) ▸ (strictMono_node n).monotone (by
        simpa [lastNode] using hi)
      have : p.1 ^ 2 ≤ (4 / 5) ^ 2 :=
        sq_le_sq' (by linarith [node_zero_le n i]) (by linarith)
      nlinarith
    · push_cast at h1 ⊢
      nlinarith [Nat.cast_nonneg (α := ℝ) G]
  · have hy := abs_le.1 hyz.1.le
    show _ < (p.1 - centre j) ^ 2 + p.2.1 ^ 2
    nlinarith [sq_nonneg (p.1 - centre j)]

/-- The collapse fixes the points of the surface. -/
theorem collapse_of_sq_eq {p : ℝ × ℝ × ℝ} (hp : p.2.2 ^ 2 = sheetProfile G (p.1, p.2.1)) :
    collapse G n p = p :=
  collapse_eq_self G n fun i hi h => by
    obtain ⟨hf, hz⟩ := nodeBox_subset G n hi h
    rw [sheetProfile_of_mem_flat G hf, sq_eq_sq_iff_abs_eq_abs,
      abs_of_pos (sheetHeight_pos G)] at hp
    exact hz.ne hp

/-- The boxes lie in the handlebody. -/
theorem nodeBox_subset_solid {i : ℕ} (hi : i ≤ lastNode G n) :
    nodeBox G n i ⊆ Model.solid G := fun p hp => by
  obtain ⟨hf, hz⟩ := nodeBox_subset G n hi hp
  rw [mem_solid_iff, sheetProfile_of_mem_flat G hf, sq_le_sq, abs_of_pos (sheetHeight_pos G)]
  exact hz.le

/-- The collapse keeps the handlebody. -/
theorem collapse_mem_solid {p : ℝ × ℝ × ℝ} (hp : p ∈ Model.solid G) :
    collapse G n p ∈ Model.solid G := by
  by_cases h : ∃ i ≤ lastNode G n, p ∈ nodeBox G n i
  · obtain ⟨i, hi, h⟩ := h
    exact nodeBox_subset_solid G n hi ((collapse_mem_nodeBox_iff G n).2 h)
  · push Not at h
    rwa [collapse_eq_self G n h]

/-- The rectangle at a vertex lies in its box. -/
theorem nodeRectangle_subset_nodeBox (i : ℕ) : nodeRectangle G n i ⊆ nodeBox G n i :=
  fun p ⟨h1, h2, h3⟩ => ⟨by linarith [boxSize_pos G n], by linarith [boxHeight_pos G n],
    (abs_eq_zero.2 h3).trans_lt (boxSize_pos G n)⟩

/-- A point of the spine is on the lifted core or in a rectangle. -/
theorem mem_spineSet_iff {p : ℝ × ℝ × ℝ} :
    p ∈ spineSet G n ↔
      p ∈ liftedCore G n ∨ ∃ i ≤ lastNode G n, p ∈ nodeRectangle G n i := by
  simp [spineSet]

/-- The vertices lie on the lifted core. -/
theorem vertex_mem_liftedCore {i : ℕ} (hi : i ≤ lastNode G n) :
    ofBoxCoord G n i 0 ∈ liftedCore G n := by
  have he : (ofBoxCoord G n i 0).1 = node n i := by
    unfold ofBoxCoord; split_ifs <;> simp
  refine (liftedCore_window_iff G n hi (by rw [he]; simp [(boxSize_pos G n).le])).2 ?_
  rw [boxCoord_ofBoxCoord]
  exact ⟨rfl, Or.inl ⟨by simp, fun _ => le_rfl, fun _ => le_rfl⟩⟩

/-- A segment is invariant under changes of scale. -/
theorem isRay_smul_iff {i : ℕ} {s : ℝ} (hs : 0 < s) {d : ℝ × ℝ × ℝ}
    (hd : |d.2.1| ≤ sheetHeight G) (hd' : |s * d.2.1| ≤ sheetHeight G) :
    IsRay G n i (s * d.1, s * d.2.1, d.2.2) ↔ IsRay G n i d := by
  have e : ∀ k : ℝ, s * d.2.1 = k * |s * d.1| ↔ d.2.1 = k * |d.1| := fun k => by
    rw [abs_mul, abs_of_pos hs, mul_left_comm, mul_right_inj' hs.ne']
  rw [abs_le] at hd hd'
  simp only [IsRay, e, mul_nonneg_iff_of_pos_left hs, mul_eq_zero, hs.ne', false_or,
    Set.mem_Icc, mul_nonpos_iff, hs.le, hs.not_ge, false_and, or_false, true_and, hd.2, hd'.2,
    and_true]

/-- **The collapse carries exactly the spine to the lifted core.** -/
theorem collapse_mem_liftedCore_iff {p : ℝ × ℝ × ℝ} :
    collapse G n p ∈ liftedCore G n ↔ p ∈ spineSet G n := by
  have hη := boxSize_pos G n
  have hh := boxHeight_pos G n
  rw [mem_spineSet_iff]
  by_cases h : ∃ i ≤ lastNode G n, p ∈ nodeBox G n i
  · obtain ⟨i, hi, hp⟩ := h
    by_cases hr : p ∈ nodeRectangle G n i
    · refine iff_of_true ?_ (Or.inr ⟨i, hi, hr⟩)
      rw [← ofBoxCoord_boxCoord G n i (collapse G n p), boxCoord_collapse G n hi hp,
        squash_rectangle hη hh hr]
      exact vertex_mem_liftedCore G n hi
    rw [or_iff_left fun ⟨l, _, hl⟩ => hr
      (eq_of_mem_nodeBoxes G n hp (nodeRectangle_subset_nodeBox G n l hl) ▸ hl)]
    have hq := (collapse_mem_nodeBox_iff G n).2 hp
    rw [liftedCore_window_iff G n hi (abs_sub_lt_of_mem_nodeBox G n hq).le,
      liftedCore_window_iff G n hi (abs_sub_lt_of_mem_nodeBox G n hp).le,
      boxCoord_collapse G n hi hp]
    have hle := boxHeight_le G n
    have hsize := boxSize_le_sheetHeight G n
    obtain ⟨-, h2, -⟩ := hq
    rw [boxCoord_collapse G n hi hp] at h2
    exact isRay_smul_iff G n
      (sub_pos.2 (lt_of_le_of_ne (pullFraction_mem hη _).2 fun e =>
        hr ((pullFraction_eq_one_iff hη hh).1 e)))
      (by linarith [hp.2.1]) (h2.le.trans (by linarith))
  · push Not at h
    rw [collapse_eq_self G n h,
      or_iff_left fun ⟨i, hi, hri⟩ => h i hi (nodeRectangle_subset_nodeBox G n i hri)]

/-- The collapse is injective off the spine. -/
theorem collapse_injOn : InjOn (collapse G n) (spineSet G n)ᶜ := by
  intro p hp p' hp' he
  have hη := boxSize_pos G n
  have hh := boxHeight_pos G n
  by_cases h : ∃ i ≤ lastNode G n, p ∈ nodeBox G n i
  · obtain ⟨i, hi, hi'⟩ := h
    have hi'' : p' ∈ nodeBox G n i :=
      (collapse_mem_nodeBox_iff G n).1 (he ▸ (collapse_mem_nodeBox_iff G n).2 hi')
    have e := congrArg (boxCoord G n i) he
    rw [boxCoord_collapse G n hi hi', boxCoord_collapse G n hi hi''] at e
    have := squash_injOn hη hh
      (fun hr => hp ((mem_spineSet_iff G n).2 (Or.inr ⟨i, hi, hr⟩)))
      (fun hr => hp' ((mem_spineSet_iff G n).2 (Or.inr ⟨i, hi, hr⟩))) e
    rw [← ofBoxCoord_boxCoord G n i p, this, ofBoxCoord_boxCoord]
  · push Not at h
    rw [collapse_eq_self G n h] at he
    rw [he, collapse_eq_self G n fun i hi hi' =>
      h i hi (he ▸ (collapse_mem_nodeBox_iff G n).2 hi')]

/-- Every point of the handlebody is an image of one of its points. -/
theorem exists_collapse_eq {q : ℝ × ℝ × ℝ} (hq : q ∈ Model.solid G) :
    ∃ p ∈ Model.solid G, collapse G n p = q := by
  by_cases h : ∃ i ≤ lastNode G n, q ∈ nodeBox G n i
  · obtain ⟨i, hi, hq'⟩ := h
    obtain ⟨d, hd⟩ := squash_surjective (boxSize_pos G n) (boxHeight_pos G n) (boxCoord G n i q)
    have hd' : ofBoxCoord G n i d ∈ nodeBox G n i := by
      show boxCoord G n i _ ∈ squashBox _ _
      rw [boxCoord_ofBoxCoord, ← squash_mem_box_iff (boxSize_pos G n) (boxHeight_pos G n), hd]
      exact hq'
    refine ⟨ofBoxCoord G n i d, nodeBox_subset_solid G n hi hd', ?_⟩
    rw [collapse_eq_collapseAt G n hi hd', collapseAt, boxCoord_ofBoxCoord, hd,
      ofBoxCoord_boxCoord]
  · push Not at h
    exact ⟨q, hq, collapse_eq_self G n h⟩

end SkeinStructure.GraphBasis

end
