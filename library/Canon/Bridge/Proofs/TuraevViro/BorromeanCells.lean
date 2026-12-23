/-
Two corners of octahedra fill the cube without neighbourhoods of three skew edges.
-/
import Canon.Lemmas.Hyperbolic.Borromean.Group
import Canon.Lemmas.Knot.BorromeanOctant
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two truncated corners and the cube without three skew edges

An octant of the 3-sphere without the Borromean rings is the unit cube without three skew edges.
When polyhedral neighbourhoods of the skew edges are removed, what remains is covered by two
copies of the corner `y ≥ 0`, `∑ y ≤ 1` of the octahedron truncated at `y k = 2/3`, by two maps
that are linear on finitely many pieces and meet exactly along the faces `∑ y = 1`.

## Main results

* `Knot.BorromeanCells.lowerMap_mem_core`, `Knot.BorromeanCells.upperMap_mem_core`
* `Knot.BorromeanCells.exists_of_mem_core`: the two maps cover the core.
* `Knot.BorromeanCells.lowerMap_eq_upperMap_iff`: they meet along the faces `∑ y = 1`.
-/

noncomputable section

open Set Hyperbolic.Borromean

namespace Knot.BorromeanCells

/-- Adding in `Fin 3`. -/
theorem add_one_add_two (i : Fin 3) : i + 1 + 2 = i := by revert i; decide

/-- Adding in `Fin 3`. -/
theorem add_two_add_one (i : Fin 3) : i + 2 + 1 = i := by revert i; decide

/-- Adding in `Fin 3`. -/
theorem add_two_add_two (i : Fin 3) : i + 2 + 2 = i + 1 := by revert i; decide

/-- Adding in `Fin 3`. -/
theorem add_one_add_one (i : Fin 3) : i + 1 + 1 = i + 2 := by revert i; decide

/-- The sum of three coordinates may begin with any of them. -/
theorem sum_shift (y : Fin 3 → ℝ) (i : Fin 3) :
    y i + y (i + 1) + y (i + 2) = y 0 + y 1 + y 2 := by
  fin_cases i <;> simp <;> ring

/-- The corner of the octahedron, truncated at its three ideal vertices. -/
def corner : Set (Fin 3 → ℝ) :=
  {y | (∀ k, 0 ≤ y k) ∧ y 0 + y 1 + y 2 ≤ 1 ∧ ∀ k, y k ≤ 2 / 3}

/-- The map of the corner onto the part of the core at the corner `0` of the cube. -/
def lowerMap (y : Fin 3 → ℝ) (k : Fin 3) : ℝ := min (3 * y k) (y k + y (k + 2))

/-- The map of the corner onto the part of the core at the corner `1` of the cube. -/
def upperMap (z : Fin 3 → ℝ) (k : Fin 3) : ℝ := min (1 - z k) (3 * (1 - z k - z (k + 1)))

/-- The gauge of the neighbourhood removed at a skew edge: `u` is the coordinate along the edge,
`p` and `q` are the distances from its two faces. -/
def edgeGauge (u p q : ℝ) : ℝ := max (max (3 * p + q) (3 * q)) (3 * (p + q) / (1 + u))

/-- The cube without the neighbourhoods of the three skew edges. -/
def core : Set (Fin 3 → ℝ) :=
  {c | c ∈ cube ∧ ∀ i, 1 ≤ edgeGauge (c (i + 1)) (1 - c i) (c (i + 2))}

theorem edgeGauge_lt_iff {u p q r : ℝ} (hu : 0 ≤ u) :
    edgeGauge u p q < r ↔ 3 * p + q < r ∧ 3 * q < r ∧ 3 * (p + q) < r * (1 + u) := by
  rw [edgeGauge, max_lt_iff, max_lt_iff, div_lt_iff₀ (by linarith), and_assoc]

theorem continuous_lowerMap : Continuous lowerMap := by
  unfold lowerMap; fun_prop

theorem continuous_upperMap : Continuous upperMap := by
  unfold upperMap; fun_prop

/-- The lower map takes values in the core. -/
theorem lowerMap_mem_core {y : Fin 3 → ℝ} (hy : y ∈ corner) : lowerMap y ∈ core := by
  obtain ⟨h0, hs, h2⟩ := hy
  refine ⟨BorromeanOctant.mem_cube_iff.2 fun k => ⟨le_min (by linarith [h0 k])
    (by linarith [h0 k, h0 (k + 2)]),
    (min_le_right _ _).trans (by linarith [sum_shift y k, h0 (k + 1)])⟩, fun i => ?_⟩
  by_contra hlt
  have hb0 : 0 ≤ lowerMap y (i + 1) :=
    le_min (by linarith [h0 (i + 1)]) (by linarith [h0 (i + 1), h0 (i + 1 + 2)])
  rw [not_le, edgeGauge_lt_iff hb0] at hlt
  obtain ⟨e1, e2, e3⟩ := hlt
  simp only [lowerMap, add_one_add_two, add_two_add_two] at e1 e2 e3
  have hS := sum_shift y i
  have hi := min_le_right (3 * y i) (y i + y (i + 2))
  have hi1 := min_le_left (3 * y (i + 1)) (y (i + 1) + y i)
  rcases min_choice (3 * y (i + 2)) (y (i + 2) + y (i + 1)) with e | e <;> rw [e] at e1 e2 e3 <;>
    linarith [h0 i, h0 (i + 1), h0 (i + 2), h2 i]

/-- The upper map takes values in the core. -/
theorem upperMap_mem_core {z : Fin 3 → ℝ} (hz : z ∈ corner) : upperMap z ∈ core := by
  obtain ⟨h0, hs, h2⟩ := hz
  refine ⟨BorromeanOctant.mem_cube_iff.2 fun k => ⟨le_min (by linarith [h2 k])
    (by linarith [sum_shift z k, h0 (k + 2)]), (min_le_left _ _).trans (by linarith [h0 k])⟩,
    fun i => ?_⟩
  by_contra hlt
  have hb0 : 0 ≤ upperMap z (i + 1) := le_min (by linarith [h2 (i + 1)])
    (by linarith [sum_shift z (i + 1), h0 (i + 1 + 2)])
  rw [not_le, edgeGauge_lt_iff hb0] at hlt
  obtain ⟨e1, e2, -⟩ := hlt
  simp only [upperMap, add_two_add_one] at e1 e2
  have hi := min_le_left (1 - z i) (3 * (1 - z i - z (i + 1)))
  rcases min_choice (1 - z (i + 2)) (3 * (1 - z (i + 2) - z i)) with e | e <;>
    rw [e] at e1 e2 <;> linarith [h0 i, h0 (i + 1), h0 (i + 2), h2 (i + 2)]

/-- A larger value of the upper map comes from a smaller sum. -/
theorem sum_le_of_upperMap_le {z z' : Fin 3 → ℝ} (h : ∀ k, upperMap z k ≤ upperMap z' k) :
    z' 0 + z' 1 + z' 2 ≤ z 0 + z 1 + z 2 := by
  have h' : ∀ k, upperMap z k ≤ 1 - z' k ∧ upperMap z k ≤ 3 * (1 - z' k - z' (k + 1)) := fun k =>
    ⟨(h k).trans (min_le_left _ _), (h k).trans (min_le_right _ _)⟩
  have a := h' 0
  have b := h' 1
  have d := h' 2
  simp only [upperMap, zero_add, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl] at a b d
  rcases min_choice (1 - z 0) (3 * (1 - z 0 - z 1)) with e | e <;>
    rcases min_choice (1 - z 1) (3 * (1 - z 1 - z 2)) with e' | e' <;>
    rcases min_choice (1 - z 2) (3 * (1 - z 2 - z 0)) with e'' | e'' <;>
    rw [e] at a <;> rw [e'] at b <;> rw [e''] at d <;> linarith

/-- The upper map is injective. -/
theorem upperMap_injective : Function.Injective upperMap := by
  intro z z' h
  have a : upperMap z 0 = upperMap z' 0 := congrFun h 0
  have b : upperMap z 1 = upperMap z' 1 := congrFun h 1
  have d : upperMap z 2 = upperMap z' 2 := congrFun h 2
  simp only [upperMap, zero_add, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl] at a b d
  have key : z 0 = z' 0 ∧ z 1 = z' 1 ∧ z 2 = z' 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [min_def] at a b d <;> split_ifs at a b d <;> linarith
  funext k; fin_cases k <;> simp [key.1, key.2.1, key.2.2]

/-- The lower map is injective. -/
theorem lowerMap_injective : Function.Injective lowerMap := by
  intro y y' h
  have a : lowerMap y 0 = lowerMap y' 0 := congrFun h 0
  have b : lowerMap y 1 = lowerMap y' 1 := congrFun h 1
  have d : lowerMap y 2 = lowerMap y' 2 := congrFun h 2
  simp only [lowerMap, zero_add, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl] at a b d
  have key : y 0 = y' 0 ∧ y 1 = y' 1 ∧ y 2 = y' 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [min_def] at a b d <;> split_ifs at a b d <;> linarith
  funext k; fin_cases k <;> simp [key.1, key.2.1, key.2.2]

/-- The point of the upper chart with the coordinates of the point `y` of the lower chart. -/
def transfer (y : Fin 3 → ℝ) (k : Fin 3) : ℝ := y (k + 1) + (1 - (y 0 + y 1 + y 2)) / 2

theorem upperMap_transfer (y : Fin 3 → ℝ) (k : Fin 3) :
    upperMap (transfer y) k =
      min ((1 + y k + y (k + 2) - y (k + 1)) / 2) (3 * y k) := by
  unfold upperMap transfer
  rw [add_one_add_one]
  have := sum_shift y k
  congr 1 <;> linarith

/-- The two maps agree exactly on the faces opposite to the corners. -/
theorem lowerMap_eq_upperMap_iff {y z : Fin 3 → ℝ} (hy : y ∈ corner) (hz : z ∈ corner) :
    lowerMap y = upperMap z ↔ y 0 + y 1 + y 2 = 1 ∧ z = fun k => y (k + 1) := by
  constructor
  · intro h
    have hle : ∀ k, upperMap z k ≤ upperMap (transfer y) k := fun k => by
      rw [← congrFun h k, upperMap_transfer]
      have := sum_shift y k
      exact le_min ((min_le_right _ _).trans (by linarith [hy.2.1])) (min_le_left _ _)
    have h1 := sum_le_of_upperMap_le hle
    have h2 : transfer y 0 + transfer y 1 + transfer y 2 = (3 - (y 0 + y 1 + y 2)) / 2 := by
      simp only [transfer, zero_add, show (1 : Fin 3) + 1 = 2 from rfl,
        show (2 : Fin 3) + 1 = 0 from rfl]
      ring
    have hS : y 0 + y 1 + y 2 = 1 := by linarith [hy.2.1, hz.2.1]
    refine ⟨hS, ?_⟩
    have ht : transfer y = fun k => y (k + 1) := funext fun k => by simp [transfer, hS]
    rw [← ht]
    refine upperMap_injective (funext fun k => ?_)
    rw [← congrFun h k, upperMap_transfer, lowerMap, min_comm]
    have := sum_shift y k
    congr 1
    linarith
  · rintro ⟨hS, rfl⟩
    funext k
    rw [lowerMap, upperMap, min_comm, add_one_add_one]
    have := sum_shift y k
    congr 1 <;> linarith

/-- Every point with nonnegative coordinates is a value of the lower map. -/
theorem exists_lowerMap_eq {c : Fin 3 → ℝ} (hc : ∀ k, 0 ≤ c k) :
    ∃ y, (∀ k, 0 ≤ y k) ∧ (∀ k, y k = max (c k / 3) (c k - y (k + 2))) ∧ lowerMap y = c := by
  let y1 : ℝ → ℝ := fun t => max (c 1 / 3) (c 1 - t)
  let y2 : ℝ → ℝ := fun t => max (c 2 / 3) (c 2 - y1 t)
  let f : ℝ → ℝ := fun t => max (c 0 / 3) (c 0 - y2 t) - t
  have hf : Continuous f := by fun_prop
  have h0 : 0 ≤ f 0 := by simpa [f] using Or.inl (div_nonneg (hc 0) (by norm_num : (0:ℝ) ≤ 3))
  have h1 : f (c 0) ≤ 0 := by
    have : 0 ≤ y2 (c 0) := le_max_of_le_left (by linarith [hc 2])
    simp only [f, sub_nonpos, max_le_iff]
    exact ⟨by linarith [hc 0], by linarith⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (hc 0) hf.continuousOn
    (mem_Icc.2 ⟨h1, h0⟩)
  have e : ∀ k, ![t, y1 t, y2 t] k =
      max (c k / 3) (c k - ![t, y1 t, y2 t] (k + 2)) := by
    intro k
    fin_cases k <;> simp [y1, y2]
    simp only [f, sub_eq_zero] at ht
    exact ht.symm
  refine ⟨![t, y1 t, y2 t], fun k => (e k).ge.trans' (le_max_of_le_left (by linarith [hc k])), e,
    funext fun k => ?_⟩
  rw [lowerMap, e k]
  rcases max_cases (c k / 3) (c k - ![t, y1 t, y2 t] (k + 2)) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
  · rw [min_eq_left (by linarith)]; ring
  · rw [min_eq_right (by linarith)]; ring

/-- Every point with coordinates in `[0, 1]` is a value of the upper map. -/
theorem exists_upperMap_eq {c : Fin 3 → ℝ} (hc : c ∈ cube) :
    ∃ z, (∀ k, z k = min (1 - c k) (1 - z (k + 1) - c k / 3)) ∧ upperMap z = c := by
  have hb := BorromeanOctant.mem_cube_iff.1 hc
  let z2 : ℝ → ℝ := fun t => min (1 - c 2) (1 - t - c 2 / 3)
  let z1 : ℝ → ℝ := fun t => min (1 - c 1) (1 - z2 t - c 1 / 3)
  let f : ℝ → ℝ := fun t => min (1 - c 0) (1 - z1 t - c 0 / 3) - t
  have hf : Continuous f := by fun_prop
  have h0 : 0 ≤ f (-1) := by
    have : z1 (-1) ≤ 1 - c 1 := min_le_left _ _
    simp only [f, sub_nonneg, le_min_iff]
    exact ⟨by linarith [(hb 0).2], by linarith [(hb 1).1, (hb 0).2]⟩
  have h1 : f (1 - c 0) ≤ 0 := sub_nonpos.2 (min_le_left _ _)
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (by linarith [(hb 0).2]) hf.continuousOn
    (mem_Icc.2 ⟨h1, h0⟩)
  have e : ∀ k, ![t, z1 t, z2 t] k =
      min (1 - c k) (1 - ![t, z1 t, z2 t] (k + 1) - c k / 3) := by
    intro k
    fin_cases k <;> simp [z1, z2]
    simp only [f, sub_eq_zero] at ht
    exact ht.symm
  refine ⟨![t, z1 t, z2 t], e, funext fun k => ?_⟩
  rw [upperMap, e k]
  rcases min_cases (1 - c k) (1 - ![t, z1 t, z2 t] (k + 1) - c k / 3) with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    rw [h]
  · rw [min_eq_left (by linarith)]; ring
  · rw [min_eq_right (by linarith)]; ring

/-- The two maps cover the core. -/
theorem exists_of_mem_core {c : Fin 3 → ℝ} (hc : c ∈ core) :
    (∃ y ∈ corner, lowerMap y = c) ∨ ∃ z ∈ corner, upperMap z = c := by
  obtain ⟨hcube, hg⟩ := hc
  have hb := BorromeanOctant.mem_cube_iff.1 hcube
  obtain ⟨y, hy0, hy, hyc⟩ := exists_lowerMap_eq fun k => (hb k).1
  rcases le_or_gt (y 0 + y 1 + y 2) 1 with hS | hS
  · refine Or.inl ⟨y, ⟨hy0, hS, fun i => not_lt.1 fun hgt => (hg i).not_gt ?_⟩, hyc⟩
    have hsum := sum_shift y i
    have e1 : y (i + 1) ≤ c (i + 1) / 3 := by
      have h := hy (i + 1)
      rw [add_one_add_two] at h
      exact h.le.trans (max_le le_rfl (by linarith [(hb (i + 1)).2]))
    have e2 := hy (i + 2)
    rw [add_two_add_two] at e2
    have e3 : c (i + 2) / 3 ≤ y (i + 2) ∧ c (i + 2) - y (i + 1) ≤ y (i + 2) :=
      ⟨e2 ▸ le_max_left _ _, e2 ▸ le_max_right _ _⟩
    have e4 : y i ≤ c i - y (i + 2) := by
      rcases max_choice (c i / 3) (c i - y (i + 2)) with h | h <;> rw [hy i, h]
      linarith [hy i, (hb i).2]
    have e5 : c (i + 1) / 3 ≤ y (i + 1) := (hy (i + 1)).ge.trans' (le_max_left _ _)
    rw [edgeGauge_lt_iff (hb (i + 1)).1]
    exact ⟨by linarith, by linarith, by linarith⟩
  · obtain ⟨z, hz, hzc⟩ := exists_upperMap_eq hcube
    have ht : transfer y 0 + transfer y 1 + transfer y 2 = (3 - (y 0 + y 1 + y 2)) / 2 := by
      simp only [transfer, zero_add, show (1 : Fin 3) + 1 = 2 from rfl,
        show (2 : Fin 3) + 1 = 0 from rfl]
      ring
    have hsum : z 0 + z 1 + z 2 < 1 := by
      have h := sum_le_of_upperMap_le (z := transfer y) (z' := z) fun k => ?_
      · linarith
      · rw [hzc, ← hyc, upperMap_transfer, lowerMap]
        have := sum_shift y k
        exact le_min (min_le_right _ _) ((min_le_left _ _).trans (by linarith))
    have hz' : ∀ k, z k ≤ 1 - c k ∧ z k ≤ 1 - z (k + 1) - c k / 3 := fun k =>
      le_min_iff.1 (hz k).le
    have hle : ∀ k, z k ≤ 2 / 3 := fun j => not_lt.1 fun hgt => by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j + 1, (add_one_add_two j).symm⟩
      have e2 := hz' (i + 2)
      rw [add_two_add_one] at e2
      have e1 := hz' (i + 1)
      rw [add_one_add_one] at e1
      have hsum' := sum_shift z i
      have e0 : z i = 1 - c i := by
        rcases min_choice (1 - c i) (1 - z (i + 1) - c i / 3) with h | h <;> rw [hz i, h]
        exfalso
        linarith [hz i, (hb i).2, (hb (i + 1)).1, (hb (i + 2)).1]
      refine (hg i).not_gt ?_
      rw [edgeGauge_lt_iff (hb (i + 1)).1]
      refine ⟨by linarith, by linarith, ?_⟩
      have h := hz (i + 1)
      rw [add_one_add_one] at h
      rcases min_choice (1 - c (i + 1)) (1 - z (i + 2) - c (i + 1) / 3) with h' | h' <;>
        rw [h'] at h <;> linarith [(hb (i + 1)).2]
    refine Or.inr ⟨z, ⟨fun k => ?_, hsum.le, hle⟩, hzc⟩
    rw [hz k]
    exact le_min (by linarith [(hb k).2]) (by linarith [(hb k).2, hle (k + 1)])

/-- A point of the wall `i` in the lower part comes from the side `y (i + 2) = 0`, or from the
common face. -/
theorem lowerMap_wall {y : Fin 3 → ℝ} (hy : y ∈ corner) {i : Fin 3}
    (h : lowerMap y (i + 2) = 0 ∨ lowerMap y i = 1) :
    y (i + 2) = 0 ∨ y 0 + y 1 + y 2 = 1 ∧ y (i + 1) = 0 := by
  obtain ⟨h0, hs, -⟩ := hy
  have hsum := sum_shift y i
  rcases h with h | h
  · left
    rw [lowerMap, add_two_add_two] at h
    rcases min_choice (3 * y (i + 2)) (y (i + 2) + y (i + 1)) with e | e <;> rw [e] at h <;>
      linarith [h0 (i + 2), h0 (i + 1)]
  · right
    have : 1 ≤ y i + y (i + 2) := h.symm.trans_le (min_le_right _ _)
    exact ⟨by linarith [h0 (i + 1)], by linarith [h0 (i + 1)]⟩

/-- A point of the wall `i` in the upper part comes from the side `z i = 0`, or from the common
face. -/
theorem upperMap_wall {z : Fin 3 → ℝ} (hz : z ∈ corner) {i : Fin 3}
    (h : upperMap z (i + 2) = 0 ∨ upperMap z i = 1) :
    z i = 0 ∨ z 0 + z 1 + z 2 = 1 ∧ z (i + 1) = 0 := by
  obtain ⟨h0, hs, h2⟩ := hz
  have hsum := sum_shift z i
  rcases h with h | h
  · right
    rw [upperMap, add_two_add_one] at h
    rcases min_choice (1 - z (i + 2)) (3 * (1 - z (i + 2) - z i)) with e | e <;> rw [e] at h <;>
      constructor <;> linarith [h0 (i + 1), h2 (i + 2)]
  · left
    have : 1 ≤ 1 - z i := h.symm.trans_le (min_le_left _ _)
    linarith [h0 i]

theorem lowerMap_eq_zero {y : Fin 3 → ℝ} (hy : y ∈ corner) {k : Fin 3} (h : y k = 0) :
    lowerMap y k = 0 := by
  rw [lowerMap, h, mul_zero, zero_add, min_eq_left (hy.1 _)]

theorem upperMap_eq_one {z : Fin 3 → ℝ} (hz : z ∈ corner) {k : Fin 3} (h : z k = 0) :
    upperMap z k = 1 := by
  rw [upperMap, h, sub_zero, min_eq_left (by linarith [hz.2.2 (k + 1)])]

end Knot.BorromeanCells

end
