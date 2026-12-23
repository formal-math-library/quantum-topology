/-
The shadow of the spine in the plane.
-/
import Canon.Homfly.GraphBasis.Proofs.Existence.Region

/-!
# The planar core

The shadow of the spine consists of the rail, which runs under all holes, and one dome over each
hole.  Each hole lies in the lens between its dome and the rail, which is star-shaped about the
centre of the hole.

## Main definitions

* `SkeinStructure.GraphBasis.slope`, `blend`, `rail`, `vault`, `roof`.
* `SkeinStructure.GraphBasis.core`: the shadow of the spine.
* `SkeinStructure.GraphBasis.lens`, `SkeinStructure.GraphBasis.lensBoundary`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace SkeinStructure.GraphBasis

variable (G n : ℕ)

/-- The slope of the arches at the vertices. -/
def slope : ℝ := min (1 / 4) (sheetHeight G / 4)

/-- The slope is positive. -/
theorem slope_pos : 0 < slope G := lt_min (by norm_num) (div_pos (sheetHeight_pos G) (by norm_num))

/-- The slope is at most `1/4`. -/
theorem slope_le : slope G ≤ 1 / 4 := min_le_left _ _

/-- The share of the plane of the holes in the direction of the arches. -/
def blend (a : ℝ) : ℝ := Real.smoothTransition (4 * a - 1)

/-- The share is smooth. -/
theorem contDiff_blend : ContDiff ℝ ∞ blend :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- Near the marks the share is zero. -/
theorem blend_of_le {a : ℝ} (h : a ≤ 1 / 4) : blend a = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- Near the holes the share is one. -/
theorem blend_of_ge {a : ℝ} (h : 1 / 2 ≤ a) : blend a = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The share is between zero and one. -/
theorem blend_mem (a : ℝ) : blend a ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The shadow of the arches. -/
def rail (a : ℝ) : ℝ := -(3 / 2) + slope G * rise G n a * blend a

/-- The rail is continuous. -/
theorem continuous_rail : Continuous (rail G n) :=
  continuous_const.add ((continuous_const.mul (continuous_rise G n)).mul contDiff_blend.continuous)

/-- The rail stays in a narrow strip. -/
theorem rail_mem (a : ℝ) : rail G n a ∈ Icc (-(3 / 2) : ℝ) (-(293 / 200)) := by
  have hk := slope_le G
  have hk0 := (slope_pos G).le
  obtain ⟨hr0, hr⟩ := rise_mem G n a
  obtain ⟨hb0, hb⟩ := blend_mem a
  have h1 : slope G * rise G n a * blend a ≤ 1 / 4 * (7 / 50) * 1 := by gcongr
  have h2 : 0 ≤ slope G * rise G n a * blend a := by positivity
  simp only [rail, Set.mem_Icc]
  constructor <;> linarith

/-- The rail is below the axis. -/
theorem rail_neg (a : ℝ) : rail G n a < 0 := by linarith [(rail_mem G n a).2]

/-- Where the arches have height zero the rail is at `-3/2`. -/
theorem rail_of_rise_eq_zero {a : ℝ} (h : rise G n a = 0) : rail G n a = -(3 / 2) := by
  simp [rail, h]

/-- At the vertices the rail is at `-3/2`. -/
theorem rail_node (i : ℕ) (hi : i ≤ lastNode G n) : rail G n (node n i) = -(3 / 2) :=
  rail_of_rise_eq_zero G n (rise_node G n i hi)

/-- The shadow of the dome over the hole `j`. -/
def vault (j : ℕ) (a : ℝ) : ℝ := -(3 / 2) + dome j a

/-- The shadows of the domes are continuous. -/
theorem continuous_vault (j : ℕ) : Continuous (vault j) :=
  continuous_const.add (contDiff_dome j).continuous

/-- The shadows of the domes stay below `2`. -/
theorem vault_le (j : ℕ) (a : ℝ) : vault j a ≤ 2 := by
  have := dome_le j a
  simp only [vault]; linarith

/-- The upper side of the core. -/
def roof (a : ℝ) : ℝ :=
  rail G n a + ∑ j ∈ Finset.range G, max 0 (vault j a - rail G n a)

/-- The upper side is continuous. -/
theorem continuous_roof : Continuous (roof G n) :=
  (continuous_rail G n).add (continuous_finsetSum _ fun j _ =>
    continuous_const.max ((continuous_vault j).sub (continuous_rail G n)))

/-- Beside its hole the shadow of a dome is not above the rail. -/
theorem vault_le_rail {j : ℕ} {a : ℝ} (ha : 7 / 5 ≤ |a - centre j|) :
    vault j a ≤ rail G n a := by
  have := dome_nonpos ha
  have := (rail_mem G n a).1
  simp only [vault]; linarith

/-- Over a hole the rail and the dome in the coordinate of the hole. -/
theorem rail_hole {j : ℕ} (hj : j < G) {x : ℝ} (hx : |x| ≤ 1) :
    rail G n (centre j + 7 / 5 * x) = -(3 / 2) + slope G * (7 / 5) * tent x := by
  rw [rail, rise_hole G n hj hx, blend_of_ge]
  · ring
  · linarith [abs_le.1 hx, three_le_centre j]

/-- The shadow of a dome is a tent. -/
theorem vault_hole (j : ℕ) (x : ℝ) : vault j (centre j + 7 / 5 * x) = -(3 / 2) + 35 * tent x := by
  rw [vault, dome]; congr 3; ring

/-- An abscissa over a hole in the coordinate of the hole. -/
theorem exists_hole_coord {j : ℕ} {a : ℝ} (ha : |a - centre j| ≤ 7 / 5) :
    ∃ x, |x| ≤ 1 ∧ a = centre j + 7 / 5 * x :=
  ⟨(a - centre j) / (7 / 5), by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 7 / 5 by norm_num), div_le_one (by norm_num)]
    exact ha, by ring⟩

/-- Over a hole the rail is not above the dome. -/
theorem rail_le_vault {j : ℕ} (hj : j < G) {a : ℝ} (ha : |a - centre j| ≤ 7 / 5) :
    rail G n a ≤ vault j a := by
  obtain ⟨x, hx, rfl⟩ := exists_hole_coord ha
  rw [rail_hole G n hj hx, vault_hole]
  nlinarith [tent_nonneg hx, slope_le G]

/-- Strictly over a hole the rail is below the dome. -/
theorem rail_lt_vault {j : ℕ} (hj : j < G) {a : ℝ} (ha : |a - centre j| < 7 / 5) :
    rail G n a < vault j a := by
  obtain ⟨x, hx, rfl⟩ := exists_hole_coord ha.le
  have hx' : |x| < 1 := by
    rwa [add_sub_cancel_left, abs_mul, abs_of_pos (show (0 : ℝ) < 7 / 5 by norm_num),
      mul_lt_iff_lt_one_right (by norm_num)] at ha
  rw [rail_hole G n hj hx, vault_hole]
  nlinarith [tent_pos hx', slope_le G]

/-- Two holes are far apart. -/
theorem centre_far {i j : ℕ} (h : i ≠ j) (a : ℝ) :
    3 ≤ |a - centre i| + |a - centre j| := by
  have h1 : (1 : ℝ) ≤ |((i : ℝ)) - j| := by
    rcases lt_or_gt_of_ne h with h | h
    · rw [abs_sub_comm, le_abs]; left
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · rw [le_abs]; left
      have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith
  have h2 : |centre i - centre j| = 3 * |((i : ℝ)) - j| := by
    rw [centre, centre, show 3 * ((i : ℝ) + 1) - 3 * (j + 1) = 3 * ((i : ℝ) - j) by ring, abs_mul,
      abs_of_pos (show (0 : ℝ) < 3 by norm_num)]
  have h3 := abs_sub (a - centre j) (a - centre i)
  rw [sub_sub_sub_cancel_left, h2] at h3
  linarith

/-- Over a hole the upper side is the dome. -/
theorem roof_eq_vault {j : ℕ} (hj : j < G) {a : ℝ} (ha : |a - centre j| ≤ 7 / 5) :
    roof G n a = vault j a := by
  rw [roof, Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hj) fun i _ hi => max_eq_left
    (sub_nonpos.2 (vault_le_rail G n (by linarith [centre_far hi a]))),
    max_eq_right (sub_nonneg.2 (rail_le_vault G n hj ha))]
  ring

/-- Between the holes the upper side is the rail. -/
theorem roof_eq_rail {a : ℝ} (ha : ∀ j < G, 7 / 5 ≤ |a - centre j|) : roof G n a = rail G n a := by
  rw [roof, Finset.sum_eq_zero fun j hj => max_eq_left
    (sub_nonpos.2 (vault_le_rail G n (ha j (Finset.mem_range.1 hj)))), add_zero]

/-- The rail is not above the upper side. -/
theorem rail_le_roof (a : ℝ) : rail G n a ≤ roof G n a :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => le_max_left _ _)

/-- The upper side stays below `2`. -/
theorem roof_le (a : ℝ) : roof G n a ≤ 2 := by
  by_cases h : ∃ j < G, |a - centre j| ≤ 7 / 5
  · obtain ⟨j, hj, ha⟩ := h
    exact roof_eq_vault G n hj ha ▸ vault_le j a
  · push Not at h
    rw [roof_eq_rail G n fun j hj => (h j hj).le]
    linarith [rail_neg G n a]

/-- The abscissa of the last vertex. -/
abbrev spineEnd : ℝ := node n (lastNode G n)

/-- The last vertex is right of the marks. -/
theorem spineEnd_nonneg : 3 / 4 ≤ spineEnd G n :=
  (node_right n).symm.le.trans ((strictMono_node n).monotone (by simp only [lastNode]; omega))

/-- The holes are left of the last vertex. -/
theorem centre_add_le_spineEnd {j : ℕ} (hj : j < G) : centre j + 7 / 5 ≤ spineEnd G n :=
  node_holeRight n j ▸ (strictMono_node n).monotone (by simp only [lastNode]; omega)

/-- At both ends the core is a point on `-3/2`. -/
theorem roof_of_end {a : ℝ} (ha : a ≤ -(3 / 4) ∨ spineEnd G n ≤ a) :
    roof G n a = -(3 / 2) ∧ rail G n a = -(3 / 2) := by
  have h : rail G n a = -(3 / 2) :=
    rail_of_rise_eq_zero G n (rise_eq_zero G n (by rwa [node_zero]))
  refine ⟨(roof_eq_rail G n fun j hj => ?_).trans h, h⟩
  rw [le_abs]
  rcases ha with ha | ha
  · right; linarith [three_le_centre j]
  · left; linarith [centre_add_le_spineEnd G n hj]

/-- The shadow of the spine. -/
def core : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Icc (-(3 / 4)) (spineEnd G n) ∧ q.2 = rail G n q.1} ∪
    {q | ∃ j < G, |q.1 - centre j| ≤ 7 / 5 ∧ q.2 = vault j q.1}

/-- The rail is in the core. -/
theorem rail_mem_core {a : ℝ} (ha : a ∈ Icc (-(3 / 4)) (spineEnd G n)) :
    (a, rail G n a) ∈ core G n :=
  Or.inl ⟨ha, rfl⟩

/-- The core lies over the span of the vertices. -/
theorem abscissa_mem_of_mem_core {q : ℝ × ℝ} (hq : q ∈ core G n) :
    q.1 ∈ Icc (-(3 / 4)) (spineEnd G n) := by
  rcases hq with hq | ⟨j, hj, hj', -⟩
  · exact hq.1
  · rw [abs_le] at hj'
    exact ⟨by linarith [three_le_centre j], by linarith [centre_add_le_spineEnd G n hj]⟩

/-- The upper side is in the core. -/
theorem roof_mem_core {a : ℝ} (ha : a ∈ Icc (-(3 / 4)) (spineEnd G n)) :
    (a, roof G n a) ∈ core G n := by
  by_cases h : ∃ j < G, |a - centre j| ≤ 7 / 5
  · obtain ⟨j, hj, haj⟩ := h
    exact Or.inr ⟨j, hj, haj, roof_eq_vault G n hj haj⟩
  · push Not at h
    rw [roof_eq_rail G n fun j hj => (h j hj).le]
    exact rail_mem_core G n ha

/-- The core consists of the rail and the upper side. -/
theorem eq_rail_or_roof_of_mem_core {q : ℝ × ℝ} (hq : q ∈ core G n) :
    q.2 = rail G n q.1 ∨ q.2 = roof G n q.1 := by
  rcases hq with hq | ⟨j, hj, hj', hq⟩
  · exact Or.inl hq.2
  · exact Or.inr (hq.trans (roof_eq_vault G n hj hj').symm)

/-- The region between the dome over the hole `j` and the rail. -/
def lens (j : ℕ) : Set (ℝ × ℝ) :=
  {q | |q.1 - centre j| < 7 / 5 ∧ rail G n q.1 < q.2 ∧ q.2 < vault j q.1}

/-- The closed region between the dome over the hole `j` and the rail. -/
def closedLens (j : ℕ) : Set (ℝ × ℝ) :=
  {q | |q.1 - centre j| ≤ 7 / 5 ∧ rail G n q.1 ≤ q.2 ∧ q.2 ≤ vault j q.1}

/-- The two edges round the hole `j`. -/
def lensBoundary (j : ℕ) : Set (ℝ × ℝ) :=
  {q | |q.1 - centre j| ≤ 7 / 5 ∧ (q.2 = rail G n q.1 ∨ q.2 = vault j q.1)}

/-- The edges round a hole are in the core. -/
theorem lensBoundary_subset_core {j : ℕ} (hj : j < G) : lensBoundary G n j ⊆ core G n := by
  rintro q ⟨hq, h | h⟩
  · refine Or.inl ⟨?_, h⟩
    rw [abs_le] at hq
    exact ⟨by linarith [three_le_centre j], by linarith [centre_add_le_spineEnd G n hj]⟩
  · exact Or.inr ⟨j, hj, hq, h⟩

/-- The edges round a hole bound its lens. -/
theorem lensBoundary_subset_closedLens {j : ℕ} (hj : j < G) :
    lensBoundary G n j ⊆ closedLens G n j := fun _ ⟨hq, h⟩ =>
  ⟨hq, h.elim (fun h => ⟨h.ge, h.trans_le (rail_le_vault G n hj hq)⟩)
    fun h => ⟨(rail_le_vault G n hj hq).trans_eq h.symm, h.le⟩⟩

/-- The lens misses the core. -/
theorem notMem_core_of_mem_lens {j : ℕ} (hj : j < G) {q : ℝ × ℝ} (hq : q ∈ lens G n j) :
    q ∉ core G n := fun h => by
  rcases eq_rail_or_roof_of_mem_core G n h with h | h
  · exact hq.2.1.ne' h
  · exact hq.2.2.ne (h.trans (roof_eq_vault G n hj hq.1.le))

/-- The closed lens is the lens with its two edges. -/
theorem mem_lens_or_mem_boundary {j : ℕ} {q : ℝ × ℝ} (hq : q ∈ closedLens G n j) :
    q ∈ lens G n j ∨ q ∈ lensBoundary G n j := by
  obtain ⟨h1, h2, h3⟩ := hq
  rcases h2.eq_or_lt with h2 | h2
  · exact Or.inr ⟨h1, Or.inl h2.symm⟩
  rcases h3.eq_or_lt with h3 | h3
  · exact Or.inr ⟨h1, Or.inr h3⟩
  refine Or.inl ⟨lt_of_le_of_ne h1 fun e => ?_, h2, h3⟩
  linarith [vault_le_rail G n (j := j) e.ge]

/-- The closed lens is star-shaped about the centre of the hole, strictly. -/
theorem mem_lens_of_mem_closedLens {j : ℕ} (hj : j < G) {x y l : ℝ}
    (h : (centre j + x, y) ∈ closedLens G n j) (hl0 : 0 ≤ l) (hl1 : l < 1) :
    (centre j + l * x, l * y) ∈ lens G n j := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [add_sub_cancel_left] at h1
  obtain ⟨u, hu, rfl⟩ : ∃ u, |u| ≤ 1 ∧ x = 7 / 5 * u := ⟨x / (7 / 5), by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 7 / 5 by norm_num), div_le_one (by norm_num)]
    exact h1, by ring⟩
  have hlu : |l * u| ≤ l := by
    rw [abs_mul, abs_of_nonneg hl0]; exact mul_le_of_le_one_right hl0 hu
  have hlu' : |l * u| ≤ 1 := hlu.trans hl1.le
  simp only [rail_hole G n hj hu, vault_hole] at h2 h3
  have e : l * (7 / 5 * u) = 7 / 5 * (l * u) := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [add_sub_cancel_left, e, abs_mul, abs_of_pos (show (0 : ℝ) < 7 / 5 by norm_num)]
    linarith
  · show rail G n (centre j + l * (7 / 5 * u)) < l * y
    rw [e, rail_hole G n hj hlu']
    have hlip : tent (l * u) - tent u ≤ 1 - l := by
      refine (le_abs_self _).trans (abs_tent_sub_le.trans ?_)
      rw [abs_mul, abs_of_nonneg hl0, show l * |u| - |u| = -((1 - l) * |u|) by ring, abs_neg,
        abs_mul, abs_abs, abs_of_nonneg (sub_nonneg.2 hl1.le)]
      exact mul_le_of_le_one_right (sub_nonneg.2 hl1.le) hu
    have hk := slope_le G
    have hk0 := (slope_pos G).le
    have ht := tent_nonneg hu
    have ht' := (tent_le u).trans tent_zero_mem.2
    have h4 : slope G * (7 / 5) * (tent (l * u) - l * tent u) ≤
        1 / 4 * (7 / 5) * ((1 - l) * (11 / 10)) := by
      refine mul_le_mul (by linarith) ?_ ?_ (by norm_num)
      · nlinarith [hlip]
      · linarith [tent_smul u hl0 hl1.le, tent_zero_mem.1, mul_nonneg (sub_nonneg.2 hl1.le)
          (show (0 : ℝ) ≤ tent 0 by linarith [tent_zero_mem.1])]
    nlinarith [mul_le_mul_of_nonneg_left h2 hl0]
  · show l * y < vault j (centre j + l * (7 / 5 * u))
    rw [e, vault_hole]
    nlinarith [mul_le_mul_of_nonneg_left h3 hl0, tent_smul u hl0 hl1.le, tent_zero_mem.1]

/-- The hole is inside the lens. -/
theorem mem_lens_of_sq_le {j : ℕ} {q : ℝ × ℝ}
    (hq : (q.1 - centre j) ^ 2 + q.2 ^ 2 ≤ 3 / 2) : q ∈ lens G n j := by
  have hx : |q.1 - centre j| ≤ 31 / 25 :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg q.2]) (by norm_num)
  have hy : |q.2| ≤ 31 / 25 :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (q.1 - centre j)]) (by norm_num)
  rw [abs_le] at hy
  refine ⟨by linarith, by linarith [(rail_mem G n q.1).2, hy.1], ?_⟩
  have := le_dome (j := j) (a := q.1) (by linarith)
  simp only [vault]
  linarith [hy.2]

/-- The closed lens is away from the hole of another index. -/
theorem lt_sq_of_mem_closedLens {i j : ℕ} (hij : i ≠ j) {q : ℝ × ℝ}
    (hq : q ∈ closedLens G n j) : 3 / 2 < (q.1 - centre i) ^ 2 + q.2 ^ 2 := by
  have := centre_far hij q.1
  have := hq.1
  have h : (8 / 5 : ℝ) ^ 2 ≤ |q.1 - centre i| ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  rw [sq_abs] at h
  nlinarith [sq_nonneg q.2]

/-- Points over the roof or under the rail are away from every hole. -/
theorem lt_sq_of_outside {j : ℕ} (hj : j < G) {q : ℝ × ℝ}
    (hq : roof G n q.1 ≤ q.2 ∨ q.2 ≤ rail G n q.1) :
    3 / 2 < (q.1 - centre j) ^ 2 + q.2 ^ 2 := by
  by_contra h
  have hl := mem_lens_of_sq_le G n (not_lt.1 h)
  rw [roof_eq_vault G n hj hl.1.le] at hq
  rcases hq with hq | hq
  · exact hq.not_gt hl.2.2
  · exact hq.not_gt hl.2.1

/-- The box of the core lies well inside the disc. -/
theorem sq_lt_of_mem_box {q : ℝ × ℝ} (ha : q.1 ∈ Icc (-(3 / 4)) (spineEnd G n))
    (hy : q.2 ∈ Icc (-(3 / 2) : ℝ) 2) (hy' : q.1 ≤ 1 → q.2 ≤ 0) :
    q.1 ^ 2 + q.2 ^ 2 < (3 * (G : ℝ) + 2) ^ 2 - 1 / 2 := by
  have hE : q.1 ≤ 3 * G + 7 / 5 := ha.2.trans (node_lastNode_le G n)
  rcases le_or_gt q.1 (3 / 4) with h | h
  · have h1 : q.1 ^ 2 ≤ 9 / 16 := by nlinarith [ha.1]
    have h2 : q.2 ^ 2 ≤ 9 / 4 := by nlinarith [hy.1, hy' (by linarith)]
    nlinarith [Nat.cast_nonneg (α := ℝ) G]
  · have h1 : q.1 ^ 2 ≤ (3 * (G : ℝ) + 7 / 5) ^ 2 := pow_le_pow_left₀ (by linarith) hE 2
    rcases G with _ | G
    · have : spineEnd 0 n = 3 / 4 := by simp [spineEnd, lastNode, node_right]
      linarith [ha.2]
    · push_cast at h1 ⊢
      nlinarith [hy.1, hy.2, Nat.cast_nonneg (α := ℝ) G]

/-- Over the marks the upper side is the rail. -/
theorem roof_of_le_one {a : ℝ} (ha : a ≤ 1) : roof G n a = rail G n a :=
  roof_eq_rail G n fun j _ => by
    rw [le_abs]; right; linarith [three_le_centre j]

/-- The core lies in the flat part. -/
theorem core_subset_flat : core G n ⊆ Model.flat G := by
  intro q hq
  have ha := abscissa_mem_of_mem_core G n hq
  have hy : q.2 ∈ Icc (rail G n q.1) (roof G n q.1) := by
    rcases eq_rail_or_roof_of_mem_core G n hq with h | h <;> rw [h]
    · exact left_mem_Icc.2 (rail_le_roof G n _)
    · exact right_mem_Icc.2 (rail_le_roof G n _)
  refine (mem_flat_iff G).2 ⟨sq_lt_of_mem_box G n ha ⟨(rail_mem G n _).1.trans hy.1,
    hy.2.trans (roof_le G n _)⟩ fun h => ?_, fun j hj => lt_sq_of_outside G n hj ?_⟩
  · linarith [roof_of_le_one G n h, rail_neg G n q.1, hy.2]
  · rcases eq_rail_or_roof_of_mem_core G n hq with h | h
    · exact Or.inr h.le
    · exact Or.inl h.ge

/-- The core is compact. -/
theorem isCompact_core : IsCompact (core G n) := by
  have e : core G n =
      (fun a => (a, rail G n a)) '' Icc (-(3 / 4)) (spineEnd G n) ∪
        ⋃ j : Fin G, (fun a => (a, vault j a)) '' Icc (centre j - 7 / 5) (centre j + 7 / 5) := by
    ext ⟨a, y⟩
    simp only [core, mem_union, Set.mem_ofPred_eq, mem_iUnion, Set.mem_image, Prod.mk.injEq,
      abs_le, Set.mem_Icc, Fin.exists_iff]
    constructor
    · rintro (⟨h, rfl⟩ | ⟨j, hj, h, rfl⟩)
      · exact Or.inl ⟨a, h, rfl, rfl⟩
      · exact Or.inr ⟨j, hj, a, by constructor <;> linarith [h.1, h.2], rfl, rfl⟩
    · rintro (⟨b, h, rfl, rfl⟩ | ⟨j, hj, b, h, rfl, rfl⟩)
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr ⟨j, hj, by constructor <;> linarith [h.1, h.2], rfl⟩
  rw [e]
  exact (isCompact_Icc.image (continuous_id.prodMk (continuous_rail G n))).union
    (isCompact_iUnion fun j => isCompact_Icc.image (continuous_id.prodMk (continuous_vault j)))

end SkeinStructure.GraphBasis

end
