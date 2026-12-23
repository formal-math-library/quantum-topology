/-
The abscissas of the vertices of the planar spine and the graphs over them.
-/
import Canon.Homfly.GraphBasis.Proofs.Existence.Tent

/-!
# The vertices and edges of the planar spine

For genus `G` and `n` marks the vertices of the spine lie on the line `-3/2` over the abscissas
`node G n i`, `i ≤ n + 1 + 2 G`: one on the left, one below each mark, one on the right of these,
and two for each hole, left and right of it.  Consecutive vertices are joined by low arches,
measured by `rise`, and the two vertices of each hole also by a dome over the hole.

## Main definitions

* `SkeinStructure.GraphBasis.node`, `SkeinStructure.GraphBasis.lastNode`.
* `SkeinStructure.GraphBasis.rise`, `SkeinStructure.GraphBasis.dome`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace SkeinStructure.GraphBasis

/-- The abscissa of the centre of the hole `j`. -/
def centre (j : ℕ) : ℝ := 3 * (j + 1)

/-- The holes are right of `3`. -/
theorem three_le_centre (j : ℕ) : 3 ≤ centre j := by
  have := Nat.cast_nonneg (α := ℝ) j
  simp only [centre]; linarith

variable (G n : ℕ)

/-- The index of the last vertex. -/
def lastNode : ℕ := n + 1 + 2 * G

/-- The abscissa of the vertex `i`. -/
def node (i : ℕ) : ℝ :=
  if i = 0 then -(3 / 4) else if i ≤ n then -(1 / 8) + i / (4 * (n + 1))
  else if i = n + 1 then 3 / 4
  else centre ((i - (n + 2)) / 2) + (if (i - (n + 2)) % 2 = 0 then -(7 / 5) else 7 / 5)

/-- The first vertex. -/
theorem node_zero : node n 0 = -(3 / 4) := if_pos rfl

/-- The vertices below the marks. -/
theorem node_mark (i : Fin n) :
    node n ((i : ℕ) + 1) = -(1 / 8) + ((i : ℕ) + 1) / (4 * (n + 1)) := by
  rw [node, if_neg (by omega), if_pos (by omega)]; push_cast; rfl

/-- The vertex right of the marks. -/
theorem node_right : node n (n + 1) = 3 / 4 := by
  rw [node, if_neg (by omega), if_neg (by omega), if_pos rfl]

/-- The left foot of a dome. -/
theorem node_holeLeft (j : ℕ) : node n (n + 2 + 2 * j) = centre j - 7 / 5 := by
  rw [node, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show (n + 2 + 2 * j - (n + 2)) / 2 = j by omega,
    if_pos (show (n + 2 + 2 * j - (n + 2)) % 2 = 0 by omega)]
  ring

/-- The right foot of a dome. -/
theorem node_holeRight (j : ℕ) : node n (n + 3 + 2 * j) = centre j + 7 / 5 := by
  rw [node, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show (n + 3 + 2 * j - (n + 2)) / 2 = j by omega,
    if_neg (show ¬ (n + 3 + 2 * j - (n + 2)) % 2 = 0 by omega)]

/-- The kinds of vertices. -/
theorem node_cases (i : ℕ) :
    i = 0 ∨ (∃ m : Fin n, i = (m : ℕ) + 1) ∨ i = n + 1 ∨ (∃ j, i = n + 2 + 2 * j) ∨
      ∃ j, i = n + 3 + 2 * j := by
  by_cases h0 : i = 0
  · exact Or.inl h0
  by_cases h1 : i ≤ n
  · exact Or.inr (Or.inl ⟨⟨i - 1, by omega⟩, by simp; omega⟩)
  by_cases h2 : i = n + 1
  · exact Or.inr (Or.inr (Or.inl h2))
  by_cases h3 : (i - (n + 2)) % 2 = 0
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(i - (n + 2)) / 2, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(i - (n + 2)) / 2, by omega⟩)))

/-- A distance below the distances of two vertices. -/
def gap : ℝ := 1 / (8 * (n + 1))

/-- The gap is positive. -/
theorem gap_pos : 0 < gap n := by unfold gap; positivity

/-- The gap is small. -/
theorem gap_le : gap n ≤ 1 / 8 := by
  unfold gap
  rw [div_le_div_iff_of_pos_left one_pos (by positivity) (by norm_num)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- The marks lie in the middle. -/
theorem node_mark_mem (m : Fin n) : node n ((m : ℕ) + 1) ∈ Icc (-(1 / 8) : ℝ) (1 / 8) := by
  have h : ((m : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast m.2
  have h4 : (0 : ℝ) < 4 * (n + 1) := by positivity
  rw [node_mark]
  refine ⟨by linarith [show (0 : ℝ) ≤ ((m : ℕ) + 1) / (4 * (n + 1)) by positivity], ?_⟩
  have : ((m : ℕ) + 1 : ℝ) / (4 * (n + 1)) ≤ 1 / 4 := by
    rw [div_le_iff₀ h4]; linarith
  linarith

/-- Consecutive vertices are at least a gap apart and at most `14/5`. -/
theorem node_succ_sub_mem (i : ℕ) : node n (i + 1) - node n i ∈ Icc (gap n) (14 / 5) := by
  have hg := gap_le n
  have hg0 := gap_pos n
  rcases node_cases n i with rfl | ⟨m, rfl⟩ | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [node_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [node_right]; constructor <;> linarith
    · have := node_mark_mem n ⟨0, hn⟩
      simp only [zero_add] at this ⊢
      constructor <;> linarith [this.1, this.2]
  · by_cases hm : (m : ℕ) + 1 < n
    · rw [show (m : ℕ) + 1 + 1 = ((⟨(m : ℕ) + 1, hm⟩ : Fin n) : ℕ) + 1 from rfl,
        node_mark n ⟨_, hm⟩, node_mark]
      have e : ((((m : ℕ) + 1 : ℕ) : ℝ) + 1) / (4 * (n + 1)) - ((m : ℕ) + 1) / (4 * (n + 1)) =
          2 * gap n := by
        unfold gap; push_cast; field_simp; ring
      push_cast at e ⊢
      constructor <;> linarith
    · rw [show (m : ℕ) + 1 + 1 = n + 1 by omega, node_right]
      have := node_mark_mem n m
      constructor <;> linarith [this.1, this.2]
  · rw [node_right, show n + 1 + 1 = n + 2 + 2 * 0 by omega, node_holeLeft]
    simp only [centre, Set.mem_Icc, Nat.cast_zero]; constructor <;> linarith
  · rw [node_holeLeft, show n + 2 + 2 * j + 1 = n + 3 + 2 * j by omega, node_holeRight]
    constructor <;> linarith
  · rw [node_holeRight, show n + 3 + 2 * j + 1 = n + 2 + 2 * (j + 1) by omega, node_holeLeft]
    simp only [centre]; push_cast; constructor <;> linarith

/-- The vertices increase. -/
theorem strictMono_node : StrictMono (node n) :=
  strictMono_nat_of_lt_succ fun i => by
    linarith [(node_succ_sub_mem n i).1, gap_pos n]

/-- The first vertex is the leftmost. -/
theorem node_zero_le (i : ℕ) : -(3 / 4) ≤ node n i :=
  node_zero n ▸ (strictMono_node n).monotone (Nat.zero_le i)

/-- The last vertex is within the disc. -/
theorem node_lastNode_le : node n (lastNode G n) ≤ 3 * G + 7 / 5 := by
  rcases G with _ | G
  · simp only [lastNode, mul_zero, add_zero, node_right]; norm_num
  · rw [lastNode, show n + 1 + 2 * (G + 1) = n + 3 + 2 * G by omega, node_holeRight]
    simp only [centre]; push_cast; linarith

/-- The half width of an arch. -/
def halfWidth (i : ℕ) : ℝ := (node n (i + 1) - node n i) / 2

/-- The half width of an arch is between the gap and that of a dome. -/
theorem halfWidth_mem (i : ℕ) : halfWidth n i ∈ Icc (gap n / 2) (7 / 5) := by
  have := node_succ_sub_mem n i
  simp only [halfWidth]
  constructor <;> linarith [this.1, this.2]

/-- The arches have positive width. -/
theorem halfWidth_pos (i : ℕ) : 0 < halfWidth n i := by
  linarith [(halfWidth_mem n i).1, gap_pos n]

/-- The arch over the vertices `i` and `i + 1`, before flattening. -/
def arch (i : ℕ) (a : ℝ) : ℝ :=
  halfWidth n i * tent ((a - node n i) / halfWidth n i - 1)

/-- The arches are smooth. -/
theorem contDiff_arch (i : ℕ) : ContDiff ℝ ∞ (arch n i) :=
  contDiff_const.mul (contDiff_tent.comp (by fun_prop))

/-- The parameter of an arch is in `[-1, 1]` exactly between its vertices. -/
theorem abs_arg_le_iff (i : ℕ) (a : ℝ) :
    |(a - node n i) / halfWidth n i - 1| ≤ 1 ↔ a ∈ Icc (node n i) (node n (i + 1)) := by
  have hw := halfWidth_pos n i
  rw [abs_le, sub_le_iff_le_add, le_sub_iff_add_le, div_le_iff₀ hw, le_div_iff₀ hw]
  simp only [halfWidth, Set.mem_Icc] at *
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Outside its vertices an arch is not positive. -/
theorem arch_nonpos (i : ℕ) {a : ℝ} (ha : a ∉ Ioo (node n i) (node n (i + 1))) :
    arch n i a ≤ 0 := by
  have hw := halfWidth_pos n i
  refine mul_nonpos_iff.2 (Or.inl ⟨hw.le, tent_nonpos ?_⟩)
  rw [le_abs]
  simp only [Set.mem_Ioo, not_and_or, not_lt] at ha
  rcases ha with h | h
  · right
    have : (a - node n i) / halfWidth n i ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
    linarith
  · left
    rw [le_sub_iff_add_le, le_div_iff₀ hw]
    simp only [halfWidth]; linarith

/-- Between its vertices an arch has a height in `[0, 7/50]`. -/
theorem arch_mem {i : ℕ} {a : ℝ} (ha : a ∈ Icc (node n i) (node n (i + 1))) :
    arch n i a ∈ Icc 0 (7 / 50) := by
  have hw := halfWidth_mem n i
  have h0 := (halfWidth_pos n i).le
  have ht := tent_nonneg ((abs_arg_le_iff n i a).2 ha)
  refine ⟨mul_nonneg h0 ht, ?_⟩
  calc arch n i a ≤ 7 / 5 * (1 / 10) :=
        mul_le_mul hw.2 ((tent_le _).trans tent_zero_mem.2) ht (by norm_num)
    _ = _ := by norm_num

/-- Near its left end an arch is linear. -/
theorem arch_near_left {i : ℕ} {a : ℝ} (ha : a ≤ node n i + gap n / 25) :
    arch n i a = a - node n i := by
  have hw := halfWidth_pos n i
  have h1 : (a - node n i) / halfWidth n i ≤ 2 / 25 := by
    rw [div_le_iff₀ hw]; linarith [(halfWidth_mem n i).1]
  have hneg : (a - node n i) / halfWidth n i - 1 < 0 := by linarith
  rw [arch, tent_eq_one_sub (by rw [abs_of_neg hneg]; linarith), abs_of_neg hneg]
  field_simp; ring

/-- Near its right end an arch is linear. -/
theorem arch_near_right {i : ℕ} {a : ℝ} (ha : node n (i + 1) - gap n / 25 ≤ a) :
    arch n i a = node n (i + 1) - a := by
  have hw := halfWidth_pos n i
  have hb : node n i = node n (i + 1) - 2 * halfWidth n i := by simp only [halfWidth]; ring
  have h1 : 23 / 25 ≤ (a - node n i) / halfWidth n i - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hw, hb]; linarith [(halfWidth_mem n i).1]
  rw [arch, tent_eq_one_sub (by rwa [abs_of_pos (by linarith)]), abs_of_pos (by linarith), hb]
  field_simp; ring

/-- The height of the arches. -/
def rise (a : ℝ) : ℝ := ∑ i ∈ Finset.range (lastNode G n), max 0 (arch n i a)

/-- The height of the arches is continuous. -/
theorem continuous_rise : Continuous (rise G n) :=
  continuous_finsetSum _ fun i _ => continuous_const.max (contDiff_arch n i).continuous

/-- Between two vertices the height is that of their arch. -/
theorem rise_eq {i : ℕ} (hi : i < lastNode G n) {a : ℝ}
    (ha : a ∈ Icc (node n i) (node n (i + 1))) : rise G n a = arch n i a := by
  rw [rise, Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi), max_eq_right (arch_mem n ha).1]
  intro l _ hl
  refine max_eq_left (arch_nonpos n l fun h => ?_)
  rcases lt_or_gt_of_ne hl with h' | h'
  · linarith [ha.1, h.2, (strictMono_node n).monotone (show l + 1 ≤ i by omega)]
  · linarith [ha.2, h.1, (strictMono_node n).monotone (show i + 1 ≤ l by omega)]

/-- Beside the vertices the height is zero. -/
theorem rise_eq_zero {a : ℝ} (ha : a ≤ node n 0 ∨ node n (lastNode G n) ≤ a) :
    rise G n a = 0 := by
  refine Finset.sum_eq_zero fun i hi => max_eq_left (arch_nonpos n i fun h => ?_)
  rcases ha with ha | ha
  · linarith [h.1, (strictMono_node n).monotone (Nat.zero_le i)]
  · linarith [h.2,
      (strictMono_node n).monotone (show i + 1 ≤ lastNode G n from Finset.mem_range.1 hi)]

/-- Every abscissa between the first and the last vertex is over an arch. -/
theorem exists_mem_arch {a : ℝ} (ha : a ∈ Icc (node n 0) (node n (lastNode G n))) :
    ∃ i < lastNode G n, a ∈ Icc (node n i) (node n (i + 1)) := by
  classical
  by_cases he : a = node n (lastNode G n)
  · refine ⟨lastNode G n - 1, by simp only [lastNode]; omega, ?_⟩
    rw [he, show lastNode G n - 1 + 1 = lastNode G n by simp only [lastNode]; omega]
    exact ⟨(strictMono_node n).monotone (Nat.sub_le _ _), le_rfl⟩
  have h : ∃ i, a < node n i := ⟨_, lt_of_le_of_ne ha.2 he⟩
  have h0 : Nat.find h ≠ 0 := fun e => by
    have := Nat.find_spec h
    rw [e] at this
    linarith [ha.1]
  refine ⟨Nat.find h - 1, ?_, not_lt.1 (Nat.find_min h (by omega)), ?_⟩
  · have := Nat.find_min' h (lt_of_le_of_ne ha.2 he)
    omega
  · rw [show Nat.find h - 1 + 1 = Nat.find h by omega]
    exact (Nat.find_spec h).le

/-- The height of the arches is in `[0, 7/50]`. -/
theorem rise_mem (a : ℝ) : rise G n a ∈ Icc 0 (7 / 50) := by
  by_cases ha : a ∈ Icc (node n 0) (node n (lastNode G n))
  · obtain ⟨i, hi, hm⟩ := exists_mem_arch G n ha
    rw [rise_eq G n hi hm]
    exact arch_mem n hm
  · rw [rise_eq_zero G n]
    · norm_num
    simp only [Set.mem_Icc, not_and_or, not_le] at ha
    exact ha.imp le_of_lt le_of_lt

/-- The arches have height zero at the vertices. -/
theorem rise_node (i : ℕ) (hi : i ≤ lastNode G n) : rise G n (node n i) = 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · exact rise_eq_zero G n (Or.inl le_rfl)
  obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
  rw [rise_eq G n (show l < lastNode G n by omega)
    ⟨(strictMono_node n).monotone (Nat.le_succ l), le_rfl⟩,
    arch_near_right n (by linarith [gap_pos n]), sub_self]

/-- Over a hole the arches are one tent. -/
theorem rise_hole {j : ℕ} (hj : j < G) {x : ℝ} (hx : |x| ≤ 1) :
    rise G n (centre j + 7 / 5 * x) = 7 / 5 * tent x := by
  rw [abs_le] at hx
  have h2 : n + 2 + 2 * j + 1 = n + 3 + 2 * j := by omega
  rw [rise_eq G n (i := n + 2 + 2 * j) (by simp only [lastNode]; omega) ?_, arch, halfWidth, h2,
    node_holeLeft, node_holeRight]
  · ring_nf
  · rw [h2, node_holeLeft, node_holeRight]
    constructor <;> linarith [hx.1, hx.2]

/-- The dome over the hole `j`, before lowering to the line of the vertices. -/
def dome (j : ℕ) (a : ℝ) : ℝ := 35 * tent ((a - centre j) / (7 / 5))

/-- The domes are smooth. -/
theorem contDiff_dome (j : ℕ) : ContDiff ℝ ∞ (dome j) :=
  contDiff_const.mul (contDiff_tent.comp (by fun_prop))

/-- Beside its hole a dome is not positive. -/
theorem dome_nonpos {j : ℕ} {a : ℝ} (ha : 7 / 5 ≤ |a - centre j|) : dome j a ≤ 0 := by
  refine mul_nonpos_iff.2 (Or.inl ⟨by norm_num, tent_nonpos ?_⟩)
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 7 / 5 by norm_num), le_div_iff₀ (by norm_num)]
  linarith

/-- The domes have height at most `7/2`. -/
theorem dome_le (j : ℕ) (a : ℝ) : dome j a ≤ 7 / 2 := by
  have := tent_le ((a - centre j) / (7 / 5))
  have := tent_zero_mem.2
  simp only [dome]; linarith

/-- The flat top of a dome. -/
theorem le_dome {j : ℕ} {a : ℝ} (ha : |a - centre j| ≤ 63 / 50) : 14 / 5 ≤ dome j a := by
  rw [dome, tent_eq_zero (by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 7 / 5 by norm_num), div_le_iff₀ (by norm_num)]
    linarith)]
  linarith [tent_zero_mem.1]

/-- Near its ends a dome is linear. -/
theorem dome_near {j : ℕ} {a : ℝ} (ha : 161 / 125 ≤ |a - centre j|) :
    dome j a = 25 * (7 / 5 - |a - centre j|) := by
  have e : |(a - centre j) / (7 / 5)| = |a - centre j| / (7 / 5) := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 7 / 5 by norm_num)]
  rw [dome, tent_eq_one_sub (by rw [e, le_div_iff₀ (by norm_num)]; linarith), e]
  ring

end SkeinStructure.GraphBasis

end
