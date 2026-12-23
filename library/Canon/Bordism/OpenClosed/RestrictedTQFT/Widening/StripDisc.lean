/-
An embedding of the closed disc in the strip.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory.Widening.Disc

/-!
# The half-strip in the strip

The disc is embedded in `ℝ × [0, 1]` with the arc between the angles `0` and `1` onto
`[3 / 4, 5 / 4] × {0}`, the arc between `2` and `3` onto `[3 / 4, 5 / 4] × {1}`, and nothing else
on the two edges.  In coordinates along and across the axis of symmetry of the two arcs the
first is scaled affinely and the second by a factor that depends on the first.
-/

open Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedHalfStrip

/-- The coordinate along the axis of symmetry of the two intervals of the strip. -/
def axisCoord (p : ClosedBall 2) : ℝ := p.val 0 * Real.cos (3 / 2) + p.val 1 * Real.sin (3 / 2)

/-- The coordinate across this axis. -/
def crossCoord (p : ClosedBall 2) : ℝ := -p.val 0 * Real.sin (3 / 2) + p.val 1 * Real.cos (3 / 2)

/-- The half-width of the disc. -/
def halfWidth (u : ℝ) : ℝ := Real.sqrt (1 - u ^ 2)

/-- The left ends of the two intervals on the axis. -/
def leftEnd : ℝ := Real.cos (3 / 2)

/-- The right ends of the two intervals on the axis. -/
def rightEnd : ℝ := Real.cos (1 / 2)

theorem leftEnd_pos : 0 < leftEnd := by
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> linarith [Real.pi_gt_three]

theorem leftEnd_lt_rightEnd : leftEnd < rightEnd :=
  Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_three]) (by norm_num)

theorem rightEnd_lt_one : rightEnd < 1 := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 1 / 2) le_rfl
    (by linarith [Real.pi_gt_three]) (by norm_num)
  rwa [Real.cos_zero] at h

theorem halfWidth_rightEnd_pos : 0 < halfWidth rightEnd :=
  Real.sqrt_pos.2 (by nlinarith [rightEnd_lt_one, leftEnd_pos, leftEnd_lt_rightEnd])

theorem halfWidth_rightEnd_le {u : ℝ} (hu : u ∈ Icc leftEnd rightEnd) :
    halfWidth rightEnd ≤ halfWidth u :=
  Real.sqrt_le_sqrt (by nlinarith [hu.1, hu.2, leftEnd_pos])

/-- The factor by which the coordinate across the axis is scaled. -/
def stretch (u : ℝ) : ℝ :=
  1 / (2 * max (halfWidth u) (halfWidth rightEnd / 2) *
    (1 + max (max (leftEnd - u) (u - rightEnd)) 0))

theorem stretch_pos (u : ℝ) : 0 < stretch u := by
  have h : 0 < max (halfWidth u) (halfWidth rightEnd / 2) :=
    lt_max_of_lt_right (by linarith [halfWidth_rightEnd_pos])
  have := le_max_right (max (leftEnd - u) (u - rightEnd)) 0
  rw [stretch]
  positivity

theorem stretch_of_mem {u : ℝ} (hu : u ∈ Icc leftEnd rightEnd) :
    halfWidth u * stretch u = 1 / 2 := by
  have h := halfWidth_rightEnd_le hu
  have hp : 0 < halfWidth u := lt_of_lt_of_le halfWidth_rightEnd_pos h
  rw [stretch, max_eq_left (by linarith [halfWidth_rightEnd_pos]),
    max_eq_right (max_le (by linarith [hu.1]) (by linarith [hu.2]))]
  field_simp
  ring

theorem halfWidth_mul_stretch_le (u : ℝ) :
    halfWidth u * stretch u ≤ 1 / 2 ∧
      (halfWidth u * stretch u = 1 / 2 → u ∈ Icc leftEnd rightEnd) := by
  have hw : 0 ≤ halfWidth u := Real.sqrt_nonneg _
  have hm : halfWidth u ≤ max (halfWidth u) (halfWidth rightEnd / 2) := le_max_left _ _
  have hp : 0 < max (halfWidth u) (halfWidth rightEnd / 2) :=
    lt_max_of_lt_right (by linarith [halfWidth_rightEnd_pos])
  set M := max (halfWidth u) (halfWidth rightEnd / 2)
  set D := max (max (leftEnd - u) (u - rightEnd)) 0 with hD
  have hD0 : 0 ≤ D := le_max_right _ _
  have e : halfWidth u * stretch u = halfWidth u / (2 * M * (1 + D)) := by
    rw [stretch, mul_one_div]
  rw [e]
  refine ⟨(div_le_iff₀ (by positivity)).2 (by nlinarith), fun h => ?_⟩
  rw [div_eq_iff (by positivity)] at h
  have hDz : D = 0 := by nlinarith
  have h1 : max (leftEnd - u) (u - rightEnd) ≤ 0 := (le_max_left _ 0).trans (hDz ▸ hD.symm).le
  constructor
  · linarith [le_max_left (leftEnd - u) (u - rightEnd)]
  · linarith [le_max_right (leftEnd - u) (u - rightEnd)]

/-- The embedding of the half-strip in the strip. -/
def stripEmbedding (p : ClosedBall 2) : ℝ × ℝ :=
  (3 / 4 + (axisCoord p - leftEnd) / (2 * (rightEnd - leftEnd)),
    1 / 2 + crossCoord p * stretch (axisCoord p))

theorem sq_axisCoord_add_sq (p : ClosedBall 2) :
    axisCoord p ^ 2 + crossCoord p ^ 2 = p.val 0 ^ 2 + p.val 1 ^ 2 := by
  have := Real.sin_sq_add_cos_sq (3 / 2 : ℝ)
  unfold axisCoord crossCoord
  linear_combination (p.val 0 ^ 2 + p.val 1 ^ 2) * this

theorem sq_sum_le_one (p : ClosedBall 2) : p.val 0 ^ 2 + p.val 1 ^ 2 ≤ 1 := by
  have h := ClosedBall.norm_val_le p
  have h2 : ‖p.val‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg p.val]
  rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs] at h2

theorem abs_crossCoord_le (p : ClosedBall 2) : |crossCoord p| ≤ halfWidth (axisCoord p) := by
  refine Real.abs_le_sqrt ?_
  nlinarith [sq_axisCoord_add_sq p, sq_sum_le_one p]

theorem eq_of_coords_eq {p q : ClosedBall 2} (hu : axisCoord p = axisCoord q)
    (hv : crossCoord p = crossCoord q) : p = q := by
  have := Real.sin_sq_add_cos_sq (3 / 2 : ℝ)
  unfold axisCoord at hu
  unfold crossCoord at hv
  refine ClosedBall.ext ?_
  ext i
  fin_cases i
  · change p.val 0 = q.val 0
    linear_combination Real.cos (3 / 2) * hu - Real.sin (3 / 2) * hv - (p.val 0 - q.val 0) * this
  · change p.val 1 = q.val 1
    linear_combination Real.sin (3 / 2) * hu + Real.cos (3 / 2) * hv - (p.val 1 - q.val 1) * this

theorem axisCoord_discPt (t : ℝ) : axisCoord (discPt t) = Real.cos (t - 3 / 2) := by
  rw [axisCoord, discPt_val_zero, discPt_val_one, Real.cos_sub]

theorem crossCoord_discPt (t : ℝ) : crossCoord (discPt t) = Real.sin (t - 3 / 2) := by
  rw [crossCoord, discPt_val_zero, discPt_val_one, Real.sin_sub]
  ring

theorem isEmbedding_stripEmbedding : Topology.IsEmbedding stripEmbedding := by
  have hc0 : Continuous fun p : ClosedBall 2 => p.val 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
  have hc1 : Continuous fun p : ClosedBall 2 => p.val 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
  have hu : Continuous axisCoord := by unfold axisCoord; fun_prop
  have hv : Continuous crossCoord := by unfold crossCoord; fun_prop
  have hs : Continuous stretch := by
    unfold stretch
    refine continuous_const.div₀ (by unfold halfWidth; fun_prop) fun u => ?_
    have h : 0 < max (halfWidth u) (halfWidth rightEnd / 2) :=
      lt_max_of_lt_right (by linarith [halfWidth_rightEnd_pos])
    have := le_max_right (max (leftEnd - u) (u - rightEnd)) 0
    positivity
  refine (Continuous.isClosedEmbedding ?_ fun p q h => ?_).isEmbedding
  · exact ((continuous_const.add ((hu.sub continuous_const).div_const _))).prodMk
      (continuous_const.add (hv.mul (hs.comp hu)))
  · simp only [stripEmbedding, Prod.mk.injEq, add_right_inj] at h
    have hu' : axisCoord p = axisCoord q := by
      have hne : (2 * (rightEnd - leftEnd)) ≠ 0 := by linarith [leftEnd_lt_rightEnd]
      have := (div_left_inj' hne).1 h.1
      linarith
    have hv' := h.2
    rw [hu'] at hv'
    exact eq_of_coords_eq hu' (mul_right_cancel₀ (stretch_pos _).ne' hv')

/-- The point with the coordinate `u` on the lower interval has the angle `3 / 2 - arccos u`,
the one on the upper interval the angle `3 / 2 + arccos u`. -/
theorem arccos_mem {u : ℝ} (hu : u ∈ Icc leftEnd rightEnd) :
    Real.arccos u ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
  have hpi := Real.pi_gt_three
  constructor
  · rw [← Real.arccos_cos (x := 1 / 2) (by norm_num) (by linarith)]
    exact Real.arccos_le_arccos hu.2
  · rw [← Real.arccos_cos (x := 3 / 2) (by norm_num) (by linarith)]
    exact Real.arccos_le_arccos hu.1

theorem coords_lower {u : ℝ} (hu : u ∈ Icc leftEnd rightEnd) :
    axisCoord (discPt (3 / 2 - Real.arccos u)) = u ∧
      crossCoord (discPt (3 / 2 - Real.arccos u)) = -halfWidth u := by
  have h1 : -1 ≤ u := by linarith [hu.1, leftEnd_pos]
  have h2 : u ≤ 1 := by linarith [hu.2, rightEnd_lt_one]
  rw [axisCoord_discPt, crossCoord_discPt,
    show 3 / 2 - Real.arccos u - 3 / 2 = -Real.arccos u by ring, Real.cos_neg, Real.sin_neg,
    Real.cos_arccos h1 h2, Real.sin_arccos]
  exact ⟨rfl, rfl⟩

theorem coords_upper {u : ℝ} (hu : u ∈ Icc leftEnd rightEnd) :
    axisCoord (discPt (3 / 2 + Real.arccos u)) = u ∧
      crossCoord (discPt (3 / 2 + Real.arccos u)) = halfWidth u := by
  have h1 : -1 ≤ u := by linarith [hu.1, leftEnd_pos]
  have h2 : u ≤ 1 := by linarith [hu.2, rightEnd_lt_one]
  rw [axisCoord_discPt, crossCoord_discPt,
    show 3 / 2 + Real.arccos u - 3 / 2 = Real.arccos u by ring,
    Real.cos_arccos h1 h2, Real.sin_arccos]
  exact ⟨rfl, rfl⟩

theorem edge_coords_lower {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    axisCoord (discPt t) ∈ Icc leftEnd rightEnd ∧
      crossCoord (discPt t) = -halfWidth (axisCoord (discPt t)) := by
  have hpi := Real.pi_gt_three
  have e : t - 3 / 2 = -(3 / 2 - t) := by ring
  rw [axisCoord_discPt, crossCoord_discPt, e, Real.cos_neg, Real.sin_neg, halfWidth,
    ← Real.sin_eq_sqrt_one_sub_cos_sq (by linarith [ht.2]) (by linarith [ht.1])]
  exact ⟨⟨Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith)
    (by linarith [ht.1]),
    Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [ht.1]) (by linarith [ht.2])⟩,
    rfl⟩

theorem edge_coords_upper {t : ℝ} (ht : t ∈ Icc (2 : ℝ) 3) :
    axisCoord (discPt t) ∈ Icc leftEnd rightEnd ∧
      crossCoord (discPt t) = halfWidth (axisCoord (discPt t)) := by
  have hpi := Real.pi_gt_three
  rw [axisCoord_discPt, crossCoord_discPt, halfWidth,
    ← Real.sin_eq_sqrt_one_sub_cos_sq (by linarith [ht.1]) (by linarith [ht.2])]
  exact ⟨⟨Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith)
    (by linarith [ht.2]),
    Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [ht.2]) (by linarith [ht.1])⟩,
    rfl⟩

/-- The image of a point whose coordinate along the axis lies on an interval. -/
theorem stripEmbedding_of_mem {p : ClosedBall 2} (hu : axisCoord p ∈ Icc leftEnd rightEnd) :
    (stripEmbedding p).1 ∈ Icc (3 / 4 : ℝ) (5 / 4) ∧
      (crossCoord p = -halfWidth (axisCoord p) → (stripEmbedding p).2 = 0) ∧
      (crossCoord p = halfWidth (axisCoord p) → (stripEmbedding p).2 = 1) := by
  have h := stretch_of_mem hu
  have hd : 0 < 2 * (rightEnd - leftEnd) := by linarith [leftEnd_lt_rightEnd]
  refine ⟨⟨?_, ?_⟩, fun e => ?_, fun e => ?_⟩
  · have := div_nonneg (sub_nonneg.2 hu.1) hd.le
    simp only [stripEmbedding]
    linarith
  · have : (axisCoord p - leftEnd) / (2 * (rightEnd - leftEnd)) ≤ 1 / 2 :=
      (div_le_iff₀ hd).2 (by linarith [hu.2])
    simp only [stripEmbedding]
    linarith
  · simp only [stripEmbedding, e, neg_mul, h]
    ring
  · simp only [stripEmbedding, e, h]
    ring

theorem surjOn_edge (b : Bool) {s : ℝ} (hs : s ∈ Icc (3 / 4 : ℝ) (5 / 4)) :
    ∃ t, (if b then t ∈ Icc (0 : ℝ) 1 else t ∈ Icc (2 : ℝ) 3) ∧
      stripEmbedding (discPt t) = (s, if b then 0 else 1) := by
  have hd : 0 < rightEnd - leftEnd := sub_pos.2 leftEnd_lt_rightEnd
  set u := leftEnd + (s - 3 / 4) * (2 * (rightEnd - leftEnd)) with hu'
  have hu : u ∈ Icc leftEnd rightEnd := ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have ha := arccos_mem hu
  have hfst : 3 / 4 + (u - leftEnd) / (2 * (rightEnd - leftEnd)) = s := by
    rw [hu']
    field_simp
    ring
  cases b
  · refine ⟨3 / 2 + Real.arccos u, ⟨by linarith [ha.1], by linarith [ha.2]⟩, ?_⟩
    obtain ⟨e1, e2⟩ := coords_upper hu
    simp only [stripEmbedding, e1, e2, stretch_of_mem hu, hfst]
    norm_num
  · refine ⟨3 / 2 - Real.arccos u, ⟨by linarith [ha.2], by linarith [ha.1]⟩, ?_⟩
    obtain ⟨e1, e2⟩ := coords_lower hu
    simp only [stripEmbedding, e1, e2, neg_mul, stretch_of_mem hu, hfst]
    norm_num

theorem stripEmbedding_ends :
    stripEmbedding (discPt 0) = (3 / 4, 0) ∧ stripEmbedding (discPt 1) = (5 / 4, 0) ∧
      stripEmbedding (discPt 3) = (3 / 4, 1) ∧ stripEmbedding (discPt 2) = (5 / 4, 1) := by
  have hd : (2 * (rightEnd - leftEnd)) ≠ 0 := by linarith [leftEnd_lt_rightEnd]
  have hlr := leftEnd_lt_rightEnd.le
  have e : ∀ t, axisCoord (discPt t) = Real.cos (t - 3 / 2) := axisCoord_discPt
  have l0 : axisCoord (discPt 0) = leftEnd := by
    rw [e, show (0 : ℝ) - 3 / 2 = -(3 / 2) by ring, Real.cos_neg, leftEnd]
  have l1 : axisCoord (discPt 1) = rightEnd := by
    rw [e, show (1 : ℝ) - 3 / 2 = -(1 / 2) by ring, Real.cos_neg, rightEnd]
  have l3 : axisCoord (discPt 3) = leftEnd := by
    rw [e, show (3 : ℝ) - 3 / 2 = 3 / 2 by ring, leftEnd]
  have l2 : axisCoord (discPt 2) = rightEnd := by
    rw [e, show (2 : ℝ) - 3 / 2 = 1 / 2 by ring, rightEnd]
  have fst : ∀ p, axisCoord p = leftEnd ∨ axisCoord p = rightEnd →
      (stripEmbedding p).1 = if axisCoord p = leftEnd then 3 / 4 else 5 / 4 := by
    rintro p (h | h)
    · simp [stripEmbedding, h]
    · rw [if_neg (h ▸ leftEnd_lt_rightEnd.ne'), stripEmbedding]
      change 3 / 4 + (axisCoord p - leftEnd) / (2 * (rightEnd - leftEnd)) = 5 / 4
      have hne : rightEnd - leftEnd ≠ 0 := sub_ne_zero.2 leftEnd_lt_rightEnd.ne'
      rw [h, show (rightEnd - leftEnd) / (2 * (rightEnd - leftEnd)) = 1 / 2 by field_simp]
      norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Prod.ext ?_ ?_
  · rw [fst _ (Or.inl l0), if_pos l0]
  · exact (stripEmbedding_of_mem (edge_coords_lower (left_mem_Icc.2 zero_le_one)).1).2.1
      (edge_coords_lower (left_mem_Icc.2 zero_le_one)).2
  · rw [fst _ (Or.inr l1), if_neg (l1 ▸ leftEnd_lt_rightEnd.ne')]
  · exact (stripEmbedding_of_mem (edge_coords_lower (right_mem_Icc.2 zero_le_one)).1).2.1
      (edge_coords_lower (right_mem_Icc.2 zero_le_one)).2
  · rw [fst _ (Or.inl l3), if_pos l3]
  · exact (stripEmbedding_of_mem (edge_coords_upper (right_mem_Icc.2 (by norm_num))).1).2.2
      (edge_coords_upper (right_mem_Icc.2 (by norm_num))).2
  · rw [fst _ (Or.inr l2), if_neg (l2 ▸ leftEnd_lt_rightEnd.ne')]
  · exact (stripEmbedding_of_mem (edge_coords_upper (left_mem_Icc.2 (by norm_num))).1).2.2
      (edge_coords_upper (left_mem_Icc.2 (by norm_num))).2

theorem stripEmbedding_snd_mem (p : ClosedBall 2) :
    (stripEmbedding p).2 ∈ Icc (0 : ℝ) 1 ∧
      ((stripEmbedding p).2 = 0 → p ∈ discEdge 0 1) ∧
      ((stripEmbedding p).2 = 1 → p ∈ discEdge 2 3) := by
  have hs := stretch_pos (axisCoord p)
  have hb := abs_le.1 (abs_crossCoord_le p)
  obtain ⟨hle, heq⟩ := halfWidth_mul_stretch_le (axisCoord p)
  have h1 : crossCoord p * stretch (axisCoord p) ≤
      halfWidth (axisCoord p) * stretch (axisCoord p) := mul_le_mul_of_nonneg_right hb.2 hs.le
  have h2 : -(halfWidth (axisCoord p) * stretch (axisCoord p)) ≤
      crossCoord p * stretch (axisCoord p) := by
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right hb.1 hs.le
  refine ⟨⟨?_, ?_⟩, fun h => ?_, fun h => ?_⟩
  · simp only [stripEmbedding]
    linarith
  · simp only [stripEmbedding]
    linarith
  · simp only [stripEmbedding] at h
    have hu := heq (by linarith)
    have hv : crossCoord p = -halfWidth (axisCoord p) :=
      mul_right_cancel₀ hs.ne' (by rw [neg_mul]; linarith)
    obtain ⟨e1, e2⟩ := coords_lower hu
    have ha := arccos_mem hu
    rw [eq_of_coords_eq (q := discPt (3 / 2 - Real.arccos (axisCoord p))) e1.symm
      (hv.trans e2.symm)]
    exact mem_image_of_mem _ ⟨by linarith [ha.2], by linarith [ha.1]⟩
  · simp only [stripEmbedding] at h
    have hu := heq (by linarith)
    have hv : crossCoord p = halfWidth (axisCoord p) := mul_right_cancel₀ hs.ne' (by linarith)
    obtain ⟨e1, e2⟩ := coords_upper hu
    have ha := arccos_mem hu
    rw [eq_of_coords_eq (q := discPt (3 / 2 + Real.arccos (axisCoord p))) e1.symm
      (hv.trans e2.symm)]
    exact mem_image_of_mem _ ⟨by linarith [ha.1], by linarith [ha.2]⟩

theorem image_edges :
    stripEmbedding '' discEdge 0 1 = Icc (3 / 4 : ℝ) (5 / 4) ×ˢ {(0 : ℝ)} ∧
      stripEmbedding '' discEdge 2 3 = Icc (3 / 4 : ℝ) (5 / 4) ×ˢ {(1 : ℝ)} := by
  constructor
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      obtain ⟨hu, hv⟩ := edge_coords_lower ht
      exact ⟨(stripEmbedding_of_mem hu).1, (stripEmbedding_of_mem hu).2.1 hv⟩
    · rintro ⟨s, y⟩ ⟨hs, rfl⟩
      obtain ⟨t, ht, e⟩ := surjOn_edge true hs
      exact ⟨discPt t, mem_image_of_mem _ ht, e⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      obtain ⟨hu, hv⟩ := edge_coords_upper ht
      exact ⟨(stripEmbedding_of_mem hu).1, (stripEmbedding_of_mem hu).2.2 hv⟩
    · rintro ⟨s, y⟩ ⟨hs, rfl⟩
      obtain ⟨t, ht, e⟩ := surjOn_edge false hs
      exact ⟨discPt t, mem_image_of_mem _ ht, e⟩

end OpenClosedHalfStrip

end
