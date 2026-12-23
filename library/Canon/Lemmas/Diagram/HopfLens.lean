/-
The bigon between the two circles of the standard diagram of the Hopf link.
-/
import Canon.Lemmas.Diagram.HopfProjection
import Canon.Lemmas.Knot.Isotopy

/-!
# The bigon in the diagram of the Hopf link

The diagram `Diagram.hopfFlatPlane` consists of two round circles. The region inside of both circles
is a lens, bounded by an arc of each circle from one crossing to the other.

## Main results

* `Diagram.HopfProjection.lens_eq`: the lens is a region of the diagram.
* `Diagram.HopfProjection.frontier_lens`: it is bounded by an arc of each circle.
* `Diagram.HopfProjection.image_arc`: these arcs in terms of the parametrisation.
-/

open Grid.Diagram Metric Real Set

noncomputable section

namespace Diagram.HopfProjection

/-- The centre of a circle of the diagram of the Hopf link. -/
def mid (k : Fin 2) : EuclideanSpace ℝ (Fin 2) := !₂[centre k, centre k]

/-- The region between the two circles. -/
def lens : Set (EuclideanSpace ℝ (Fin 2)) := ball (mid 0) √2 ∩ ball (mid 1) √2

theorem dist_mid_sq (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    dist x (mid k) ^ 2 = (x 0 - centre k) ^ 2 + (x 1 - centre k) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [mid, Real.dist_eq, sq_abs]

theorem dist_mid_lt_iff {k : Fin 2} {x : EuclideanSpace ℝ (Fin 2)} :
    dist x (mid k) < √2 ↔ (x 0 - centre k) ^ 2 + (x 1 - centre k) ^ 2 < 2 := by
  rw [← dist_mid_sq, Real.lt_sqrt dist_nonneg]

theorem dist_mid_eq_iff {k : Fin 2} {x : EuclideanSpace ℝ (Fin 2)} :
    dist x (mid k) = √2 ↔ (x 0 - centre k) ^ 2 + (x 1 - centre k) ^ 2 = 2 := by
  rw [← dist_mid_sq, ← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt zero_le_two]

theorem hopfFlatPlane_apply_zero (k : Fin 2) (s : ℝ) :
    hopfFlatPlane k s 0 = centre k - cos s - sin s := by
  rw [hopfFlatPlane_apply]
  rfl

theorem hopfFlatPlane_apply_one (k : Fin 2) (s : ℝ) :
    hopfFlatPlane k s 1 = centre k + cos s - sin s := by
  rw [hopfFlatPlane_apply]
  rfl

/-- The two curves are round circles. -/
theorem range_hopfFlatPlane (k : Fin 2) : range (hopfFlatPlane k) = {x | dist x (mid k) = √2} := by
  ext x
  rw [mem_ofPred_eq, dist_mid_eq_iff]
  constructor
  · rintro ⟨s, rfl⟩
    rw [hopfFlatPlane_apply_zero, hopfFlatPlane_apply_one]
    linear_combination 2 * sin_sq_add_cos_sq s
  · intro h
    obtain ⟨s, hs, hs'⟩ := Knot.exists_cos_eq_sin_eq (x := (x 1 - x 0) / 2)
      (y := centre k - (x 0 + x 1) / 2) (by linear_combination h / 2)
    refine ⟨s, PiLp.ext fun a => ?_⟩
    fin_cases a
    · change hopfFlatPlane k s 0 = x 0
      rw [hopfFlatPlane_apply_zero, hs, hs']
      ring
    · change hopfFlatPlane k s 1 = x 1
      rw [hopfFlatPlane_apply_one, hs, hs']
      ring

theorem mem_lens : !₂[2, 2] ∈ lens :=
  ⟨dist_mid_lt_iff.2 (by norm_num [centre]), dist_mid_lt_iff.2 (by norm_num [centre])⟩

/-- The closed lens. -/
theorem closure_lens : closure lens = closedBall (mid 0) √2 ∩ closedBall (mid 1) √2 := by
  have h2 : √2 ≠ 0 := by positivity
  have h : interior (closedBall (mid 0) √2 ∩ closedBall (mid 1) √2) = lens := by
    rw [interior_inter, interior_closedBall _ h2, interior_closedBall _ h2, lens]
  have hne : lens.Nonempty := ⟨_, mem_lens⟩
  rw [← h] at hne ⊢
  rw [((convex_closedBall _ _).inter (convex_closedBall _ _)
    ).closure_interior_eq_closure_of_nonempty_interior hne,
    (isClosed_closedBall.inter isClosed_closedBall).closure_eq]

theorem isOpen_lens : IsOpen lens := isOpen_ball.inter isOpen_ball

/-- The boundary of the lens. -/
theorem frontier_lens : frontier lens =
    {x | dist x (mid 0) = √2 ∧ dist x (mid 1) ≤ √2} ∪
      {x | dist x (mid 1) = √2 ∧ dist x (mid 0) ≤ √2} := by
  rw [isOpen_lens.frontier_eq, closure_lens]
  ext x
  simp only [lens, Set.mem_sdiff, mem_inter_iff, mem_closedBall, mem_ball, mem_union, mem_ofPred_eq,
    not_and_or, not_lt]
  constructor
  · rintro ⟨⟨h0, h1⟩, h | h⟩
    exacts [.inl ⟨h0.antisymm h, h1⟩, .inr ⟨h1.antisymm h, h0⟩]
  · rintro (⟨h0, h1⟩ | ⟨h1, h0⟩)
    exacts [⟨⟨h0.le, h1⟩, .inl h0.ge⟩, ⟨⟨h0, h1.le⟩, .inr h1.ge⟩]

theorem mem_compl_iff_dist {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ (⋃ i, range (hopfFlatPlane i))ᶜ ↔ dist x (mid 0) ≠ √2 ∧ dist x (mid 1) ≠ √2 := by
  simp only [range_hopfFlatPlane, mem_compl_iff, mem_iUnion, mem_ofPred_eq, Fin.exists_fin_two,
    not_or]

theorem lens_subset : lens ⊆ (⋃ i, range (hopfFlatPlane i))ᶜ := fun _ hx =>
  mem_compl_iff_dist.2 ⟨(mem_ball.1 hx.1).ne, (mem_ball.1 hx.2).ne⟩

/-- The lens is a region of the diagram. -/
theorem lens_eq : lens = connectedComponentIn (⋃ i, range (hopfFlatPlane i))ᶜ !₂[2, 2] := by
  refine Subset.antisymm (((convex_ball _ _).inter (convex_ball _ _)
    ).isPreconnected.subset_connectedComponentIn mem_lens lens_subset) ?_
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_lens
    isClosed_closure.isOpen_compl (disjoint_compl_right_iff_subset.2 subset_closure)
    (fun x hx => ?_) ⟨_, mem_connectedComponentIn (lens_subset mem_lens), mem_lens⟩
  by_contra h
  rw [mem_union, not_or, mem_compl_iff, not_not] at h
  have h1 : x ∈ frontier lens := isOpen_lens.frontier_eq ▸ ⟨h.2, h.1⟩
  rw [frontier_lens] at h1
  have h2 := mem_compl_iff_dist.1 (connectedComponentIn_subset _ _ hx)
  exact h1.elim (fun h => h2.1 h.1) fun h => h2.2 h.1

/-- The middle of the arc of a circle between the two crossings, in the disc of the other circle. -/
def arcMid (k : Fin 2) : ℝ := if k = 0 then -(π / 2) else π / 2

/-- Half of the length of this arc, with a sign. -/
def arcHalf (k : Fin 2) : ℝ := if k = 0 then -(π / 3) else π / 3

theorem mem_uIcc_arc_iff {k : Fin 2} {s : ℝ} :
    s ∈ uIcc (arcMid k - arcHalf k) (arcMid k + arcHalf k) ↔ |s - arcMid k| ≤ π / 3 := by
  have h3 := pi_pos
  rw [abs_le]
  by_cases hk : k = 0
  · rw [arcHalf, if_pos hk, uIcc_of_ge (by linarith), mem_Icc]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  · rw [arcHalf, if_neg hk, uIcc_of_le (by linarith), mem_Icc]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

/-- The distance to the centre of the other circle. -/
theorem dist_other (k : Fin 2) (s : ℝ) :
    dist (hopfFlatPlane k s) (mid (1 - k)) ≤ √2 ↔ 1 / 2 ≤ cos (s - arcMid k) := by
  have h := sin_sq_add_cos_sq s
  rw [Real.le_sqrt dist_nonneg (by norm_num), dist_mid_sq, hopfFlatPlane_apply_zero,
    hopfFlatPlane_apply_one]
  fin_cases k
  · rw [show arcMid ⟨0, by omega⟩ = -(π / 2) from if_pos rfl, sub_neg_eq_add, cos_add_pi_div_two]
    simp only [centre]
    norm_num
    constructor <;> intro <;> nlinarith
  · rw [show arcMid ⟨1, by omega⟩ = π / 2 from if_neg (by decide), cos_sub_pi_div_two]
    simp only [centre]
    norm_num
    constructor <;> intro <;> nlinarith

theorem half_le_cos_iff {u : ℝ} (hu : |u| ≤ π) : 1 / 2 ≤ cos u ↔ |u| ≤ π / 3 := by
  rw [← cos_pi_div_three, ← cos_abs u]
  exact strictAntiOn_cos.le_iff_ge ⟨by positivity, by linarith [pi_pos]⟩ ⟨abs_nonneg u, hu⟩

/-- The part of a circle in the disc of the other is an arc. -/
theorem image_arc (k : Fin 2) :
    hopfFlatPlane k '' uIcc (arcMid k - arcHalf k) (arcMid k + arcHalf k) =
      {x | dist x (mid k) = √2 ∧ dist x (mid (1 - k)) ≤ √2} := by
  have h3 := pi_pos
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [mem_uIcc_arc_iff] at hs
    exact ⟨(range_hopfFlatPlane k).subset (mem_range_self s),
      (dist_other k s).2 ((half_le_cos_iff (by linarith)).2 hs)⟩
  · rintro ⟨h, h'⟩
    obtain ⟨s, rfl⟩ := (range_hopfFlatPlane k).superset h
    obtain ⟨t, ht, hst⟩ := (hopfFlatPlane.periodic k).exists_mem_Ico two_pi_pos s (arcMid k - π)
    rw [hst] at h' ⊢
    refine ⟨t, mem_uIcc_arc_iff.2 ((half_le_cos_iff ?_).1 ((dist_other k t).1 h')), rfl⟩
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]

/-- The two crossings of the diagram. -/
def vertex (ε : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[2 - ε * (√3 / 2), 2 + ε * (√3 / 2)]

theorem apply_eq_vertex {k : Fin 2} {s ε : ℝ} (hs : sin s = if k = 0 then -1 / 2 else 1 / 2)
    (hc : cos s = ε * (√3 / 2)) : hopfFlatPlane k s = vertex ε := by
  refine PiLp.ext fun a => ?_
  fin_cases a
  · refine (hopfFlatPlane_apply_zero k s).trans (?_ : _ = 2 - ε * (√3 / 2))
    rw [hs, hc, centre]
    split_ifs <;> ring
  · refine (hopfFlatPlane_apply_one k s).trans (?_ : _ = 2 + ε * (√3 / 2))
    rw [hs, hc, centre]
    split_ifs <;> ring

theorem apply_arc_left (k : Fin 2) : hopfFlatPlane k (arcMid k - arcHalf k) = vertex 1 := by
  by_cases hk : k = 0
  · have h : arcMid k - arcHalf k = -(π / 6) := by
      rw [arcMid, arcHalf, if_pos hk, if_pos hk]
      ring
    exact apply_eq_vertex (by rw [h, if_pos hk, sin_neg, sin_pi_div_six]; ring)
      (by rw [h, cos_neg, cos_pi_div_six]; ring)
  · have h : arcMid k - arcHalf k = π / 6 := by
      rw [arcMid, arcHalf, if_neg hk, if_neg hk]
      ring
    exact apply_eq_vertex (by rw [h, if_neg hk, sin_pi_div_six])
      (by rw [h, cos_pi_div_six]; ring)

theorem apply_arc_right (k : Fin 2) : hopfFlatPlane k (arcMid k + arcHalf k) = vertex (-1) := by
  by_cases hk : k = 0
  · have h : arcMid k + arcHalf k = -(π - π / 6) := by
      rw [arcMid, arcHalf, if_pos hk, if_pos hk]
      ring
    exact apply_eq_vertex (by rw [h, if_pos hk, sin_neg, sin_pi_sub, sin_pi_div_six]; ring)
      (by rw [h, cos_neg, cos_pi_sub, cos_pi_div_six]; ring)
  · have h : arcMid k + arcHalf k = π - π / 6 := by
      rw [arcMid, arcHalf, if_neg hk, if_neg hk]
      ring
    exact apply_eq_vertex (by rw [h, if_neg hk, sin_pi_sub, sin_pi_div_six])
      (by rw [h, cos_pi_sub, cos_pi_div_six]; ring)

theorem vertex_mem_crossings {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    vertex ε ∈ hopfFlatPlane.crossings := by
  have hne (s t : ℝ) : ¬ SameParam (0 : Fin 2) 1 s t := fun h => absurd h.1 (by decide)
  rcases hε with rfl | rfl
  · exact ⟨0, 1, _, _, apply_arc_left 0, apply_arc_left 1, hne _ _⟩
  · exact ⟨0, 1, _, _, apply_arc_right 0, apply_arc_right 1, hne _ _⟩

/-- The crossings lie on a line. -/
theorem add_eq_of_mem_crossings {x : EuclideanSpace ℝ (Fin 2)} (h : x ∈ hopfFlatPlane.crossings) :
    x 0 + x 1 = 4 := by
  obtain ⟨i, -, s, -, rfl, -⟩ := id h
  rw [hopfFlatPlane_apply_zero, hopfFlatPlane_apply_one, sin_eq_of_mem_crossings h, centre]
  split_ifs <;> ring

theorem vertex_ne : vertex 1 ≠ vertex (-1) := fun h => by
  have h1 : 2 - 1 * (√3 / 2) = 2 - -1 * (√3 / 2) :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
  linarith [sqrt_three_pos]

/-- The parameters of the first crossing. -/
theorem sin_cos_of_eq_vertex {k : Fin 2} {s : ℝ} (h : hopfFlatPlane k s = vertex 1) :
    sin s = centre k - 2 ∧ cos s = √3 / 2 := by
  have h0 : centre k - cos s - sin s = 2 - 1 * (√3 / 2) :=
    (hopfFlatPlane_apply_zero k s).symm.trans (congrArg (fun x => x 0) h)
  have h1 : centre k + cos s - sin s = 2 + 1 * (√3 / 2) :=
    (hopfFlatPlane_apply_one k s).symm.trans (congrArg (fun x => x 1) h)
  constructor <;> linarith

/-- The arcs pass through the crossings only at their ends. -/
theorem arc_mem_crossings_iff {k : Fin 2} {s : ℝ}
    (hs : s ∈ uIcc (arcMid k - arcHalf k) (arcMid k + arcHalf k)) :
    hopfFlatPlane k s ∈ hopfFlatPlane.crossings ↔
      s = arcMid k - arcHalf k ∨ s = arcMid k + arcHalf k := by
  constructor
  · intro h
    have h1 := sin_eq_of_mem_crossings h
    have h2 : cos (s - arcMid k) = 1 / 2 := by
      by_cases hk : k = 0
      · rw [arcMid, if_pos hk, sub_neg_eq_add, cos_add_pi_div_two, h1, if_pos hk]
        ring
      · rw [arcMid, if_neg hk, cos_sub_pi_div_two, h1, if_neg hk]
    rw [mem_uIcc_arc_iff] at hs
    have h3 : |s - arcMid k| = π / 3 := by
      refine injOn_cos ⟨abs_nonneg _, by linarith [pi_pos]⟩ ⟨by positivity, by linarith [pi_pos]⟩ ?_
      rw [cos_abs, h2, cos_pi_div_three]
    have h4 : |s - arcMid k| = |arcHalf k| := by
      have h5 : |π / 3| = π / 3 := abs_of_pos (by positivity)
      rw [h3, arcHalf]
      split_ifs
      · rw [abs_neg, h5]
      · rw [h5]
    rcases abs_eq_abs.1 h4 with h | h
    · exact .inr (by linarith)
    · exact .inl (by linarith)
  · rintro (rfl | rfl)
    · exact apply_arc_left k ▸ vertex_mem_crossings (.inl rfl)
    · exact apply_arc_right k ▸ vertex_mem_crossings (.inr rfl)

/-- The two arcs are different. -/
theorem image_arc_ne : hopfFlatPlane 0 '' uIcc (arcMid 0 - arcHalf 0) (arcMid 0 + arcHalf 0) ≠
    hopfFlatPlane 1 '' uIcc (arcMid 1 - arcHalf 1) (arcMid 1 + arcHalf 1) := by
  intro h
  rw [image_arc, image_arc] at h
  have h1 : dist (mid 1) (mid 0) = √2 := dist_mid_eq_iff.2 (by simp [mid, centre]; norm_num)
  have h2 := (h.subset ⟨h1, (dist_self _).trans_le (Real.sqrt_nonneg 2)⟩).1
  rw [dist_self] at h2
  exact absurd h2 (by positivity)

/-- A point over the segment through the first crossing in the direction of `u`. -/
theorem sq_add_sq_vertex (k : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) (a : ℝ) :
    ((vertex 1 + a • u) 0 - centre k) ^ 2 + ((vertex 1 + a • u) 1 - centre k) ^ 2 =
      2 * (2 - centre k) ^ 2 + 3 / 2 +
        2 * a * ((2 - centre k) * (u 0 + u 1) + √3 / 2 * (u 1 - u 0)) +
        a ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := by
  change (2 - 1 * (√3 / 2) + a * u 0 - centre k) ^ 2 +
    (2 + 1 * (√3 / 2) + a * u 1 - centre k) ^ 2 = _
  linear_combination (1 / 2) * sqrt_three_sq

end Diagram.HopfProjection
