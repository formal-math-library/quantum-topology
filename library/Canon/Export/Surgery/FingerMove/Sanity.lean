/-
Tests of finger moves.
-/
import Canon.Export.Surgery.FingerMove
import Canon.Lemmas.Export.Surgery.FingerMove
import Canon.Lemmas.Export.Surgery.HalfPlaneChart
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Tests for `Export.IsFingerChart` and `Export.IsFingerMove`

The example: in the plane the circle of radius `1` is pushed, inside the half plane `x > 0`, across
the circle of radius `2`.

* the half plane with its polar chart is an admissible chart avoiding the origin; it is none with
  the families exchanged, with a further circle of the moved family in it, with the orientation
  reversed, with a marked point inside, or shrunk;
* the circle of radius `1` with a bump is the result of the move, and is again a closed curve
  without double points; a further circle to the left is kept; the unmoved circles, circles changed
  outside the chart or in another index, and circles obtained from one that is not the line of the
  chart are no results of a move;
* the segment between the two lines is an arc from the moved circle to the crossed family which
  meets neither in between;
* a move is realised by an isotopy of the moved circle, through embedded circles, off the marked
  points and fixed outside the chart;
* a move creates exactly two crossings in its chart, where there was none, keeps the family
  crossed, and changes nothing outside the chart;
* the profile vanishes far out, is nowhere negative and exceeds `1` exactly on `(-1, 1)`.
-/


namespace Export.FingerMoveTests

open Set Filter Topology Manifold3
open scoped Manifold ContDiff
open Export.PlaneModel

/-- Value: the profile vanishes where the square of the abscissa is at least `49/25`. -/
theorem fingerHeight_eq_zero {x : ℝ} (hx : 49 / 25 ≤ x ^ 2) : fingerHeight x = 0 :=
  Export.fingerHeight_eq_zero hx

/-- The profile is nowhere negative. -/
theorem fingerHeight_nonneg (x : ℝ) : 0 ≤ fingerHeight x :=
  Export.fingerHeight_nonneg x

/-- The finger reaches beyond the line `y = 1` exactly over `(-1, 1)`. -/
theorem one_lt_fingerHeight_iff (x : ℝ) : 1 < fingerHeight x ↔ |x| < 1 := by
  have hs : |x| < 1 ↔ x ^ 2 < 1 := by rw [← sq_abs x, sq_lt_one_iff₀ (abs_nonneg x)]
  rw [hs]
  constructor
  · intro h
    by_contra hx
    rcases le_or_gt (2 - x ^ 2) 0 with h2 | h2
    · exact (mul_nonpos_of_nonpos_of_nonneg h2
        (Real.smoothTransition.nonneg _)).not_gt (zero_lt_one.trans h)
    · exact h.not_ge ((mul_le_of_le_one_right h2.le (Real.smoothTransition.le_one _)).trans
        (by linarith [not_lt.1 hx]))
  · intro h
    rw [fingerHeight, Real.smoothTransition.one_of_one_le
      ((one_le_div (by norm_num)).2 (by linarith)), mul_one]
    linarith

/-- The finger meets the line `y = 1` exactly over `1` and `-1`. -/
theorem fingerHeight_eq_one_iff (x : ℝ) : fingerHeight x = 1 ↔ x = 1 ∨ x = -1 := by
  rw [← sq_eq_one_iff]
  constructor
  · intro h
    rcases lt_trichotomy (x ^ 2) 1 with hx | hx | hx
    · rw [fingerHeight, Real.smoothTransition.one_of_one_le
        ((one_le_div (by norm_num)).2 (by linarith)), mul_one] at h
      linarith
    · exact hx
    · rcases le_or_gt (2 - x ^ 2) 0 with h2 | h2
      · exact absurd (mul_nonpos_of_nonpos_of_nonneg h2 (Real.smoothTransition.nonneg
          ((49 / 25 - x ^ 2) / (13 / 25)))) (by rw [← fingerHeight, h]; norm_num)
      · have := mul_le_of_le_one_right h2.le (Real.smoothTransition.le_one
          ((49 / 25 - x ^ 2) / (13 / 25)))
        rw [← fingerHeight, h] at this
        linarith
  · intro h
    rw [fingerHeight, Real.smoothTransition.one_of_one_le
      ((one_le_div (by norm_num)).2 (by linarith)), mul_one, h]
    norm_num

/-- Positive example: the right half plane, with minus the slope and the logarithm to base `2` of
the radius, is a chart for a move of the circle of radius `1` across that of radius `2`. -/
theorem isFingerChart_halfPlane :
    IsFingerChart (Manifold.Orientation.euclidean 2) (fun _ : Fin 1 => planeCircle 2)
      (fun _ : Fin 1 => planeCircle 1) {(0 : EuclideanSpace ℝ (Fin 2))} 0 halfPlaneChart where
  mem_maximalAtlas := halfPlaneChart_mem_maximalAtlas
  preservesAt _ hx := halfPlaneChart_preservesAt hx
  target_eq := rfl
  disjoint := disjoint_singleton_right.2 fun h => lt_irrefl (0 : ℝ) h
  mem_alpha_iff x hx := by
    rw [circleSet_const, mem_range_planeCircle_iff two_pos, halfPlaneChart_one_eq_iff hx, one_mul,
      Real.exp_log two_pos]
  mem_beta_iff x hx i := by
    rw [mem_range_planeCircle_iff one_pos, halfPlaneChart_one_eq_iff hx, zero_mul, Real.exp_zero]
    simp [Subsingleton.elim i 0]

/-- Non-example: the move pushes `β` across `α`, so with the two circles exchanged this is no
chart for a move. -/
theorem not_isFingerChart_swap :
    ¬ IsFingerChart (Manifold.Orientation.euclidean 2) (fun _ : Fin 1 => planeCircle 1)
      (fun _ : Fin 1 => planeCircle 2) {(0 : EuclideanSpace ℝ (Fin 2))} 0 halfPlaneChart := fun h => by
  have hp : (0 : ℝ) < planeCircle 1 1 0 := by simp [planeCircle_zero_apply]
  have h1 := (h.mem_alpha_iff _ hp).1 (mem_iUnion.2 ⟨0, 1, rfl⟩)
  rw [halfPlaneChart_one_eq_iff hp, sq_planeCircle, one_mul, Real.exp_log two_pos] at h1
  norm_num at h1

/-- Non-example: with the orientation of the plane reversed the chart is negative. -/
theorem not_isFingerChart_neg :
    ¬ IsFingerChart (-Manifold.Orientation.euclidean 2) (fun _ : Fin 1 => planeCircle 2)
      (fun _ : Fin 1 => planeCircle 1) {(0 : EuclideanSpace ℝ (Fin 2))} 0 halfPlaneChart := fun h => by
  have hp : planeCircle 1 1 ∈ halfPlaneChart.source := by
    rw [mem_source_iff, planeCircle_zero_apply]
    simp
  exact (h.preservesAt _ hp).not_neg
    (Manifold.Orientation.preservesAt_neg_neg_iff.2 (halfPlaneChart_preservesAt hp))

/-- Non-example: the chart must be smooth; the polar chart followed by `(x, y) ↦ (x + x |x|, y)`
is none for the move. -/
theorem not_isFingerChart_bent :
    ¬ IsFingerChart (Manifold.Orientation.euclidean 2) (fun _ : Fin 1 => planeCircle 2)
      (fun _ : Fin 1 => planeCircle 1) {(0 : EuclideanSpace ℝ (Fin 2))} 0 bentChart := fun h =>
  bentChart_notMem_maximalAtlas h.mem_maximalAtlas

/-- Non-example: the move must avoid the marked points. -/
theorem not_isFingerChart_marked :
    ¬ IsFingerChart (Manifold.Orientation.euclidean 2) (fun _ : Fin 1 => planeCircle 2)
      (fun _ : Fin 1 => planeCircle 1) {(0 : EuclideanSpace ℝ (Fin 2)), planeCircle 1 1} 0 halfPlaneChart := fun h =>
  disjoint_left.1 h.disjoint (show planeCircle 1 1 ∈ halfPlaneChart.source by
    rw [mem_source_iff, planeCircle_zero_apply]; simp) (Or.inr rfl)

/-- Non-example: the chart must fill the plane, so no part of it is a chart for the move. -/
theorem not_isFingerChart_restr :
    ¬ IsFingerChart (Manifold.Orientation.euclidean 2) (fun _ : Fin 1 => planeCircle 2)
      (fun _ : Fin 1 => planeCircle 1) {(0 : EuclideanSpace ℝ (Fin 2))} 0
      (halfPlaneChart.restrOpen {p : EuclideanSpace ℝ (Fin 2) | 0 < p 1}
        (isOpen_lt continuous_const
          (continuous_apply 1 |>.comp (PiLp.continuous_ofLp 2 _)))) := fun h => by
  have hm : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (halfPlaneChart.restrOpen {p : EuclideanSpace ℝ (Fin 2) | 0 < p 1}
      (isOpen_lt continuous_const
        (continuous_apply 1 |>.comp (PiLp.continuous_ofLp 2 _)))).target := h.target_eq ▸ mem_univ _
  have := hm.2
  simp [halfPlaneChart] at this

/-- Non-example: a further circle of the moved family must not enter the chart. -/
theorem not_isFingerChart_second :
    ¬ IsFingerChart (Manifold.Orientation.euclidean 2) (fun _ : Fin 1 => planeCircle 2)
      ![planeCircle 1, planeCircle 4] {(0 : EuclideanSpace ℝ (Fin 2))} 0 halfPlaneChart := fun h => by
  have hp : (0 : ℝ) < planeCircle 4 1 0 := by simp [planeCircle_zero_apply]
  exact absurd ((h.mem_beta_iff _ hp 1).1 ⟨1, rfl⟩).1 (by decide)

/-- Positive example: in this chart the circle of radius `1` with the bump is the result of the
move. -/
theorem isFingerMove_halfPlane :
    IsFingerMove (Manifold.Orientation.euclidean 2) (fun _ : Fin 1 => planeCircle 2)
      (fun _ : Fin 1 => planeCircle 1) {(0 : EuclideanSpace ℝ (Fin 2))} 0 halfPlaneChart
      (fun _ : Fin 1 => planeCircle 2) (fun _ : Fin 1 => bumpCircle fingerHeight) where
  toIsFingerChart := isFingerChart_halfPlane
  range_alpha _ := rfl
  range_beta i hi := absurd (Subsingleton.elim i 0) hi
  range_moved := by
    ext x
    by_cases hx : x ∈ halfPlaneChart.source
    · rw [mem_range_bumpCircle_iff _ hx]
      refine ⟨fun h => Or.inr ⟨_, h, halfPlaneChart.left_inv hx⟩, ?_⟩
      rintro (h | ⟨q, hq, rfl⟩)
      · exact absurd hx h.2
      · rw [halfPlaneChart.right_inv (mem_univ q)]
        exact hq
    · rw [mem_range_bumpCircle_iff_of_nonpos _ (not_lt.1 hx)]
      refine ⟨fun h => Or.inl ⟨h, hx⟩, ?_⟩
      rintro (h | ⟨q, -, rfl⟩)
      · exact h.1
      · exact absurd (halfPlaneChart.map_target (mem_univ q)) hx

/-- The moved circle has no double points. -/
theorem injective_bumpCircle : Function.Injective (bumpCircle fingerHeight) := by
  have key : ∀ u, ∃ r : ℝ, 0 < r ∧ bumpCircle fingerHeight u = planeCircle r u := fun u => by
    unfold bumpCircle
    split
    · exact ⟨_, Real.exp_pos _, rfl⟩
    · exact ⟨1, one_pos, rfl⟩
  intro u v huv
  obtain ⟨r, hr, hu⟩ := key u
  obtain ⟨s, hs, hv⟩ := key v
  rw [hu, hv] at huv
  have hrs : r = s := by
    have h := sq_planeCircle r u
    rw [huv, sq_planeCircle] at h
    exact (sq_eq_sq₀ hr.le hs.le).1 h.symm
  subst hrs
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) huv
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) huv
  simp only [planeCircle_zero_apply, planeCircle_one_apply] at h0 h1
  exact Circle.ext (Complex.ext (mul_left_cancel₀ hr.ne' h0) (mul_left_cancel₀ hr.ne' h1))

/-- The moved circle is a closed curve. -/
theorem continuous_bumpCircle : Continuous (bumpCircle fingerHeight) := by
  have hc : ∀ R : Circle → ℝ, ∀ u, ContinuousAt R u →
      ContinuousAt (fun v => planeCircle (R v) v) u := fun R u hR => by
    unfold planeCircle
    fun_prop
  refine continuous_iff_continuousAt.2 fun u => ?_
  have hfar : ∀ u : Circle, (u : ℂ).re < 0 ∨ 49 / 25 * (u : ℂ).re ^ 2 < (u : ℂ).im ^ 2 →
      bumpCircle fingerHeight u = planeCircle 1 u := fun u hu => by
    unfold bumpCircle
    split
    · next hre =>
      rw [fingerHeight_eq_zero, zero_mul, Real.exp_zero]
      rw [neg_sq, div_pow, le_div_iff₀ (by positivity)]
      exact (hu.resolve_left (lt_asymm hre)).le
    · rfl
  rcases lt_or_ge 0 (u : ℂ).re with hu | hu
  · have hev : bumpCircle fingerHeight =ᶠ[𝓝 u] fun v => planeCircle
        (Real.exp (fingerHeight (-((v : ℂ).im / (v : ℂ).re)) * Real.log 2)) v := by
      filter_upwards [(isOpen_lt continuous_const
        (Complex.continuous_re.comp continuous_subtype_val)).mem_nhds hu] with v hv
      exact if_pos hv
    refine ContinuousAt.congr (hc _ _ ?_) hev.symm
    have hf : Continuous fingerHeight := by
      unfold fingerHeight
      exact (continuous_const.sub (continuous_pow 2)).mul
        (Real.smoothTransition.continuous.comp (by fun_prop))
    exact Real.continuous_exp.continuousAt.comp ((hf.continuousAt.comp
      (((Complex.continuous_im.comp continuous_subtype_val).continuousAt.div
        (Complex.continuous_re.comp continuous_subtype_val).continuousAt hu.ne').neg)).mul
        continuousAt_const)
  · have hev : bumpCircle fingerHeight =ᶠ[𝓝 u] planeCircle 1 := by
      rcases hu.lt_or_eq with hu | hu
      · filter_upwards [(isOpen_lt (Complex.continuous_re.comp continuous_subtype_val)
          continuous_const).mem_nhds hu] with v hv
        exact hfar v (Or.inl hv)
      · have hmem : 49 / 25 * (u : ℂ).re ^ 2 < (u : ℂ).im ^ 2 := by
          nlinarith [re_sq_add_im_sq u]
        filter_upwards [(isOpen_lt (by fun_prop : Continuous fun v : Circle =>
            49 / 25 * (v : ℂ).re ^ 2) (by fun_prop : Continuous fun v : Circle =>
            (v : ℂ).im ^ 2)).mem_nhds hmem] with v hv
        exact hfar v (Or.inr hv)
    exact ContinuousAt.congr (hc _ _ continuousAt_const) hev.symm

/-- Positive example: of two circles the one in the chart is moved and the other is kept. -/
theorem isFingerMove_two :
    IsFingerMove (Manifold.Orientation.euclidean 2) (fun _ : Fin 1 => planeCircle 2)
      ![planeCircle 1, leftCircle (-3)] {(0 : EuclideanSpace ℝ (Fin 2))} 0 halfPlaneChart
      (fun _ : Fin 1 => planeCircle 2) ![bumpCircle fingerHeight, leftCircle (-3)] where
  mem_maximalAtlas := isFingerMove_halfPlane.mem_maximalAtlas
  preservesAt := isFingerMove_halfPlane.preservesAt
  target_eq := rfl
  disjoint := isFingerMove_halfPlane.disjoint
  mem_alpha_iff := isFingerMove_halfPlane.mem_alpha_iff
  mem_beta_iff x hx i := by
    fin_cases i
    · simpa using isFingerMove_halfPlane.mem_beta_iff x hx 0
    · refine iff_of_false ?_ fun h => absurd h.1 (by decide)
      rintro ⟨u, rfl⟩
      exact leftCircle_notMem (by norm_num) u hx
  range_alpha _ := rfl
  range_beta i hi := by
    fin_cases i
    · exact absurd rfl hi
    · rfl
  range_moved := isFingerMove_halfPlane.range_moved

/-- Non-example: a circle other than the one moved may not be replaced. -/
theorem not_isFingerMove_two :
    ¬ IsFingerMove (Manifold.Orientation.euclidean 2) (fun _ : Fin 1 => planeCircle 2)
      ![planeCircle 1, leftCircle (-3)] {(0 : EuclideanSpace ℝ (Fin 2))} 0 halfPlaneChart
      (fun _ : Fin 1 => planeCircle 2) ![bumpCircle fingerHeight, leftCircle (-6)] := fun h => by
  have hr : range (leftCircle (-6)) = range (leftCircle (-3)) := h.range_beta 1 (by decide)
  obtain ⟨u, hu⟩ := hr ▸ mem_range_self (f := leftCircle (-6)) 1
  have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hu
  simp only [leftCircle, PiLp.add_apply, planeCircle_zero_apply] at this
  simp at this
  nlinarith [re_sq_add_im_sq u, sq_nonneg (u : ℂ).im]

/-- Non-example: only a circle that is the line of the chart can be moved in it. -/
theorem not_isFingerMove_unrelated (α' β' : Fin 1 → Circle → EuclideanSpace ℝ (Fin 2)) :
    ¬ IsFingerMove (Manifold.Orientation.euclidean 2) (fun _ : Fin 1 => planeCircle 2)
      (fun _ : Fin 1 => planeCircle 3) {(0 : EuclideanSpace ℝ (Fin 2))} 0 halfPlaneChart α' β' :=
  fun h => by
  have hp : (0 : ℝ) < planeCircle 3 1 0 := by simp [planeCircle_zero_apply]
  have h1 := ((h.mem_beta_iff _ hp 0).1 ⟨1, rfl⟩).2
  rw [halfPlaneChart_one_eq_iff hp, sq_planeCircle, zero_mul, Real.exp_zero] at h1
  norm_num at h1

/-- Non-example: the result of a move is not the system it started from. -/
theorem not_isFingerMove_self :
    ¬ IsFingerMove (Manifold.Orientation.euclidean 2) (fun _ : Fin 1 => planeCircle 2)
      (fun _ : Fin 1 => planeCircle 1) {(0 : EuclideanSpace ℝ (Fin 2))} 0 halfPlaneChart
      (fun _ : Fin 1 => planeCircle 2) (fun _ : Fin 1 => planeCircle 1) := fun h => by
  have hp : (0 : ℝ) < planeCircle 1 1 0 := by simp [planeCircle_zero_apply]
  have h1 := ((h.mem_range_iff_of_mem hp 0).1 ⟨1, rfl⟩).2
  have hy := ((h.mem_beta_iff _ hp 0).1 ⟨1, rfl⟩).2
  have hx : halfPlaneChart (planeCircle 1 1) 0 = 0 := by
    simp [halfPlaneChart_zero_apply, planeCircle_zero_apply, planeCircle_one_apply]
  rw [hx, hy] at h1
  exact absurd ((one_lt_fingerHeight_iff 0).2 (by norm_num)) (by rw [← h1]; norm_num)

/-- Non-example: outside the chart nothing may change. -/
theorem not_isFingerMove_outside :
    ¬ IsFingerMove (Manifold.Orientation.euclidean 2) (fun _ : Fin 1 => planeCircle 2)
      (fun _ : Fin 1 => planeCircle 1) {(0 : EuclideanSpace ℝ (Fin 2))} 0 halfPlaneChart
      (fun _ : Fin 1 => planeCircle 2)
      (fun _ : Fin 1 => fun u : Circle =>
        if 0 < (u : ℂ).re then bumpCircle fingerHeight u else planeCircle 3 u) := fun h => by
  have hp : planeCircle 3 (Circle.exp Real.pi) ∉ halfPlaneChart.source := by
    rw [mem_source_iff, planeCircle_zero_apply]
    simp [Circle.coe_exp]
  obtain ⟨u, hu⟩ := (h.mem_range_iff_of_notMem hp 0).1
    ⟨Circle.exp Real.pi, if_neg (by simp [Circle.coe_exp])⟩
  have := sq_planeCircle 1 u
  rw [hu, sq_planeCircle] at this
  norm_num at this

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {ι κ : Type*} {o : Manifold.Orientation (𝓡 2) S} {X : Set S} {j : κ}
  {c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {α α' : ι → Circle → S}
  {β β' : κ → Circle → S}

/-- A move keeps the family that is crossed. -/
theorem circleSet_alpha_eq (h : IsFingerMove o α β X j c α' β') : circleSet α' = circleSet α :=
  iUnion_congr h.range_alpha

/-- A move changes no circle outside its chart. -/
theorem mem_range_iff_of_notMem (h : IsFingerMove o α β X j c α' β') {x : S} (hx : x ∉ c.source)
    (i : κ) : x ∈ range (β' i) ↔ x ∈ range (β i) :=
  h.mem_range_iff_of_notMem hx i

/-- The segment between the two lines is an arc from the moved circle to the crossed family: it
avoids the marked points, meets the moved family only at its first end and the crossed family only
at its last one. -/
theorem arc_of_isFingerChart (hc : IsFingerChart o α β X j c) {t : ℝ} :
    c.symm !₂[0, t] ∉ X ∧ (c.symm !₂[0, t] ∈ range (β j) ↔ t = 0) ∧
      (c.symm !₂[0, t] ∈ circleSet β ↔ t = 0) ∧ (c.symm !₂[0, t] ∈ circleSet α ↔ t = 1) := by
  have ht : !₂[0, t] ∈ c.target := hc.target_eq ▸ mem_univ _
  have hs := c.map_target ht
  refine ⟨disjoint_left.1 hc.disjoint hs, ?_, ?_, ?_⟩
  · rw [hc.mem_beta_iff _ hs, c.right_inv ht]
    simp
  · simp only [circleSet, mem_iUnion]
    simp only [hc.mem_beta_iff _ hs, c.right_inv ht]
    simp
  · rw [hc.mem_alpha_iff _ hs, c.right_inv ht]
    simp

/-- Before the move the two families do not meet in its chart. -/
theorem crossings_eq_empty (hc : IsFingerChart o α β X j c) :
    c.source ∩ (circleSet α ∩ circleSet β) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x ⟨hx, ha, hb⟩ => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 hb
  rw [hc.mem_alpha_iff x hx] at ha
  rw [hc.mem_beta_iff x hx i, ha] at hi
  norm_num at hi

/-- A move creates exactly two crossings in its chart. -/
theorem crossings_eq_pair (h : IsFingerMove o α β X j c α' β') :
    c.source ∩ (circleSet α' ∩ circleSet β') = {c.symm !₂[1, 1], c.symm !₂[-1, 1]} := by
  have hα : circleSet α' = circleSet α := iUnion_congr h.range_alpha
  have hβ : ∀ x ∈ c.source, x ∈ circleSet β' ↔ c x 1 = fingerHeight (c x 0) := fun x hx => by
    simp only [circleSet, mem_iUnion, h.mem_range_iff_of_mem hx]
    simp
  ext x
  constructor
  · rintro ⟨hx, ha, hb⟩
    rw [hα, h.mem_alpha_iff x hx] at ha
    rw [hβ x hx, ha, eq_comm, fingerHeight_eq_one_iff] at hb
    rcases hb with hb | hb
    · left
      rw [← c.left_inv hx]
      congr 1
      ext i; fin_cases i <;> simp [ha, hb]
    · right
      show x = c.symm !₂[-1, 1]
      rw [← c.left_inv hx]
      congr 1
      ext i; fin_cases i <;> simp [ha, hb]
  · intro hx
    have key : ∀ a : ℝ, (a = 1 ∨ a = -1) →
        c.symm !₂[a, 1] ∈ c.source ∩ (circleSet α' ∩ circleSet β') := fun a ha => by
      have ht : !₂[a, 1] ∈ c.target := h.target_eq ▸ mem_univ _
      refine ⟨c.map_target ht, ?_, ?_⟩
      · rw [hα, h.mem_alpha_iff _ (c.map_target ht), c.right_inv ht]
        simp
      · rw [hβ _ (c.map_target ht), c.right_inv ht]
        simp [(fingerHeight_eq_one_iff a).2 ha]
    rcases hx with rfl | rfl
    · exact key 1 (Or.inl rfl)
    · exact key (-1) (Or.inr rfl)

open Classical in
/-- A finger move is an isotopy: on a Hausdorff surface an embedded circle `β j` is carried onto
the moved circle through embedded circles that are fixed outside the chart and avoid every marked
point that the circle avoids. -/
theorem exists_isotopy [T2Space S] (h : IsFingerMove o α β X j c α' β')
    (hcont : Continuous (β j)) (hinj : Function.Injective (β j)) :
    ∃ γ : ℝ → Circle → S, Continuous (fun p : ℝ × Circle => γ p.1 p.2) ∧ γ 0 = β j ∧
      range (γ 1) = range (β' j) ∧ (∀ t, Function.Injective (γ t)) ∧
      (∀ t u, β j u ∉ c.source → γ t u = β j u) ∧ ∀ t u, β j u ∉ X → γ t u ∉ X := by
  set γ : ℝ → Circle → S := fun t u => if β j u ∈ c.source then
    c.symm !₂[c (β j u) 0, t * fingerHeight (c (β j u) 0)] else β j u with hγ
  have htgt : ∀ q, q ∈ c.target := fun q => h.target_eq ▸ mem_univ q
  have hline : ∀ u, β j u ∈ c.source → c (β j u) 1 = 0 := fun u hu =>
    ((h.mem_beta_iff _ hu j).1 ⟨u, rfl⟩).2
  have hin : ∀ t u, γ t u ∈ c.source ↔ β j u ∈ c.source := fun t u => by
    simp only [hγ]
    split_ifs with hu
    · simp [hu, c.map_target (htgt _)]
    · simp [hu]
  refine ⟨γ, ?_, funext fun u => ?_, ?_, fun t u v huv => ?_, fun t u hu => if_neg hu,
    fun t u hu => ?_⟩
  · set K : Set S := c.symm '' Metric.closedBall 0 4
    have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
      (c.continuousOn_symm.mono fun q _ => htgt q)
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : β j p.2 ∈ c.source
    · have hev : (fun q : ℝ × Circle => γ q.1 q.2) =ᶠ[𝓝 p]
          fun q => c.symm !₂[c (β j q.2) 0, q.1 * fingerHeight (c (β j q.2) 0)] := by
        filter_upwards [(c.open_source.preimage (hcont.comp continuous_snd)).mem_nhds hp]
          with q hq
        exact if_pos hq
      refine ContinuousAt.congr ?_ hev.symm
      have hb : ContinuousAt (fun q : ℝ × Circle => c (β j q.2) 0) p :=
        (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin 2) => y 0).continuousAt.comp
          (ContinuousAt.comp (g := c) (c.continuousAt hp) (hcont.comp continuous_snd).continuousAt)
      refine ContinuousAt.comp (g := c.symm) (c.continuousAt_symm (htgt _)) ?_
      refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
      fin_cases i
      · exact hb
      · exact continuousAt_fst.mul (continuous_fingerHeight.continuousAt.comp hb)
    · have hpK : β j p.2 ∉ K := by
        rintro ⟨q, -, hq⟩
        exact hp (hq ▸ c.map_target (htgt q))
      have hev : (fun q : ℝ × Circle => γ q.1 q.2) =ᶠ[𝓝 p] fun q => β j q.2 := by
        filter_upwards [(hK.isClosed.isOpen_compl.preimage
          (hcont.comp continuous_snd)).mem_nhds hpK] with q hq
        by_cases hqs : β j q.2 ∈ c.source
        · have hfar : fingerHeight (c (β j q.2) 0) = 0 := by
            by_contra hne
            have hlt : c (β j q.2) 0 ^ 2 < 49 / 25 := by
              by_contra hle
              exact hne (fingerHeight_eq_zero (not_lt.1 hle))
            refine hq ⟨c (β j q.2), ?_, c.left_inv hqs⟩
            rw [Metric.mem_closedBall, dist_zero_right,
              ← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq,
              Fin.sum_univ_two]
            simp only [Real.norm_eq_abs, sq_abs, hline _ hqs]
            linarith
          simp only [hγ, if_pos hqs, hfar, mul_zero]
          conv_rhs => rw [← c.left_inv hqs]
          congr 1
          ext i; fin_cases i <;> simp [hline _ hqs]
        · exact if_neg hqs
      exact ContinuousAt.congr (hcont.comp continuous_snd).continuousAt hev.symm
  · simp only [hγ]
    split_ifs with hu
    · conv_rhs => rw [← c.left_inv hu]
      congr 1
      ext i; fin_cases i <;> simp [hline _ hu]
    · rfl
  · rw [h.range_moved]
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      simp only [hγ]
      split_ifs with hu
      · exact Or.inr ⟨_, by simp, rfl⟩
      · exact Or.inl ⟨⟨u, rfl⟩, hu⟩
    · rintro (⟨⟨u, rfl⟩, hu⟩ | ⟨q, hq, rfl⟩)
      · exact ⟨u, if_neg hu⟩
      · obtain ⟨u, hu⟩ := (h.mem_beta_iff _ (c.map_target (htgt !₂[q 0, 0])) j).2
          ⟨rfl, by rw [c.right_inv (htgt _)]; simp⟩
        refine ⟨u, ?_⟩
        simp only [hγ, hu, if_pos (c.map_target (htgt _)), c.right_inv (htgt _)]
        congr 1
        have hq' : q 1 = fingerHeight (q 0) := hq
        ext i; fin_cases i <;> simp [hq']
  · by_cases hu : β j u ∈ c.source
    · have hv : β j v ∈ c.source := (hin t v).1 (huv ▸ (hin t u).2 hu)
      refine hinj (c.injOn hu hv ?_)
      simp only [hγ, if_pos hu, if_pos hv] at huv
      have := congrArg (fun x => c x 0) huv
      simp only [c.right_inv (htgt _)] at this
      ext i; fin_cases i
      · simpa using this
      · simp [hline _ hu, hline _ hv]
    · have hv : β j v ∉ c.source := fun hv => hu ((hin t u).1 (huv.symm ▸ (hin t v).2 hv))
      simp only [hγ, if_neg hu, if_neg hv] at huv
      exact hinj huv
  · by_cases hus : β j u ∈ c.source
    · exact disjoint_left.1 h.disjoint ((hin t u).2 hus)
    · simpa only [hγ, if_neg hus] using hu

end Export.FingerMoveTests
