/-
The closed polygon of a polygonal knot as a periodic curve in the plane times the line of heights.
-/
import Canon.Diagram.Polygonal
import Canon.Lemmas.Diagram.Polygon
import Canon.Lemmas.Diagram.PolygonUnique
import Canon.Lemmas.Knot.FibrewiseIsotopy

/-!
# A polygonal knot as a periodic curve

A closed polygon with vertices `w 0, …, w n` in `ℝ³` is run through by a curve of period `n + 1`:
during the time from `i` to `i + 1` the curve runs along the `i`-th edge.  The curve is written
in the coordinates `Knot.spaceComplexReal`, the plane of the complex numbers times the line of
the heights.

* `Diagram.polygonEdgeAt n t`: the edge on which the curve is at the time `t`.
* `Diagram.polygonCurve w`, `Diagram.polygonFwd w`, `Diagram.polygonBwd w`: the curve, its velocity
  after the time `t`, and the velocity before the time `t` of the curve run backwards.
* `Diagram.polygonCurve_straight`: near every time the curve is straight on both sides.
* `Diagram.continuous_polygonCurve`, `Diagram.polygonCurve_periodic`, `Diagram.range_polygonCurve`.
* `Diagram.polygonSlope w`: a bound for the slopes of the edges.

For the only polygon `v 0` of a polygonal knot with a diagram (`Diagram.PD.IsDiagramOfPolygons`):

* `Diagram.polygonParamAt m t`: the parameter of the point at which the curve is at the time `t`;
  `Diagram.polygonParamAt_eq_iff`: it determines the time up to periods.
* `Diagram.eq_add_of_polygonCurve_eq`: the curve is injective up to periods.
* `Diagram.spaceComplexReal_sub_fst_ne`: no edge is vertical.
* `Diagram.exists_dart_of_polygonCurve_lt`,
  `Diagram.exists_dart_eq_polygonPlace_of_polygonCurve_lt`: two points of the curve on one
  vertical line are the two passages of a crossing, the lower one being the passage of the
  undercrossing strand.
* `Diagram.polygonCurve_crossing`: at such points the curve is inside two edges with crossing
  shadows, and no third point of the curve lies on the vertical line.
* `Diagram.polygonCurve_lt_of_isOver_eq_false`: conversely, the passage of an undercrossing dart
  lies below the other passage of its crossing.
-/

open Set

namespace Diagram

variable {n : ℕ}

/-! ### The edge at a time -/

/-- The edge of a closed polygon with `n + 1` edges that is run through at the time `t`: the
integer part of `t`, reduced modulo `n + 1`. -/
noncomputable def polygonEdgeAt (n : ℕ) (t : ℝ) : Fin (n + 1) :=
  ⟨(⌊t⌋ % ((n : ℤ) + 1)).toNat, by
    have h := Int.emod_lt_of_pos ⌊t⌋ (show (0 : ℤ) < (n : ℤ) + 1 by positivity)
    have h0 := Int.emod_nonneg ⌊t⌋ (show ((n : ℤ) + 1) ≠ 0 by positivity)
    omega⟩

/-- The index of the edge at the time `t` is the remainder of the integer part of `t`. -/
theorem polygonEdgeAt_coe (n : ℕ) (t : ℝ) :
    ((polygonEdgeAt n t : ℕ) : ℤ) = ⌊t⌋ % ((n : ℤ) + 1) :=
  Int.toNat_of_nonneg (Int.emod_nonneg ⌊t⌋ (show ((n : ℤ) + 1) ≠ 0 by positivity))

/-- The edge at a time depends only on the integer part of the time. -/
theorem polygonEdgeAt_of_floor_eq {t t' : ℝ} (h : ⌊t'⌋ = ⌊t⌋) :
    polygonEdgeAt n t' = polygonEdgeAt n t := by
  apply Fin.ext
  simp only [polygonEdgeAt, h]

/-- Two times lie on the same edge exactly when their integer parts differ by a multiple of the
number of edges. -/
theorem polygonEdgeAt_eq_iff {t t' : ℝ} :
    polygonEdgeAt n t = polygonEdgeAt n t' ↔ ∃ z : ℤ, ⌊t'⌋ = ⌊t⌋ + z * ((n : ℤ) + 1) := by
  rw [Fin.ext_iff, ← Int.natCast_inj, polygonEdgeAt_coe, polygonEdgeAt_coe]
  constructor
  · intro h
    have hd : ((n : ℤ) + 1) ∣ ⌊t'⌋ - ⌊t⌋ := Int.ModEq.dvd h
    obtain ⟨z, hz⟩ := hd
    exact ⟨z, by linarith [mul_comm z ((n : ℤ) + 1)]⟩
  · rintro ⟨z, hz⟩
    rw [hz, Int.add_mul_emod_self_right]

/-- At the time `i + s`, with `0 ≤ s < 1`, the curve is on the edge `i`. -/
theorem polygonEdgeAt_natCast_add (i : Fin (n + 1)) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    polygonEdgeAt n ((i : ℕ) + s) = i := by
  have hf : ⌊((i : ℕ) : ℝ) + s⌋ = ((i : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    exact ⟨le_add_of_nonneg_right hs.1, add_lt_add_of_le_of_lt le_rfl hs.2⟩
  apply Fin.ext
  rw [← Int.natCast_inj, polygonEdgeAt_coe, hf]
  exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.2)

/-- One unit of time later the curve is on the next edge. -/
theorem polygonEdgeAt_add_one (n : ℕ) (t : ℝ) :
    polygonEdgeAt n (t + 1) = polygonEdgeAt n t + 1 := by
  apply Fin.ext
  rw [← Int.natCast_inj, polygonEdgeAt_coe, Int.floor_add_one, Fin.val_add, Fin.val_one',
    Int.natCast_mod, Nat.cast_add, polygonEdgeAt_coe, Int.natCast_mod]
  push_cast
  rw [← Int.add_emod]

/-- One unit of time earlier the curve is on the previous edge. -/
theorem polygonEdgeAt_sub_one (n : ℕ) (t : ℝ) :
    polygonEdgeAt n (t - 1) = polygonEdgeAt n t - 1 := by
  have h := polygonEdgeAt_add_one n (t - 1)
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- After one period the curve is on the same edge. -/
theorem polygonEdgeAt_add_period (n : ℕ) (t : ℝ) :
    polygonEdgeAt n (t + ((n : ℝ) + 1)) = polygonEdgeAt n t := by
  refine (polygonEdgeAt_eq_iff.2 ⟨1, ?_⟩).symm
  have : t + ((n : ℝ) + 1) = t + ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [this, Int.floor_add_natCast]
  push_cast
  ring

/-! ### The curve -/

section Curve

/-- The coordinates `Knot.spaceComplexReal` carry a point of a segment to the point of the image
segment with the same parameter. -/
theorem spaceComplexReal_lineMap (x y : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    Knot.spaceComplexReal (AffineMap.lineMap x y s) =
      Knot.spaceComplexReal x + s • (Knot.spaceComplexReal y - Knot.spaceComplexReal x) := by
  simp only [Knot.spaceComplexReal_apply, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
    PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, Complex.real_smul]
    push_cast
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    exact add_comm _ _

/-- A map of the line that is straight on both sides of every point is continuous. -/
theorem continuous_of_straight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f F B : ℝ → E}
    (h : ∀ t, ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) δ, f (t + s) = f t + s • F t ∧ f (t - s) = f t + s • B t) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨δ, hδ, hf⟩ := h t
  rw [continuousAt_iff_continuous_left_right]
  constructor
  · have hg : ContinuousWithinAt (fun x : ℝ => f t + (t - x) • B t) (Iic t) t :=
      Continuous.continuousWithinAt (by fun_prop)
    refine hg.congr_of_eventuallyEq ?_ (by simp)
    have hmem : Ioi (t - δ) ∈ nhdsWithin t (Iic t) :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (sub_lt_self _ hδ))
    filter_upwards [hmem, self_mem_nhdsWithin] with x hx hx'
    have := (hf (t - x) ⟨sub_nonneg.2 (mem_Iic.1 hx'), sub_le_comm.1 (mem_Ioi.1 hx).le⟩).2
    rwa [sub_sub_cancel] at this
  · have hg : ContinuousWithinAt (fun x : ℝ => f t + (x - t) • F t) (Ici t) t :=
      Continuous.continuousWithinAt (by fun_prop)
    refine hg.congr_of_eventuallyEq ?_ (by simp)
    have hmem : Iio (t + δ) ∈ nhdsWithin t (Ici t) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_of_pos_right _ hδ))
    filter_upwards [hmem, self_mem_nhdsWithin] with x hx hx'
    have := (hf (x - t) ⟨sub_nonneg.2 (mem_Ici.1 hx'), sub_le_iff_le_add'.2 (mem_Iio.1 hx).le⟩).1
    rwa [add_sub_cancel] at this

variable (w : Fin (n + 1) → EuclideanSpace ℝ (Fin 3))

/-- The closed polygon through `w 0, …, w n` as a curve of period `n + 1` in the plane of the
complex numbers times the line of the heights: at the time `i + s`, with `0 ≤ s < 1`, the curve is
at the position `s` of the edge from `w i` to `w (i + 1)`. -/
noncomputable def polygonCurve (t : ℝ) : ℂ × ℝ :=
  Knot.spaceComplexReal (Knot.polygonPath w (polygonEdgeAt n t, Int.fract t))

/-- The velocity of the curve `Diagram.polygonCurve w` just after the time `t`: the vector from
the first end to the second end of the edge at the time `t`. -/
noncomputable def polygonFwd (t : ℝ) : ℂ × ℝ :=
  Knot.spaceComplexReal (w (polygonEdgeAt n t + 1)) - Knot.spaceComplexReal (w (polygonEdgeAt n t))

/-- The velocity, just before the time `t`, of the curve `Diagram.polygonCurve w` run backwards:
the opposite of the forward velocity inside an edge, and the vector to the previous vertex at a
vertex. -/
noncomputable def polygonBwd (t : ℝ) : ℂ × ℝ :=
  if Int.fract t = 0 then
    Knot.spaceComplexReal (w (polygonEdgeAt n t - 1)) -
      Knot.spaceComplexReal (w (polygonEdgeAt n t))
  else -polygonFwd w t

/-- Inside an edge the backward velocity is the opposite of the forward velocity. -/
theorem polygonBwd_eq_neg {t : ℝ} (ht : Int.fract t ≠ 0) : polygonBwd w t = -polygonFwd w t :=
  if_neg ht

/-- The curve at the time `t`: the first end of the edge plus a multiple of the velocity. -/
theorem polygonCurve_eq (t : ℝ) :
    polygonCurve w t =
      Knot.spaceComplexReal (w (polygonEdgeAt n t)) + Int.fract t • polygonFwd w t := by
  unfold polygonCurve polygonFwd Knot.polygonPath
  exact spaceComplexReal_lineMap _ _ _

/-- At the time `i + s`, with `0 ≤ s < 1`, the curve is at the position `s` of the edge `i`. -/
theorem polygonCurve_natCast_add (i : Fin (n + 1)) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    polygonCurve w ((i : ℕ) + s) = Knot.spaceComplexReal (Knot.polygonPath w (i, s)) := by
  unfold polygonCurve
  rw [polygonEdgeAt_natCast_add i hs, Int.fract_natCast_add, Int.fract_eq_self.2 ⟨hs.1, hs.2⟩]

/-- The curve is straight after the time `t`, until the end of the edge. -/
theorem polygonCurve_add (t : ℝ) {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1 - Int.fract t) :
    polygonCurve w (t + u) = polygonCurve w t + u • polygonFwd w t := by
  have hf : ⌊t + u⌋ = ⌊t⌋ := by
    rw [Int.floor_eq_iff]
    have := Int.self_sub_floor t
    constructor <;> linarith [Int.fract_nonneg t]
  have he := polygonEdgeAt_of_floor_eq (n := n) hf
  have hfr : Int.fract (t + u) = Int.fract t + u := by
    unfold Int.fract
    rw [hf]
    exact add_sub_right_comm _ _ _
  rw [polygonCurve_eq, polygonCurve_eq, he, hfr]
  unfold polygonFwd
  rw [he]
  module

/-- The curve is straight before the time `t`, back to the beginning of the edge. -/
theorem polygonCurve_sub (t : ℝ) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ Int.fract t) :
    polygonCurve w (t - u) = polygonCurve w t + u • (-polygonFwd w t) := by
  have hf : ⌊t - u⌋ = ⌊t⌋ := by
    rw [Int.floor_eq_iff]
    have := Int.self_sub_floor t
    constructor <;> linarith [Int.fract_lt_one t]
  have he := polygonEdgeAt_of_floor_eq (n := n) hf
  have hfr : Int.fract (t - u) = Int.fract t - u := by
    unfold Int.fract
    rw [hf]
    ring
  rw [polygonCurve_eq, polygonCurve_eq, he, hfr]
  unfold polygonFwd
  rw [he]
  module

/-- Before a vertex the curve is straight along the previous edge. -/
theorem polygonCurve_sub_of_fract_eq_zero {t : ℝ} (ht : Int.fract t = 0) {u : ℝ} (h0 : 0 < u)
    (h1 : u ≤ 1) :
    polygonCurve w (t - u) = polygonCurve w t +
      u • (Knot.spaceComplexReal (w (polygonEdgeAt n t - 1)) -
        Knot.spaceComplexReal (w (polygonEdgeAt n t))) := by
  have htf : (⌊t⌋ : ℝ) = t := by
    have := Int.self_sub_floor t
    linarith
  have hf : ⌊t - u⌋ = ⌊t - 1⌋ := by
    rw [Int.floor_sub_one, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have he : polygonEdgeAt n (t - u) = polygonEdgeAt n t - 1 := by
    rw [polygonEdgeAt_of_floor_eq hf, polygonEdgeAt_sub_one]
  have hfr : Int.fract (t - u) = 1 - u := by
    unfold Int.fract
    rw [hf, Int.floor_sub_one]
    push_cast
    linarith
  rw [polygonCurve_eq, polygonCurve_eq, ht, zero_smul, add_zero, hfr]
  unfold polygonFwd
  rw [he, sub_add_cancel]
  module

/-- Near every time the curve is straight on both sides. -/
theorem polygonCurve_straight (t : ℝ) :
    ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) δ,
      polygonCurve w (t + s) = polygonCurve w t + s • polygonFwd w t ∧
        polygonCurve w (t - s) = polygonCurve w t + s • polygonBwd w t := by
  have h1 : 0 < 1 - Int.fract t := sub_pos.2 (Int.fract_lt_one t)
  by_cases ht : Int.fract t = 0
  · refine ⟨1 / 2, by norm_num, fun s hs =>
      ⟨polygonCurve_add w t hs.1 (by linarith [hs.2]), ?_⟩⟩
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · simp
    · rw [polygonBwd, if_pos ht]
      exact polygonCurve_sub_of_fract_eq_zero w ht hs0 (by linarith [hs.2])
  · have h2 : 0 < Int.fract t := lt_of_le_of_ne (Int.fract_nonneg t) (Ne.symm ht)
    refine ⟨min ((1 - Int.fract t) / 2) (Int.fract t), lt_min (div_pos h1 zero_lt_two) h2, fun s hs
        =>
      ⟨polygonCurve_add w t hs.1 ?_, ?_⟩⟩
    · have := hs.2.trans (min_le_left _ _)
      exact this.trans_lt (half_lt_self h1)
    · rw [polygonBwd_eq_neg w ht]
      exact polygonCurve_sub w t hs.1 (hs.2.trans (min_le_right _ _))

/-- The curve is continuous. -/
theorem continuous_polygonCurve : Continuous (polygonCurve w) :=
  continuous_of_straight (polygonCurve_straight w)

/-- The curve has period `n + 1`. -/
theorem polygonCurve_periodic : Function.Periodic (polygonCurve w) ((n : ℝ) + 1) := by
  intro t
  have hfr : Int.fract (t + ((n : ℝ) + 1)) = Int.fract t := by
    have : t + ((n : ℝ) + 1) = t + ((n + 1 : ℕ) : ℝ) := by push_cast; exact rfl
    rw [this, Int.fract_add_natCast]
  unfold polygonCurve
  rw [polygonEdgeAt_add_period, hfr]

/-- The forward velocity has period `n + 1`. -/
theorem polygonFwd_periodic : Function.Periodic (polygonFwd w) ((n : ℝ) + 1) := by
  intro t
  unfold polygonFwd
  rw [polygonEdgeAt_add_period]

/-- The backward velocity has period `n + 1`. -/
theorem polygonBwd_periodic : Function.Periodic (polygonBwd w) ((n : ℝ) + 1) := by
  intro t
  have hfr : Int.fract (t + ((n : ℝ) + 1)) = Int.fract t := by
    have : t + ((n : ℝ) + 1) = t + ((n + 1 : ℕ) : ℝ) := by push_cast; exact rfl
    rw [this, Int.fract_add_natCast]
  unfold polygonBwd
  rw [polygonFwd_periodic w t, polygonEdgeAt_add_period, hfr]

/-- The curve runs through the points of the closed polygon. -/
theorem range_polygonCurve :
    range (polygonCurve w) =
      Knot.spaceComplexReal '' (Knot.polygonPath w '' (univ ×ˢ Ico (0 : ℝ) 1)) := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨(polygonEdgeAt n t, Int.fract t),
      ⟨mem_univ _, Int.fract_nonneg t, Int.fract_lt_one t⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨⟨i, s⟩, ⟨-, hs⟩, rfl⟩, rfl⟩
    exact ⟨(i : ℕ) + s, polygonCurve_natCast_add w i hs⟩

/-- A bound for the slopes of the edges of a closed polygon: the sum of the quotients of the
change of height by the length of the shadow, over all edges. -/
noncomputable def polygonSlope : ℝ :=
  ∑ i, |(Knot.spaceComplexReal (w (i + 1)) - Knot.spaceComplexReal (w i)).2| /
    ‖(Knot.spaceComplexReal (w (i + 1)) - Knot.spaceComplexReal (w i)).1‖

/-- Along an edge that is not vertical, the change of height is bounded by the slope times the
length of the shadow. -/
theorem abs_snd_le_polygonSlope_mul (i : Fin (n + 1))
    (hi : (Knot.spaceComplexReal (w (i + 1)) - Knot.spaceComplexReal (w i)).1 ≠ 0) :
    |(Knot.spaceComplexReal (w (i + 1)) - Knot.spaceComplexReal (w i)).2| ≤
      polygonSlope w * ‖(Knot.spaceComplexReal (w (i + 1)) - Knot.spaceComplexReal (w i)).1‖ := by
  have hpos : 0 < ‖(Knot.spaceComplexReal (w (i + 1)) - Knot.spaceComplexReal (w i)).1‖ :=
    norm_pos_iff.2 hi
  have hle : |(Knot.spaceComplexReal (w (i + 1)) - Knot.spaceComplexReal (w i)).2| /
      ‖(Knot.spaceComplexReal (w (i + 1)) - Knot.spaceComplexReal (w i)).1‖ ≤ polygonSlope w :=
    Finset.single_le_sum
      (f := fun i => |(Knot.spaceComplexReal (w (i + 1)) - Knot.spaceComplexReal (w i)).2| /
        ‖(Knot.spaceComplexReal (w (i + 1)) - Knot.spaceComplexReal (w i)).1‖)
      (fun j _ => by positivity) (Finset.mem_univ i)
  calc |(Knot.spaceComplexReal (w (i + 1)) - Knot.spaceComplexReal (w i)).2|
      = |(Knot.spaceComplexReal (w (i + 1)) - Knot.spaceComplexReal (w i)).2| /
        ‖(Knot.spaceComplexReal (w (i + 1)) - Knot.spaceComplexReal (w i)).1‖ *
        ‖(Knot.spaceComplexReal (w (i + 1)) - Knot.spaceComplexReal (w i)).1‖ := by
        field_simp
    _ ≤ polygonSlope w *
        ‖(Knot.spaceComplexReal (w (i + 1)) - Knot.spaceComplexReal (w i)).1‖ := by
        gcongr

/-- The first coordinate of the shadow of the forward velocity. -/
theorem polygonFwd_fst_re (t : ℝ) :
    (polygonFwd w t).1.re = w (polygonEdgeAt n t + 1) 0 - w (polygonEdgeAt n t) 0 := by
  simp [polygonFwd, Knot.spaceComplexReal_apply]

/-- The second coordinate of the shadow of the forward velocity. -/
theorem polygonFwd_fst_im (t : ℝ) :
    (polygonFwd w t).1.im = w (polygonEdgeAt n t + 1) 1 - w (polygonEdgeAt n t) 1 := by
  simp [polygonFwd, Knot.spaceComplexReal_apply]

/-- The forward velocity of a polygon without vertical edges is bounded by the slope. -/
theorem abs_polygonFwd_snd_le
    (hw : ∀ i, (Knot.spaceComplexReal (w (i + 1)) - Knot.spaceComplexReal (w i)).1 ≠ 0) (t : ℝ) :
    |(polygonFwd w t).2| ≤ polygonSlope w * ‖(polygonFwd w t).1‖ :=
  abs_snd_le_polygonSlope_mul w _ (hw _)

/-- The backward velocity of a polygon without vertical edges is bounded by the slope. -/
theorem abs_polygonBwd_snd_le
    (hw : ∀ i, (Knot.spaceComplexReal (w (i + 1)) - Knot.spaceComplexReal (w i)).1 ≠ 0) (t : ℝ) :
    |(polygonBwd w t).2| ≤ polygonSlope w * ‖(polygonBwd w t).1‖ := by
  unfold polygonBwd
  split_ifs with ht
  · have h := abs_snd_le_polygonSlope_mul w (polygonEdgeAt n t - 1) (hw _)
    rw [sub_add_cancel] at h
    rw [← neg_sub, Prod.snd_neg, abs_neg, Prod.fst_neg, norm_neg]
    exact h
  · rw [Prod.snd_neg, abs_neg, Prod.fst_neg, norm_neg]
    exact abs_polygonFwd_snd_le w hw t

/-- The velocities of a polygon without vertical edges are not vertical. -/
theorem polygonFwd_fst_ne
    (hw : ∀ i, (Knot.spaceComplexReal (w (i + 1)) - Knot.spaceComplexReal (w i)).1 ≠ 0) (t : ℝ) :
    (polygonFwd w t).1 ≠ 0 :=
  hw _

/-- The backward velocities of a polygon without vertical edges are not vertical. -/
theorem polygonBwd_fst_ne
    (hw : ∀ i, (Knot.spaceComplexReal (w (i + 1)) - Knot.spaceComplexReal (w i)).1 ≠ 0) (t : ℝ) :
    (polygonBwd w t).1 ≠ 0 := by
  unfold polygonBwd
  split_ifs with ht
  · have h := hw (polygonEdgeAt n t - 1)
    rw [sub_add_cancel] at h
    rw [← neg_sub, Prod.fst_neg, neg_ne_zero]
    exact h
  · rw [Prod.fst_neg, neg_ne_zero]
    exact hw _

end Curve

/-! ### A polygonal knot with a diagram -/

section Knot

variable {m : Fin 1 → ℕ}

/-- The parameter of the point of the polygon at which the curve is at the time `t`. -/
noncomputable def polygonParamAt (m : Fin 1 → ℕ) (t : ℝ) : (Σ j : Fin 1, Fin (m j + 1)) × ℝ :=
  (⟨0, polygonEdgeAt (m 0) t⟩, Int.fract t)

/-- The parameter at a time is a parameter of the polygon. -/
theorem polygonParamAt_mem (t : ℝ) :
    polygonParamAt m t ∈ (univ : Set (Σ j : Fin 1, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1 :=
  ⟨mem_univ _, Int.fract_nonneg t, Int.fract_lt_one t⟩

/-- The time is the place of its parameter, up to a number of periods. -/
theorem exists_eq_polygonPlace_add (t : ℝ) :
    ∃ z : ℤ, t = polygonPlace (polygonParamAt m t) + z * ((m 0 : ℝ) + 1) := by
  refine ⟨⌊t⌋ / ((m 0 : ℤ) + 1), ?_⟩
  have h1 := polygonEdgeAt_coe (m 0) t
  have h2 := Int.emod_add_mul_ediv ⌊t⌋ ((m 0 : ℤ) + 1)
  rw [← h1] at h2
  have h3 : (⌊t⌋ : ℝ) = ((polygonEdgeAt (m 0) t : ℕ) : ℝ) +
      ((m 0 : ℝ) + 1) * ((⌊t⌋ / ((m 0 : ℤ) + 1) : ℤ) : ℝ) := by
    exact_mod_cast h2.symm
  have h4 := Int.floor_add_fract t
  unfold polygonPlace polygonParamAt
  simp only
  linarith

/-- The parameter at the place of a parameter is that parameter. -/
theorem polygonParamAt_polygonPlace {p : (Σ j : Fin 1, Fin (m j + 1)) × ℝ}
    (hp : p.2 ∈ Ico (0 : ℝ) 1) : polygonParamAt m (polygonPlace p) = p := by
  obtain ⟨⟨j, i⟩, s⟩ := p
  obtain rfl : j = 0 := Subsingleton.elim _ _
  unfold polygonParamAt polygonPlace
  simp only
  rw [polygonEdgeAt_natCast_add i hp, Int.fract_natCast_add, Int.fract_eq_self.2 ⟨hp.1, hp.2⟩]

/-- The parameter does not change when the time changes by a number of periods. -/
theorem polygonParamAt_add_int_mul (t : ℝ) (z : ℤ) :
    polygonParamAt m (t + z * ((m 0 : ℝ) + 1)) = polygonParamAt m t := by
  have h : t + z * ((m 0 : ℝ) + 1) = t + ((z * ((m 0 : ℤ) + 1) : ℤ) : ℝ) := by
    push_cast
    ring
  unfold polygonParamAt
  rw [h, Int.fract_add_intCast,
    (polygonEdgeAt_eq_iff (t := t)).2 ⟨z, Int.floor_add_intCast t _⟩]

/-- Two times have the same parameter exactly when they differ by a number of periods. -/
theorem polygonParamAt_eq_iff {t t' : ℝ} :
    polygonParamAt m t = polygonParamAt m t' ↔ ∃ z : ℤ, t' = t + z * ((m 0 : ℝ) + 1) := by
  constructor
  · intro h
    have he : polygonEdgeAt (m 0) t = polygonEdgeAt (m 0) t' := by
      have := congrArg Prod.fst h
      simpa [polygonParamAt] using this
    have hf : Int.fract t = Int.fract t' := congrArg Prod.snd h
    obtain ⟨z, hz⟩ := polygonEdgeAt_eq_iff.1 he
    refine ⟨z, ?_⟩
    have h1 := Int.floor_add_fract t
    have h2 := Int.floor_add_fract t'
    have h3 : (⌊t'⌋ : ℝ) = ⌊t⌋ + z * ((m 0 : ℝ) + 1) := by exact_mod_cast hz
    linarith
  · rintro ⟨z, rfl⟩
    exact (polygonParamAt_add_int_mul t z).symm

variable (v : (j : Fin 1) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3))

/-- The curve of the only polygon of a family, at the time `t`, is at the point with the parameter
of `t`. -/
theorem polygonCurve_eq_polygonPoint (t : ℝ) :
    polygonCurve (v 0) t = Knot.spaceComplexReal (polygonPoint v (polygonParamAt m t)) :=
  rfl

/-- At the place of a parameter the curve is at the point with this parameter. -/
theorem polygonCurve_polygonPlace {p : (Σ j : Fin 1, Fin (m j + 1)) × ℝ}
    (hp : p.2 ∈ Ico (0 : ℝ) 1) :
    polygonCurve (v 0) (polygonPlace p) = Knot.spaceComplexReal (polygonPoint v p) := by
  rw [polygonCurve_eq_polygonPoint, polygonParamAt_polygonPlace hp]

/-- The curve of the only polygon of a family runs through the link of the family. -/
theorem range_polygonCurve_eq_image_polygonCarrier :
    range (polygonCurve (v 0)) = Knot.spaceComplexReal '' polygonCarrier v := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨polygonParamAt m t, polygonParamAt_mem t, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨polygonPlace p, polygonCurve_polygonPlace v hp.2⟩

/-- Two points of the curve lie on the same vertical line exactly when the points of the polygon
have the same shadow. -/
theorem polygonCurve_fst_eq_iff {t t' : ℝ} :
    (polygonCurve (v 0) t).1 = (polygonCurve (v 0) t').1 ↔
      polygonShadow (polygonPoint v (polygonParamAt m t)) =
        polygonShadow (polygonPoint v (polygonParamAt m t')) := by
  rw [polygonCurve_eq_polygonPoint, polygonCurve_eq_polygonPoint]
  simp only [Knot.spaceComplexReal_apply, polygonShadow, Prod.mk.injEq]
  constructor
  · intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at h1
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
      Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

/-- The height of the curve is the third coordinate of the point of the polygon. -/
theorem polygonCurve_snd (t : ℝ) :
    (polygonCurve (v 0) t).2 = polygonPoint v (polygonParamAt m t) 2 :=
  rfl

/-- The determinant of the shadows of the velocities at two times is the turn of the two
edges. -/
theorem polygonFwd_cross (t t' : ℝ) :
    (polygonFwd (v 0) t').1.re * (polygonFwd (v 0) t).1.im -
        (polygonFwd (v 0) t').1.im * (polygonFwd (v 0) t).1.re =
      polygonTurn v (polygonParamAt m t').1 (polygonParamAt m t).1 := by
  rw [polygonFwd_fst_re, polygonFwd_fst_im, polygonFwd_fst_re, polygonFwd_fst_im]
  rfl

variable {v} {D : PD} {a b : Fin D.numCrossings → (Σ j : Fin 1, Fin (m j + 1)) × ℝ}
  {ε : Fin D.numCrossings → ℤˣ}

variable (hv : InjOn (polygonPoint v) (univ ×ˢ Ico (0 : ℝ) 1))
  (hinj : Function.Injective (Sum.elim a b))
  (hc : ∀ c, (a c).2 ∈ Ioo (0 : ℝ) 1 ∧ (b c).2 ∈ Ioo (0 : ℝ) 1 ∧
    polygonShadow (polygonPoint v (a c)) = polygonShadow (polygonPoint v (b c)) ∧
    polygonTurn v (a c).1 (b c).1 ≠ 0 ∧
    (D.oddOver c = true ↔ polygonPoint v (a c) 2 < polygonPoint v (b c) 2))
  (hsh : ∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, ∀ q ∈ univ ×ˢ Ico (0 : ℝ) 1, p ≠ q →
    polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
      ∃ c, (p = a c ∧ q = b c) ∨ (p = b c ∧ q = a c))

include hv in
/-- The curve of a simple closed polygon meets a point only at times that differ by a number of
periods. -/
theorem eq_add_of_polygonCurve_eq {t t' : ℝ} (h : polygonCurve (v 0) t = polygonCurve (v 0) t') :
    ∃ z : ℤ, t' = t + z * ((m 0 : ℝ) + 1) := by
  rw [polygonCurve_eq_polygonPoint, polygonCurve_eq_polygonPoint] at h
  exact polygonParamAt_eq_iff.1
    (hv (polygonParamAt_mem t) (polygonParamAt_mem t') (Knot.spaceComplexReal.injective h))

include hc hsh in
/-- A polygonal knot with a diagram has no vertical edge. -/
theorem spaceComplexReal_sub_fst_ne (i : Fin (m 0 + 1)) :
    (Knot.spaceComplexReal (v 0 (i + 1)) - Knot.spaceComplexReal (v 0 i)).1 ≠ 0 := by
  intro h
  have h0 : v 0 (i + 1) 0 = v 0 i 0 := by
    have := congrArg Complex.re h
    simpa [Knot.spaceComplexReal_apply, sub_eq_zero] using this
  have h1 : v 0 (i + 1) 1 = v 0 i 1 := by
    have := congrArg Complex.im h
    simpa [Knot.spaceComplexReal_apply, sub_eq_zero] using this
  have hs : polygonShadow (polygonPoint v (⟨0, i⟩, 0)) =
      polygonShadow (polygonPoint v (⟨0, i⟩, 1 / 2)) := by
    simp only [polygonShadow, polygonPoint_apply, h0, h1]
    apply Prod.ext <;> ring
  have hne : ((⟨0, i⟩, 0) : (Σ j : Fin 1, Fin (m j + 1)) × ℝ) ≠ (⟨0, i⟩, 1 / 2) := by
    intro h
    have := congrArg Prod.snd h
    norm_num at this
  obtain ⟨c, ⟨hp, -⟩ | ⟨hp, -⟩⟩ := hsh (⟨0, i⟩, 0) ⟨mem_univ _, le_rfl, one_pos⟩
    (⟨0, i⟩, 1 / 2) ⟨mem_univ _, by norm_num, by norm_num⟩ hne hs
  · have := (hc c).1.1
    rw [← hp] at this
    exact lt_irrefl _ this
  · have := (hc c).2.1.1
    rw [← hp] at this
    exact lt_irrefl _ this

include hv hinj hc hsh in
/-- **Crossings of the curve.** If the curve is, at the time `t`, below its point at the time
`t'`, then `t` is a time of the passage of a dart `d` on the undercrossing strand of a crossing,
and `t'` is a time of the other passage of this crossing, the passage of the next dart
counterclockwise. The dart `d` may be taken to leave its crossing against the direction of the
curve. -/
theorem exists_dart_of_polygonCurve_lt (ε : Fin D.numCrossings → ℤˣ) {t t' : ℝ}
    (h1 : (polygonCurve (v 0) t).1 = (polygonCurve (v 0) t').1)
    (h2 : (polygonCurve (v 0) t).2 < (polygonCurve (v 0) t').2) :
    ∃ d : D.Dart, D.isOver d = false ∧ dartDirection v a b ε d = -1 ∧
      polygonParamAt m t = dartPassage a b d ∧ polygonParamAt m t' = dartPassage a b (D.rot d) := by
  have hs := (polygonCurve_fst_eq_iff v).1 h1
  rw [polygonCurve_snd, polygonCurve_snd] at h2
  have hne : polygonParamAt m t ≠ polygonParamAt m t' := fun h => by
    rw [h] at h2
    exact lt_irrefl _ h2
  obtain ⟨c, hcase⟩ := hsh _ (polygonParamAt_mem t) _ (polygonParamAt_mem t') hne hs
  obtain ⟨i, hi, hi'⟩ : ∃ i : ZMod 4, dartPassage a b (c, i) = polygonParamAt m t ∧
      dartPassage a b (c, i + 1) = polygonParamAt m t' := by
    rcases hcase with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact ⟨0, by rw [dartPassage_zero, hp], by rw [zero_add, dartPassage_one, hq]⟩
    · exact ⟨1, by rw [dartPassage_one, hp], by
        rw [show (1 : ZMod 4) + 1 = 2 from rfl, dartPassage_two, hq]⟩
  have hunder : D.isOver (c, i) = false := by
    by_contra hcon
    have := (isOver_iff_height_lt hv hinj hc c i).1 (by simpa using hcon)
    rw [hi, hi'] at this
    exact lt_asymm this h2
  rcases dartDirection_eq_one_or (ε := ε) (fun c => (hc c).2.2.2.1) (c, i) with hdir | hdir
  · refine ⟨(c, i + 2), ?_, by rw [dartDirection_add_two, hdir], ?_, ?_⟩
    · rw [show i + 2 = i + 1 + 1 by ring, D.isOver_rot, D.isOver_rot, hunder]
      rfl
    · rw [dartPassage_add_two, hi]
    · change polygonParamAt m t' = dartPassage a b (c, i + 2 + 1)
      rw [show i + 2 + 1 = i + 1 + 2 from add_right_comm _ _ _, dartPassage_add_two, hi']
  · exact ⟨(c, i), hunder, hdir, hi.symm, hi'.symm⟩

include hv hinj hc in
/-- Conversely, at the passage of a dart on the undercrossing strand the curve is below the other
passage of the crossing. -/
theorem polygonCurve_lt_of_isOver_eq_false {d : D.Dart} (hd : D.isOver d = false) :
    (polygonCurve (v 0) (polygonPlace (dartPassage a b d))).1 =
        (polygonCurve (v 0) (polygonPlace (dartPassage a b (D.rot d)))).1 ∧
      (polygonCurve (v 0) (polygonPlace (dartPassage a b d))).2 <
        (polygonCurve (v 0) (polygonPlace (dartPassage a b (D.rot d)))).2 := by
  obtain ⟨c, i⟩ := d
  have hmem : ∀ d : D.Dart, (dartPassage a b d).2 ∈ Ico (0 : ℝ) 1 := by
    intro d
    unfold dartPassage
    split_ifs
    · exact ⟨(hc d.1).1.1.le, (hc d.1).1.2⟩
    · exact ⟨(hc d.1).2.1.1.le, (hc d.1).2.1.2⟩
  have hover : D.isOver (c, i + 1) = true := by
    rw [D.isOver_rot, hd]
    rfl
  have hlt := (isOver_iff_height_lt hv hinj hc c (i + 1)).1 hover
  rw [show i + 1 + 1 = i + 2 by ring, dartPassage_add_two] at hlt
  have hsame : polygonShadow (polygonPoint v (dartPassage a b (c, i))) =
      polygonShadow (polygonPoint v (dartPassage a b (c, i + 1))) := by
    rw [dartPassage_add_one]
    unfold dartPassage
    dsimp only
    split_ifs
    · exact (hc c).2.2.1
    · exact (hc c).2.2.1.symm
  refine ⟨?_, ?_⟩
  · rw [polygonCurve_fst_eq_iff, polygonParamAt_polygonPlace (hmem _),
      polygonParamAt_polygonPlace (hmem _)]
    exact hsame
  · rw [polygonCurve_snd, polygonCurve_snd, polygonParamAt_polygonPlace (hmem _),
      polygonParamAt_polygonPlace (hmem _)]
    exact hlt

include hinj hsh in
/-- No three points of the curve lie on one vertical line: a third time at which the curve is
above or below its points at two given times, with different parameters, has the parameter of
one of these. -/
theorem polygonParamAt_eq_or_of_fst_eq {t t' t'' : ℝ}
    (h1 : (polygonCurve (v 0) t).1 = (polygonCurve (v 0) t').1)
    (hne : polygonParamAt m t ≠ polygonParamAt m t')
    (h : (polygonCurve (v 0) t'').1 = (polygonCurve (v 0) t).1) :
    polygonParamAt m t'' = polygonParamAt m t ∨ polygonParamAt m t'' = polygonParamAt m t' := by
  by_cases h' : polygonParamAt m t = polygonParamAt m t''
  · exact Or.inl h'.symm
  · exact Or.inr (eq_of_polygonShadow_eq_of_ne hinj hsh (polygonParamAt_mem t)
      (polygonParamAt_mem t') (polygonParamAt_mem t'') hne h' ((polygonCurve_fst_eq_iff v).1 h1)
      ((polygonCurve_fst_eq_iff v).1 h.symm)).symm

include hc in
/-- The shadows of the two edges through a crossing are not parallel. -/
theorem polygonTurn_dartPassage_rot_ne (d : D.Dart) :
    polygonTurn v (dartPassage a b (D.rot d)).1 (dartPassage a b d).1 ≠ 0 := by
  obtain ⟨c, i⟩ := d
  change polygonTurn v (dartPassage a b (c, i + 1)).1 (dartPassage a b (c, i)).1 ≠ 0
  rw [dartPassage_add_one]
  unfold dartPassage
  dsimp only
  split_ifs
  · rw [polygonTurn_swap, neg_ne_zero]
    exact (hc c).2.2.2.1
  · exact (hc c).2.2.2.1

include hv hinj hc hsh in
/-- **Crossings of the curve, in times.** If the curve is, at the time `t`, below its point at
the time `t'`, then `t` and `t'` are, up to periods, the places of the two passages of a crossing:
of a dart `d` on the undercrossing strand that leaves the crossing against the direction of the
curve, and of the next dart counterclockwise. -/
theorem exists_dart_eq_polygonPlace_of_polygonCurve_lt (ε : Fin D.numCrossings → ℤˣ) {t t' : ℝ}
    (h1 : (polygonCurve (v 0) t).1 = (polygonCurve (v 0) t').1)
    (h2 : (polygonCurve (v 0) t).2 < (polygonCurve (v 0) t').2) :
    ∃ (d : D.Dart) (z z' : ℤ), D.isOver d = false ∧ dartDirection v a b ε d = -1 ∧
      t = polygonPlace (dartPassage a b d) + z * ((m 0 : ℝ) + 1) ∧
      t' = polygonPlace (dartPassage a b (D.rot d)) + z' * ((m 0 : ℝ) + 1) := by
  obtain ⟨d, hunder, hdir, hp, hq⟩ := exists_dart_of_polygonCurve_lt hv hinj hc hsh ε h1 h2
  obtain ⟨z, hz⟩ := exists_eq_polygonPlace_add (m := m) t
  obtain ⟨z', hz'⟩ := exists_eq_polygonPlace_add (m := m) t'
  rw [hp] at hz
  rw [hq] at hz'
  exact ⟨d, z, z', hunder, hdir, hz, hz'⟩

include hv hinj hc hsh in
/-- **Crossings of the curve, the geometry.** If the curve is, at the time `t`, below its point
at the time `t'`, then both times lie inside edges, the shadows of the two velocities are not
parallel, and the curve meets the vertical line through the two points at no other time, up to
periods. -/
theorem polygonCurve_crossing {t t' : ℝ}
    (h1 : (polygonCurve (v 0) t).1 = (polygonCurve (v 0) t').1)
    (h2 : (polygonCurve (v 0) t).2 < (polygonCurve (v 0) t').2) :
    polygonBwd (v 0) t = -polygonFwd (v 0) t ∧ polygonBwd (v 0) t' = -polygonFwd (v 0) t' ∧
      (polygonFwd (v 0) t').1.re * (polygonFwd (v 0) t).1.im -
        (polygonFwd (v 0) t').1.im * (polygonFwd (v 0) t).1.re ≠ 0 ∧
      ∀ t'', (polygonCurve (v 0) t'').1 = (polygonCurve (v 0) t).1 →
        (∃ z : ℤ, t'' = t + z * ((m 0 : ℝ) + 1)) ∨ ∃ z : ℤ, t'' = t' + z * ((m 0 : ℝ) + 1) := by
  obtain ⟨d, -, -, hp, hq⟩ :=
    exists_dart_of_polygonCurve_lt hv hinj hc hsh (fun _ => 1) h1 h2
  have hmem : ∀ d : D.Dart, (dartPassage a b d).2 ∈ Ioo (0 : ℝ) 1 := by
    intro d
    unfold dartPassage
    split_ifs
    · exact (hc d.1).1
    · exact (hc d.1).2.1
  have ht : Int.fract t ≠ 0 := by
    have h : Int.fract t = (dartPassage a b d).2 := congrArg Prod.snd hp
    rw [h]
    exact (hmem d).1.ne'
  have ht' : Int.fract t' ≠ 0 := by
    have h : Int.fract t' = (dartPassage a b (D.rot d)).2 := congrArg Prod.snd hq
    rw [h]
    exact (hmem _).1.ne'
  have hne : polygonParamAt m t ≠ polygonParamAt m t' := fun h => by
    rw [polygonCurve_snd, polygonCurve_snd, h] at h2
    exact lt_irrefl _ h2
  refine ⟨polygonBwd_eq_neg _ ht, polygonBwd_eq_neg _ ht', ?_, fun t'' h => ?_⟩
  · rw [polygonFwd_cross, hp, hq]
    exact polygonTurn_dartPassage_rot_ne hc d
  · rcases polygonParamAt_eq_or_of_fst_eq hinj hsh h1 hne h with h' | h'
    · exact Or.inl (polygonParamAt_eq_iff.1 h'.symm)
    · exact Or.inr (polygonParamAt_eq_iff.1 h'.symm)

include hv hinj hc in
/-- At every time of the passage of a dart on the undercrossing strand, the curve is below
another of its points. -/
theorem exists_polygonCurve_lt_of_isOver_eq_false {d : D.Dart} (hd : D.isOver d = false)
    (z : ℤ) :
    ∃ t', (polygonCurve (v 0) t').1 =
        (polygonCurve (v 0) (polygonPlace (dartPassage a b d) + z * ((m 0 : ℝ) + 1))).1 ∧
      (polygonCurve (v 0) (polygonPlace (dartPassage a b d) + z * ((m 0 : ℝ) + 1))).2 <
        (polygonCurve (v 0) t').2 := by
  have h := polygonCurve_lt_of_isOver_eq_false hv hinj hc hd
  have hper := (polygonCurve_periodic (v 0)).int_mul z (polygonPlace (dartPassage a b d))
  rw [hper]
  exact ⟨_, h.1.symm, h.2⟩

end Knot

end Diagram
