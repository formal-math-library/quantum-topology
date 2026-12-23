import Canon.Lemmas.Surface.RoundDouble
import Canon.Lemmas.Surface.TorusTunnel
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeHandle

/-!
# The torus with a vertical tunnel has genus two

`Surface.TorusTunnel.carrier` is the torus of revolution without two opposite caps, together with
the wall of the vertical tunnel between their rims.  Here it is shown to be a closed surface of
genus two (`Checks.TunnelGenus.isOfType_carrier`).

The surface is mapped to the double of the unit disc with two round holes, of radius `1/3` about
the origin and of radius `1/10` about `(2/3, 0)`.  What is left of the torus goes to the part of
the double at distance at least `1/6` from the vertical line through `(2/3, 0)`, by a change of the
heights.  The wall goes to the rest: a point of the wall moves towards the axis of the tunnel, the
further the closer it is to the horizontal plane.
-/

open Set Topology Function Surface Surface.TorusTunnel

noncomputable section

namespace Checks.TunnelGenus

/-- The defining function of the unit disc with two round holes, of radius `1/3` about the origin
and of radius `1/10` about `(2/3, 0)`. -/
abbrev height : EuclideanSpace ℝ (Fin 2) → ℝ :=
  roundProfile ![!₂[0, 0], !₂[2 / 3, 0]] ![1 / 3, 1 / 10]

/-- A point lies on the double of the disc with two holes exactly when the square of its height is
the profile of the torus times the defining function of the second hole. -/
theorem mem_doubleSet_height {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ doubleSet height ↔ q 2 ^ 2 = profile (q 0) (q 1) * (axisDist q - 1 / 100) := by
  have h : height !₂[q 0, q 1] = profile (q 0) (q 1) * (axisDist q - 1 / 100) := by
    simp only [height, roundProfile, Fin.prod_univ_two, norm_sq_fin_two, profile, axisDist,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [doubleSet, mem_ofPred_eq, h]

/-- The double of the disc with two holes has genus two. -/
theorem isOfType_doubleSet_height : IsOfType ↥(doubleSet height) 2 0 0 := by
  obtain ⟨e⟩ := nonempty_homeomorph_doubleSet_roundProfile ![!₂[0, 0], !₂[2 / 3, 0]]
    ![1 / 3, 1 / 10] (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> simp [norm_axis_point] <;> norm_num)
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp [dist_axis_point] at hij ⊢ <;> norm_num)
  exact isOfType_of_homeomorph_standard e

/-! ### The two parts of the surface in the double -/

/-- The map from the torus to space that changes the height of a point by the square root of the
defining function of the second hole. -/
def outerMap (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  point₃ (q 0) (q 1) (q 2 * √(axisDist q - 1 / 100))

/-- The height of a point of the wall of the tunnel, from `-1` on the lower sheet of the torus to
`1` on the upper sheet. -/
def level (q : EuclideanSpace ℝ (Fin 3)) : ℝ := q 2 / √(profile (q 0) (q 1))

/-- The distance from the axis of the tunnel to which a point of the wall of level `t` moves. -/
def radius (t : ℝ) : ℝ := √(1 / 100 + 4 / 225 * t ^ 2)

/-- The map from the wall of the tunnel to space that moves a point of level `t` to the distance
`radius t` from the axis and puts it on the double. -/
def innerMap (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  point₃ (2 / 3 + 6 * radius (level q) * (q 0 - 2 / 3)) (6 * radius (level q) * q 1)
    (2 / 15 * level q * √(profile (2 / 3 + 6 * radius (level q) * (q 0 - 2 / 3))
      (6 * radius (level q) * q 1)))

/-- The distances `radius t` are positive. -/
theorem radius_pos (t : ℝ) : 0 < radius t := Real.sqrt_pos.2 (by positivity)

/-- The square of the distance `radius t`. -/
theorem radius_sq (t : ℝ) : radius t ^ 2 = 1 / 100 + 4 / 225 * t ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The outer map keeps the distance from the axis of the tunnel. -/
theorem axisDist_outerMap (q : EuclideanSpace ℝ (Fin 3)) : axisDist (outerMap q) = axisDist q := by
  simp only [axisDist, outerMap, point₃_zero, point₃_one]

/-- The squared distance from the axis of the image of a point of the wall. -/
theorem axisDist_innerMap {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ wall) :
    axisDist (innerMap q) = 1 / 100 + 4 / 225 * level q ^ 2 := by
  have h : (q 0 - 2 / 3) ^ 2 + q 1 ^ 2 = 1 / 36 := hq.1
  have e : axisDist (innerMap q) =
      36 * radius (level q) ^ 2 * ((q 0 - 2 / 3) ^ 2 + q 1 ^ 2) := by
    simp only [axisDist, innerMap, point₃_zero, point₃_one]
    ring
  rw [e, h, radius_sq]
  ring

/-- On the wall of the tunnel the square of the level is at most one. -/
theorem level_sq_le {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ wall) : level q ^ 2 ≤ 1 := by
  have hp := profile_pos_of_axisDist hq.1
  rw [level, div_pow, Real.sq_sqrt hp.le]
  exact (div_le_one hp).2 hq.2

/-- The height of a point of the wall is its level times the square root of the profile. -/
theorem level_mul_sqrt {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ wall) :
    level q * √(profile (q 0) (q 1)) = q 2 :=
  div_mul_cancel₀ _ (Real.sqrt_pos.2 (profile_pos_of_axisDist hq.1)).ne'

/-- A point of the wall whose level has square one lies on the torus. -/
theorem mem_torusPart_of_level {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ wall)
    (h : level q ^ 2 = 1) : q ∈ torusPart := by
  have hp := profile_pos_of_axisDist hq.1
  refine mem_torusPart.2 ⟨mem_standard_one.2 ?_, hq.1.ge⟩
  rw [← level_mul_sqrt hq, mul_pow, h, one_mul, Real.sq_sqrt hp.le]

/-- The profile is positive under the image of a point of the wall. -/
theorem profile_innerMap_pos {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ wall) :
    0 < profile (innerMap q 0) (innerMap q 1) := by
  refine profile_pos ?_
  have h1 := axisDist_innerMap hq
  have h2 := level_sq_le hq
  unfold axisDist at h1
  rw [h1]
  linarith

/-- The height of the image of a point of the wall. -/
theorem innerMap_two (q : EuclideanSpace ℝ (Fin 3)) :
    innerMap q 2 = 2 / 15 * level q * √(profile (innerMap q 0) (innerMap q 1)) := by
  simp only [innerMap, point₃_zero, point₃_one, point₃_two]

/-- On the rims of the tunnel the two maps agree. -/
theorem outerMap_eq_innerMap {q : EuclideanSpace ℝ (Fin 3)} (ha : q ∈ torusPart) (hb : q ∈ wall) :
    outerMap q = innerMap q := by
  have hp := profile_pos_of_axisDist hb.1
  have hl : level q ^ 2 = 1 := by
    rw [level, div_pow, Real.sq_sqrt hp.le, TorusTunnel.mem_standard_one.1 ha.1, div_self hp.ne']
  have hr : radius (level q) = 1 / 6 := by
    rw [radius, hl, show (1 / 100 + 4 / 225 * 1 : ℝ) = (1 / 6) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hd : √(axisDist q - 1 / 100) = 2 / 15 := by
    rw [(mem_wall.1 hb).1, show (1 / 36 - 1 / 100 : ℝ) = (2 / 15) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have e0 : 2 / 3 + 6 * (1 / 6) * (q 0 - 2 / 3) = q 0 := by ring
  have e1 : 6 * (1 / 6) * q 1 = q 1 := by ring
  rw [outerMap, innerMap, hr, hd, e0, e1, mul_assoc, level_mul_sqrt hb, mul_comm]

/-- The outer map is injective on what is left of the torus. -/
theorem injective_outerMap : Injective fun q : ↥torusPart => outerMap q := by
  intro q q' h
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  simp only [outerMap, point₃_zero, point₃_one, point₃_two] at h0 h1 h2
  have hd : axisDist q = axisDist q' := by rw [axisDist, axisDist, h0, h1]
  have hq : 1 / 36 ≤ axisDist (q' : EuclideanSpace ℝ (Fin 3)) := (mem_torusPart.1 q'.2).2
  rw [hd] at h2
  have h2' := mul_right_cancel₀ (Real.sqrt_pos.2 (by linarith)).ne' h2
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2'

/-- The inner map is injective on the wall of the tunnel. -/
theorem injective_innerMap : Injective fun q : ↥wall => innerMap q := by
  intro q q' h
  have h' : innerMap q = innerMap q' := h
  have h2 : innerMap q 2 = innerMap q' 2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h'
  rw [innerMap_two q, innerMap_two q', h'] at h2
  have hl : level q = level q' := by
    have := mul_right_cancel₀ (Real.sqrt_pos.2 (profile_innerMap_pos q'.2)).ne' h2
    linarith
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h'
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h'
  simp only [innerMap, point₃_zero, point₃_one, hl] at h0 h1
  have hr : 6 * radius (level (q' : EuclideanSpace ℝ (Fin 3))) ≠ 0 :=
    (mul_pos (by norm_num) (radius_pos _)).ne'
  have e0 : (q : EuclideanSpace ℝ (Fin 3)) 0 = (q' : EuclideanSpace ℝ (Fin 3)) 0 := by
    have := mul_left_cancel₀ hr (add_left_cancel h0)
    linarith
  have e1 : (q : EuclideanSpace ℝ (Fin 3)) 1 = (q' : EuclideanSpace ℝ (Fin 3)) 1 :=
    mul_left_cancel₀ hr h1
  ext i
  fin_cases i
  · exact e0
  · exact e1
  · change (q : EuclideanSpace ℝ (Fin 3)) 2 = (q' : EuclideanSpace ℝ (Fin 3)) 2
    rw [← level_mul_sqrt q.2, ← level_mul_sqrt q'.2, hl, e0, e1]

/-- The two maps take a common value only at a point of the rims. -/
theorem eq_of_outerMap_eq_innerMap {q q' : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ torusPart)
    (hq' : q' ∈ wall) (h : outerMap q = innerMap q') : q = q' := by
  have h1 := axisDist_innerMap hq'
  rw [← h, axisDist_outerMap] at h1
  have h2 := (mem_torusPart.1 hq).2
  have h3 := level_sq_le hq'
  have h4 : q' ∈ torusPart := mem_torusPart_of_level hq' (by linarith)
  rw [← outerMap_eq_innerMap h4 hq'] at h
  exact congrArg Subtype.val (injective_outerMap (a₁ := ⟨q, hq⟩) (a₂ := ⟨q', h4⟩) h)

/-- The outer map is continuous. -/
theorem continuous_outerMap : Continuous outerMap :=
  continuous_point₃ (continuous_coord 0) (continuous_coord 1)
    ((continuous_coord 2).mul (continuous_axisDist.sub continuous_const).sqrt)

/-- The inner map is continuous on the wall of the tunnel. -/
theorem continuous_innerMap : Continuous fun q : ↥wall => innerMap q := by
  have hc : ∀ i, Continuous fun q : ↥wall => (q : EuclideanSpace ℝ (Fin 3)) i := fun i =>
    (continuous_coord i).comp continuous_subtype_val
  have hl : Continuous fun q : ↥wall => level q :=
    (hc 2).div (continuous_profile (hc 0) (hc 1)).sqrt fun q =>
      (Real.sqrt_pos.2 (profile_pos_of_axisDist q.2.1)).ne'
  have hr : Continuous fun q : ↥wall => 6 * radius (level q) :=
    continuous_const.mul (continuous_const.add (continuous_const.mul (hl.pow 2))).sqrt
  have h0 : Continuous fun q : ↥wall =>
      2 / 3 + 6 * radius (level q) * ((q : EuclideanSpace ℝ (Fin 3)) 0 - 2 / 3) :=
    continuous_const.add (hr.mul ((hc 0).sub continuous_const))
  have h1 : Continuous fun q : ↥wall =>
      6 * radius (level q) * (q : EuclideanSpace ℝ (Fin 3)) 1 := hr.mul (hc 1)
  exact continuous_point₃ h0 h1 ((continuous_const.mul hl).mul (continuous_profile h0 h1).sqrt)

/-- The images of the two maps make up the double of the disc with two holes. -/
theorem range_union_range :
    range (fun q : ↥torusPart => outerMap q) ∪ range (fun q : ↥wall => innerMap q) =
      doubleSet height := by
  apply Subset.antisymm
  · rintro _ (⟨q, rfl⟩ | ⟨q, rfl⟩)
    · have h := (mem_torusPart.1 q.2).2
      rw [mem_doubleSet_height, axisDist_outerMap]
      simp only [outerMap, point₃_zero, point₃_one, point₃_two]
      rw [mul_pow, Real.sq_sqrt (by linarith),
        TorusTunnel.mem_standard_one.1 (mem_torusPart.1 q.2).1]
    · rw [mem_doubleSet_height, innerMap_two, axisDist_innerMap q.2, mul_pow,
        Real.sq_sqrt (profile_innerMap_pos q.2).le]
      ring
  · intro p hp
    rw [mem_doubleSet_height] at hp
    rcases le_or_gt (1 / 36) (axisDist p) with h | h
    · -- the part that comes from the torus
      have hs : 0 < √(axisDist p - 1 / 100) := Real.sqrt_pos.2 (by linarith)
      have e : axisDist (point₃ (p 0) (p 1) (p 2 / √(axisDist p - 1 / 100))) = axisDist p := by
        simp only [axisDist, point₃_zero, point₃_one]
      have hm : point₃ (p 0) (p 1) (p 2 / √(axisDist p - 1 / 100)) ∈ torusPart := by
        refine mem_torusPart.2 ⟨?_, e ▸ h⟩
        rw [TorusTunnel.mem_standard_one, point₃_zero, point₃_one, point₃_two, div_pow,
          Real.sq_sqrt (by linarith), hp, mul_div_cancel_right₀ _ (by linarith)]
      refine Or.inl ⟨⟨_, hm⟩, Eq.trans ?_ (point₃_eta p)⟩
      change outerMap (point₃ (p 0) (p 1) (p 2 / √(axisDist p - 1 / 100))) = _
      rw [outerMap, e, point₃_zero, point₃_one, point₃_two, div_mul_cancel₀ _ hs.ne']
    · -- the part that comes from the wall
      have hP : 0 < profile (p 0) (p 1) := profile_pos (h.trans (by norm_num))
      have hs := Real.sqrt_pos.2 hP
      have hd : 1 / 100 ≤ axisDist p := by
        by_contra hlt
        nlinarith [sq_nonneg (p 2), not_le.1 hlt]
      obtain ⟨t, ht⟩ : ∃ t, t = 15 / 2 * (p 2 / √(profile (p 0) (p 1))) := ⟨_, rfl⟩
      have ht2 : t ^ 2 = 225 / 4 * (axisDist p - 1 / 100) := by
        rw [ht, mul_pow, div_pow (p 2), Real.sq_sqrt hP.le, hp, mul_div_cancel_left₀ _ hP.ne']
        norm_num
      have hr2 : radius t ^ 2 = axisDist p := by
        rw [radius_sq, ht2]
        ring
      have hr := radius_pos t
      obtain ⟨x, hx⟩ : ∃ x, x = 2 / 3 + (p 0 - 2 / 3) / (6 * radius t) := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y, y = p 1 / (6 * radius t) := ⟨_, rfl⟩
      have hx' : 2 / 3 + 6 * radius t * (x - 2 / 3) = p 0 := by
        rw [hx]
        field_simp
        ring
      have hy' : 6 * radius t * y = p 1 := by
        rw [hy]
        field_simp
      have hxy : (x - 2 / 3) ^ 2 + y ^ 2 = 1 / 36 := by
        have e : 36 * radius t ^ 2 * ((x - 2 / 3) ^ 2 + y ^ 2) = axisDist p := by
          rw [axisDist, ← hx', ← hy']
          ring
        rw [hr2] at e
        have : 0 < axisDist p := by linarith
        have e' : axisDist p * (36 * ((x - 2 / 3) ^ 2 + y ^ 2)) = axisDist p * 1 := by linarith
        linarith [mul_left_cancel₀ this.ne' e']
      have hQ : 0 < profile x y := profile_pos (by rw [hxy]; norm_num)
      have hw : point₃ x y (t * √(profile x y)) ∈ wall := by
        refine mem_wall.2 ⟨by simpa only [axisDist, point₃_zero, point₃_one] using hxy, ?_⟩
        rw [point₃_zero, point₃_one, point₃_two, mul_pow, Real.sq_sqrt hQ.le]
        have : t ^ 2 ≤ 1 := by linarith
        nlinarith
      have hl : level (point₃ x y (t * √(profile x y))) = t := by
        rw [level, point₃_zero, point₃_one, point₃_two,
          mul_div_cancel_right₀ _ (Real.sqrt_pos.2 hQ).ne']
      refine Or.inr ⟨⟨_, hw⟩, ?_⟩
      refine Eq.trans ?_ (point₃_eta p)
      change innerMap _ = _
      rw [innerMap, hl, point₃_zero, point₃_one, hx', hy', ht]
      congr 1
      field_simp

/-- **The torus with a vertical tunnel has genus two.**  What is left of the torus of revolution
when two opposite caps are removed, together with the wall of the tunnel between their rims, is a
closed surface of genus two. -/
theorem isOfType_carrier : IsOfType ↥carrier 2 0 0 := by
  have hA : IsCompact torusPart :=
    (isCompact_standard 1).inter_right (isClosed_le continuous_const continuous_axisDist)
  have hB : IsCompact wall := by
    have h : wall = (fun p : Circle × ℝ => wallParam p.1 p.2) '' (univ ×ˢ Icc (-1) 1) := by
      ext q
      constructor
      · intro hq
        obtain ⟨z, t, ht, rfl⟩ := exists_wallParam_eq hq
        exact ⟨(z, t), ⟨mem_univ _, abs_le.1 ((sq_le_one_iff_abs_le_one t).1 ht)⟩, rfl⟩
      · rintro ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
        exact wallParam_mem_wall z ((sq_le_one_iff_abs_le_one t).2 (abs_le.2 ht))
    rw [h]
    exact (isCompact_univ.prod isCompact_Icc).image continuous_wallParam
  obtain ⟨Ψ, -, -⟩ := exists_homeomorph_union_of_agree hA hB
    (continuous_outerMap.comp continuous_subtype_val) continuous_innerMap injective_outerMap
    injective_innerMap (fun q ha hb => outerMap_eq_innerMap ha hb)
    fun q q' h => eq_of_outerMap_eq_innerMap q.2 q'.2 h
  exact isOfType_doubleSet_height.of_homeomorph
    (Ψ.trans (Homeomorph.setCongr range_union_range)).symm

end Checks.TunnelGenus
