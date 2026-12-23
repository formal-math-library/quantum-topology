/-
Circles about the axis of the solid cylinder, stretched level by level.
-/
import Canon.BarNatan.CylinderCobordism

/-!
# Stretching the solid cylinder about its axis

Let `a t` and `b t` be two radii, smaller than `1`, that vary continuously with the level `t` of the
solid cylinder, vanish at the same levels and agree at the bottom and at the top.  There is a
homeomorphism of the cylinder that keeps every level, the axis and every point of the boundary, and
carries the circle of radius `a t` to the circle of radius `b t` at each level `t`.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_bijOn_radial`.
-/

open Set Metric BarNatan.CylinderCobordism
open scoped Topology

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

/-- The factor by which the points at the distance `r` from the centre of the unit disc are
stretched so that the circle of radius `a` goes to the circle of radius `b`. -/
def stretchFactor (a b r : ℝ) : ℝ :=
  1 + (b - a) * ((1 - max r a) / ((1 - a) * max r a))

variable {a b r : ℝ}

/-- Nothing is stretched if the two circles agree. -/
theorem stretchFactor_self (a r : ℝ) : stretchFactor a a r = 1 := by
  rw [stretchFactor, sub_self, zero_mul, add_zero]

/-- Inside the circle the factor is constant. -/
theorem stretchFactor_of_le (ha : 0 < a) (ha1 : a < 1) (h : r ≤ a) :
    stretchFactor a b r = b / a := by
  have h1 : 1 - a ≠ 0 := by linarith
  rw [stretchFactor, max_eq_right h]
  field_simp
  ring

/-- Outside the circle the distance from the boundary is stretched by a constant factor. -/
theorem stretchFactor_mul_of_ge (ha : 0 < a) (ha1 : a < 1) (h : a ≤ r) :
    stretchFactor a b r * r = 1 - (1 - r) * (1 - b) / (1 - a) := by
  have h1 : 1 - a ≠ 0 := by linarith
  have h2 : r ≠ 0 := by linarith
  rw [stretchFactor, max_eq_left h]
  field_simp
  ring

/-- The stretched disc is the disc, stretching back is the inverse, and the circle of radius `a`
goes to the circle of radius `b`. -/
theorem stretchFactor_mul_mem (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1)
    (hab : a = 0 ↔ b = 0) (hr : r ∈ Icc (0 : ℝ) 1) :
    0 < stretchFactor a b r ∧ stretchFactor a b r * r ≤ 1 ∧
      stretchFactor b a (stretchFactor a b r * r) * stretchFactor a b r = 1 ∧
      (stretchFactor a b r * r = b ↔ r = a) := by
  rcases ha.1.eq_or_lt with h0 | h0
  · obtain rfl := hab.1 h0.symm
    rw [← h0, stretchFactor_self, stretchFactor_self, one_mul]
    exact ⟨one_pos, hr.2, one_mul 1, Iff.rfl⟩
  have h0' : 0 < b := hb.1.lt_of_ne fun h => h0.ne' (hab.2 h.symm)
  have h1 : 0 < 1 - a := sub_pos.2 ha.2
  have h1' : 0 < 1 - b := sub_pos.2 hb.2
  rcases le_total r a with h | h
  · have h2 : b / a * r ≤ b := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h0]
      exact mul_le_mul_of_nonneg_left h h0'.le
    rw [stretchFactor_of_le h0 ha.2 h, stretchFactor_of_le h0' hb.2 h2]
    refine ⟨by positivity, h2.trans hb.2.le, by field_simp, ?_⟩
    rw [div_mul_eq_mul_div, div_eq_iff h0.ne', mul_right_inj' h0'.ne']
  · have h3 := stretchFactor_mul_of_ge (b := b) h0 ha.2 h
    have hr0 : 0 < r := h0.trans_le h
    have h4 : (1 - r) * (1 - b) / (1 - a) ≤ 1 - b := by
      rw [div_le_iff₀ h1]
      nlinarith
    have h5 : 0 ≤ (1 - r) * (1 - b) / (1 - a) :=
      div_nonneg (mul_nonneg (sub_nonneg.2 hr.2) h1'.le) h1.le
    have h6 := stretchFactor_mul_of_ge (b := a) (r := stretchFactor a b r * r) h0' hb.2
      (by linarith)
    refine ⟨(mul_pos_iff_of_pos_right hr0).1 (by linarith), by linarith, ?_, ?_⟩
    · refine mul_right_cancel₀ hr0.ne' ?_
      rw [one_mul, mul_assoc, h6, h3]
      field_simp
      ring
    · rw [h3, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', eq_comm, div_eq_iff h1.ne']
      constructor
      · intro h7
        have := mul_right_cancel₀ h1'.ne' (h7.trans (mul_comm _ _))
        linarith
      · rintro rfl
        ring

/-- A point is moved by less than the two radii differ. -/
theorem norm_stretchFactor_smul_sub_le (ha : a ∈ Ico (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖stretchFactor a b ‖z‖ • z - z‖ ≤ |b - a| := by
  have h1 : 0 < 1 - a := sub_pos.2 ha.2
  set m : ℝ := max ‖z‖ a with hm
  have h2 : 0 ≤ m := (norm_nonneg z).trans (le_max_left _ _)
  have h3 : stretchFactor a b ‖z‖ • z - z = ((b - a) * ((1 - m) / ((1 - a) * m))) • z := by
    rw [stretchFactor, add_smul, one_smul, add_sub_cancel_left]
  have h4 : 0 ≤ (1 - m) / ((1 - a) * m) :=
    div_nonneg (sub_nonneg.2 (max_le hz ha.2.le)) (mul_nonneg h1.le h2)
  rw [h3, norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg h4, mul_assoc]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rw [div_mul_eq_mul_div]
  refine div_le_one_of_le₀ (mul_le_mul ?_ (le_max_left _ _) (norm_nonneg z) h1.le)
    (mul_nonneg h1.le h2)
  exact sub_le_sub_left (le_max_right _ _) 1

/-- **Circles about the axis, stretched level by level.**  There is a homeomorphism of the solid
cylinder that keeps the levels, the axis and the boundary and carries the circle of radius `a t` to
the circle of radius `b t` at each level `t`. -/
theorem exists_bijOn_radial {a b : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 1))
    (hb : ContinuousOn b (Icc 0 1)) (ha' : ∀ t ∈ Icc (0 : ℝ) 1, a t ∈ Ico (0 : ℝ) 1)
    (hb' : ∀ t ∈ Icc (0 : ℝ) 1, b t ∈ Ico (0 : ℝ) 1)
    (hab : ∀ t ∈ Icc (0 : ℝ) 1, a t = 0 ↔ b t = 0) (h0 : a 0 = b 0) (h1 : a 1 = b 1) :
    ∃ h : ℂ × ℝ → ℂ × ℝ, ContinuousOn h solidCylinder ∧ BijOn h solidCylinder solidCylinder ∧
      (∀ q ∈ solidCylinder, ‖q.1‖ = 1 ∨ q.2 = 0 ∨ q.2 = 1 → h q = q) ∧ (∀ q, (h q).2 = q.2) ∧
      (∀ t, h (0, t) = (0, t)) ∧ ∀ q ∈ solidCylinder, ‖(h q).1‖ = b q.2 ↔ ‖q.1‖ = a q.2 := by
  have hr : ∀ q ∈ solidCylinder, ‖q.1‖ ∈ Icc (0 : ℝ) 1 := fun q hq =>
    ⟨norm_nonneg _, mem_closedBall_zero_iff.1 hq.1⟩
  have hn : ∀ {c d : ℝ} (z : ℂ), c ∈ Ico (0 : ℝ) 1 → d ∈ Ico (0 : ℝ) 1 → (c = 0 ↔ d = 0) →
      ‖z‖ ∈ Icc (0 : ℝ) 1 → ‖stretchFactor c d ‖z‖ • z‖ = stretchFactor c d ‖z‖ * ‖z‖ :=
    fun z hc hd hcd hz => by
      rw [norm_smul, Real.norm_of_nonneg (stretchFactor_mul_mem hc hd hcd hz).1.le]
  have key : ∀ {a b : ℝ → ℝ}, (∀ t ∈ Icc (0 : ℝ) 1, a t ∈ Ico (0 : ℝ) 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, b t ∈ Ico (0 : ℝ) 1) → (∀ t ∈ Icc (0 : ℝ) 1, a t = 0 ↔ b t = 0) →
      MapsTo (fun q : ℂ × ℝ => (stretchFactor (a q.2) (b q.2) ‖q.1‖ • q.1, q.2)) solidCylinder
        solidCylinder ∧
      LeftInvOn (fun q : ℂ × ℝ => (stretchFactor (b q.2) (a q.2) ‖q.1‖ • q.1, q.2))
        (fun q : ℂ × ℝ => (stretchFactor (a q.2) (b q.2) ‖q.1‖ • q.1, q.2)) solidCylinder := by
    intro a b ha' hb' hab
    have h : ∀ q ∈ solidCylinder, _ := fun q hq =>
      stretchFactor_mul_mem (ha' _ hq.2) (hb' _ hq.2) (hab _ hq.2) (hr q hq)
    refine ⟨fun q hq => ⟨mem_closedBall_zero_iff.2 ?_, hq.2⟩, fun q hq => Prod.ext ?_ rfl⟩
    · exact (hn _ (ha' _ hq.2) (hb' _ hq.2) (hab _ hq.2) (hr q hq)).trans_le (h q hq).2.1
    · show stretchFactor (b q.2) (a q.2) ‖stretchFactor (a q.2) (b q.2) ‖q.1‖ • q.1‖ •
        stretchFactor (a q.2) (b q.2) ‖q.1‖ • q.1 = q.1
      rw [hn _ (ha' _ hq.2) (hb' _ hq.2) (hab _ hq.2) (hr q hq), smul_smul, (h q hq).2.2.1,
        one_smul]
  refine ⟨fun q => (stretchFactor (a q.2) (b q.2) ‖q.1‖ • q.1, q.2), ?_,
    InvOn.bijOn ⟨(key ha' hb' hab).2, (key hb' ha' fun t ht => (hab t ht).symm).2⟩
      (key ha' hb' hab).1 (key hb' ha' fun t ht => (hab t ht).symm).1,
    fun q hq h => Prod.ext ?_ rfl, fun _ => rfl, fun t => Prod.ext (smul_zero _) rfl,
    fun q hq => ?_⟩
  · refine ContinuousOn.prodMk (fun q hq => ?_) continuousOn_snd
    have ha2 : ContinuousWithinAt (fun q : ℂ × ℝ => a q.2) solidCylinder q :=
      (ha _ hq.2).comp continuousWithinAt_snd fun p hp => hp.2
    have hb2 : ContinuousWithinAt (fun q : ℂ × ℝ => b q.2) solidCylinder q :=
      (hb _ hq.2).comp continuousWithinAt_snd fun p hp => hp.2
    have hz : ContinuousWithinAt (fun q : ℂ × ℝ => q.1) solidCylinder q := continuousWithinAt_fst
    rcases (ha' _ hq.2).1.eq_or_lt with h | h
    · have h2 : b q.2 - a q.2 = 0 := by rw [← h, (hab _ hq.2).1 h.symm, sub_zero]
      have h3 : Filter.Tendsto (fun p : ℂ × ℝ => stretchFactor (a p.2) (b p.2) ‖p.1‖ • p.1 - p.1)
          (𝓝[solidCylinder] q) (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun p : ℂ × ℝ => |b p.2 - a p.2|) ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with p hp
          exact norm_stretchFactor_smul_sub_le (ha' _ hp.2) (hr p hp).2
        · have := (hb2.sub ha2).abs
          rwa [ContinuousWithinAt, Pi.sub_apply, h2, abs_zero] at this
      have h4 := h3.add hz
      have h5 : stretchFactor (a q.2) (b q.2) ‖q.1‖ = 1 := by
        rw [stretchFactor, h2, zero_mul, add_zero]
      rw [ContinuousWithinAt, h5, one_smul]
      simpa using h4
    · have h2 : (1 - a q.2) * max ‖q.1‖ (a q.2) ≠ 0 :=
        mul_ne_zero (sub_pos.2 (ha' _ hq.2).2).ne' (h.trans_le (le_max_right _ _)).ne'
      have h3 : ContinuousWithinAt (fun q : ℂ × ℝ => max ‖q.1‖ (a q.2)) solidCylinder q :=
        hz.norm.max ha2
      exact ((continuousWithinAt_const.add ((hb2.sub ha2).mul ((continuousWithinAt_const.sub h3).div
        ((continuousWithinAt_const.sub ha2).mul h3) h2))).smul hz)
  · have h2 : stretchFactor (a q.2) (b q.2) ‖q.1‖ = 1 := by
      rcases h with h | h | h
      · rw [stretchFactor, h, max_eq_left (ha' _ hq.2).2.le, sub_self, zero_div, mul_zero, add_zero]
      · rw [h, h0, stretchFactor_self]
      · rw [h, h1, stretchFactor_self]
    show stretchFactor (a q.2) (b q.2) ‖q.1‖ • q.1 = q.1
    rw [h2, one_smul]
  · show ‖stretchFactor (a q.2) (b q.2) ‖q.1‖ • q.1‖ = b q.2 ↔ _
    rw [hn _ (ha' _ hq.2) (hb' _ hq.2) (hab _ hq.2) (hr q hq)]
    exact (stretchFactor_mul_mem (ha' _ hq.2) (hb' _ hq.2) (hab _ hq.2) (hr q hq)).2.2.2

end ComparisonTheorems.WehrliEmbedded
