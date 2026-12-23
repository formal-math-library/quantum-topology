/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Spanning.LoopRadii

/-!
# The collapse of the coupon of the loops

Turning every circle about the centre of the first hole collapses the sector of the coupon onto a
segment of the axis, by a map of space that keeps the handlebody and is one-to-one off the
coupon.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.loopCore`: the circles of the loops and the segment.
* `FieldTheoryResults.SurgeryHQFT.loopSupport`: the circles of the loops and the sector of the coupon.
* `FieldTheoryResults.SurgeryHQFT.loopCollapse`: the map.

## Main results

* `FieldTheoryResults.SurgeryHQFT.loopCollapse_mem_core_iff`: what goes onto the core.
* `FieldTheoryResults.SurgeryHQFT.loopCollapse_injOn`, `FieldTheoryResults.SurgeryHQFT.exists_loopCollapse_eq`.
-/

open Set SkeinStructure.GraphBasis Filter
open scoped Topology

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-! ### The fold of the angle -/

/-- The angle to take off: the angle itself in the quarter about `0`, none from a right angle
on. -/
def fold (α : ℝ) : ℝ :=
  max (min α (max 0 (Real.pi / 2 - α))) (min 0 (-(Real.pi / 2) - α))

/-- The fold is continuous. -/
theorem continuous_fold : Continuous fold := by
  unfold fold; fun_prop

/-- The fold moves no faster than the angle. -/
theorem abs_fold_sub_le (a b : ℝ) : |fold b - fold a| ≤ |b - a| := by
  have h₁ : |max 0 (Real.pi / 2 - b) - max 0 (Real.pi / 2 - a)| ≤ |b - a| :=
    (abs_max_sub_max_le_max _ _ _ _).trans (by simp [abs_sub_comm])
  have h₂ : |min b (max 0 (Real.pi / 2 - b)) - min a (max 0 (Real.pi / 2 - a))| ≤ |b - a| :=
    (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl h₁)
  have h₃ : |min 0 (-(Real.pi / 2) - b) - min 0 (-(Real.pi / 2) - a)| ≤ |b - a| :=
    (abs_min_sub_min_le_max _ _ _ _).trans (by simp [abs_sub_comm])
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le h₂ h₃)

/-- The fold of a positive angle. -/
theorem fold_of_nonneg {α : ℝ} (h : 0 ≤ α) : fold α = min α (max 0 (Real.pi / 2 - α)) := by
  rw [fold, max_eq_left ((min_le_left _ _).trans (le_min h (le_max_left _ _)))]

/-- The fold is odd. -/
theorem fold_neg (α : ℝ) : fold (-α) = -fold α := by
  rcases le_total 0 α with h | h
  · rw [fold_of_nonneg h, fold, min_eq_left ((neg_nonpos.2 h).trans (le_max_left _ _)),
      ← max_neg_neg, ← min_neg_neg, neg_zero, neg_sub']
  · rw [fold_of_nonneg (neg_nonneg.2 h), fold, min_eq_left (h.trans (le_max_left _ _)),
      ← min_neg_neg, ← max_neg_neg, neg_zero]
    ring_nf

/-- The fold lies between `0` and the angle. -/
theorem fold_mem_of_nonneg {α : ℝ} (h : 0 ≤ α) : fold α ∈ Icc 0 α := by
  rw [fold_of_nonneg h]
  exact ⟨le_min h (le_max_left _ _), min_le_left _ _⟩

/-- The fold is the angle exactly up to half a right angle. -/
theorem fold_eq_self_iff {α : ℝ} : fold α = α ↔ |α| ≤ Real.pi / 4 := by
  suffices key : ∀ α, 0 ≤ α → (fold α = α ↔ α ≤ Real.pi / 4) by
    rcases le_total 0 α with h | h
    · rw [abs_of_nonneg h, key α h]
    · rw [abs_of_nonpos h, ← key _ (neg_nonneg.2 h), fold_neg, neg_inj]
  intro α h
  rw [fold_of_nonneg h, min_eq_left_iff, le_max_iff]
  constructor
  · rintro (h' | h') <;> linarith [Real.pi_pos]
  · exact fun h' => Or.inr (by linarith)

/-- From a right angle on nothing is taken off. -/
theorem fold_eq_zero {α : ℝ} (h : Real.pi / 2 ≤ |α|) : fold α = 0 := by
  suffices key : ∀ α, Real.pi / 2 ≤ α → fold α = 0 by
    rcases le_total 0 α with h' | h'
    · exact key α (by rwa [abs_of_nonneg h'] at h)
    · have := key (-α) (by rwa [abs_of_nonpos h'] at h)
      rwa [fold_neg, neg_eq_zero] at this
  intro α h
  have : 0 ≤ α := le_trans (by positivity) h
  rw [fold_of_nonneg this, max_eq_left (by linarith), min_eq_right this]

/-- Off the quarter about `0` the angle less its fold grows. -/
theorem strict_sub_fold {a b : ℝ} (hab : a < b) (h : a - fold a = b - fold b) :
    a - fold a = 0 := by
  suffices key : ∀ a b, Real.pi / 4 < b → a < b → a - fold a < b - fold b by
    by_contra hne
    rcases lt_or_ge (Real.pi / 4) b with hb | hb
    · exact (key a b hb hab).ne h
    · rcases lt_or_ge a (-(Real.pi / 4)) with ha | ha
      · have := key (-b) (-a) (by linarith) (by linarith)
        rw [fold_neg, fold_neg] at this
        linarith
      · exact hne (sub_eq_zero.2 (fold_eq_self_iff.2 (abs_le.2 ⟨ha, by linarith⟩)).symm)
  intro a b hb hab
  rcases le_or_gt a (Real.pi / 4) with ha | ha
  · rcases le_or_gt 0 a with h0 | h0
    · have h1 := fold_eq_self_iff.2 (abs_le.2 ⟨by linarith [Real.pi_pos], ha⟩)
      have h2 := (fold_mem_of_nonneg (h0.trans hab.le)).2
      rcases eq_or_lt_of_le h2 with e | e
      · exact absurd (fold_eq_self_iff.1 e) (by rw [abs_of_pos (by linarith)]; linarith)
      · linarith
    · have h1 := (fold_mem_of_nonneg (neg_nonneg.2 h0.le)).2
      rw [fold_neg] at h1
      have h2 : 0 ≤ b - fold b := by
        linarith [(fold_mem_of_nonneg (show 0 ≤ b by linarith [Real.pi_pos])).2]
      rcases eq_or_lt_of_le h2 with e | e
      · exact absurd (fold_eq_self_iff.1 (sub_eq_zero.1 e.symm).symm)
          (by rw [abs_of_pos (by linarith [Real.pi_pos])]; linarith)
      · linarith
  · have hbig : ∀ c, Real.pi / 4 ≤ c → fold c = max 0 (Real.pi / 2 - c) := fun c hc => by
      rw [fold_of_nonneg (le_trans (by positivity) hc),
        min_eq_right (max_le (le_trans (by positivity) hc) (by linarith))]
    rw [hbig a ha.le, hbig b hb.le]
    have := max_le_max_left 0 (show Real.pi / 2 - b ≤ Real.pi / 2 - a by linarith)
    linarith

/-! ### The turn -/

/-- The angle from the negative axis, folded. -/
def turnAngle (w : ℂ) : ℝ := fold (Complex.arg (-w))

/-- In the right half of the plane nothing is turned. -/
theorem turnAngle_of_re_nonneg {w : ℂ} (h : 0 ≤ w.re) : turnAngle w = 0 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [turnAngle, fold_of_nonneg le_rfl]
  refine fold_eq_zero (le_of_not_gt fun hlt => ?_)
  have h1 := (Complex.abs_arg_lt_pi_div_two_iff (z := -w)).1 hlt
  rcases h1 with h1 | h1
  · simp at h1; linarith
  · exact hw (neg_eq_zero.1 h1)

/-- The turn is continuous away from the centre. -/
theorem continuousAt_turnAngle {w : ℂ} (hw : w ≠ 0) : ContinuousAt turnAngle w := by
  rcases lt_or_ge 0 w.re with h | h
  · refine ContinuousAt.congr (f := fun _ => (0 : ℝ)) continuousAt_const ?_
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds h)] with v hv
    exact (turnAngle_of_re_nonneg hv.le).symm
  · refine continuous_fold.continuousAt.comp ((Complex.continuousAt_arg ?_).comp (by fun_prop))
    rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im]
    rcases h.lt_or_eq with h' | h'
    · exact Or.inl (by linarith)
    · exact Or.inr fun h0 => hw (Complex.ext h' (neg_eq_zero.1 h0))

/-! ### The collapse -/

variable (g : ℕ)

/-- The width of the band outside which the collapse does nothing. -/
def collapseSize : ℝ := min (1 / 10) (sheetHeight g / 2)

/-- The width is positive. -/
theorem collapseSize_pos : 0 < collapseSize g :=
  lt_min (by norm_num) (half_pos (sheetHeight_pos g))

/-- The share of the fold that is left: none on the radii of the coupon in the middle plane,
all of it away from them. -/
def keptShare (r z : ℝ) : ℝ :=
  min 1 ((max 0 (max (innerRadius - r) (r - outerRadius g)) + |z|) / collapseSize g)

/-- The share is at most one and not negative. -/
theorem keptShare_mem (r z : ℝ) : keptShare g r z ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg (by positivity) (collapseSize_pos g).le), min_le_left _ _⟩

/-- Where the share is not one, the band is near. -/
theorem band_of_keptShare_ne_one {r z : ℝ} (h : keptShare g r z ≠ 1) :
    13 / 10 ≤ r ∧ r ≤ outerRadius g + 1 / 10 ∧ |z| < sheetHeight g := by
  have hlt : (max 0 (max (innerRadius - r) (r - outerRadius g)) + |z|) / collapseSize g < 1 := by
    by_contra hh
    exact h (min_eq_left (not_lt.1 hh))
  rw [div_lt_one (collapseSize_pos g)] at hlt
  have h10 := min_le_left (1 / 10) (sheetHeight g / 2)
  have hH := min_le_right (1 / 10) (sheetHeight g / 2)
  have hz := abs_nonneg z
  have hm := le_max_right 0 (max (innerRadius - r) (r - outerRadius g))
  have hl := le_max_left (innerRadius - r) (r - outerRadius g)
  have hr := le_max_right (innerRadius - r) (r - outerRadius g)
  have hp := le_max_left 0 (max (innerRadius - r) (r - outerRadius g))
  have := sheetHeight_pos g
  simp only [collapseSize, innerRadius] at *
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The share is none exactly on the radii of the coupon in the middle plane. -/
theorem keptShare_eq_zero_iff {r z : ℝ} :
    keptShare g r z = 0 ↔ (r ∈ Icc innerRadius (outerRadius g) ∧ z = 0) := by
  have hd := collapseSize_pos g
  set a := max 0 (max (innerRadius - r) (r - outerRadius g)) with ha
  have ha0 : 0 ≤ a := le_max_left _ _
  constructor
  · intro h
    have h' : (a + |z|) / collapseSize g = 0 := by
      rcases min_choice (1 : ℝ) ((a + |z|) / collapseSize g) with e | e
      · exact absurd (e.symm.trans h) one_ne_zero
      · exact e.symm.trans h
    rw [div_eq_zero_iff, or_iff_left hd.ne', add_eq_zero_iff_of_nonneg ha0 (abs_nonneg z),
      abs_eq_zero, ha, max_eq_left_iff, max_le_iff] at h'
    exact ⟨⟨by linarith [h'.1.1], by linarith [h'.1.2]⟩, h'.2⟩
  · rintro ⟨⟨h1, h2⟩, rfl⟩
    rw [keptShare, max_eq_left (max_le (by linarith) (by linarith))]
    simp

/-- The change of the angle at a coordinate and a height. -/
def collapseAngle (w : ℂ) (z : ℝ) : ℝ := (keptShare g ‖w‖ z - 1) * turnAngle w

/-- The change of the angle is continuous. -/
theorem continuous_collapseAngle : Continuous fun x : ℂ × ℝ => collapseAngle g x.1 x.2 := by
  have hs : Continuous fun x : ℂ × ℝ => keptShare g ‖x.1‖ x.2 := by
    unfold keptShare; fun_prop
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x.1 = 0
  · refine ContinuousAt.congr (f := fun _ => (0 : ℝ)) continuousAt_const ?_
    filter_upwards [continuous_fst.norm.continuousAt.eventually
      (gt_mem_nhds (show ‖x.1‖ < (13 / 10 : ℝ) by simp [hx]))] with y hy
    rw [collapseAngle, show keptShare g ‖y.1‖ y.2 = 1 by
      by_contra h; linarith [(band_of_keptShare_ne_one g h).1]]
    simp
  · exact (hs.continuousAt.sub continuousAt_const).mul
      ((continuousAt_turnAngle hx).comp continuousAt_fst)

/-- The collapse of the coupon. -/
def loopCollapse (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let w := planeCoord (p.1, p.2.1)
  let q := planePoint (w * Complex.exp ((collapseAngle g w p.2.2 : ℝ) * Complex.I))
  (q.1, q.2, p.2.2)

/-- The collapse is continuous. -/
theorem continuous_loopCollapse : Continuous (loopCollapse g) := by
  have hw : Continuous fun p : ℝ × ℝ × ℝ => planeCoord (p.1, p.2.1) :=
    continuous_planeCoord.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have ha : Continuous fun p : ℝ × ℝ × ℝ => collapseAngle g (planeCoord (p.1, p.2.1)) p.2.2 := by
    have hp : Continuous fun p : ℝ × ℝ × ℝ => (planeCoord (p.1, p.2.1), p.2.2) :=
      hw.prodMk continuous_snd.snd
    have h := (continuous_collapseAngle g).comp hp
    simpa only [Function.comp_def] using h
  have he : Continuous fun p : ℝ × ℝ × ℝ => planeCoord (p.1, p.2.1) *
      Complex.exp ((collapseAngle g (planeCoord (p.1, p.2.1)) p.2.2 : ℝ) * Complex.I) :=
    hw.mul ((Complex.continuous_ofReal.comp ha).mul continuous_const).cexp
  have hq : Continuous fun p : ℝ × ℝ × ℝ => planePoint (planeCoord (p.1, p.2.1) *
      Complex.exp ((collapseAngle g (planeCoord (p.1, p.2.1)) p.2.2 : ℝ) * Complex.I)) :=
    continuous_planePoint.comp he
  unfold loopCollapse
  exact hq.fst.prodMk (hq.snd.prodMk continuous_snd.snd)

/-- The collapsed angle lies between `0` and the angle. -/
theorem abs_add_fold_le {α c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 0) : |α + c * fold α| ≤ |α| := by
  suffices key : ∀ α, 0 ≤ α → |α + c * fold α| ≤ α by
    rcases le_total 0 α with h | h
    · exact (key α h).trans_eq (abs_of_nonneg h).symm
    · have := key (-α) (neg_nonneg.2 h)
      rwa [fold_neg, mul_neg, ← neg_add, abs_neg, ← abs_of_nonpos h] at this
  intro α h
  obtain ⟨h0, h1⟩ := fold_mem_of_nonneg h
  exact abs_le.2 ⟨by nlinarith [hc.1, hc.2], by nlinarith [hc.1, hc.2]⟩

/-- The collapse turns a coordinate to the collapsed angle. -/
theorem arg_neg_mul_exp {w : ℂ} (hw : w ≠ 0) (z : ℝ) :
    Complex.arg (-(w * Complex.exp ((collapseAngle g w z : ℝ) * Complex.I))) =
      Complex.arg (-w) + (keptShare g ‖w‖ z - 1) * fold (Complex.arg (-w)) := by
  set α := Complex.arg (-w)
  set c := keptShare g ‖w‖ z - 1
  have hc : c ∈ Icc (-1 : ℝ) 0 := by
    have := keptShare_mem g ‖w‖ z
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hα := Complex.arg_mem_Ioc (-w)
  have hmem : α + c * fold α ∈ Ioc (-Real.pi) Real.pi := by
    have h := abs_le.1 (abs_add_fold_le hc (α := α))
    have ha : |α| ≤ Real.pi := Complex.abs_arg_le_pi _
    refine ⟨?_, by linarith [h.2]⟩
    rcases eq_or_lt_of_le ha with e | e
    · rw [fold_eq_zero (by rw [e]; linarith [Real.pi_pos]), mul_zero, add_zero]
      exact hα.1
    · linarith [h.1]
  have e : -(w * Complex.exp ((collapseAngle g w z : ℝ) * Complex.I)) =
      (‖w‖ : ℂ) * (Complex.cos (α + c * fold α : ℝ) + Complex.sin (α + c * fold α : ℝ) *
        Complex.I) := by
    rw [← Complex.exp_mul_I, show collapseAngle g w z = c * fold α from rfl, Complex.ofReal_add,
      add_mul, Complex.exp_add, ← mul_assoc, ← norm_neg w, Complex.norm_mul_exp_arg_mul_I,
      ← neg_mul]
  rw [e, Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.2 hw) hmem]

/-- The collapse keeps the distance to the centre. -/
theorem norm_mul_exp (w : ℂ) (a : ℝ) : ‖w * Complex.exp ((a : ℂ) * Complex.I)‖ = ‖w‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- A point that the collapse may move, and its image, lie over the flat part inside the
handlebody. -/
theorem flat_of_collapseAngle_ne_zero {w : ℂ} {z : ℝ} (h : collapseAngle g w z ≠ 0) :
    planePoint w ∈ Model.flat g ∧
      planePoint (w * Complex.exp ((collapseAngle g w z : ℝ) * Complex.I)) ∈ Model.flat g ∧
      |z| < sheetHeight g := by
  obtain ⟨hs, ht⟩ := mul_ne_zero_iff.1 h
  obtain ⟨hr₀, hr₁, hz⟩ := band_of_keptShare_ne_one g (sub_ne_zero.1 hs)
  have hre : w.re < 0 := not_le.1 fun h' => ht (turnAngle_of_re_nonneg h')
  have hw : w ≠ 0 := fun e => by simp [e] at hre
  refine ⟨planePoint_mem_flat_of_re_nonpos hre.le hr₀ hr₁, planePoint_mem_flat_of_re_nonpos ?_
    (by rwa [norm_mul_exp]) (by rwa [norm_mul_exp]), hz⟩
  have hlt : |Complex.arg (-w)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by simpa using hre))
  have hk := keptShare_mem g ‖w‖ z
  have h' := (abs_add_fold_le (α := Complex.arg (-w)) (c := keptShare g ‖w‖ z - 1)
    ⟨by linarith [hk.1], by linarith [hk.2]⟩).trans_lt hlt
  rw [← arg_neg_mul_exp g hw, Complex.abs_arg_lt_pi_div_two_iff] at h'
  rcases h' with h' | h'
  · simpa using h'.le
  · simp [hw] at h'

/-- The collapse preserves the handlebody. -/
theorem loopCollapse_mem_solid_iff (p : ℝ × ℝ × ℝ) :
    loopCollapse g p ∈ Model.solid g ↔ p ∈ Model.solid g := by
  set w := planeCoord (p.1, p.2.1) with hw
  by_cases h : collapseAngle g w p.2.2 = 0
  · simp [loopCollapse, ← hw, h]
    simp [hw]
  · obtain ⟨h₁, h₂, hz⟩ := flat_of_collapseAngle_ne_zero g h
    rw [hw, planePoint_planeCoord] at h₁
    rw [mem_solid_iff, mem_solid_iff, sheetProfile_of_mem_flat g h₁,
      show sheetProfile g ((loopCollapse g p).1, (loopCollapse g p).2.1) = sheetHeight g ^ 2 from
        sheetProfile_of_mem_flat g h₂]
    exact Iff.rfl

/-- On the surface of the handlebody the collapse does nothing. -/
theorem loopCollapse_of_sq_eq {p : ℝ × ℝ × ℝ} (hp : p.2.2 ^ 2 = sheetProfile g (p.1, p.2.1)) :
    loopCollapse g p = p := by
  set w := planeCoord (p.1, p.2.1) with hw
  by_cases h : collapseAngle g w p.2.2 = 0
  · simp [loopCollapse, ← hw, h]
    simp [hw]
  · obtain ⟨h₁, -, hz⟩ := flat_of_collapseAngle_ne_zero g h
    rw [hw, planePoint_planeCoord] at h₁
    rw [sheetProfile_of_mem_flat g h₁] at hp
    have := pow_lt_pow_left₀ hz (abs_nonneg _) two_ne_zero
    rw [sq_abs] at this
    exact absurd hp this.ne

/-- The circles of the loops and the segment, in the middle plane. -/
def loopCore : Set (ℝ × ℝ) :=
  {q | (∃ i < g, ‖planeCoord q‖ = loopRadius i) ∨
    (‖planeCoord q‖ ∈ Icc innerRadius (outerRadius g) ∧ Complex.arg (-planeCoord q) = 0)}

/-- The circles of the loops and the sector of the coupon, in space. -/
def loopSupport : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.2 = 0 ∧ ((∃ i < g, ‖planeCoord (p.1, p.2.1)‖ = loopRadius i) ∨
    (‖planeCoord (p.1, p.2.1)‖ ∈ Icc innerRadius (outerRadius g) ∧
      |Complex.arg (-planeCoord (p.1, p.2.1))| ≤ Real.pi / 4))}

/-- A point away from the centre on the radii of the loops. -/
theorem ne_zero_of_mem_radii {w : ℂ} (h : ‖w‖ ∈ Icc innerRadius (outerRadius g)) : w ≠ 0 :=
  fun e => by simp [e, innerRadius] at h; linarith [h.1]

/-- **The collapse carries exactly the circles and the sector onto the core.** -/
theorem loopCollapse_mem_core_iff (p : ℝ × ℝ × ℝ) :
    ((loopCollapse g p).1, (loopCollapse g p).2.1) ∈ loopCore g ∧ (loopCollapse g p).2.2 = 0 ↔
      p ∈ loopSupport g := by
  set w := planeCoord (p.1, p.2.1) with hw
  show planePoint _ ∈ loopCore g ∧ p.2.2 = 0 ↔ _
  simp only [loopCore, loopSupport, Set.mem_ofPred_eq, planeCoord_planePoint, ← hw, norm_mul_exp]
  refine and_comm.trans (and_congr_right fun hz => or_congr Iff.rfl (and_congr_right fun hr => ?_))
  rw [arg_neg_mul_exp g (ne_zero_of_mem_radii g hr), hz,
    (keptShare_eq_zero_iff g).2 ⟨hr, rfl⟩, zero_sub, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero,
    eq_comm, fold_eq_self_iff]

/-- **Off the circles and the sector the collapse is one-to-one.** -/
theorem loopCollapse_injOn : InjOn (loopCollapse g) (loopSupport g)ᶜ := by
  intro p hp p' hp' h
  have hz : (loopCollapse g p).2.2 = (loopCollapse g p').2.2 := by rw [h]
  change p.2.2 = p'.2.2 at hz
  set w := planeCoord (p.1, p.2.1) with hw
  set w' := planeCoord (p'.1, p'.2.1) with hw'
  have he : w * Complex.exp ((collapseAngle g w p.2.2 : ℝ) * Complex.I) =
      w' * Complex.exp ((collapseAngle g w' p'.2.2 : ℝ) * Complex.I) := by
    have := congrArg (fun q : ℝ × ℝ × ℝ => planeCoord (q.1, q.2.1)) h
    simpa [loopCollapse, ← hw, ← hw'] using this
  have hn : ‖w‖ = ‖w'‖ := by simpa [norm_mul_exp] using congrArg (‖·‖) he
  suffices hww : w = w' by
    have h2 := congrArg planePoint hww
    rw [hw, hw', planePoint_planeCoord, planePoint_planeCoord, Prod.mk.injEq] at h2
    exact Prod.ext h2.1 (Prod.ext h2.2 hz)
  rcases eq_or_ne w 0 with h0 | h0
  · rw [h0, norm_zero, eq_comm, norm_eq_zero] at hn
    rw [h0, hn]
  have h0' : w' ≠ 0 := norm_ne_zero_iff.1 (hn ▸ norm_ne_zero_iff.2 h0)
  have ha := congrArg (fun v : ℂ => Complex.arg (-v)) he
  simp only [arg_neg_mul_exp g h0, arg_neg_mul_exp g h0', ← hn, ← hz] at ha
  suffices hα : Complex.arg (-w) = Complex.arg (-w') from
    neg_injective (Complex.ext_norm_arg (by simpa using hn) hα)
  obtain ⟨hk0, hk1⟩ := keptShare_mem g ‖w‖ p.2.2
  set k := keptShare g ‖w‖ p.2.2 with hk
  set a := Complex.arg (-w)
  set b := Complex.arg (-w')
  rcases eq_or_lt_of_le hk0 with h1 | h1
  · have hz0 := (keptShare_eq_zero_iff g).1 (hk ▸ h1.symm)
    rw [← h1, zero_sub, neg_one_mul, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at ha
    by_contra hab
    have hzero : a - fold a = 0 := by
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact strict_sub_fold hlt ha
      · exact ha.trans (strict_sub_fold hlt ha.symm)
    exact hp ⟨hz0.2, Or.inr ⟨hz0.1, fold_eq_self_iff.1 (sub_eq_zero.1 hzero).symm⟩⟩
  · by_contra hab
    have hfold := abs_fold_sub_le a b
    have h2 : |b - a| = (1 - k) * |fold b - fold a| := by
      rw [show b - a = (1 - k) * (fold b - fold a) by linarith, abs_mul,
        abs_of_nonneg (by linarith : 0 ≤ 1 - k)]
    have h3 : 0 < |b - a| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hab))
    nlinarith [abs_nonneg (fold b - fold a)]

/-- **The collapse is onto the handlebody.** -/
theorem exists_loopCollapse_eq {p : ℝ × ℝ × ℝ} (hp : p ∈ Model.solid g) :
    ∃ p₀ ∈ Model.solid g, loopCollapse g p₀ = p := by
  suffices h : ∃ p₀, loopCollapse g p₀ = p by
    obtain ⟨p₀, rfl⟩ := h
    exact ⟨p₀, (loopCollapse_mem_solid_iff g p₀).1 hp, rfl⟩
  set v := planeCoord (p.1, p.2.1) with hv
  rcases eq_or_ne v 0 with h0 | h0
  · exact ⟨p, by simp [loopCollapse, ← hv, h0, collapseAngle, turnAngle_of_re_nonneg,
      show planePoint 0 = (p.1, p.2.1) by rw [← h0, hv, planePoint_planeCoord]]⟩
  obtain ⟨c, hc⟩ : ∃ c, c = keptShare g ‖v‖ p.2.2 - 1 := ⟨_, rfl⟩
  set β := Complex.arg (-v)
  have hzero : ∀ s, Real.pi ≤ |s| → s + c * fold s = s := fun s hs => by
    rw [fold_eq_zero (by linarith [Real.pi_pos]), mul_zero, add_zero]
  obtain ⟨α, hα, hαβ⟩ : ∃ α ∈ Ioc (-Real.pi) Real.pi, α + c * fold α = β := by
    have hf : Continuous fun s => s + c * fold s :=
      continuous_id.add (continuous_const.mul continuous_fold)
    have hπ := Real.pi_pos
    have e₁ := hzero (-Real.pi) (by rw [abs_neg, abs_of_pos hπ])
    have e₂ := hzero Real.pi (le_abs_self _)
    obtain ⟨α, ⟨ha₁, ha₂⟩, hαβ⟩ := intermediate_value_Icc (by linarith : -Real.pi ≤ Real.pi)
      hf.continuousOn (show β ∈ Icc _ _ by
        simp only [e₁, e₂]
        exact ⟨(Complex.arg_mem_Ioc _).1.le, (Complex.arg_mem_Ioc _).2⟩)
    refine ⟨α, ⟨lt_of_le_of_ne ha₁ fun e => ?_, ha₂⟩, hαβ⟩
    simp only [← e, e₁] at hαβ
    exact (Complex.arg_mem_Ioc (-v)).1.ne hαβ
  set w : ℂ := -((‖v‖ : ℂ) * (Complex.cos α + Complex.sin α * Complex.I)) with hw
  have hr : ‖w‖ = ‖v‖ := by
    rw [hw, norm_neg, norm_mul, ← Complex.exp_mul_I, Complex.norm_exp_ofReal_mul_I]
    simp
  have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (hr.symm ▸ norm_ne_zero_iff.2 h0)
  have harg : Complex.arg (-w) = α := by
    rw [hw, neg_neg, Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.2 h0) hα]
  have key : w * Complex.exp ((collapseAngle g w p.2.2 : ℝ) * Complex.I) = v := by
    refine neg_injective (Complex.ext_norm_arg ?_ ?_)
    · rw [norm_neg, norm_mul_exp, hr, norm_neg]
    · rw [arg_neg_mul_exp g hw0, harg, hr, ← hc, hαβ]
  refine ⟨((planePoint w).1, (planePoint w).2, p.2.2), ?_⟩
  simp only [loopCollapse, Prod.mk.eta, planeCoord_planePoint, key]
  rw [hv, planePoint_planeCoord]

end FieldTheoryResults.SurgeryHQFT

end
