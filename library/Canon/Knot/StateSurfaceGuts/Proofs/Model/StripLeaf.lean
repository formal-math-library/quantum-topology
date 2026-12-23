/-
The strips at the crossings and the levels of the white faces over them.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.BoxLeaf

/-!
# Strips at the crossings

Below the knees the leaves stand on the horizontal parts in strips, the lines `t = const` of a
coordinate `t` that is strictly increasing in `q`. For the level `s` of the white faces the part
`3 / 2 ≤ |t| ≤ 2` of the plane goes onto the leaf `± (2 + s)`, and the part `2 ≤ |t| ≤ 16 / 5`
onto the horizontal level from that leaf on; from `|t| = 16 / 5` on nothing moves sideways.

## Main definitions

* `SkeinStructure.Guts.BoxLeaf.stripPos`: the foot of a leaf in the plane.
* `SkeinStructure.Guts.BoxLeaf.levelPoint`: a level of a white face over a strip.

## Main results

* `SkeinStructure.Guts.BoxLeaf.injOn_levelPoint`: the levels are disjoint.
* `SkeinStructure.Guts.BoxLeaf.levelPoint_of_mem`: they lie below the plane, off band and tube.
-/

open Real Set

noncomputable section

namespace SkeinStructure.Guts.BoxLeaf

/-- Where the leaf `t` stands, in the coordinate `q`. -/
def stripPos (h : ℝ → ℝ) (p t : ℝ) : ℝ := -p + outer * (halfLength (h p) p * sin (tilt p t))

/-- The shift of the horizontal parts, full at `|t| = 2`. -/
def tent (a : ℝ) : ℝ := max 0 (1 - 5 / 6 * (a - 2))

/-- The end of the range in which the levels move. -/
def reach : ℝ := 16 / 5

/-- The leaf onto which the level `s` takes the side of the sign of `t`. -/
def leafOf (s t : ℝ) : ℝ := if 0 ≤ t then 2 + s else -(2 + s)

/-- The shift along the horizontal part. -/
def slide (s t : ℝ) : ℝ := if 0 ≤ t then t + s * tent t else t - s * tent (-t)

/-- The parameter of the leaf at the coordinate `t`. -/
def leafParam (t : ℝ) : ℝ := min 2 (4 * (|t| - 3 / 2))

/-- The level `s` over the coordinates `(p, t)` of a strip. -/
def levelPoint (h : ℝ → ℝ) (r c s p t : ℝ) : ℝ × ℝ × ℝ :=
  if |t| ≤ 2 then point h r c p (leafOf s t) (leafParam t)
  else (p, stripPos h p (slide s t), floor (2 + s))

variable {h : ℝ → ℝ} {r c p t s : ℝ}

/-- A leaf stands at its foot. -/
theorem point_two_eq (hh : IsHeight h c) (r p t : ℝ) :
    point h r c p t 2 = (p, stripPos h p t, floor t) :=
  point_two hh r p t

/-- The tilt stays away from the horizontal slightly beyond the leaves. -/
theorem tilt_mem_of_le (hp : |p| ≤ 6 / 5) (ht : |t| ≤ 7 / 2) :
    tilt p t ∈ Ioo (-(π / 2)) (π / 2) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hp
  obtain ⟨h3, h4⟩ := abs_le.1 ht
  simp only [tilt, speed]
  constructor <;> nlinarith [pi_gt_three]

/-- The feet of the leaves follow their order. -/
theorem stripPos_lt (hh : IsHeight h c) {t' : ℝ} (hp : |p| ≤ 6 / 5) (ht : |t| ≤ 7 / 2)
    (ht' : |t'| ≤ 7 / 2) (hlt : t < t') : stripPos h p t < stripPos h p t' := by
  have hs : sin (tilt p t) < sin (tilt p t') :=
    strictMonoOn_sin (Ioo_subset_Icc_self (tilt_mem_of_le hp ht))
      (Ioo_subset_Icc_self (tilt_mem_of_le hp ht')) (by simp only [tilt, speed]; linarith)
  have := mul_lt_mul_of_pos_left hs (halfLength_pos (hh.ne_zero p))
  simp only [stripPos, outer]
  linarith

/-- The feet of the leaves are injective. -/
theorem stripPos_inj (hh : IsHeight h c) {t' : ℝ} (hp : |p| ≤ 6 / 5) (ht : |t| ≤ 7 / 2)
    (ht' : |t'| ≤ 7 / 2) (e : stripPos h p t = stripPos h p t') : t = t' := by
  rcases lt_trichotomy t t' with hlt | heq | hlt
  · exact absurd e (stripPos_lt hh hp ht ht' hlt).ne
  · exact heq
  · exact absurd e (stripPos_lt hh hp ht' ht hlt).ne'

/-- The shift vanishes at the end of the range. -/
theorem tent_of_reach_le {a : ℝ} (ha : reach ≤ a) : tent a = 0 := by
  simp only [reach] at ha
  rw [tent, max_eq_left (by linarith)]

/-- The shift is full at the leaf. -/
theorem tent_two : tent 2 = 1 := by norm_num [tent]

/-- The shift changes more slowly than the coordinate. -/
theorem tent_sub_le {a b : ℝ} (hab : a ≤ b) :
    tent a - 5 / 6 * (b - a) ≤ tent b ∧ tent b ≤ tent a := by
  simp only [tent]
  constructor
  · rcases max_cases 0 (1 - 5 / 6 * (a - 2)) with ⟨e, -⟩ | ⟨e, -⟩ <;>
      linarith [le_max_left 0 (1 - 5 / 6 * (b - 2)), le_max_right 0 (1 - 5 / 6 * (b - 2))]
  · exact max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _))

/-- The leaf of a level keeps its side. -/
theorem leafOf_mem (hs : s ∈ Ioo (-1 : ℝ) 1) (t : ℝ) :
    |leafOf s t| = 2 + s ∧ (0 < leafOf s t ↔ 0 ≤ t) := by
  unfold leafOf
  split_ifs with h
  · exact ⟨abs_of_pos (by linarith [hs.1]), iff_of_true (by linarith [hs.1]) h⟩
  · exact ⟨by rw [abs_neg, abs_of_pos (by linarith [hs.1])],
      iff_of_false (by linarith [hs.1]) h⟩

/-- The leaf of a level is among the leaves. -/
theorem leafOf_mem_width (hs : s ∈ Ioo (-1 : ℝ) 1) (t : ℝ) :
    leafOf s t ∈ Icc (-width) width :=
  abs_le.1 (by rw [(leafOf_mem hs t).1]; simp only [width]; linarith [hs.2])

/-- The height of the foot of the leaf of a level is that of the level. -/
theorem floor_leafOf (hs : s ∈ Ioo (-1 : ℝ) 1) (t : ℝ) : floor (leafOf s t) = floor (2 + s) := by
  rw [floor, floor, (leafOf_mem hs t).1, abs_of_pos (by linarith [hs.1] : 0 < 2 + s)]

/-- The leaf parameter on the strip of the leaf. -/
theorem leafParam_of_le (ht : |t| ≤ 2) : leafParam t = 4 * (|t| - 3 / 2) := by
  rw [leafParam, min_eq_right (by linarith)]

/-- The shift keeps the range beyond the leaves, and the side. -/
theorem slide_mem (hs : s ∈ Ioo (-1 : ℝ) 1) (ht : |t| ∈ Ioc 2 reach) :
    (0 ≤ t → slide s t = |t| + s * tent |t|) ∧ (¬0 ≤ t → slide s t = -(|t| + s * tent |t|)) ∧
      |t| + s * tent |t| ∈ Ioc (2 + s) reach := by
  refine ⟨fun h => by rw [slide, if_pos h, abs_of_nonneg h],
    fun h => by rw [slide, if_neg h, abs_of_neg (not_le.1 h)]; ring, ?_, ?_⟩
  · have h := tent_sub_le ht.1.le
    rw [tent_two] at h
    nlinarith [hs.1, hs.2, ht.1]
  · have h := tent_sub_le ht.2
    rw [tent_of_reach_le le_rfl] at h
    nlinarith [hs.1, hs.2, ht.2, h.1, h.2]

/-- A level off the leaves is at its height. -/
theorem levelPoint_of_lt (ht : 2 < |t|) :
    levelPoint h r c s p t = (p, stripPos h p (slide s t), floor (2 + s)) :=
  if_neg ht.not_ge

/-- A level on the leaves. -/
theorem levelPoint_of_le (ht : |t| ≤ 2) :
    levelPoint h r c s p t = point h r c p (leafOf s t) (leafParam t) :=
  if_pos ht

/-- At the end of the range a level stands over its coordinate. -/
theorem levelPoint_reach (ht : |t| = reach) :
    levelPoint h r c s p t = (p, stripPos h p t, floor (2 + s)) := by
  rw [levelPoint_of_lt (by rw [ht]; norm_num [reach])]
  suffices slide s t = t by rw [this]
  unfold slide
  split_ifs with h
  · rw [abs_of_nonneg h] at ht
    rw [tent_of_reach_le ht.ge, mul_zero, add_zero]
  · rw [abs_of_neg (not_le.1 h)] at ht
    rw [tent_of_reach_le ht.ge, mul_zero, sub_zero]

/-- **The levels are disjoint.** -/
theorem injOn_levelPoint (hh : IsHeight h c) (hr : r ∈ Ioo 0 outer) :
    InjOn (fun x : ℝ × ℝ × ℝ => levelPoint h r c x.1 x.2.1 x.2.2)
      {x | x.1 ∈ Ioo (-1 : ℝ) 1 ∧ x.2.1 ∈ Icc (-1 : ℝ) 1 ∧ |x.2.2| ∈ Icc (3 / 2) reach} := by
  rintro ⟨s, p, t⟩ ⟨hs, hp, ht⟩ ⟨s', p', t'⟩ ⟨hs', -, ht'⟩ e
  simp only at hs hp ht hs' ht' e
  have hp6 : |p| ≤ 6 / 5 := (abs_le.2 hp).trans (by norm_num)
  have hfst : ∀ {s t : ℝ}, (levelPoint h r c s p t).1 = p := fun {s t} => by
    unfold levelPoint
    split_ifs <;> rfl
  obtain rfl : p = p' := by
    have := congrArg Prod.fst e
    rw [hfst] at this
    unfold levelPoint at this
    split_ifs at this <;> exact this
  have hle : ∀ {t : ℝ}, |t| ∈ Icc (3 / 2) reach → |t| ≤ 2 → leafParam t ∈ Icc (0 : ℝ) 2 :=
    fun {t} h1 h2 => by
      rw [leafParam_of_le h2]
      constructor <;> linarith [h1.1]
  -- a point of a leaf at a horizontal height is the foot of the leaf
  have hfoot : ∀ {s t s' : ℝ}, s ∈ Ioo (-1 : ℝ) 1 → s' ∈ Ioo (-1 : ℝ) 1 →
      |t| ∈ Icc (3 / 2) reach → |t| ≤ 2 → ∀ q,
      point h r c p (leafOf s t) (leafParam t) = (p, q, floor (2 + s')) →
        q = stripPos h p (leafOf s t) ∧ s ≤ s' := by
    intro s t s' hs hs' ht ht2 q e
    have hl := hle ht ht2
    have hw := leafOf_mem_width hs t
    have hk := (knee_height_mem hh hp hw).1
    rw [floor_leafOf hs] at hk
    have hf : floor (2 + s') < -1 + speed := by
      simp only [floor, speed, abs_of_pos (by linarith [hs'.1] : 0 < 2 + s')]
      linarith [hs'.2]
    rcases le_or_gt (leafParam t) 1 with h1 | h1
    · exfalso
      have hz := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) e
      have hd := congrArg (fun x : ℝ × ℝ × ℝ => (x.2.1 + p) ^ 2 + (x.2.2 + h p) ^ 2) e
      rw [point_of_le_one h1, bend] at hz hd
      simp only [sectionPoint_dist_sq] at hd
      obtain ⟨h2, h3⟩ := innerRadius_mem hr.2 (innerParam c p (leafOf s t))
      set ρ := (1 - leafParam t) * innerRadius r (innerParam c p (leafOf s t)) + leafParam t * outer
      have hρ : 0 ≤ ρ ∧ ρ ≤ 1 / 4 := by
        simp only [ρ, outer] at *
        constructor <;> nlinarith [hl.1, hr.1]
      have hL := hh.halfLength_le hp
      have hL0 := halfLength_pos (hh.ne_zero p)
      simp only [speed] at hf
      have := hh.le_quarter p
      have : (ρ * halfLength (h p) p) ^ 2 ≤ (1 / 4 * (5 / 4)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hρ.1 hL0.le) (by nlinarith) 2
      nlinarith [sq_nonneg (q + p)]
    · rw [point_of_one_lt h1] at e
      simp only [Prod.mk.injEq, true_and] at e
      obtain ⟨e1, e2⟩ := e
      rw [knee_eq hh] at e1
      rw [floor_leafOf hs] at e2
      have hss : floor (2 + s') - floor (2 + s) = speed * (s' - s) := by
        simp only [floor, abs_of_pos (by linarith [hs.1] : 0 < 2 + s),
          abs_of_pos (by linarith [hs'.1] : 0 < 2 + s')]
        ring
      refine ⟨e1.symm, ?_⟩
      simp only [speed] at hss
      nlinarith [hl.2]
  -- so a leaf meets no horizontal part beyond its foot
  have hmixed : ∀ {s t s' t' : ℝ}, s ∈ Ioo (-1 : ℝ) 1 → s' ∈ Ioo (-1 : ℝ) 1 →
      |t| ∈ Icc (3 / 2) reach → |t'| ∈ Icc (3 / 2) reach → |t| ≤ 2 → 2 < |t'| →
      levelPoint h r c s p t ≠ levelPoint h r c s' p t' := by
    intro s t s' t' hs hs' ht ht' h1 h1' e
    rw [levelPoint_of_le h1, levelPoint_of_lt h1'] at e
    obtain ⟨eq, hss⟩ := hfoot hs hs' ht h1 _ e
    obtain ⟨p1, n1, m1⟩ := slide_mem hs' ⟨h1', ht'.2⟩
    have hb : |slide s' t'| = |t'| + s' * tent |t'| := by
      by_cases h : 0 ≤ t'
      · rw [p1 h, abs_of_pos (by linarith [m1.1, hs'.1])]
      · rw [n1 h, abs_neg, abs_of_pos (by linarith [m1.1, hs'.1])]
    have := stripPos_inj hh hp6 (by rw [hb]; simp only [reach] at m1; linarith [m1.2])
      (by rw [(leafOf_mem hs t).1]; linarith [hs.2]) eq
    rw [this, (leafOf_mem hs t).1] at hb
    linarith [m1.1]
  rcases le_or_gt |t| 2 with h1 | h1 <;> rcases le_or_gt |t'| 2 with h1' | h1'
  · rw [levelPoint_of_le h1, levelPoint_of_le h1'] at e
    have e' : (p, leafOf s t, leafParam t) = (p, leafOf s' t', leafParam t') :=
      injOn_point hh hr ⟨hp, leafOf_mem_width hs t, hle ht h1⟩
        ⟨hp, leafOf_mem_width hs' t', hle ht' h1'⟩ e
    simp only [Prod.mk.injEq, true_and, leafParam_of_le h1, leafParam_of_le h1'] at e'
    obtain ⟨e1, e2⟩ := e'
    obtain ⟨ea, eb⟩ := leafOf_mem hs t
    obtain ⟨ea', eb'⟩ := leafOf_mem hs' t'
    rw [e1] at ea eb
    obtain rfl : s = s' := by linarith
    have hsign : 0 ≤ t ↔ 0 ≤ t' := eb.symm.trans eb'
    have habs : |t| = |t'| := by linarith
    refine Prod.ext rfl (Prod.ext rfl ?_)
    by_cases h : 0 ≤ t
    · rwa [abs_of_nonneg h, abs_of_nonneg (hsign.1 h)] at habs
    · rw [abs_of_neg (not_le.1 h), abs_of_neg (not_le.1 (mt hsign.2 h))] at habs
      exact neg_inj.1 habs
  · exact absurd e (hmixed hs hs' ht ht' h1 h1')
  · exact absurd e.symm (hmixed hs' hs ht' ht h1' h1)
  rw [levelPoint_of_lt h1, levelPoint_of_lt h1'] at e
  simp only [Prod.mk.injEq, true_and] at e
  obtain ⟨e1, e2⟩ := e
  obtain rfl : s = s' := by
    simp only [floor, speed, abs_of_pos (by linarith [hs.1] : 0 < 2 + s),
      abs_of_pos (by linarith [hs'.1] : 0 < 2 + s')] at e2
    linarith
  obtain ⟨p1, n1, m1⟩ := slide_mem hs ⟨h1, ht.2⟩
  obtain ⟨p1', n1', m1'⟩ := slide_mem hs ⟨h1', ht'.2⟩
  have hb : ∀ {u : ℝ}, |u| + s * tent |u| ∈ Ioc (2 + s) reach → ∀ {v : ℝ},
      v = |u| + s * tent |u| ∨ v = -(|u| + s * tent |u|) → |v| ≤ 7 / 2 := fun {u} hu {v} hv => by
    simp only [reach] at hu
    rcases hv with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith [hu.1, hu.2, hs.1]
  have := stripPos_inj hh hp6
    (hb m1 (by by_cases h : 0 ≤ t; exacts [Or.inl (p1 h), Or.inr (n1 h)]))
    (hb m1' (by by_cases h : 0 ≤ t'; exacts [Or.inl (p1' h), Or.inr (n1' h)])) e1
  have hmono : ∀ {a b : ℝ}, a ≤ b → a + s * tent a = b + s * tent b → a = b := fun {a b} hab he => by
    have := tent_sub_le hab
    nlinarith [hs.1, hs.2]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  by_cases h : 0 ≤ t <;> by_cases h' : 0 ≤ t'
  · rw [p1 h, p1' h', abs_of_nonneg h, abs_of_nonneg h'] at this
    rcases le_total t t' with hab | hab
    exacts [hmono hab this, (hmono hab this.symm).symm]
  · rw [p1 h, n1' h'] at this
    linarith [m1.1, m1'.1, hs.1]
  · rw [n1 h, p1' h'] at this
    linarith [m1.1, m1'.1, hs.1]
  · rw [n1 h, n1' h', neg_inj, abs_of_neg (not_le.1 h), abs_of_neg (not_le.1 h')] at this
    rcases le_total (-t) (-t') with hab | hab
    exacts [neg_inj.1 (hmono hab this), neg_inj.1 (hmono hab this.symm).symm]

/-- A level above a strip. -/
theorem levelPoint_of_mem (hh : IsHeight h c) (hr : r ∈ Ioo 0 outer) (hs : s ∈ Ioo (-1 : ℝ) 1)
    (hp : p ∈ Icc (-1 : ℝ) 1) (ht : 3 / 2 < |t|) :
    (levelPoint h r c s p t).2.2 ≤ 0 ∧
      (∀ u ∈ Icc (-1 : ℝ) 1, levelPoint h r c s p t ≠ (p, u * p, u * h p)) ∧
      (r * halfLength (h p) p) ^ 2 < ((levelPoint h r c s p t).2.1 + p) ^ 2 +
        ((levelPoint h r c s p t).2.2 + h p) ^ 2 := by
  rcases le_or_gt |t| 2 with h2 | h2
  · have hl : leafParam t ∈ Ioc (0 : ℝ) 2 := by
      rw [leafParam_of_le h2]
      constructor <;> linarith
    rw [levelPoint_of_le h2]
    have hw := leafOf_mem_width hs t
    exact ⟨point_height_nonpos hh hr hp hw (Ioc_subset_Icc_self hl),
      fun u hu => point_ne_band hh hr hp hw hl hu, tube_lt_point hh hr hp hw hl⟩
  · rw [levelPoint_of_lt h2]
    have hf : floor (2 + s) < -(39 / 40) := by
      simp only [floor, speed, abs_of_pos (by linarith [hs.1] : 0 < 2 + s)]
      linarith [hs.2]
    have h0 := hh.nonneg p
    have h4 := hh.le_quarter p
    refine ⟨by simp only; linarith, fun u hu e => ?_, ?_⟩
    · have := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) e
      simp only at this
      nlinarith [hu.1]
    · have hL := hh.halfLength_le hp
      have hL0 := halfLength_pos (hh.ne_zero p)
      have : (r * halfLength (h p) p) ^ 2 ≤ (1 / 4 * (5 / 4)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hr.1.le hL0.le)
          (mul_le_mul hr.2.le hL hL0.le (by norm_num [outer])) 2
      simp only
      nlinarith [sq_nonneg (stripPos h p (slide s t) + p)]

/-- The levels are continuous in all their arguments. -/
theorem continuousOn_levelPoint (hh : IsHeight h c) (r : ℝ) :
    ContinuousOn (fun x : ℝ × ℝ × ℝ => levelPoint h r c x.1 x.2.1 x.2.2)
      {x | x.1 ∈ Ioo (-1 : ℝ) 1 ∧ x.2.2 ≠ 0} := by
  intro x hx
  obtain ⟨hs, ht⟩ := hx
  refine ContinuousAt.continuousWithinAt ?_
  -- locally the side of the strip is fixed
  have hc := continuous_point hh r
  have hsgn : ∃ a : ℝ, ∀ᶠ y : ℝ × ℝ × ℝ in nhds x,
      leafOf y.1 y.2.2 = a * (2 + y.1) ∧ slide y.1 y.2.2 = y.2.2 + a * y.1 * tent (a * y.2.2) := by
    have hcont : Continuous fun y : ℝ × ℝ × ℝ => y.2.2 := by fun_prop
    rcases lt_or_gt_of_ne ht with h | h
    · refine ⟨-1, (hcont.continuousAt.eventually (eventually_lt_nhds h)).mono fun y hy => ?_⟩
      simp only [leafOf, slide, if_neg (not_le.2 hy)]
      constructor <;> ring_nf
    · refine ⟨1, (hcont.continuousAt.eventually (eventually_gt_nhds h)).mono fun y hy => ?_⟩
      simp only [leafOf, slide, if_pos hy.le]
      constructor <;> ring_nf
  obtain ⟨a, ha⟩ := hsgn
  have hpos : ∀ᶠ y : ℝ × ℝ × ℝ in nhds x, -1 < y.1 ∧ y.1 < 1 :=
    (continuous_fst.continuousAt.eventually (Ioo_mem_nhds hs.1 hs.2)).mono fun y hy => hy
  have hst : Continuous fun y : ℝ × ℝ × ℝ =>
      stripPos h y.2.1 (y.2.2 + a * y.1 * tent (a * y.2.2)) := by
    have := hh.continuous
    simp only [stripPos, halfLength, tilt, tent]
    fun_prop
  have hl : Continuous fun y : ℝ × ℝ × ℝ =>
      point h r c y.2.1 (a * (2 + y.1)) (leafParam y.2.2) := by
    refine hc.comp (f := fun y : ℝ × ℝ × ℝ => (y.2.1, a * (2 + y.1), leafParam y.2.2)) ?_
    simp only [leafParam]
    fun_prop
  have hr' : Continuous fun y : ℝ × ℝ × ℝ =>
      ((y.2.1, stripPos h y.2.1 (y.2.2 + a * y.1 * tent (a * y.2.2)), floor (2 + y.1)) :
        ℝ × ℝ × ℝ) := by
    simp only [floor]
    fun_prop
  rcases lt_trichotomy |x.2.2| 2 with hx2 | hx2 | hx2
  · refine hl.continuousAt.congr ?_
    filter_upwards [ha, (Continuous.abs (by fun_prop : Continuous fun y : ℝ × ℝ × ℝ => y.2.2)
      ).continuousAt.eventually (eventually_lt_nhds hx2)] with y hy hy'
    rw [levelPoint_of_le hy'.le, hy.1]
  · have e : (fun y : ℝ × ℝ × ℝ => point h r c y.2.1 (a * (2 + y.1)) (leafParam y.2.2)) x =
        (fun y : ℝ × ℝ × ℝ => ((y.2.1, stripPos h y.2.1 (y.2.2 + a * y.1 * tent (a * y.2.2)),
          floor (2 + y.1)) : ℝ × ℝ × ℝ)) x := by
      obtain ⟨e1, e2⟩ := ha.self_of_nhds
      simp only
      rw [leafParam_of_le hx2.le, hx2, show (4 : ℝ) * (2 - 3 / 2) = 2 by norm_num,
        point_two_eq hh, ← e2, ← e1, floor_leafOf hs]
      suffices slide x.1 x.2.2 = leafOf x.1 x.2.2 by rw [this]
      unfold slide leafOf
      split_ifs with h0
      · rw [abs_of_nonneg h0] at hx2
        rw [hx2, tent_two]
        ring
      · rw [abs_of_neg (not_le.1 h0)] at hx2
        rw [hx2, tent_two]
        linarith
    rw [ContinuousAt, levelPoint_of_le hx2.le, ha.self_of_nhds.1, Filter.tendsto_def]
    intro U hU
    filter_upwards [ha, hl.continuousAt hU, hr'.continuousAt (by simp only at e; rwa [e] at hU)] with y hy h1 h2
    rcases le_or_gt |y.2.2| 2 with h3 | h3
    · rw [mem_preimage, levelPoint_of_le h3, hy.1]
      exact h1
    · rw [mem_preimage, levelPoint_of_lt h3, hy.2]
      exact h2
  · refine hr'.continuousAt.congr ?_
    filter_upwards [ha, (Continuous.abs (by fun_prop : Continuous fun y : ℝ × ℝ × ℝ => y.2.2)
      ).continuousAt.eventually (eventually_gt_nhds hx2)] with y hy hy'
    rw [levelPoint_of_lt hy', hy.2]

end SkeinStructure.Guts.BoxLeaf

end
