/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Shape
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.BoxFace

/-!
# The cones opened at the slits and moved onto the rectangle

Each cone of a shape is opened at the slits towards its own side and its unit is moved radially
onto the rectangle of the coupon.  This covers the rectangle less the holes, two points of the
cones having one image by a rule that the shape does not enter.  On the circles about the slots
nothing depends on the shape.

## Main definitions

* `FieldTheoryResults.PinchCollar.Sheet`: the points of the two cones.
* `FieldTheoryResults.PinchCollar.Shape.moved`: their places on the rectangle.

## Main results

* `FieldTheoryResults.PinchCollar.Shape.moved_eq_moved_iff`: the identifications.
* `FieldTheoryResults.PinchCollar.Shape.exists_moved_eq`: the rectangle less the holes is covered.
* `FieldTheoryResults.PinchCollar.Shape.moved_eq_of_circle`: the circles stand still.
* `FieldTheoryResults.PinchCollar.Shape.continuous_moved`: continuity along a segment of shapes as well.
-/

open Set Filter Topology
open DefectTQFT.SurgeryHQFT.OpenBook.Model (IsSize slitDir frame push collapse opened rise chord)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (slots isCentres_slots)
open FieldTheoryResults.CutExterior (couponPage wholeSegment wholeSegment_centre)

noncomputable section

namespace FieldTheoryResults.PinchCollar

variable {r : ℕ}

/-- A point of the two cones: the side, the level and the abscissa. -/
abbrev Sheet (r : ℕ) : Type :=
  Bool × Icc (0 : ℝ) 1 × Shape.span r

/-- The abscissa of a point inside a slit. -/
def InSlit (r : ℕ) (x : ℝ) : Prop :=
  ∃ j < r, |x - ((j : ℝ) + 1 / 2 - r / 2)| < slitReach

/-- One point on the rectangle: one place of the cones, and one side inside a slit. -/
def SameSheet (p p' : Sheet r) : Prop :=
  ((p.2.1 : ℝ) = 1 ∧ (p'.2.1 : ℝ) = 1 ∧ p.1 = p'.1) ∨
    (p.2.1 = p'.2.1 ∧ p.2.2 = p'.2.2 ∧
      (p.1 = p'.1 ∨ (p.2.1 : ℝ) = 0 ∧ ¬ InSlit r p.2.2))

/-- The frame of a slit is a turn by a small angle. -/
theorem frame_formula (a z : ℂ) :
    (frame a z).re = 9999 / 10001 * (z.re - a.re) + 200 / 10001 * (z.im - a.im) ∧
      (frame a z).im = 9999 / 10001 * ((z.im - a.im) - slitRise * (z.re - a.re)) := by
  constructor <;>
    simp [frame, slitDir, slitRise, Complex.div_re, Complex.div_im, Complex.normSq_apply] <;>
    ring

/-- On the line of a slit the abscissa along it gives the one across. -/
theorem abs_re_sub_of_frame {a z : ℂ} (h₀ : (frame a z).im = 0) :
    |(frame a z).re| < 1 / 20 ↔ |z.re - a.re| < slitReach := by
  obtain ⟨e₁, e₂⟩ := frame_formula a z
  rw [e₂] at h₀
  have hy : z.im - a.im = slitRise * (z.re - a.re) := by linarith
  rw [e₁, hy, show 9999 / 10001 * (z.re - a.re) + 200 / 10001 * (slitRise * (z.re - a.re)) =
    (z.re - a.re) * (10001 / 9999) by norm_num [slitRise]; ring, abs_mul,
    abs_of_pos (show (0 : ℝ) < 10001 / 9999 by norm_num)]
  norm_num [slitReach]
  constructor <;> intro <;> linarith

/-- A point of the plane where the two openings of a slit differ has a neighbourhood on one side
only. -/
theorem continuousAt_opened {T : Type*} [TopologicalSpace T] {o : T → ℂ} (ho : Continuous o)
    (b : Bool) (t : T)
    (h : (o t).im = 0 → |(o t).re| < 1 / 20 →
      ∀ᶠ u in 𝓝 t, cond b (0 ≤ (o u).im) ((o u).im ≤ 0)) :
    ContinuousAt (fun u => opened b (o u)) t := by
  have hx := Complex.continuous_re.comp ho
  have hy := Complex.continuous_im.comp ho
  have hup : Continuous fun u => rise (o u).re (o u).im :=
    DefectTQFT.SurgeryHQFT.OpenBook.Model.continuous_rise hx hy
  have hdown : Continuous fun u => -rise (o u).re (-(o u).im) :=
    (DefectTQFT.SurgeryHQFT.OpenBook.Model.continuous_rise hx hy.neg).neg
  by_cases hin : (o t).im = 0 ∧ |(o t).re| < 1 / 20
  · have hev := h hin.1 hin.2
    cases b
    · refine hdown.continuousAt.congr (hev.mono fun u hu => ?_)
      rw [cond_false] at hu
      simp [opened, hu.not_gt]
    · refine hup.continuousAt.congr (hev.mono fun u hu => ?_)
      rw [cond_true] at hu
      simp [opened, hu.lt_or_eq.imp id Eq.symm]
  rcases lt_trichotomy (o t).im 0 with l | e | l
  · refine hdown.continuousAt.congr ?_
    filter_upwards [hy.continuousAt.eventually_lt continuousAt_const l] with u hu
    have hu' : (o u).im < 0 := hu
    simp [opened, hu'.not_gt, hu'.ne]
  · have hge : 1 / 20 ≤ |(o t).re| := not_lt.1 fun hlt => hin ⟨e, hlt⟩
    have hc : chord (o t).re = 0 := by
      by_contra hne
      exact absurd (DefectTQFT.SurgeryHQFT.OpenBook.Model.chord_ne_zero.1 hne) hge.not_gt
    have h0 : rise (o t).re (o t).im = 0 ∧ -rise (o t).re (-(o t).im) = 0 := by
      rw [e, neg_zero, DefectTQFT.SurgeryHQFT.OpenBook.Model.rise_zero, hc, neg_zero]
      exact ⟨rfl, rfl⟩
    have hv : opened b (o t) = 0 := by
      rw [opened]
      split_ifs
      exacts [h0.1, h0.2]
    have hu := hup.continuousAt (x := t)
    have hd := hdown.continuousAt (x := t)
    rw [ContinuousAt, h0.1] at hu
    rw [ContinuousAt, h0.2] at hd
    rw [ContinuousAt, hv]
    exact (hu.if' (p := fun u => 0 < (o u).im ∨ (o u).im = 0 ∧ b = true) hd).congr fun u => by
      rw [opened]
  · refine hup.continuousAt.congr ?_
    filter_upwards [continuousAt_const.eventually_lt hy.continuousAt l] with u hu
    have hu' : 0 < (o u).im := hu
    simp [opened, hu']

namespace Shape

variable (S : Shape r)

/-- A point of the cones. -/
def spot (p : Sheet r) : ℂ :=
  S.cone p.1 p.2.1 p.2.2

/-- A point of the cones opened, in the coordinates from the first slot. -/
def openedSpot (p : Sheet r) : ℂ :=
  push (slots r) (fun _ => p.1) (DefectTQFT.SurgeryHQFT.OpenBook.Model.mid r + S.spot p)

/-- **The place of a point of the cones on the rectangle**, from the first slot. -/
def moved (p : Sheet r) : ℂ :=
  DefectTQFT.SurgeryHQFT.OpenBook.Model.mid r +
    radialPush (wholeSegment S.size_pos).core (wholeSegment S.size_pos).rect S.gauge 1
      (S.openedSpot p - DefectTQFT.SurgeryHQFT.OpenBook.Model.mid r)

include S in
theorem centre_whole : (wholeSegment S.size_pos).centre =
    DefectTQFT.SurgeryHQFT.OpenBook.Model.mid r :=
  wholeSegment_centre S.size_pos

/-- The rectangle is inside, strictly. -/
theorem gauge_lt_rect (v : ℂ) (hv : v ≠ 0) : S.gauge v < (wholeSegment S.size_pos).rect v := by
  have hr := S.one_le_size
  set s := wholeSegment S.size_pos with hs
  have hsize : (s.size : ℝ) = r := rfl
  have ht := s.isSize_rect.pos v hv
  set u := (s.rect v)⁻¹ • v with hu
  have hone : s.rect u = 1 := by
    rw [hu, s.isSize_rect.smul _ (inv_nonneg.2 ht.le), inv_mul_cancel₀ ht.ne']
  obtain ⟨hx, hy⟩ := max_le_iff.1 hone.le
  rw [div_le_one (by rw [hsize]; linarith), hsize] at hx
  rw [div_le_one (by norm_num)] at hy
  have h := S.gauge_lt_one_of_rect hx hy
  rw [hu, S.gauge_smul (inv_nonneg.2 ht.le), inv_mul_lt_iff₀ ht, mul_one] at h
  exact h

/-- A point within `1 / 10` of a slot is in the core, inside the unit. -/
theorem near_slot {v : ℂ} {k : Fin r}
    (h : ‖(DefectTQFT.SurgeryHQFT.OpenBook.Model.mid r : ℂ) + v - slots r k‖ ≤ 1 / 10) :
    (wholeSegment S.size_pos).rect v ≤ (wholeSegment S.size_pos).core ∧ S.gauge v < 1 := by
  set s := wholeSegment S.size_pos with hs
  have h' := s.rect_le_core (k := (k : ℕ)) (show 0 ≤ (k : ℕ) from Nat.zero_le _)
    (show (k : ℕ) < 0 + r by rw [zero_add]; exact k.isLt) h
  rw [hs, S.centre_whole, add_sub_cancel_left] at h'
  refine ⟨h', ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · rw [S.isSize_gauge.map_zero]
    exact one_pos
  · exact (S.gauge_lt_rect v hv).trans_le (h'.trans s.core_mem.2.le)

/-- The opening keeps the size for the unit, its edge included. -/
theorem gauge_push_iff (b : Fin r → Bool) (v : ℂ) :
    (S.gauge (push (slots r) b (DefectTQFT.SurgeryHQFT.OpenBook.Model.mid r + v) -
        DefectTQFT.SurgeryHQFT.OpenBook.Model.mid r) ≤ 1 ↔ S.gauge v ≤ 1) ∧
      (S.gauge (push (slots r) b (DefectTQFT.SurgeryHQFT.OpenBook.Model.mid r + v) -
        DefectTQFT.SurgeryHQFT.OpenBook.Model.mid r) = 1 ↔ S.gauge v = 1) := by
  set m : ℂ := (DefectTQFT.SurgeryHQFT.OpenBook.Model.mid r : ℂ)
  by_cases h : ∃ k, ‖m + v - slots r k‖ < 1 / 10
  · obtain ⟨k, hk⟩ := h
    have h₁ := (S.near_slot hk.le).2
    have h₂ := (S.near_slot (v := push (slots r) b (m + v) - m) (k := k) (by
      rw [add_sub_cancel]
      exact (DefectTQFT.SurgeryHQFT.OpenBook.Model.norm_push_sub_lt isCentres_slots b hk).le)).2
    exact ⟨iff_of_true h₂.le h₁.le, iff_of_false h₂.ne h₁.ne⟩
  · push Not at h
    rw [DefectTQFT.SurgeryHQFT.OpenBook.Model.push_of_far b h, add_sub_cancel_left]
    exact ⟨Iff.rfl, Iff.rfl⟩

theorem gauge_openedSpot (p : Sheet r) :
    S.gauge (S.openedSpot p - DefectTQFT.SurgeryHQFT.OpenBook.Model.mid r) ≤ 1 ∧
      (S.gauge (S.openedSpot p - DefectTQFT.SurgeryHQFT.OpenBook.Model.mid r) = 1 ↔
        (p.2.1 : ℝ) = 1 ∨ (p.2.2 : ℝ) = -((r : ℝ) / 2) ∨ (p.2.2 : ℝ) = r / 2) := by
  obtain ⟨e₁, e₂⟩ := S.gauge_push_iff (fun _ => p.1) (S.spot p)
  obtain ⟨h₁, h₂⟩ := S.gauge_cone p.1 p.2.1.2 p.2.2.2
  exact ⟨e₁.2 h₁, e₂.trans h₂⟩

/-- The abscissa of a slot on the chain. -/
theorem slot_abscissa (j : Fin r) :
    (slots r j).re - DefectTQFT.SurgeryHQFT.OpenBook.Model.mid r =
        (j : ℕ) + 1 / 2 - (r : ℝ) / 2 ∧ (slots r j).im = 0 := by
  simp [slots, DefectTQFT.SurgeryHQFT.OpenBook.Model.mid]
  ring

/-- **Inside a slit are only its points of the chain.** -/
theorem onSlit_iff (p : Sheet r) (k : Fin r) :
    ((frame (slots r k) (DefectTQFT.SurgeryHQFT.OpenBook.Model.mid r + S.spot p)).im = 0 ∧
      |(frame (slots r k) (DefectTQFT.SurgeryHQFT.OpenBook.Model.mid r + S.spot p)).re| <
        1 / 20) ↔
    (p.2.1 : ℝ) = 0 ∧ |(p.2.2 : ℝ) - ((k : ℕ) + 1 / 2 - (r : ℝ) / 2)| < slitReach := by
  set m := DefectTQFT.SurgeryHQFT.OpenBook.Model.mid r
  obtain ⟨sa, si⟩ := slot_abscissa k
  obtain ⟨-, e₂⟩ := frame_formula (slots r k) ((m : ℂ) + S.spot p)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add, si,
    sub_zero] at e₂
  obtain ⟨hreach, hreach', -⟩ := slit_consts
  constructor
  · rintro ⟨h₀, h₁⟩
    rw [abs_re_sub_of_frame h₀] at h₁
    rw [e₂] at h₀
    simp only [Complex.add_re, Complex.ofReal_re] at h₁
    set d := m + (S.spot p).re - (slots r k).re with hd
    have hx : ((k : ℕ) : ℝ) + 1 / 2 + d - r / 2 ∈ span r := by
      have : ((k : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast k.isLt
      have : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
      obtain ⟨a, b⟩ := abs_lt.1 h₁
      constructor <;> linarith
    have e : S.spot p = S.cone p.1 0 (((k : ℕ) : ℝ) + 1 / 2 + d - r / 2) := by
      rw [cone, sub_zero, one_smul, zero_smul, add_zero, S.chain_slit k.isLt h₁.le]
      refine Complex.ext ?_ ?_ <;> simp only [hd] <;> linarith
    rcases (S.cone_eq_cone_iff p.2.1.2 ⟨le_rfl, zero_le_one⟩ p.2.2.2 hx).1 e with
      ⟨-, h, -⟩ | ⟨ht, hx', -⟩
    · exact absurd h zero_ne_one
    · refine ⟨ht, ?_⟩
      rw [hx']
      convert h₁ using 2
      ring
  · rintro ⟨ht, hx⟩
    set d := (p.2.2 : ℝ) - ((k : ℕ) + 1 / 2 - (r : ℝ) / 2) with hd
    have e : S.spot p = ⟨((k : ℕ) : ℝ) + 1 / 2 + d - r / 2, slitRise * d⟩ := by
      rw [spot, cone, ht, sub_zero, one_smul, zero_smul, add_zero, ← S.chain_slit k.isLt hx.le]
      congr 1
      rw [hd]
      ring
    have hre : (m : ℝ) + (S.spot p).re - (slots r k).re = d := by
      rw [e]
      show m + (((k : ℕ) : ℝ) + 1 / 2 + d - r / 2) - _ = d
      linarith
    have h₀ : (frame (slots r k) ((m : ℂ) + S.spot p)).im = 0 := by
      rw [e₂, hre, e]
      simp
    refine ⟨h₀, (abs_re_sub_of_frame h₀).2 ?_⟩
    simpa [hre] using hx

/-- **The openings identify by a rule without the shape.** -/
theorem openedSpot_eq_iff (p p' : Sheet r) :
    S.openedSpot p = S.openedSpot p' ↔ SameSheet p p' := by
  rw [openedSpot, openedSpot,
    DefectTQFT.SurgeryHQFT.OpenBook.Model.push_eq_push_iff isCentres_slots, add_right_inj,
    spot, spot, S.cone_eq_cone_iff p.2.1.2 p'.2.1.2 p.2.2.2 p'.2.2.2]
  have key := fun k => S.onSlit_iff p k
  constructor
  · rintro ⟨⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩, hs⟩
    · exact Or.inl ⟨h₁, h₂, h₃⟩
    · refine Or.inr ⟨Subtype.ext h₁, Subtype.ext h₂, ?_⟩
      rcases h₃ with ht | hb
      · by_cases hslit : InSlit r p.2.2
        · obtain ⟨j, hj, hd⟩ := hslit
          obtain ⟨a, b⟩ := (key ⟨j, hj⟩).2 ⟨ht, hd⟩
          exact Or.inl (hs _ a b)
        · exact Or.inr ⟨ht, hslit⟩
      · exact Or.inl hb
  · rintro (⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩)
    · exact ⟨Or.inl ⟨h₁, h₂, h₃⟩, fun _ _ _ => h₃⟩
    · refine ⟨Or.inr ⟨congrArg Subtype.val h₁, congrArg Subtype.val h₂,
        h₃.symm.imp (fun h => h.1) id⟩, fun k a b => ?_⟩
      obtain ⟨-, hd⟩ := (key k).1 ⟨a, b⟩
      exact h₃.resolve_right fun h => h.2 ⟨k, k.isLt, hd⟩

/-- **The identifications on the rectangle.** -/
theorem moved_eq_moved_iff (p p' : Sheet r) : S.moved p = S.moved p' ↔ SameSheet p p' := by
  rw [← S.openedSpot_eq_iff]
  refine ⟨fun e => ?_, fun e => by rw [moved, moved, e]⟩
  set s := wholeSegment S.size_pos
  have := (radialPush_injective s.isSize_rect S.isSize_gauge S.gauge_lt_rect s.core_mem.1
    s.core_mem.2 (S.gauge_openedSpot p).1 (S.gauge_openedSpot p').1 ⟨zero_le_one, le_rfl⟩
    ⟨zero_le_one, le_rfl⟩ (add_left_cancel e) (by simp)).1
  exact sub_left_inj.1 this

/-- At the time `1` the radial move takes only the core into the core. -/
theorem radialPush_one_le {v : ℂ}
    (h : (wholeSegment S.size_pos).rect (radialPush (wholeSegment S.size_pos).core
      (wholeSegment S.size_pos).rect S.gauge 1 v) ≤ (wholeSegment S.size_pos).core) :
    radialPush (wholeSegment S.size_pos).core (wholeSegment S.size_pos).rect S.gauge 1 v = v := by
  set s := wholeSegment S.size_pos
  obtain ⟨h₀, h₁⟩ := s.core_mem
  refine radialPush_of_le h₀ (not_lt.1 fun hv => ?_) 1
  rw [size_radialPush s.isSize_rect S.isSize_gauge S.gauge_lt_rect h₀ h₁ hv.le
    ⟨zero_le_one, le_rfl⟩] at h
  have hl := (radialLevel_nonneg s.isSize_rect S.isSize_gauge S.gauge_lt_rect h₀ h₁ v).lt_of_ne'
    fun e => hv.not_ge
      ((radialLevel_eq_zero_iff s.isSize_rect S.isSize_gauge S.gauge_lt_rect h₀ h₁).1 e)
  nlinarith [mul_pos hl (sub_pos.2 h₁)]

/-- **The places are on the rectangle less the holes**, on its edge by a rule without the shape. -/
theorem moved_spec (p : Sheet r) : S.moved p ∈ couponPage r ∧
    ((wholeSegment S.size_pos).rect (S.moved p - DefectTQFT.SurgeryHQFT.OpenBook.Model.mid r) = 1 ↔
      (p.2.1 : ℝ) = 1 ∨ (p.2.2 : ℝ) = -((r : ℝ) / 2) ∨ (p.2.2 : ℝ) = r / 2) := by
  set s := wholeSegment S.size_pos with hs
  set m := DefectTQFT.SurgeryHQFT.OpenBook.Model.mid r with hm
  obtain ⟨hu, hu1⟩ := S.gauge_openedSpot p
  obtain ⟨hle, heq⟩ := size_radialPush_one s.isSize_rect S.isSize_gauge S.gauge_lt_rect
    s.core_mem.1 s.core_mem.2 hu
  have e : S.moved p - m = radialPush s.core s.rect S.gauge 1 (S.openedSpot p - m) := by
    rw [moved, add_sub_cancel_left]
  refine ⟨?_, by rw [e, heq, hu1]⟩
  have hr := S.one_le_size
  have hsize : (s.size : ℝ) = r := rfl
  have hle' := hle
  rw [← e] at hle'
  obtain ⟨a, a'⟩ := max_le_iff.1 hle'
  rw [div_le_one (by rw [hsize]; linarith), abs_le] at a
  rw [div_le_one (by norm_num), abs_le] at a'
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero,
    hsize] at a a'
  have hmid : m = ((r : ℝ) - 1) / 2 := rfl
  refine ⟨⟨by linarith [a.1], by linarith [a.2]⟩, abs_le.2 a', fun j => not_lt.1 fun hj => ?_⟩
  have hcore := (S.near_slot (v := S.moved p - m) (k := j) (by
    rw [add_sub_cancel]
    exact (le_of_lt hj).trans (by norm_num))).1
  rw [e] at hcore
  have hid := S.radialPush_one_le hcore
  rw [← e, sub_left_inj] at hid
  rw [hid] at hj
  exact hj.not_ge (DefectTQFT.SurgeryHQFT.OpenBook.Model.norm_push_sub isCentres_slots _ _ j).1

/-- Inside a slit there is one slot. -/
theorem slot_unique {x : ℝ} {j k : Fin r}
    (hj : |x - (((j : ℕ) : ℝ) + 1 / 2 - r / 2)| < slitReach)
    (hk : |x - (((k : ℕ) : ℝ) + 1 / 2 - r / 2)| < slitReach) : j = k := by
  obtain ⟨a, b⟩ := abs_lt.1 hj
  obtain ⟨c, d⟩ := abs_lt.1 hk
  have := slit_consts.2.1
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · have : ((j : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast h
    linarith
  · have : ((k : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
    linarith

/-- **The cones opened cover the unit less the holes.** -/
theorem exists_openedSpot_eq {w : ℂ}
    (hu : S.gauge (w - DefectTQFT.SurgeryHQFT.OpenBook.Model.mid r) ≤ 1)
    (hw : ∀ k, 1 / 20 ≤ ‖w - slots r k‖) : ∃ p, S.openedSpot p = w := by
  set m := DefectTQFT.SurgeryHQFT.OpenBook.Model.mid r
  set z := collapse (slots r) w with hz
  have hzu : S.gauge (z - m) ≤ 1 := by
    by_cases h : ∃ k, ‖w - slots r k‖ < 1 / 10
    · obtain ⟨k, hk⟩ := h
      refine (S.near_slot (k := k) ?_).2.le
      rw [add_sub_cancel]
      exact (DefectTQFT.SurgeryHQFT.OpenBook.Model.norm_collapse_sub_lt isCentres_slots hk).le
    · push Not at h
      rwa [hz, DefectTQFT.SurgeryHQFT.OpenBook.Model.collapse_of_far h]
  obtain ⟨b, t, ht, x, hx, e⟩ := S.exists_cone_eq hzu
  suffices h : ∃ b', S.cone b' t x = z - m ∧ ∀ k, (frame (slots r k) z).im = 0 →
      |(frame (slots r k) z).re| < 1 / 20 → (b' = true ↔ 0 ≤ (frame (slots r k) w).im) by
    obtain ⟨b', e', hb'⟩ := h
    refine ⟨(b', ⟨t, ht⟩, ⟨x, hx⟩), ?_⟩
    show push (slots r) _ ((m : ℂ) + S.cone b' t x) = w
    rw [e', add_sub_cancel]
    exact DefectTQFT.SurgeryHQFT.OpenBook.Model.push_collapse isCentres_slots _ hw hb'
  have ez : (m : ℂ) + S.spot (b, ⟨t, ht⟩, ⟨x, hx⟩) = z := by
    show (m : ℂ) + S.cone b t x = z
    rw [e, add_sub_cancel]
  by_cases hs : ∃ k, (frame (slots r k) z).im = 0 ∧ |(frame (slots r k) z).re| < 1 / 20
  · obtain ⟨k, hk⟩ := hs
    have hk' := (S.onSlit_iff (b, ⟨t, ht⟩, ⟨x, hx⟩) k).1 (by rw [ez]; exact hk)
    refine ⟨decide (0 ≤ (frame (slots r k) w).im), ?_, fun j h₀ h₁ => ?_⟩
    · rw [← e]
      exact (S.cone_eq_cone_iff ht ht hx hx).2 (Or.inr ⟨rfl, rfl, Or.inl hk'.1⟩)
    · have hj' := (S.onSlit_iff (b, ⟨t, ht⟩, ⟨x, hx⟩) j).1 (by rw [ez]; exact ⟨h₀, h₁⟩)
      rw [slot_unique hj'.2 hk'.2, decide_eq_true_iff]
  · exact ⟨b, e, fun k h₀ h₁ => absurd ⟨k, h₀, h₁⟩ hs⟩

/-- **The rectangle less the holes is covered.** -/
theorem exists_moved_eq {z : ℂ} (hz : z ∈ couponPage r) : ∃ p, S.moved p = z := by
  set s := wholeSegment S.size_pos with hs
  set m := DefectTQFT.SurgeryHQFT.OpenBook.Model.mid r
  obtain ⟨h₀, h₁⟩ := s.core_mem
  have hr := S.one_le_size
  have hsize : (s.size : ℝ) = r := rfl
  have hmid : m = ((r : ℝ) - 1) / 2 := rfl
  set v := z - m with hv
  have hrect : s.rect v ≤ 1 := by
    refine max_le ?_ ?_
    · rw [div_le_one (by rw [hsize]; linarith), hsize, abs_le, hv, Complex.sub_re,
        Complex.ofReal_re]
      constructor <;> linarith [hz.1.1, hz.1.2]
    · rw [div_le_one (by norm_num), hv, Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact hz.2.1
  have hlow : S.gauge v ≤ 1 := by
    rcases eq_or_ne v 0 with e | e
    · rw [e, S.isSize_gauge.map_zero]
      exact zero_le_one
    · exact (S.gauge_lt_rect v e).le.trans hrect
  obtain ⟨t, ht, u, hu, hpush, hweight⟩ := exists_radialPush_eq s.isSize_rect S.isSize_gauge
    S.gauge_lt_rect h₀ h₁ hlow le_rfl
    (sub_nonneg.2 ((radialLevel_le_one_iff s.isSize_rect S.isSize_gauge S.gauge_lt_rect h₀ h₁
      v).1.2 hlow))
  have ht1 : t = 1 := by
    by_contra hne
    have hlt : t < 1 := ht.2.lt_of_ne hne
    have hlev : radialLevel s.core s.rect S.gauge u = 1 := by
      rcases mul_eq_zero.1 hweight with h | h <;> linarith
    have hu1 := ((radialLevel_le_one_iff s.isSize_rect S.isSize_gauge S.gauge_lt_rect h₀ h₁
      u).2).1 hlev
    have hu0 : u ≠ 0 := fun e => by
      rw [e, S.isSize_gauge.map_zero] at hu1
      exact zero_ne_one hu1
    have hru : 1 < s.rect u := hu1.symm.trans_lt (S.gauge_lt_rect u hu0)
    have := size_radialPush s.isSize_rect S.isSize_gauge S.gauge_lt_rect h₀ h₁
      (h₁.le.trans hru.le) ht
    rw [hpush, hlev] at this
    nlinarith [mul_lt_mul_of_pos_left hru (sub_pos.2 hlt)]
  subst ht1
  obtain ⟨p, hp⟩ := S.exists_openedSpot_eq (w := (m : ℂ) + u) (by rwa [add_sub_cancel_left])
    fun k => not_lt.1 fun hk => by
      have hc := (S.near_slot (v := u) (k := k) (hk.le.trans (by norm_num))).1
      have e : v = u := by rw [← hpush, radialPush_of_le h₀ hc]
      rw [← e, hv, add_sub_cancel] at hk
      exact hk.not_ge (hz.2.2 k)
  refine ⟨p, ?_⟩
  rw [moved, hp, add_sub_cancel_left, hpush, hv, add_sub_cancel]

/-- **On the circles nothing depends on the shape.** -/
theorem moved_eq_of_circle (T : Shape r) (p : Sheet r) {k : Fin r}
    (hk : ‖S.moved p - (k : ℕ)‖ = 1 / 20) : T.moved p = S.moved p := by
  set s := wholeSegment S.size_pos with hs
  set m := DefectTQFT.SurgeryHQFT.OpenBook.Model.mid r
  obtain ⟨h₀, h₁⟩ := s.core_mem
  have hcore := (S.near_slot (v := S.moved p - m) (k := k) (by
    rw [add_sub_cancel]
    exact hk.le.trans (by norm_num))).1
  rw [show S.moved p - m = radialPush s.core s.rect S.gauge 1 (S.openedSpot p - m) by
    rw [moved, add_sub_cancel_left]] at hcore
  have hid := S.radialPush_one_le hcore
  have hS : S.moved p = S.openedSpot p := by
    rw [moved, hid, add_sub_cancel]
  rw [hS] at hk ⊢
  obtain ⟨hi, hre⟩ :=
    (DefectTQFT.SurgeryHQFT.OpenBook.Model.norm_push_sub isCentres_slots (fun _ => p.1)
      ((m : ℂ) + S.spot p) k).2.1 hk
  have hspot : T.spot p = S.spot p := by
    obtain ⟨e₁, e₂⟩ := frame_formula (slots r k) ((m : ℂ) + S.spot p)
    obtain ⟨sa, si⟩ := slot_abscissa k
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add, si,
      sub_zero] at e₁ e₂
    rw [hi] at e₂
    set d := m + (S.spot p).re - (slots r k).re with hd
    have hy : (S.spot p).im = slitRise * d := by linarith
    have hd' : |d| ≤ slitReach := by
      rw [e₁, hy, show 9999 / 10001 * d + 200 / 10001 * (slitRise * d) = d * (10001 / 9999) by
        norm_num [slitRise]; ring, abs_mul,
        abs_of_pos (show (0 : ℝ) < 10001 / 9999 by norm_num)] at hre
      rw [slitReach]
      linarith
    have hx : ((k : ℕ) : ℝ) + 1 / 2 + d - r / 2 ∈ span r := by
      have : ((k : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast k.isLt
      have : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
      have := slit_consts.2.1
      obtain ⟨a, b⟩ := abs_le.1 hd'
      constructor <;> linarith
    have e : S.spot p = S.cone p.1 0 (((k : ℕ) : ℝ) + 1 / 2 + d - r / 2) := by
      rw [cone, sub_zero, one_smul, zero_smul, add_zero, S.chain_slit k.isLt hd']
      refine Complex.ext ?_ ?_ <;> simp only [hd] <;> linarith
    rcases (S.cone_eq_cone_iff p.2.1.2 ⟨le_rfl, zero_le_one⟩ p.2.2.2 hx).1 e with
      ⟨-, h, -⟩ | ⟨ht, hx', -⟩
    · exact absurd h zero_ne_one
    · simp only [spot, cone, ht, hx', S.chain_slit k.isLt hd', T.chain_slit k.isLt hd', sub_zero,
        one_smul, zero_smul, add_zero]
  have hT : T.openedSpot p = S.openedSpot p := by rw [openedSpot, openedSpot, hspot]
  rw [moved, hT, radialPush_of_le (wholeSegment T.size_pos).core_mem.1 ?_, add_sub_cancel]
  rw [← hid]
  exact hcore

/-- A cone lies on its side of the slits. -/
theorem side_of_near (p : Sheet r) (k : Fin r)
    (h : |DefectTQFT.SurgeryHQFT.OpenBook.Model.mid r + (S.spot p).re - (slots r k).re| ≤
      slitReach) :
    cond p.1
      (0 ≤ (frame (slots r k) (DefectTQFT.SurgeryHQFT.OpenBook.Model.mid r + S.spot p)).im)
      ((frame (slots r k) (DefectTQFT.SurgeryHQFT.OpenBook.Model.mid r + S.spot p)).im ≤ 0) := by
  set m := DefectTQFT.SurgeryHQFT.OpenBook.Model.mid r
  obtain ⟨b, ⟨t, ht⟩, ⟨x, hx⟩⟩ := p
  obtain ⟨sa, si⟩ := slot_abscissa k
  obtain ⟨-, e₂⟩ := frame_formula (slots r k) ((m : ℂ) + S.cone b t x)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add, si,
    sub_zero] at e₂
  set z := S.cone b t x with hz
  set d := m + z.re - (slots r k).re with hd
  set x' := ((k : ℕ) : ℝ) + 1 / 2 + d - r / 2 with hx'
  have hc' : (S.chain x').re = z.re ∧ (S.chain x').im = slitRise * d := by
    have h' : |d| ≤ slitReach := h
    rw [hx', S.chain_slit k.isLt h']
    exact ⟨show _ + _ + d - _ = z.re by linarith, rfl⟩
  obtain ⟨z₁, z₂⟩ := S.re_cone b t x
  rw [← hz] at z₁ z₂
  have hchain := (S.chain_sub (x := x') (y := x)).2
  rw [hc'.1, hc'.2, z₁, show (1 - t) * (S.chain x).re + t * S.mid - (S.chain x).re =
    t * (S.mid - (S.chain x).re) by ring, abs_mul, abs_of_nonneg ht.1] at hchain
  obtain ⟨a, a'⟩ := abs_le.1 hchain
  obtain ⟨hs, -⟩ := S.steep hx b
  have hts := mul_le_mul_of_nonneg_left hs.le ht.1
  show cond b (0 ≤ (frame (slots r k) ((m : ℂ) + z)).im)
    ((frame (slots r k) ((m : ℂ) + z)).im ≤ 0)
  rw [e₂]
  cases b <;> simp [pole] at hts z₂ ⊢ <;> nlinarith

theorem between_zero (T : Shape r) : S.between T ⟨0, le_rfl, zero_le_one⟩ = S := by
  obtain ⟨a, b, c, d, e, f, g, h, i, j⟩ := S
  simp [between]

theorem between_one (T : Shape r) : S.between T ⟨1, zero_le_one, le_rfl⟩ = T := by
  obtain ⟨a, b, c, d, e, f, g, h, i, j⟩ := T
  simp [between]

/-- **The places are continuous along a segment of shapes.** -/
theorem continuous_moved (T : Shape r) :
    Continuous fun q : Icc (0 : ℝ) 1 × Sheet r => (S.between T q.1).moved q.2 := by
  set m : ℂ := (DefectTQFT.SurgeryHQFT.OpenBook.Model.mid r : ℂ)
  set s := wholeSegment S.size_pos with hs
  obtain ⟨h₀, h₁⟩ := s.core_mem
  have hb : Continuous fun q : Icc (0 : ℝ) 1 × Sheet r => q.2.1 := by fun_prop
  have hl : Continuous fun q : Icc (0 : ℝ) 1 × Sheet r => (q.1 : ℝ) := by fun_prop
  have ht : Continuous fun q : Icc (0 : ℝ) 1 × Sheet r => (q.2.2.1 : ℝ) := by fun_prop
  have hx : Continuous fun q : Icc (0 : ℝ) 1 × Sheet r => (q.2.2.2 : ℝ) := by fun_prop
  have hspot : Continuous fun q : Icc (0 : ℝ) 1 × Sheet r => (S.between T q.1).spot q.2 := by
    have hw := (continuous_wave r).comp hx
    have hL : Continuous fun q : Icc (0 : ℝ) 1 × Sheet r => leftRamp r q.2.2.2 := by
      unfold leftRamp; fun_prop
    have hR : Continuous fun q : Icc (0 : ℝ) 1 × Sheet r => rightRamp r q.2.2.2 := by
      unfold rightRamp; fun_prop
    have hc : Continuous fun q : Icc (0 : ℝ) 1 × Sheet r => cond q.2.1 (1 : ℝ) (-1) :=
      (continuous_of_discreteTopology (f := fun b : Bool => cond b (1 : ℝ) (-1))).comp hb
    have e : (fun q : Icc (0 : ℝ) 1 × Sheet r => (S.between T q.1).spot q.2) = fun q =>
        Complex.equivRealProdCLM.symm
          ((1 - (q.2.2.1 : ℝ)) * ((S.between T q.1).chain q.2.2.2).re +
            q.2.2.1 * (S.between T q.1).mid,
          (1 - (q.2.2.1 : ℝ)) * ((S.between T q.1).chain q.2.2.2).im +
            q.2.2.1 * (cond q.2.1 (1 : ℝ) (-1) * (S.between T q.1).height)) := by
      funext q
      obtain ⟨l, b, t, x⟩ := q
      obtain ⟨e₁, e₂⟩ := (S.between T l).re_cone b t x
      refine Complex.ext e₁ (e₂.trans ?_)
      cases b <;> simp
    rw [e]
    simp only [chain, between, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]
    fun_prop
  have hopen : Continuous fun q : Icc (0 : ℝ) 1 × Sheet r =>
      (S.between T q.1).openedSpot q.2 := by
    refine (continuous_const.add hspot).add (continuous_finsetSum _ fun k _ => ?_)
    have ho : Continuous fun q : Icc (0 : ℝ) 1 × Sheet r =>
        frame (slots r k) (m + (S.between T q.1).spot q.2) :=
      DefectTQFT.SurgeryHQFT.OpenBook.Model.continuous_frame continuous_const
        (continuous_const.add hspot)
    refine (Continuous.sub ?_ (Complex.continuous_im.comp ho)).smul continuous_const
    refine continuous_iff_continuousAt.2 fun q => ?_
    have hev : ∀ᶠ u in 𝓝 q, u.2.1 = q.2.1 :=
      hb.continuousAt.preimage_mem_nhds ((isOpen_discrete {q.2.1}).mem_nhds rfl)
    refine (continuousAt_opened ho q.2.1 q fun h₀ h₁ => ?_).congr
      (hev.mono fun u hu => by simp only [hu, m])
    rw [abs_re_sub_of_frame h₀] at h₁
    have hre : Continuous fun u : Icc (0 : ℝ) 1 × Sheet r =>
        |(m + (S.between T u.1).spot u.2).re - (slots r k).re| :=
      ((Complex.continuous_re.comp (continuous_const.add hspot)).sub continuous_const).abs
    filter_upwards [hev, hre.continuousAt.eventually_lt continuousAt_const h₁] with u hu hlt
    have := (S.between T u.1).side_of_near u.2 k (by
      simpa [m] using hlt.le)
    rwa [hu] at this
  have hv : Continuous fun q : Icc (0 : ℝ) 1 × Sheet r =>
      (S.between T q.1).openedSpot q.2 - m := hopen.sub continuous_const
  set V := fun q : Icc (0 : ℝ) 1 × Sheet r => (S.between T q.1).openedSpot q.2 - m with hV
  have hrectV : Continuous fun q => s.rect (V q) := s.isSize_rect.continuous.comp hv
  have hgauge : Continuous fun q => (S.between T q.1).gauge (V q) := by
    have key : ∀ (X : Icc (0 : ℝ) 1 → ℂ), Continuous X →
        (∀ l, ((S.between T l).IsEnd (X l) (-((r : ℝ) / 2))) ∨
          (S.between T l).IsEnd (X l) (r / 2)) →
        Continuous fun q : Icc (0 : ℝ) 1 × Sheet r =>
          sideForm (X q.1) (S.between T q.1).mid (S.between T q.1).height (V q) := by
      intro X hX hend
      have hf : ∀ l, (X l).re ≠ 0 ∧
          |(X l).im / (X l).re * (S.between T l).mid| < (S.between T l).height := fun l => by
        rcases hend l with h | h <;>
          obtain ⟨-, -, a, -, b⟩ := (S.between T l).end_facts h <;>
          exact ⟨a, by linarith [abs_nonneg ((S.between T l).mid - (X l).re)]⟩
      have hXr := (Complex.continuous_re.comp hX).comp
        (continuous_fst : Continuous fun q : Icc (0 : ℝ) 1 × Sheet r => q.1)
      have hXi := (Complex.continuous_im.comp hX).comp
        (continuous_fst : Continuous fun q : Icc (0 : ℝ) 1 × Sheet r => q.1)
      have hM : Continuous fun q : Icc (0 : ℝ) 1 × Sheet r => (S.between T q.1).mid := by
        simp only [between]; fun_prop
      have hP : Continuous fun q : Icc (0 : ℝ) 1 × Sheet r => (S.between T q.1).height := by
        simp only [between]; fun_prop
      have hne : ∀ q : Icc (0 : ℝ) 1 × Sheet r, (X q.1).re ≠ 0 := fun q => (hf q.1).1
      have hσ := hXi.div hXr hne
      have hvr := Complex.continuous_re.comp hv
      have hvi := Complex.continuous_im.comp hv
      unfold sideForm
      refine (hvr.div hXr hne).add (((continuous_const.sub (hM.div hXr hne))).mul
        ((((hvi.sub (hσ.mul hvr)).max continuous_const).div (hP.sub (hσ.mul hM)) ?_).add
          (((hvi.sub (hσ.mul hvr)).neg.max continuous_const).div (hP.add (hσ.mul hM)) ?_))) <;>
        intro q <;> have := abs_lt.1 (hf q.1).2
      · exact (sub_pos.2 this.2).ne'
      · exact ne_of_gt (show (0 : ℝ) < (S.between T q.1).height +
          (X q.1).im / (X q.1).re * (S.between T q.1).mid by linarith)
    exact (key (fun l => (S.between T l).left) (by simp only [between]; fun_prop)
      fun l => Or.inl (Or.inl ⟨rfl, rfl⟩)).max
      (key (fun l => (S.between T l).right) (by simp only [between]; fun_prop)
        fun l => Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hlevel : Continuous fun q : Icc (0 : ℝ) 1 × Sheet r =>
      radialLevel s.core s.rect (S.between T q.1).gauge (V q) := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    rcases eq_or_ne (V q) 0 with e | e
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hrectV.continuousAt.eventually_lt continuousAt_const
        (show s.rect (V q) < s.core by rw [e, s.isSize_rect.map_zero]; exact h₀)] with u hu
      exact (radialLevel_of_le hu.le).symm
    · exact ((continuous_const.max (hrectV.sub continuous_const)).mul hgauge).continuousAt.div
        (hrectV.sub (continuous_const.mul hgauge)).continuousAt
        (radial_denom_pos (S.between T q.1).isSize_gauge (S.between T q.1).gauge_lt_rect h₁ e).ne'
  have hscale : Continuous fun q : Icc (0 : ℝ) 1 × Sheet r =>
      radialScale s.core s.rect (S.between T q.1).gauge (V q) :=
    (continuous_const.add (hlevel.mul continuous_const)).div (hrectV.max continuous_const)
      fun q => (h₀.trans_le (le_max_right _ _)).ne'
  exact continuous_const.add
    ((continuous_const.add (continuous_const.mul hscale)).smul hv)

end Shape

end FieldTheoryResults.PinchCollar

end
