/-
The loops of a slab slid off it along the two bridges.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.PairColours

/-!
# Sliding the loops of a slab

Near a slab the loops of its two bridges slide towards the end of the slab: at the time `t` a
bridge has the points of its loop from `t` on.  So the slide starts at the colour with the two
loops, ends at the base point, is still at the end of the slab, and at the start of the slab runs
once along each loop.

## Main definitions and results

* `FusionFieldTheory.Handles.slideColour`: the slide.
* `FusionFieldTheory.Handles.slideColour_zero`, `slideColour_one`: **its ends.**
* `FusionFieldTheory.Handles.slideColour_of_ge`: **it is still at the end of the slab.**
-/

open Set Surface.StandardModel

noncomputable section

namespace FusionFieldTheory.Handles

variable {g : ℕ} {a t : ℝ} {B : Type} [TopologicalSpace B] {b : B} {L : Fin g → Path b b}
  {i : Fin g} {p m : Path b b} {w : ℂ}

/-- The loops on the two bridges of a slab at a time of their slide to the end of the slab. -/
def slideColour (a : ℝ) (i : Fin g) (p m : Path b b) (z : ℝ × ℂ) : B :=
  if 0 < z.2.im then p.extend (max z.1 (slabTime a i z.2))
  else m.extend (max z.1 (slabTime a i z.2))

/-- The slide is continuous off the axis. -/
theorem continuousOn_slideColour (a : ℝ) (i : Fin g) (p m : Path b b) :
    ContinuousOn (slideColour a i p m) {z | z.2.im ≠ 0} := by
  have him : Continuous fun z : ℝ × ℂ => z.2.im := Complex.continuous_im.comp continuous_snd
  have htime : Continuous fun z : ℝ × ℂ => max z.1 (slabTime a i z.2) :=
    continuous_fst.max ((((Complex.continuous_re.comp continuous_snd).sub continuous_const).add
      continuous_const).div_const _)
  refine continuousOn_of_forall_continuousAt fun z hz => ?_
  rcases lt_or_gt_of_ne hz with h | h
  · refine (m.continuous_extend.comp htime).continuousAt.congr ?_
    filter_upwards [(isOpen_lt him continuous_const).mem_nhds h] with y hy
    exact (if_neg (not_lt.2 hy.le)).symm
  · refine (p.continuous_extend.comp htime).continuousAt.congr ?_
    filter_upwards [(isOpen_lt continuous_const him).mem_nhds h] with y hy
    exact (if_pos hy).symm

/-- Just before a slab the colour of a tuple is the base point. -/
theorem planarColour_eq_of_near (har : a < radius g) (L : Fin g → Path b b)
    (h : centre g i - radius g ≤ w.re) (h' : w.re ≤ centre g i - a) :
    planarColour a L w = b := by
  refine planarColour_of_forall L fun j => Or.inl ?_
  rcases lt_or_ge j i with hj | hj
  · rcases le_or_gt 0 a with ha | ha
    · have h3 := three_radius_lt_abs_sub_centre hj.ne
      rw [abs_of_nonpos (by linarith [centre_lt_centre hj])] at h3
      have hr : 0 < radius g := radius_pos i
      rw [abs_of_nonneg (by linarith)]
      linarith
    · exact ha.le.trans (abs_nonneg _)
  · rcases le_or_gt a 0 with ha | ha
    · exact ha.trans (abs_nonneg _)
    · exact le_abs_of_re_le ha hj h'

/-- **The slide starts at the colour with two loops.** -/
theorem slideColour_zero (ha : 0 < a) (har : a < radius g)
    (h : centre g i - radius g ≤ w.re) :
    slideColour a i p m (0, w) = pairColour a L i p m w := by
  rcases le_or_gt w.re (centre g i - a) with h' | h'
  · rw [pairColour_of_le h', planarColour_eq_of_near har L h h']
    have hs : max 0 (slabTime a i w) = 0 :=
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    simp only [slideColour, hs, Path.extend_zero, ite_self]
  · have hs : max 0 (slabTime a i w) = slabTime a i w :=
      max_eq_right (div_nonneg (by linarith) (by linarith))
    simp only [slideColour, hs, pairColour, slabGlue, if_neg h'.not_ge]

/-- **The slide ends at the colour without loops.** -/
theorem slideColour_one (har : a < radius g) (h : centre g i - radius g ≤ w.re) :
    slideColour a i p m (1, w) = pairColour a L i (Path.refl b) (Path.refl b) w := by
  have hs : 1 ≤ max (1 : ℝ) (slabTime a i w) := le_max_left _ _
  have h0 : slideColour a i p m (1, w) = b := by
    simp only [slideColour, p.extend_of_one_le hs, m.extend_of_one_le hs, ite_self]
  rcases le_or_gt w.re (centre g i - a) with h' | h'
  · rw [h0, pairColour_of_le h', planarColour_eq_of_near har L h h']
  · simp [h0, pairColour, slabGlue, h'.not_ge]

/-- **At the end of the slab the slide is still.** -/
theorem slideColour_of_ge (ha : 0 < a) (h : centre g i + a ≤ w.re) :
    slideColour a i p m (t, w) = b := by
  have hs : 1 ≤ max t (slabTime a i w) := (one_le_slabTime ha h).trans (le_max_right _ _)
  simp only [slideColour, p.extend_of_one_le hs, m.extend_of_one_le hs, ite_self]

end FusionFieldTheory.Handles
