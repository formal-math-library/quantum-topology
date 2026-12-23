/-
A strand that crosses the disc, and a hole beside it.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Collared
import Canon.Lemmas.Jordan.ArcChain

/-!
# A hole beside a strand

## Main definitions and results

* `BarNatan.holeBesideStrand`: the picture of the diameter from `i` to `-i` and of a hole beside it.
* `BarNatan.isCollared_holeBesideStrand`: it is collared.
-/

open Set Metric Jordan
open scoped Real

noncomputable section

namespace BarNatan

theorem exp_markAngle_two (q : Fin 2) :
    (Circle.exp (markAngle 2 q) : ℂ) = if q = 0 then Complex.I else -Complex.I := by
  have h : markAngle 2 q = π / 2 + q * π := by
    rw [markAngle]
    push_cast
    ring
  rw [Circle.coe_exp, h]
  fin_cases q
  · simp [Complex.exp_mul_I]
  · simp [Complex.exp_mul_I, add_mul, Complex.exp_add]

theorem eq_I_or_eq_neg_I_iff {z : ℂ} :
    z = Complex.I ∨ z = -Complex.I ↔ ‖z‖ = 1 ∧ z.re = 0 := by
  constructor
  · rintro (rfl | rfl) <;> simp
  · rintro ⟨hz, hre⟩
    have h1 : z.im * z.im = 1 := by
      have := Complex.sq_norm z
      rw [hz, Complex.normSq_apply, hre] at this
      linarith
    exact (mul_self_eq_one_iff.1 h1).imp (fun h => Complex.ext (by simpa) (by simpa))
      fun h => Complex.ext (by simpa) (by simpa)

theorem mem_circlePoints_two {z : ℂ} : z ∈ circlePoints 2 ↔ ‖z‖ = 1 ∧ z.re = 0 := by
  rw [← eq_I_or_eq_neg_I_iff]
  simp only [circlePoints, mem_range, exp_markAngle_two, Fin.exists_fin_two]
  exact or_congr eq_comm eq_comm

/-- The diameter from `i` to `-i`. -/
theorem mem_segment_I {z : ℂ} : z ∈ segment ℝ Complex.I (-Complex.I) ↔ z.re = 0 ∧ ‖z‖ ≤ 1 := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨by simp, (norm_add_le _ _).trans ?_⟩
    simp [abs_of_nonneg ha, abs_of_nonneg hb, hab]
  · rintro ⟨hre, hz⟩
    have him := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
    exact ⟨(1 + z.im) / 2, (1 - z.im) / 2, by linarith, by linarith, by ring,
      Complex.ext (by simp [hre]) (by simp; ring)⟩

/-- The disc with a hole on the right. -/
def rightHoledDisc : HoledDisc (Fin 1) where
  centre _ := 1 / 2
  radius _ := 1 / 4
  radius_pos _ := by norm_num
  closedBall_subset _ := closedBall_subset_ball' (by norm_num)
  pairwise_disjoint := Subsingleton.pairwise
  start _ := 1

theorem rightHoledDisc_point (q : Fin 2) :
    rightHoledDisc.point none (markAngle 2 q) = if q = 0 then Complex.I else -Complex.I := by
  rw [← exp_markAngle_two]
  simp [HoledDisc.point, rightHoledDisc]

theorem coord_rightHoledDisc (i : Fin 1) (w : ℂ) : rightHoledDisc.coord i w = 1 / 2 + w / 4 := by
  simp [HoledDisc.coord, rightHoledDisc]
  ring

/-- The picture of the diameter from `i` to `-i` and of a hole without marked points beside it. -/
def holeBesideStrand : ArcPicture (Fin 1) (fun _ => 0) 2 where
  toHoledDisc := rightHoledDisc
  angle := Sum.elim (markAngle 2) fun y => y.2.elim0
  angle_mem := by
    rintro (q | ⟨i, p⟩)
    exacts [markAngle_mem q, p.elim0]
  angle_outer := strictMono_markAngle 2
  angle_hole i p := p.elim0
  arcs := {segment ℝ Complex.I (-Complex.I)}
  finite_arcs := finite_singleton _
  disjoint_arcs := pairwiseDisjoint_singleton _ _
  closed_or_ends := by
    rintro _ rfl
    refine Or.inr ⟨Sum.inl 0, Sum.inl 1, ?_⟩
    simp only [ArcDiagram.circle, Sum.elim_inl, rightHoledDisc_point, if_true, one_ne_zero,
      if_false]
    refine ⟨isArc_segment fun h => ?_, fun z hz => ?_⟩
    · have := congrArg Complex.im h
      norm_num at this
    · obtain ⟨hre, hz1⟩ := mem_segment_I.1 hz.1
      refine ⟨mem_ball_zero_iff.2 (hz1.lt_of_ne fun h => hz.2 (eq_I_or_eq_neg_I_iff.2 ⟨h, hre⟩)),
        fun h => ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      have h1 := (Complex.abs_re_le_norm _).trans (mem_closedBall_iff_norm.1 hi)
      norm_num [rightHoledDisc, hre] at h1
  exists_arc := by
    rintro (q | ⟨i, p⟩)
    · simp only [ArcDiagram.circle, Sum.elim_inl, rightHoledDisc_point]
      refine ⟨_, rfl, ?_⟩
      split_ifs
      exacts [left_mem_segment .., right_mem_segment ..]
    · exact p.elim0

theorem sUnion_holeBesideStrand :
    ⋃₀ holeBesideStrand.arcs = {z : ℂ | z.re = 0 ∧ ‖z‖ ≤ 1} :=
  (sUnion_singleton _).trans (ext fun _ => mem_segment_I)

theorem isCollared_holeBesideStrand : holeBesideStrand.IsCollared where
  start_none := rfl
  exists_collar := by
    rw [sUnion_holeBesideStrand]
    refine ⟨1 / 8, by norm_num, fun z hz hz' => ?_, fun i w hw hw' => ?_⟩
    · have h0 : ‖z‖ ≠ 0 := by linarith
      rw [mem_circlePoints_two, norm_div, Complex.norm_real, norm_norm, Complex.div_ofReal_re,
        div_self h0, div_eq_zero_iff, or_iff_left h0]
      exact and_comm.trans (and_congr_left fun _ => iff_of_true hz' rfl)
    · refine iff_of_false (fun h => ?_) fun ⟨q, _⟩ => q.elim0
      have h1 := abs_le.1 ((Complex.abs_re_le_norm w).trans hw')
      have h2 : (holeBesideStrand.coord i w).re = 1 / 2 + w.re / 4 := by
        rw [show holeBesideStrand.coord i w = _ from coord_rightHoledDisc i w]
        norm_num
      linarith [h.1, h1.1]

end BarNatan
