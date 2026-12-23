/-
Straight arcs and round loops in the plane with two marks and with three marks.
-/
import Canon.Lemmas.CurveDiagram.DiscChart
import Canon.Lemmas.CurveDiagram.KinkedArc
import Canon.Lemmas.CurveDiagram.Reparam
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Arcs and loops in the plane with two and with three marks

This file builds the curve diagrams which serve as examples of irreducible diagrams and of
integer laminations.

* `CurveDiagram.lineArc` : the straight arc between two marked points of the real line with no
  mark between them; it covers a segment of the real line and has no crossing.
* In the plane with the marks `0` and `1`: the arc `CurveDiagram.unitArc` from `0` to `1`, the
  loop `CurveDiagram.pairLoop` round both marks (the circle of radius `2` about `0`) and the
  loop `CurveDiagram.markLoop` round the mark `0` alone (the circle of radius `1 / 4`).
* In the plane with the marks `-2`, `0` and `1`: the arcs `CurveDiagram.leftArc` from `-2` to
  `0` and `CurveDiagram.rightArc` from `0` to `1`, which share the mark `0`, and the loop
  `CurveDiagram.roundLoop` round the marks `0` and `1` (the circle of radius `3 / 2` about `0`),
  which crosses the left arc at `-3 / 2`.
-/

open Set Topology
open scoped Manifold ContDiff

namespace CurveDiagram

/-! ### Straight arcs on the real line -/

/-- The curve `t ↦ a + t (b - a)` on the real line of the plane is smooth. -/
theorem contDiff_lineArc (a b : ℝ) : ContDiff ℝ ∞ fun t : ℝ ↦ ((a + t * (b - a) : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_id.mul contDiff_const))

/-- The curve `t ↦ a + t (b - a)` on the real line of the plane has velocity `b - a`. -/
theorem mfderiv_lineArc (a b t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ ↦ ((a + t * (b - a) : ℝ) : ℂ)) t (1 : ℝ) =
      ((b - a : ℝ) : ℂ) := by
  have h : HasDerivAt (fun t : ℝ ↦ ((a + t * (b - a) : ℝ) : ℂ)) ((b - a : ℝ) : ℂ) t := by
    simpa using (((hasDerivAt_id t).mul_const (b - a)).const_add a).ofReal_comp
  rw [mfderiv_eq_fderiv, h.hasFDerivAt.fderiv]
  exact one_smul ℝ _

/-- The curve `t ↦ a + t (b - a)` is injective, for `a < b`. -/
theorem lineArc_injective {a b : ℝ} (hab : a < b) {s t : ℝ}
    (h : ((a + s * (b - a) : ℝ) : ℂ) = ((a + t * (b - a) : ℝ) : ℂ)) : s = t :=
  mul_right_cancel₀ (sub_pos.2 hab).ne' (add_left_cancel (Complex.ofReal_injective h))

/-- The straight arc `t ↦ a + t (b - a)` from the marked point `a` to the marked point `b` of
the real line, in the plane `ℂ` with a set `P` of marked points none of which lies strictly
between `a` and `b`. -/
noncomputable def lineArc (P : Finset ℂ) (a b : ℝ) (hab : a < b) (ha : (a : ℂ) ∈ P)
    (hb : (b : ℂ) ∈ P) (hP : ∀ x : ℝ, a < x → x < b → (x : ℂ) ∉ P) :
    CurveDiagram 𝓘(ℝ, ℂ) ℂ P where
  nA := 1
  nL := 0
  path _ t := ((a + t * (b - a) : ℝ) : ℂ)
  contMDiffOn _ := (contDiff_lineArc a b).contMDiff.contMDiffOn
  mfderivWithin_ne_zero c s hs := by
    rcases c with i | j
    swap
    · exact j.elim0
    intro h
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) s :=
      (uniqueDiffOn_Icc_zero_one s hs).uniqueMDiffWithinAt
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ ↦ ((a + t * (b - a) : ℝ) : ℂ)) s :=
      (contDiff_lineArc a b).contMDiff.mdifferentiableAt (by simp)
    have h1 := mfderiv_lineArc a b s
    rw [← mfderivWithin_eq_mfderiv hu hd] at h1
    change mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ ↦ ((a + t * (b - a) : ℝ) : ℂ))
      (Icc 0 1) s = 0 at h
    rw [h] at h1
    exact (sub_pos.2 hab).ne (Complex.ofReal_injective h1)
  periodic j := j.elim0
  end_mem _ := by
    refine ⟨?_, ?_⟩
    · rw [zero_mul, add_zero]
      exact ha
    · rw [one_mul, add_sub_cancel]
      exact hb
  notMem c s hs := by
    rcases c with i | j
    swap
    · exact j.elim0
    have h0 : (0 : ℝ) < s := hs.1
    have h1 : s < 1 := hs.2
    have h2 : 0 < b - a := sub_pos.2 hab
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty, empty_union]
    exact hP _ (by nlinarith) (by nlinarith)
  simple x y _ _ _ _ hxy _ := Or.inl (eq_of_snd_eq_of_arc x y (lineArc_injective hab hxy))
  transverse x y _ _ hne hxy := absurd (eq_of_snd_eq_of_arc x y (lineArc_injective hab hxy)) hne
  doublePoints_finite := finite_empty.subset fun _ ⟨x, y, hne, _, _, hx, hy⟩ ↦
    hne (eq_of_snd_eq_of_arc x y (lineArc_injective hab (hx.trans hy.symm)))

section LineArc

variable (P : Finset ℂ) (a b : ℝ) (hab : a < b) (ha : (a : ℂ) ∈ P) (hb : (b : ℂ) ∈ P)
  (hP : ∀ x : ℝ, a < x → x < b → (x : ℂ) ∉ P)

/-- A straight arc has one component, an arc. -/
theorem connected_lineArc : (lineArc P a b hab ha hb hP).Connected := rfl

/-- The straight arc from `a` to `b` covers the segment `[a, b]` of the real line. -/
theorem mem_support_lineArc (z : ℂ) :
    z ∈ (lineArc P a b hab ha hb hP).support ↔ z.im = 0 ∧ a ≤ z.re ∧ z.re ≤ b := by
  have h2 : 0 < b - a := sub_pos.2 hab
  simp only [support, mem_iUnion, mem_image]
  constructor
  · rintro ⟨c, t, ht, rfl⟩
    rcases c with i | j
    swap
    · exact j.elim0
    have h0 : (0 : ℝ) ≤ t := ht.1
    have h1 : t ≤ 1 := ht.2
    refine ⟨Complex.ofReal_im _, ?_, ?_⟩
    · change a ≤ ((a + t * (b - a) : ℝ) : ℂ).re
      rw [Complex.ofReal_re]
      nlinarith
    · change ((a + t * (b - a) : ℝ) : ℂ).re ≤ b
      rw [Complex.ofReal_re]
      nlinarith
  · rintro ⟨h1, h3, h4⟩
    refine ⟨.inl (0 : Fin 1), (z.re - a) / (b - a),
      ⟨div_nonneg (by linarith) h2.le, (div_le_one h2).2 (by linarith)⟩, ?_⟩
    change ((a + (z.re - a) / (b - a) * (b - a) : ℝ) : ℂ) = z
    rw [div_mul_cancel₀ _ h2.ne', add_sub_cancel]
    exact Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, h1])

/-- A straight arc has no crossing. -/
theorem cross_lineArc : (lineArc P a b hab ha hb hP).cross = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨x, y, hne, _, _, hx, hy⟩ ↦
    hne (eq_of_snd_eq_of_arc x y (lineArc_injective hab (hx.trans hy.symm)))

end LineArc

/-! ### The plane with the marks `0` and `1` -/

/-- The unit arc: the straight arc `t ↦ t` from the mark `0` to the mark `1` of the plane `ℂ`
with the two marked points `0` and `1`. -/
noncomputable def unitArc : CurveDiagram 𝓘(ℝ, ℂ) ℂ ({0, 1} : Finset ℂ) :=
  lineArc {0, 1} 0 1 zero_lt_one (by simp) (by simp) fun x h0 h1 ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, Complex.ofReal_eq_zero,
      Complex.ofReal_eq_one, not_or]
    exact ⟨h0.ne', h1.ne⟩

/-- The unit arc has one component, an arc. -/
theorem connected_unitArc : unitArc.Connected := rfl

/-- The unit arc covers the segment `[0, 1]` of the real line. -/
theorem mem_support_unitArc (z : ℂ) :
    z ∈ unitArc.support ↔ z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1 :=
  mem_support_lineArc _ _ _ _ _ _ _ z

/-- The pair loop: the circle `s ↦ 2 exp (2πis)` of radius `2` about `0`, a loop round both
marks of the plane `ℂ` with the two marked points `0` and `1`. -/
noncomputable def pairLoop : CurveDiagram 𝓘(ℝ, ℂ) ℂ ({0, 1} : Finset ℂ) :=
  (circleLoop {0, 1} 0 2 two_ne_zero fun s ↦ by
    simp only [zero_add, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨mul_ne_zero two_ne_zero (Complex.exp_ne_zero _), fun h ↦ ?_⟩
    have h1 := congrArg norm h
    rw [norm_mul, norm_exp_two_pi_I_mul, Complex.norm_two, norm_one] at h1
    norm_num at h1).toCurveDiagram

/-- The pair loop has one component, a loop. -/
theorem connected_pairLoop : pairLoop.Connected := rfl

/-- The pair loop covers the circle of radius `2` about `0`. -/
theorem mem_support_pairLoop (z : ℂ) : z ∈ pairLoop.support ↔ ‖z‖ = 2 := by
  rw [pairLoop, mem_support_circleLoop, sub_zero, Complex.norm_two]

/-- The pair loop has no crossing. -/
theorem cross_pairLoop : pairLoop.cross = ∅ :=
  cross_circleLoop _ _ _ _ _

/-- The unit arc and the pair loop do not meet. -/
theorem support_unitArc_inter_pairLoop : unitArc.support ∩ pairLoop.support = ∅ := by
  refine eq_empty_of_forall_notMem fun z ⟨h1, h2⟩ ↦ ?_
  obtain ⟨h3, h4, h5⟩ := (mem_support_unitArc z).1 h1
  have h6 := Complex.sq_norm z
  rw [(mem_support_pairLoop z).1 h2, Complex.normSq_apply, h3] at h6
  nlinarith

/-- The mark loop: the circle `s ↦ exp (2πis) / 4` of radius `1 / 4` about `0`, a loop round the
mark `0` alone in the plane `ℂ` with the two marked points `0` and `1`. -/
noncomputable def markLoop : CurveDiagram 𝓘(ℝ, ℂ) ℂ ({0, 1} : Finset ℂ) :=
  (circleLoop {0, 1} 0 (1 / 4) (by norm_num) fun s ↦ by
    simp only [zero_add, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨mul_ne_zero (by norm_num) (Complex.exp_ne_zero _), fun h ↦ ?_⟩
    have h1 := congrArg norm h
    rw [norm_mul, norm_exp_two_pi_I_mul, norm_one] at h1
    norm_num at h1).toCurveDiagram

/-- The mark loop covers the circle of radius `1 / 4` about `0`. -/
theorem mem_support_markLoop (z : ℂ) : z ∈ markLoop.support ↔ ‖z‖ = 1 / 4 := by
  rw [markLoop, mem_support_circleLoop, sub_zero]
  norm_num

/-- The disc with centre `0` and radius `1 / 2` holds one of the two marked points `0` and `1`
of the plane, the point `0`, at its centre. -/
theorem marks_discChart_quarter :
    ↑({0, 1} : Finset ℂ) ∩ range (discChart 0 (1 / 4)) =
      discChart 0 (1 / 4) '' {z | ↑z ∈ ({0} : Set ℂ)} := by
  rw [range_discChart 0 (by norm_num)]
  ext x
  simp only [Finset.coe_insert, Finset.coe_singleton, mem_inter_iff, mem_insert_iff,
    mem_singleton_iff, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨rfl | rfl, h⟩
    · exact ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, rfl, by simp [discChart]⟩
    · rw [mem_closedBall_iff_norm] at h
      norm_num at h
  · rintro ⟨z, hz, rfl⟩
    rw [discChart, hz]
    simp

/-! ### The plane with the marks `-2`, `0` and `1` -/

/-- The left arc: the straight arc from the mark `-2` to the mark `0` of the plane `ℂ` with the
three marked points `-2`, `0` and `1`. -/
noncomputable def leftArc : CurveDiagram 𝓘(ℝ, ℂ) ℂ ({-2, 0, 1} : Finset ℂ) :=
  lineArc {-2, 0, 1} (-2) 0 (by norm_num) (by simp) (by simp) fun x h0 h1 ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, Complex.ofReal_eq_zero,
      Complex.ofReal_eq_one, not_or]
    refine ⟨fun h ↦ ?_, h1.ne, fun h ↦ ?_⟩
    · have h2 := congrArg Complex.re h
      simp only [Complex.ofReal_re, Complex.neg_re, Complex.re_ofNat] at h2
      linarith
    · linarith

/-- The right arc: the straight arc from the mark `0` to the mark `1` of the plane `ℂ` with the
three marked points `-2`, `0` and `1`. -/
noncomputable def rightArc : CurveDiagram 𝓘(ℝ, ℂ) ℂ ({-2, 0, 1} : Finset ℂ) :=
  lineArc {-2, 0, 1} 0 1 zero_lt_one (by simp) (by simp) fun x h0 h1 ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, Complex.ofReal_eq_zero,
      Complex.ofReal_eq_one, not_or]
    refine ⟨fun h ↦ ?_, h0.ne', h1.ne⟩
    have h2 := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.re_ofNat] at h2
    linarith

/-- The left arc covers the segment `[-2, 0]` of the real line. -/
theorem mem_support_leftArc (z : ℂ) :
    z ∈ leftArc.support ↔ z.im = 0 ∧ -2 ≤ z.re ∧ z.re ≤ 0 :=
  mem_support_lineArc _ _ _ _ _ _ _ z

/-- The right arc covers the segment `[0, 1]` of the real line. -/
theorem mem_support_rightArc (z : ℂ) :
    z ∈ rightArc.support ↔ z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1 :=
  mem_support_lineArc _ _ _ _ _ _ _ z

/-- The left arc and the right arc meet at the mark `0` only. -/
theorem support_leftArc_inter_rightArc : leftArc.support ∩ rightArc.support = {0} := by
  ext z
  rw [mem_inter_iff, mem_support_leftArc, mem_support_rightArc, mem_singleton_iff]
  constructor
  · rintro ⟨⟨h1, -, h2⟩, -, h3, -⟩
    exact Complex.ext (le_antisymm h2 h3) h1
  · rintro rfl
    simp

/-- The left arc and the right arc are not ambient isotopic, in either direction: an ambient
isotopy fixes the marks, and each arc ends at a mark which is not on the other arc. -/
theorem not_ambientIsotopic_leftArc_rightArc :
    ¬ leftArc.AmbientIsotopic rightArc ∧ ¬ rightArc.AmbientIsotopic leftArc := by
  constructor
  · rintro ⟨h, -, -, hP, hr⟩
    have h1 : (-2 : ℂ) ∈ leftArc.support := (mem_support_leftArc _).2 (by norm_num)
    have h2 : h 1 (-2) ∈ rightArc.support := by
      rw [hr.support_eq]
      exact mem_image_of_mem _ h1
    rw [hP 1 (-2) (by simp)] at h2
    have h3 := ((mem_support_rightArc _).1 h2).2.1
    norm_num at h3
  · rintro ⟨h, -, -, hP, hr⟩
    have h1 : (1 : ℂ) ∈ rightArc.support := (mem_support_rightArc _).2 (by norm_num)
    have h2 : h 1 1 ∈ leftArc.support := by
      rw [hr.support_eq]
      exact mem_image_of_mem _ h1
    rw [hP 1 1 (by simp)] at h2
    have h3 := ((mem_support_leftArc _).1 h2).2.2
    norm_num at h3

/-- The round loop: the circle `s ↦ (3 / 2) exp (2πis)` of radius `3 / 2` about `0`, a loop
round the marks `0` and `1` of the plane `ℂ` with the three marked points `-2`, `0` and `1`. -/
noncomputable def roundLoop : CurveDiagram 𝓘(ℝ, ℂ) ℂ ({-2, 0, 1} : Finset ℂ) :=
  (circleLoop {-2, 0, 1} 0 (3 / 2) (by norm_num) fun s ↦ by
    simp only [zero_add, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, mul_ne_zero (by norm_num) (Complex.exp_ne_zero _), fun h ↦ ?_⟩
    · have h1 := congrArg norm h
      rw [norm_mul, norm_exp_two_pi_I_mul, norm_neg, Complex.norm_two] at h1
      norm_num at h1
    · have h1 := congrArg norm h
      rw [norm_mul, norm_exp_two_pi_I_mul, norm_one] at h1
      norm_num at h1).toCurveDiagram

/-- The round loop covers the circle of radius `3 / 2` about `0`. -/
theorem mem_support_roundLoop (z : ℂ) : z ∈ roundLoop.support ↔ ‖z‖ = 3 / 2 := by
  rw [roundLoop, mem_support_circleLoop, sub_zero]
  norm_num

/-- The round loop has no crossing. -/
theorem cross_roundLoop : roundLoop.cross = ∅ :=
  cross_circleLoop _ _ _ _ _

/-- The left arc and the round loop cross at the point `-3 / 2`, which is not a mark. -/
theorem neg_three_halves_mem_support :
    (-3 / 2 : ℂ) ∈ leftArc.support ∩ roundLoop.support ∧
      (-3 / 2 : ℂ) ∉ ({-2, 0, 1} : Finset ℂ) := by
  refine ⟨⟨(mem_support_leftArc _).2 ?_, (mem_support_roundLoop _).2 ?_⟩, ?_⟩
  · norm_num
  · norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    · have h2 := congrArg Complex.re h
      norm_num at h2

end CurveDiagram
