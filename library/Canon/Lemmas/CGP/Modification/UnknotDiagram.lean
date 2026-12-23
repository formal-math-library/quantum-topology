/-
The local modification of the standing unknot as a ribbon diagram of the cube.
-/
import Canon.Lemmas.CGP.Modification.CircleDiagram
import Canon.Lemmas.CGP.Modification.UnknotBands
import Canon.Lemmas.RibbonGraph.Examples
import Canon.Lemmas.RibbonGraph.Witness
import Canon.Lemmas.RibbonGraph.DiagramMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The modification of the standing unknot as a diagram

The diagram in which the arc of the standing circle in the image of the cube is replaced by the
image of the graph of a local modification: the rest of the circle coloured `P`, two coupons and
two middle ribbons. The diagram of the standing circle itself is `CGP.StandingUnknot.circleDiagram`.

## Main definitions and results

* `CGP.StandingUnknot.modifiedDiagram`: the modified diagram.
* `CGP.StandingUnknot.modifiedDiagram_figure_fst`,
  `CGP.StandingUnknot.modifiedDiagram_figure_snd`: its figure.
* `CGP.StandingUnknot.circleDiagram_part`, `CGP.StandingUnknot.modifiedDiagram_part`: the parts
  of the figures in the image of the cube and outside it.
* `CGP.StandingUnknot.mem_support_modifiedDiagram`: the zeros of the functions of the two curves
  are points of the modified diagram.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonSkein
open scoped ContDiff Topology Real

noncomputable section

namespace CGP.StandingUnknot

/-! ### The curves -/

theorem angleCurve_eq_of_abs_lt {θ θ' : ℝ} (h : angleCurve θ = angleCurve θ')
    (hlt : |θ - θ'| < 2 * π) : θ = θ' := by
  obtain ⟨k, hk⟩ := angleCurve_eq h
  rw [hk, abs_mul, abs_of_pos (show 0 < 2 * π by positivity)] at hlt
  have h2 : |(k : ℝ)| < 1 := by
    by_contra h'
    rw [not_lt] at h'
    nlinarith [Real.pi_pos]
  have h3 : |k| < 1 := by exact_mod_cast h2
  obtain rfl : k = 0 := Int.abs_lt_one_iff.1 h3
  simp at hk
  linarith

/-- The angle of the point at which the kept arc begins. -/
def startAngle : ℝ :=
  Real.arcsin (1 / 6)

theorem startAngle_pos : 0 < startAngle :=
  Real.arcsin_pos.2 (by norm_num)

theorem startAngle_lt : startAngle < π / 2 :=
  Real.arcsin_lt_pi_div_two.2 (by norm_num)

theorem sin_startAngle : Real.sin startAngle = 1 / 6 :=
  Real.sin_arcsin (by norm_num) (by norm_num)

theorem cos_startAngle : Real.cos startAngle = Real.sqrt 35 / 6 := by
  rw [startAngle, Real.cos_arcsin, show (1 : ℝ) - (1 / 6) ^ 2 = 35 / 6 ^ 2 by norm_num,
    Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]

theorem angleCurve_startAngle : angleCurve startAngle = tube (line 0 (5 / 6)) := by
  rw [tube_line (by simp) ⟨by norm_num, by norm_num⟩, angleCurve, cos_startAngle, sin_startAngle]
  simp only [Prod.mk.injEq, true_and]
  refine ⟨?_, by norm_num⟩
  rw [show (1 / 4 + 0 * bigonWidth (5 / 6) / 8) ^ 2 - ((5 / 6 - 1 / 2) / 8) ^ 2 =
    (35 : ℝ) / 24 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 24)]
  ring

theorem angleCurve_two_pi_sub_startAngle :
    angleCurve (2 * π - startAngle) = tube (line 0 (1 / 6)) := by
  rw [tube_line (by simp) ⟨by norm_num, by norm_num⟩, angleCurve, Real.cos_two_pi_sub,
    Real.sin_two_pi_sub, cos_startAngle, sin_startAngle]
  simp only [Prod.mk.injEq, true_and]
  refine ⟨?_, by norm_num⟩
  rw [show (1 / 4 + 0 * bigonWidth (1 / 6) / 8) ^ 2 - ((1 / 6 - 1 / 2) / 8) ^ 2 =
    (35 : ℝ) / 24 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 24)]
  ring

/-- The outer arc is the part of the circle with the angles away from the middle of the arc in
the cube. -/
theorem image_angleCurve_eq_outerArc :
    angleCurve '' Icc startAngle (2 * π - startAngle) = outerArc := by
  have h0 := startAngle_pos
  have h1 := startAngle_lt
  have hpi := Real.pi_pos
  ext p
  constructor
  · rintro ⟨θ, ⟨ha, hb⟩, rfl⟩
    refine ⟨angleCurve_mem_circle θ, ?_⟩
    have hcos : Real.cos θ ≤ Real.cos startAngle := by
      rcases le_total θ π with h | h
      · exact Real.cos_le_cos_of_nonneg_of_le_pi h0.le h ha
      · rw [← Real.cos_two_pi_sub θ]
        exact Real.cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith) (by linarith)
    rw [cos_startAngle] at hcos
    simp only [angleCurve]
    linarith
  · rintro ⟨hp, hy⟩
    obtain ⟨θ, ⟨ha, hb⟩, rfl⟩ := exists_angle hp
    refine ⟨θ, ⟨?_, ?_⟩, rfl⟩
    · by_contra h
      have h' := Real.cos_lt_cos_of_nonneg_of_le_pi ha (by linarith) (not_le.1 h)
      rw [cos_startAngle] at h'
      simp only [angleCurve] at hy
      linarith
    · by_contra h
      have h' := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 2 * π - θ) (y := startAngle)
        (by linarith) (by linarith) (by linarith [not_le.1 h])
      rw [Real.cos_two_pi_sub, cos_startAngle] at h'
      simp only [angleCurve] at hy
      linarith

/-- The kept arc, from the top coupon around the circle to the bottom coupon. -/
def arcStrand (s : ℝ) : ℝ × ℝ × ℝ :=
  angleCurve (startAngle + s * (2 * π - 2 * startAngle))

theorem arc_length_pos : 0 < 2 * π - 2 * startAngle := by
  linarith [startAngle_lt, Real.pi_pos]

theorem hasDerivAt_arcStrand (s : ℝ) :
    HasDerivAt arcStrand ((2 * π - 2 * startAngle) • velocity 0 (arcStrand s)) s :=
  (hasDerivAt_angleCurve _).scomp s
    (by simpa using ((hasDerivAt_id s).mul_const (2 * π - 2 * startAngle)).const_add startAngle)

theorem image_arcStrand : arcStrand '' Icc 0 1 = outerArc := by
  rw [← image_angleCurve_eq_outerArc]
  have h := arc_length_pos
  ext p
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, rfl⟩
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨(θ - startAngle) / (2 * π - 2 * startAngle),
      ⟨div_nonneg (by linarith [hθ.1]) h.le, (div_le_one h).2 (by linarith [hθ.2])⟩, ?_⟩
    rw [arcStrand, div_mul_cancel₀ _ h.ne']
    congr 1
    ring

theorem arcStrand_injOn : InjOn arcStrand (Icc 0 1) := by
  intro s hs s' hs' h
  have hL := arc_length_pos
  have h0 := startAngle_pos
  have h2 := angleCurve_eq_of_abs_lt h (by
    rw [abs_lt]
    constructor <;> nlinarith [hs.1, hs.2, hs'.1, hs'.2])
  have h3 : (s - s') * (2 * π - 2 * startAngle) = 0 := by linarith
  linarith [(mul_eq_zero.1 h3).resolve_right hL.ne']

/-- The middle ribbon `c`. -/
def ribbonStrand (c s : ℝ) : ℝ × ℝ × ℝ :=
  tube (line c ((1 + s) / 3))

theorem height_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (1 + s) / 3 ∈ Icc (1 / 3 : ℝ) (2 / 3) :=
  ⟨by linarith [hs.1], by linarith [hs.2]⟩

theorem Icc_middle_subset : Icc (1 / 3 : ℝ) (2 / 3) ⊆ Icc 0 1 :=
  Icc_subset_Icc (by norm_num) (by norm_num)

theorem contDiff_ribbonStrand (c : ℝ) : ContDiff ℝ ∞ (ribbonStrand c) := by
  have hw : ContDiff ℝ ∞ bigonWidth := by
    have hs := contDiff_smoothStep (1 / 3) (2 / 3)
    unfold bigonWidth
    exact (contDiff_const.add ((hs.comp (by fun_prop)).div_const 8)).sub
      ((hs.comp (by fun_prop)).div_const 8)
  have hl : ContDiff ℝ ∞ fun s : ℝ => line c ((1 + s) / 3) := by
    unfold line
    exact contDiff_const.prodMk ((contDiff_const.add (contDiff_const.mul
      (hw.comp (by fun_prop)))).prodMk (by fun_prop))
  exact contDiff_tube.comp hl

theorem hasDerivAt_ribbonStrand {c s : ℝ} (hc : |c| ≤ 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (ribbonStrand c)
      ((1 / (8 * Real.sqrt (tubeRadiusSq (line c ((1 + s) / 3)))) / 3) •
        velocity c (ribbonStrand c s)) s := by
  have h := (hasDerivAt_tube_line hc (Icc_middle_subset (height_mem hs))).scomp s
    (show HasDerivAt (fun s : ℝ => (1 + s) / 3) (1 / 3) s by
      simpa using ((hasDerivAt_id s).const_add 1).div_const 3)
  refine h.congr_deriv ?_
  rw [smul_smul]
  simp only [ribbonStrand]
  congr 1
  ring

theorem image_ribbonStrand (c : ℝ) :
    ribbonStrand c '' Icc 0 1 = tube '' (line c '' Icc (1 / 3) (2 / 3)) := by
  ext p
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, ⟨_, height_mem hs, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨3 * t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [ribbonStrand]
    congr 2
    ring

theorem ribbonStrand_inj {c c' s s' : ℝ} (hc : |c| ≤ 1) (hc' : |c'| ≤ 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : ribbonStrand c s = ribbonStrand c' s') : c = c' ∧ s = s' := by
  have h' := injOn_tube (line_mem_tubeDom hc (Icc_middle_subset (height_mem hs)))
    (line_mem_tubeDom hc' (Icc_middle_subset (height_mem hs'))) h
  simp only [line, Prod.mk.injEq, true_and] at h'
  obtain ⟨h1, h2⟩ := h'
  obtain rfl : s = s' := by linarith
  have hw := (bigonWidth_mem ((1 + s) / 3)).1
  exact ⟨mul_right_cancel₀ (by linarith) (add_left_cancel h1), rfl⟩

theorem ribbonStrand_notMem_circle {c s : ℝ} (hc : |c| ≤ 1) (hc0 : c ≠ 0)
    (hs : s ∈ Icc (0 : ℝ) 1) : ribbonStrand c s ∉ circle := by
  intro h
  have h' := exists_tube_line_zero_of_mem_circle
    (line_mem_Icc hc (Icc_middle_subset (height_mem hs))) h
  simp only [line, Prod.mk.injEq, true_and, and_true, zero_mul] at h'
  rcases mul_eq_zero.1 (show c * bigonWidth ((1 + s) / 3) = 0 by linarith) with h1 | h1
  · exact hc0 h1
  · linarith [(bigonWidth_mem ((1 + s) / 3)).1]

/-! ### The squares of the two coupons -/

/-- The square of a coupon in the half `top` of the cube. -/
def halfSquare (top : Bool) : ℝ × ℝ → ℝ × ℝ × ℝ :=
  flatPlaque (1 / 2, 1 / 4, if top then 2 / 3 else 1 / 6) (1 / 2) (1 / 6)

theorem squeeze_square (top : Bool) (q : ℝ × ℝ) :
    squeeze top (RibbonDiagramB.square q) = halfSquare top q := by
  cases top <;>
    simp only [squeeze, RibbonDiagramB.square, halfSquare, flatPlaque, level, Bool.false_eq_true,
      if_false, if_true, Prod.mk.injEq, true_and] <;>
    constructor <;> ring

theorem halfSquare_mem_Icc (top : Bool) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    halfSquare top q ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  refine mem_Icc_space_iff.2 ?_
  cases top <;> simp only [halfSquare, flatPlaque, Bool.false_eq_true, if_false, if_true] <;>
    refine ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The square of a coupon, carried by the tube map. -/
def plaqueMap (top : Bool) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  tube (halfSquare top q)

theorem contDiff_plaqueMap (top : Bool) : ContDiff ℝ ∞ (plaqueMap top) :=
  contDiff_tube.comp (contDiff_flatPlaque _ _ _)

theorem fderiv_plaqueMap (top : Bool) {q : ℝ × ℝ} (hq : halfSquare top q ∈ tubeDom) (u : ℝ × ℝ) :
    fderiv ℝ (plaqueMap top) q u =
      tubeDeriv (halfSquare top q) ((0 : ℝ), 1 / 2 * u.1, 1 / 6 * u.2) := by
  have h : fderiv ℝ (plaqueMap top) q =
      (tubeDeriv (halfSquare top q)).comp (fderiv ℝ (halfSquare top) q) :=
    ((hasFDerivAt_tube hq).comp q
      ((contDiff_flatPlaque _ _ _).differentiable (by simp) q).hasFDerivAt).fderiv
  rw [h, ContinuousLinearMap.comp_apply, halfSquare, fderiv_flatPlaque]

theorem tubeDeriv_injective {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDom) :
    Function.Injective (tubeDeriv p) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [tubeDeriv_apply] at hv
  simp only [Prod.mk_eq_zero] at hv
  obtain ⟨h1, h2, h3⟩ := hv
  have hz : v.2.2 = 0 := by linarith
  have hx : v.1 = 0 := by linarith
  have hs : 0 < Real.sqrt (tubeRadiusSq p) := Real.sqrt_pos.2 (by linarith [hp.1])
  rw [hz, mul_zero, sub_zero, div_eq_zero_iff] at h2
  have hy : v.2.1 = 0 :=
    (mul_eq_zero.1 (h2.resolve_right (by positivity))).resolve_left hp.2.ne'
  exact Prod.ext hx (Prod.ext hy hz)

/-- The image of the cube under the tube map lies in the open cube. -/
theorem tube_mem_openCube {p : ℝ × ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    tube p ∈ openCube := by
  have hd := Icc_subset_tubeDom hp
  rw [tube_of_mem hd]
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, e, g⟩ := mem_Icc_space_iff.1 hp
  have h0 := Real.sqrt_nonneg (tubeRadiusSq p)
  have h1 : Real.sqrt (tubeRadiusSq p) ≤ 5 / 16 :=
    (Real.sqrt_le_left (by norm_num)).2 (by unfold tubeRadiusSq; nlinarith)
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩ <;> dsimp only <;> linarith

/-- A curve ending at a point of a base of a square, upwards along a line at which it is
vertical, is attached there. -/
theorem isLegAt_plaqueMap {γ : ℝ → ℝ × ℝ × ℝ} {e top side : Bool} {x c t k : ℝ} (he : e = !top)
    (hc : |c| ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) (hx : halfSquare side (x, level top) = line c t)
    (hslope : c * bigonSlope t = 0) (hγ : γ (level e) = tube (line c t)) (hk : 0 < k)
    (hd : deriv γ (level e) = k • velocity c (tube (line c t))) :
    IsLegAt γ (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (plaqueMap side) e top x := by
  have hdom := line_mem_tubeDom hc ht
  have hv := tubeDeriv_line hc ht
  rw [hslope] at hv
  set σ := 1 / (8 * Real.sqrt (tubeRadiusSq (line c t))) with hσdef
  have hσ : 0 < σ := tube_line_scale_pos hc ht
  have hq : halfSquare side (x, level top) ∈ tubeDom := by rwa [hx]
  have h2 : fderiv ℝ (plaqueMap side) (x, level top) (0, 1) =
      (1 / 6 * σ) • velocity c (tube (line c t)) := by
    rw [fderiv_plaqueMap side hq, hx, mul_smul, ← hv, ← map_smul]
    simp
  refine ⟨hγ.trans (congrArg tube hx).symm, ⟨0, 6 * k / σ, by positivity, ?_⟩, ?_⟩
  · rw [zero_smul, zero_add, hd, h2, smul_smul, smul_smul, he]
    congr 1
    cases top <;> simp [outward] <;> field_simp
  · rw [fderiv_plaqueMap side hq, fderiv_plaqueMap side hq, hx]
    have h3 : ((1 : ℝ), (0 : ℝ), (0 : ℝ)) =
        tubeDeriv (line c t) ((8 : ℝ) • ((1 : ℝ), (0 : ℝ), (0 : ℝ))) := by
      rw [map_smul, tubeDeriv_fst]
      norm_num
    rw [h3, det3_map]
    refine mul_pos (det3_tubeDeriv_pos hdom) ?_
    norm_num [det3]

/-! ### The diagrams -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The ribbon graph of the modified unknot: a ribbon from the upper coupon around to the lower
one and two ribbons from the lower to the upper coupon. -/
def modifiedShape : RibbonGraphB where
  ribbons := 3
  coupons := 2
  dir _ := true
  annular _ := false
  legs c top :=
    if c = 0 then (if top then [(1, false), (2, false)] else [(0, true)])
    else (if top then [(0, false)] else [(1, true), (2, true)])
  legs_nodup := by decide
  legs_disjoint := by
    intro c top c' top' h
    fin_cases c <;> fin_cases c' <;> cases top <;> cases top' <;> simp_all
  annular_not_leg := by simp

theorem exists_leg (r : Fin 3) (e : Bool) : ∃ c top, (r, e) ∈ modifiedShape.legs c top := by
  fin_cases r <;> cases e
  · exact ⟨(1 : Fin 2), true, List.Mem.head _⟩
  · exact ⟨(0 : Fin 2), false, List.Mem.head _⟩
  · exact ⟨(0 : Fin 2), true, List.Mem.head _⟩
  · exact ⟨(1 : Fin 2), false, List.Mem.head _⟩
  · exact ⟨(0 : Fin 2), true, List.Mem.tail _ (List.Mem.head _)⟩
  · exact ⟨(1 : Fin 2), false, List.Mem.tail _ (List.Mem.head _)⟩

/-- The curve of a ribbon of the modified unknot. -/
def modifiedStrand : Fin 3 → ℝ → ℝ × ℝ × ℝ :=
  ![arcStrand, ribbonStrand (-1), ribbonStrand 1]

variable {P V W : C} (f : P ⟶ V ⊗ W) (g : V ⊗ W ⟶ P)

/-- The colouring of the modified unknot. -/
def modifiedColouring : modifiedShape.Colouring C where
  ribbon := ![P, V, W]
  coupon c :=
    match c with
    | ⟨0, _⟩ => f
    | ⟨1, _⟩ => g

/-- The diagram of the standing circle with the arc in the image of the cube replaced by the
graph of a local modification. -/
def modifiedDiagram : Diagram (Boundary.empty : Boundary C) Boundary.empty where
  graph := modifiedShape
  colouring := modifiedColouring f g
  strand := modifiedStrand
  framing := fun _ _ => (1, 0, 0)
  plaque := fun c : Fin 2 => plaqueMap (decide (c = 1))
  boundary_covered := by
    intro top a ha
    cases top <;> simp [Boundary.empty] at ha
  plaque_upward := fun (c : Fin 2) q hq => by
    rw [fderiv_plaqueMap _ (Icc_subset_tubeDom (halfSquare_mem_Icc _ hq)), tubeDeriv_apply]
    norm_num
  strand_contDiff := by
    intro (r : Fin 3)
    fin_cases r
    · exact contDiff_angleCurve.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
    · exact contDiff_ribbonStrand _
    · exact contDiff_ribbonStrand _
  framing_contDiff := fun _ => contDiff_const
  plaque_contDiff := fun _ => contDiff_plaqueMap _
  framing_independent := by
    intro (r : Fin 3) s hs
    have hvel : ∀ c : ℝ, |c| ≤ 1 → velocity c (ribbonStrand c s) ≠ 0 := fun c hc h => by
      have h2 := (tube_line_bounds hc (height_mem hs)).2.1.1
      have h3 : (ribbonStrand c s).2.1 - 1 / 2 = 0 := congrArg (fun p => p.2.2) h
      rw [ribbonStrand] at h3
      linarith
    fin_cases r
    · show LinearIndependent ℝ ![deriv arcStrand s, _]
      rw [(hasDerivAt_arcStrand s).deriv]
      exact linearIndependent_frame (by simp [velocity])
        (smul_ne_zero arc_length_pos.ne' (velocity_zero_ne_zero (angleCurve_mem_circle _)))
    · show LinearIndependent ℝ ![deriv (ribbonStrand (-1)) s, _]
      rw [(hasDerivAt_ribbonStrand (by simp) hs).deriv]
      exact linearIndependent_frame (by simp [velocity]) (smul_ne_zero (div_pos
        (tube_line_scale_pos (by simp) (Icc_middle_subset (height_mem hs))) (by norm_num)).ne'
        (hvel _ (by simp)))
    · show LinearIndependent ℝ ![deriv (ribbonStrand 1) s, _]
      rw [(hasDerivAt_ribbonStrand (by simp) hs).deriv]
      exact linearIndependent_frame (by simp [velocity]) (smul_ne_zero (div_pos
        (tube_line_scale_pos (by simp) (Icc_middle_subset (height_mem hs))) (by norm_num)).ne'
        (hvel _ (by simp)))
  plaque_immersion := fun (c : Fin 2) q hq => by
    intro u u' h
    have hd := Icc_subset_tubeDom (halfSquare_mem_Icc (decide (c = (1 : Fin 2))) hq)
    rw [fderiv_plaqueMap _ hd, fderiv_plaqueMap _ hd] at h
    have h' := tubeDeriv_injective hd h
    simp only [Prod.mk.injEq, true_and] at h'
    exact Prod.ext (by linarith [h'.1]) (by linarith [h'.2])
  annular_periodic := fun _ h => absurd h (by simp [modifiedShape])
  strand_injective := by
    intro (r : Fin 3) (r' : Fin 3) s s' hs hs' h
    have harc : ∀ u ∈ Icc (0 : ℝ) 1, arcStrand u ∈ circle := fun u _ => angleCurve_mem_circle _
    fin_cases r <;> fin_cases r'
    · exact ⟨rfl, Or.inl (arcStrand_injOn hs hs' h)⟩
    · exact (ribbonStrand_notMem_circle (c := -1) (by simp) (by norm_num) hs'
        ((show arcStrand s = ribbonStrand (-1) s' from h) ▸ harc s hs)).elim
    · exact (ribbonStrand_notMem_circle (c := 1) (by simp) (by norm_num) hs'
        ((show arcStrand s = ribbonStrand 1 s' from h) ▸ harc s hs)).elim
    · exact (ribbonStrand_notMem_circle (c := -1) (by simp) (by norm_num) hs
        ((show ribbonStrand (-1) s = arcStrand s' from h).symm ▸ harc s' hs')).elim
    · exact ⟨rfl, Or.inl (ribbonStrand_inj (by simp) (by simp) hs hs' h).2⟩
    · exact absurd (ribbonStrand_inj (c := -1) (c' := 1) (by simp) (by simp) hs hs' h).1
        (by norm_num)
    · exact (ribbonStrand_notMem_circle (c := 1) (by simp) (by norm_num) hs
        ((show ribbonStrand 1 s = arcStrand s' from h).symm ▸ harc s' hs')).elim
    · exact absurd (ribbonStrand_inj (c := 1) (c' := -1) (by simp) (by simp) hs hs' h).1
        (by norm_num)
    · exact ⟨rfl, Or.inl (ribbonStrand_inj (by simp) (by simp) hs hs' h).2⟩
  plaque_injective := by
    intro (c : Fin 2) (c' : Fin 2) q q' hq hq' h
    have h' := injOn_tube (Icc_subset_tubeDom (halfSquare_mem_Icc _ hq))
      (Icc_subset_tubeDom (halfSquare_mem_Icc _ hq')) h
    obtain ⟨⟨-, -⟩, hq0, hq1⟩ := hq
    obtain ⟨⟨-, -⟩, hq0', hq1'⟩ := hq'
    have h2 : (if decide (c = (1 : Fin 2)) then (2 / 3 : ℝ) else 1 / 6) + 1 / 6 * q.2 =
        (if decide (c' = (1 : Fin 2)) then (2 / 3 : ℝ) else 1 / 6) + 1 / 6 * q'.2 :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h'
    obtain rfl : c = c' := by
      fin_cases c <;> fin_cases c' <;> first
        | rfl
        | (exfalso; simp at h2; linarith)
    exact ⟨rfl, flatPlaque_injective _ (by norm_num) (by norm_num) h'⟩
  strand_plaque := by
    intro (r : Fin 3) (c : Fin 2) s q hs hq h
    have hqI := halfSquare_mem_Icc (decide (c = (1 : Fin 2))) hq
    obtain ⟨-, hq0, hq1⟩ := hq
    fin_cases r
    · -- the kept arc
      have hmem : arcStrand s ∈ outerArc := image_arcStrand ▸ mem_image_of_mem _ hs
      have heq := exists_tube_line_zero_of_mem_circle hqI
        ((show arcStrand s = tube (halfSquare (decide (c = (1 : Fin 2))) q) from h) ▸ hmem.1)
      obtain ⟨-, -, ht⟩ := mem_Icc_space_iff.1 hqI
      have hiff := tube_line_zero_mem_outerArc_iff ht
      have hmem' : tube (line 0 (halfSquare (decide (c = (1 : Fin 2))) q).2.2) ∈ outerArc :=
        heq ▸ ((show arcStrand s = tube (halfSquare (decide (c = (1 : Fin 2))) q) from h) ▸ hmem)
      have hor := hiff.1 hmem'
      fin_cases c
      · have hq2 : q.2 = 0 := by
          simp [halfSquare, flatPlaque] at hor
          rcases hor with hor | hor <;> linarith
        refine ⟨true, false, List.mem_singleton.2 rfl, ?_, hq2⟩
        refine arcStrand_injOn hs ⟨zero_le_one, le_rfl⟩ (h.trans ?_)
        show tube (halfSquare false q) = arcStrand 1
        rw [arcStrand, show startAngle + 1 * (2 * π - 2 * startAngle) = 2 * π - startAngle by ring,
          angleCurve_two_pi_sub_startAngle]
        refine congrArg tube (heq.trans ?_)
        congr 1
        simp [halfSquare, flatPlaque, hq2]
      · have hq2 : q.2 = 1 := by
          simp [halfSquare, flatPlaque] at hor
          rcases hor with hor | hor <;> linarith
        refine ⟨false, true, List.mem_singleton.2 rfl, ?_, hq2⟩
        refine arcStrand_injOn hs ⟨le_rfl, zero_le_one⟩ (h.trans ?_)
        show tube (halfSquare true q) = arcStrand 0
        rw [arcStrand, show startAngle + 0 * (2 * π - 2 * startAngle) = startAngle by ring,
          angleCurve_startAngle]
        refine congrArg tube (heq.trans ?_)
        congr 1
        simp [halfSquare, flatPlaque, hq2]
        norm_num
    all_goals
      have h' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2)
        (injOn_tube (line_mem_tubeDom (by simp) (Icc_middle_subset (height_mem hs)))
          (Icc_subset_tubeDom hqI) h)
      fin_cases c
      · simp [line, halfSquare, flatPlaque] at h'
        refine ⟨false, true, by decide, ?_, ?_⟩ <;> simp [level] <;> linarith [hs.1]
      · simp [line, halfSquare, flatPlaque] at h'
        refine ⟨true, false, by decide, ?_, ?_⟩ <;> simp [level] <;> linarith [hs.2]
  legs_attached := by
    have h0 : bigonSlope (1 / 3) = 0 := by
      rw [bigonSlope_of_le (by norm_num), deriv_smoothStep_of_lt (by norm_num) (by norm_num),
        mul_zero]
    have h1 : bigonSlope (2 / 3) = 0 := by
      rw [bigonSlope_of_ge (by norm_num), deriv_smoothStep_of_gt (by norm_num) (by norm_num),
        mul_zero, neg_zero]
    have w0 : bigonWidth (1 / 3) = 1 / 8 := by
      rw [bigonWidth_of_le (by norm_num), smoothStep_of_le (by norm_num) (by norm_num)]
      norm_num
    have w1 : bigonWidth (2 / 3) = 1 / 8 := by
      rw [bigonWidth_of_ge (by norm_num), smoothStep_of_ge (by norm_num) (by norm_num)]
      norm_num
    have low : ∀ c x : ℝ, |c| ≤ 1 → x = 1 / 2 + c / 4 → IsLegAt (ribbonStrand c)
        (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (plaqueMap false) false true x := fun c x hc hx =>
      isLegAt_plaqueMap (c := c) (t := 1 / 3) rfl hc ⟨by norm_num, by norm_num⟩
        (by rw [line, w0]; simp [halfSquare, flatPlaque, level, hx]; constructor <;> ring)
        (by rw [h0, mul_zero]) (by simp [ribbonStrand, level])
        (div_pos (tube_line_scale_pos hc (Icc_middle_subset (height_mem ⟨le_rfl, zero_le_one⟩)))
          (by norm_num : (0 : ℝ) < 3))
        (by
          rw [show level false = (0 : ℝ) from rfl,
            (hasDerivAt_ribbonStrand hc ⟨le_rfl, zero_le_one⟩).deriv]
          simp [ribbonStrand])
    have high : ∀ c x : ℝ, |c| ≤ 1 → x = 1 / 2 + c / 4 → IsLegAt (ribbonStrand c)
        (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (plaqueMap true) true false x := fun c x hc hx =>
      isLegAt_plaqueMap (c := c) (t := 2 / 3) rfl hc ⟨by norm_num, by norm_num⟩
        (by rw [line, w1]; simp [halfSquare, flatPlaque, level, hx]; ring)
        (by rw [h1, mul_zero]) (by simp [ribbonStrand, level]; norm_num)
        (div_pos (tube_line_scale_pos hc (Icc_middle_subset (height_mem ⟨zero_le_one, le_rfl⟩)))
          (by norm_num : (0 : ℝ) < 3))
        (by
          rw [show level true = (1 : ℝ) from rfl,
            (hasDerivAt_ribbonStrand hc ⟨zero_le_one, le_rfl⟩).deriv]
          norm_num [ribbonStrand])
    intro (c : Fin 2) top
    fin_cases c <;> cases top
    · refine ⟨[1 / 2], List.sortedLT_iff_pairwise.2 (List.pairwise_singleton _ _),
        by simp; norm_num, List.Forall₂.cons ?_ List.Forall₂.nil⟩
      exact isLegAt_plaqueMap (c := 0) (t := 1 / 6) rfl (by simp) ⟨by norm_num, by norm_num⟩
        (by simp [halfSquare, flatPlaque, line, level]; norm_num) (zero_mul _)
        (by
          show arcStrand 1 = _
          rw [arcStrand, ← angleCurve_two_pi_sub_startAngle]
          congr 1
          ring)
        arc_length_pos
        (by
          show deriv arcStrand 1 = _
          rw [(hasDerivAt_arcStrand 1).deriv, arcStrand, ← angleCurve_two_pi_sub_startAngle]
          congr 3
          ring)
    · refine ⟨[1 / 4, 3 / 4], List.sortedLT_iff_pairwise.2 (by simp; norm_num),
        by simp; norm_num, List.Forall₂.cons (low (-1) _ (by simp) (by norm_num))
          (List.Forall₂.cons (low 1 _ (by simp) (by norm_num)) List.Forall₂.nil)⟩
    · refine ⟨[1 / 4, 3 / 4], List.sortedLT_iff_pairwise.2 (by simp; norm_num),
        by simp; norm_num, List.Forall₂.cons (high (-1) _ (by simp) (by norm_num))
          (List.Forall₂.cons (high 1 _ (by simp) (by norm_num)) List.Forall₂.nil)⟩
    · refine ⟨[1 / 2], List.sortedLT_iff_pairwise.2 (List.pairwise_singleton _ _),
        by simp; norm_num, List.Forall₂.cons ?_ List.Forall₂.nil⟩
      exact isLegAt_plaqueMap (c := 0) (t := 5 / 6) rfl (by simp) ⟨by norm_num, by norm_num⟩
        (by simp [halfSquare, flatPlaque, line, level]; norm_num) (zero_mul _)
        (by
          show arcStrand 0 = _
          rw [arcStrand, ← angleCurve_startAngle]
          congr 1
          ring)
        arc_length_pos
        (by
          show deriv arcStrand 0 = _
          rw [(hasDerivAt_arcStrand 0).deriv, arcStrand, ← angleCurve_startAngle]
          congr 3
          ring)
  strand_mem_openCube := by
    intro (r : Fin 3) s hs _
    fin_cases r
    · exact circle_subset_openCube (angleCurve_mem_circle _)
    · exact tube_mem_openCube (line_mem_Icc (by simp) (Icc_middle_subset (height_mem hs)))
    · exact tube_mem_openCube (line_mem_Icc (by simp) (Icc_middle_subset (height_mem hs)))
  plaque_mem_openCube := fun c q hq => tube_mem_openCube (halfSquare_mem_Icc _ hq)
  free_end := by
    rintro ⟨r, e⟩ hb
    obtain ⟨c, top, hmem⟩ := exists_leg r e
    exact absurd hmem (hb.2 c top)

/-! ### The figures -/

/-- The image of the cube under the tube map. -/
def tubeImage : Set (ℝ × ℝ × ℝ) :=
  tube '' Icc 0 1

/-- The three bands of the modified unknot. -/
theorem modifiedDiagram_figure_fst :
    (modifiedDiagram f g).figure.1 = bandFigure outerArc (velocity 0) P ∪
      (bandFigure (tube '' (line (-1) '' Icc (1 / 3) (2 / 3))) (velocity (-1)) V ∪
        bandFigure (tube '' (line 1 '' Icc (1 / 3) (2 / 3))) (velocity 1) W) := by
  have hk : ∀ c : ℝ, |c| ≤ 1 → ∀ s ∈ Icc (0 : ℝ) 1, ∃ k > (0 : ℝ),
      deriv (ribbonStrand c) s = k • velocity c (ribbonStrand c s) := fun c hc s hs =>
    ⟨_, div_pos (tube_line_scale_pos hc (Icc_middle_subset (height_mem hs))) (by norm_num),
      (hasDerivAt_ribbonStrand hc hs).deriv⟩
  rw [← image_arcStrand, ← image_ribbonStrand, ← image_ribbonStrand,
    ← curve_eq_bandFigure (τ := deriv arcStrand)
      (fun s _ => ⟨_, arc_length_pos, (hasDerivAt_arcStrand s).deriv⟩),
    ← curve_eq_bandFigure (τ := deriv (ribbonStrand (-1))) (hk _ (by simp)),
    ← curve_eq_bandFigure (τ := deriv (ribbonStrand 1)) (hk _ (by simp))]
  ext z
  constructor
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    revert r
    intro (r : Fin 3)
    fin_cases r
    · exact Or.inl ⟨s, hs, a, ha, b, hb, c,
        by simp [modifiedDiagram, modifiedShape, modifiedStrand, modifiedColouring, outward]⟩
    · exact Or.inr (Or.inl ⟨s, hs, a, ha, b, hb, c,
        by simp [modifiedDiagram, modifiedShape, modifiedStrand, modifiedColouring, outward]⟩)
    · exact Or.inr (Or.inr ⟨s, hs, a, ha, b, hb, c,
        by simp [modifiedDiagram, modifiedShape, modifiedStrand, modifiedColouring, outward]⟩)
  · rintro (⟨s, hs, a, ha, b, hb, c, rfl⟩ | ⟨s, hs, a, ha, b, hb, c, rfl⟩ |
      ⟨s, hs, a, ha, b, hb, c, rfl⟩)
    · exact ⟨(0 : Fin 3), s, hs, a, ha, b, hb, c,
        by simp [modifiedDiagram, modifiedShape, modifiedStrand, modifiedColouring, outward]⟩
    · exact ⟨(1 : Fin 3), s, hs, a, ha, b, hb, c,
        by simp [modifiedDiagram, modifiedShape, modifiedStrand, modifiedColouring, outward]⟩
    · exact ⟨(2 : Fin 3), s, hs, a, ha, b, hb, c,
        by simp [modifiedDiagram, modifiedShape, modifiedStrand, modifiedColouring, outward]⟩

/-- The two coupons of the modified unknot. -/
theorem modifiedDiagram_figure_snd :
    (modifiedDiagram f g).figure.2 = ((RibbonDiagramB.bigon f g).figure.map tube).2 := by
  rw [figure_bigon_map_tube_snd]
  have hsq : ∀ b, unitSquare.domRestrict (plaqueMap b) =
      tube ∘ squeeze b ∘ unitSquare.domRestrict RibbonDiagramB.square := fun b => by
    funext q
    exact congrArg tube (squeeze_square b q).symm
  show range (fun c : Fin 2 => (unitSquare.domRestrict (plaqueMap (decide (c = (1 : Fin 2)))),
    Arrow.mk ((modifiedColouring f g).coupon c))) = _
  rw [← hsq, ← hsq]
  ext w
  constructor
  · rintro ⟨c, rfl⟩
    fin_cases c
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨(0 : Fin 2), rfl⟩
    · exact ⟨(1 : Fin 2), rfl⟩

theorem tube_line_zero_subset_tubeImage {J : Set ℝ} (hJ : J ⊆ Icc 0 1) {c : ℝ} (hc : |c| ≤ 1) :
    tube '' (line c '' J) ⊆ tubeImage := by
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  exact ⟨_, line_mem_Icc hc (hJ ht), rfl⟩

theorem circle_inter_tubeImage : circle ∩ tubeImage = tube '' (line 0 '' Icc 0 1) := by
  refine Subset.antisymm ?_ fun p hp =>
    ⟨?_, tube_line_zero_subset_tubeImage subset_rfl (by simp) hp⟩
  · rintro _ ⟨hp, q, hq, rfl⟩
    exact ⟨_, ⟨q.2.2, (mem_Icc_space_iff.1 hq).2.2, rfl⟩,
      congrArg tube (exists_tube_line_zero_of_mem_circle hq hp).symm⟩
  · obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hp
    exact tube_line_zero_mem_circle ht

theorem outerArc_inter_tubeImage :
    outerArc ∩ tubeImage = tube '' (line 0 '' (Icc 0 (1 / 6) ∪ Icc (5 / 6) 1)) := by
  ext p
  constructor
  · rintro ⟨hp, q, hq, rfl⟩
    have he := exists_tube_line_zero_of_mem_circle hq hp.1
    have ht := (mem_Icc_space_iff.1 hq).2.2
    rw [he] at hp
    refine ⟨_, ⟨q.2.2, ?_, rfl⟩, congrArg tube he.symm⟩
    rcases (tube_line_zero_mem_outerArc_iff ht).1 hp with h | h
    exacts [Or.inl ⟨ht.1, h⟩, Or.inr ⟨h, ht.2⟩]
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h : t ∈ Icc (0 : ℝ) 1 := ⟨h1, by linarith⟩
      exact ⟨(tube_line_zero_mem_outerArc_iff h).2 (Or.inl h2), _, line_mem_Icc (by simp) h, rfl⟩
    · have h : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, h2⟩
      exact ⟨(tube_line_zero_mem_outerArc_iff h).2 (Or.inr h1), _, line_mem_Icc (by simp) h, rfl⟩

/-- Outside the image of the cube the kept arc is the whole circle. -/
theorem outerArc_sdiff_tubeImage : outerArc ∩ tubeImageᶜ = circle ∩ tubeImageᶜ := by
  refine Subset.antisymm (inter_subset_inter_left _ outerArc_subset_circle) ?_
  rintro p ⟨hp, hK⟩
  refine ⟨(mem_circle_cases hp).resolve_right ?_, hK⟩
  rintro ⟨t, ht, rfl⟩
  exact hK ⟨_, line_mem_Icc (by simp) ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩

/-- The part of a figure of space in a set. -/
def figurePart (F : Figure C) (K : Set (ℝ × ℝ × ℝ)) : Figure C :=
  ({z ∈ F.1 | z.1 ∈ K}, {w ∈ F.2 | (range w.1 ∩ K).Nonempty})

/-- The parts of the circle in the image of the cube and outside it. -/
theorem circleDiagram_part (P : C) :
    figurePart (circleDiagram P).figure tubeImage =
        (RibbonDiagramB.id (FreeMonoidalCategory.of (P, true))).figure.map tube ∧
      figurePart (circleDiagram P).figure tubeImageᶜ =
        (bandFigure (circle ∩ tubeImageᶜ) (velocity 0) P, ∅) := by
  rw [circleDiagram_figure]
  refine ⟨Prod.ext ?_ ?_, Prod.ext (bandFigure_sep _ _ _ _) (by simp [figurePart])⟩
  · rw [figure_id_map_tube, ← circle_inter_tubeImage]
    exact bandFigure_sep _ _ _ _
  · simp [figurePart, Figure.map, RibbonDiagramB.figure, Boundary.cylinder]

/-- The parts of the modified unknot in the image of the cube and outside it. -/
theorem modifiedDiagram_part :
    figurePart (modifiedDiagram f g).figure tubeImage =
        (RibbonDiagramB.bigon f g).figure.map tube ∧
      figurePart (modifiedDiagram f g).figure tubeImageᶜ =
        (bandFigure (circle ∩ tubeImageᶜ) (velocity 0) P, ∅) := by
  have hc : ∀ c : ℝ, |c| ≤ 1 → tube '' (line c '' Icc (1 / 3) (2 / 3)) ⊆ tubeImage :=
    fun c hc => tube_line_zero_subset_tubeImage Icc_middle_subset hc
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hw : ∀ w ∈ (modifiedDiagram f g).figure.2, range w.1 ⊆ tubeImage := by
    rintro _ ⟨c, rfl⟩ _ ⟨q, rfl⟩
    exact ⟨_, halfSquare_mem_Icc _ q.2, rfl⟩
  have hsplit : ∀ K, {z ∈ (modifiedDiagram f g).figure.1 | z.1 ∈ K} =
      bandFigure (outerArc ∩ K) (velocity 0) P ∪
        (bandFigure (tube '' (line (-1) '' Icc (1 / 3) (2 / 3)) ∩ K) (velocity (-1)) V ∪
          bandFigure (tube '' (line 1 '' Icc (1 / 3) (2 / 3)) ∩ K) (velocity 1) W) := by
    intro K
    rw [modifiedDiagram_figure_fst, ← bandFigure_sep, ← bandFigure_sep, ← bandFigure_sep]
    ext z
    simp only [mem_union, mem_ofPred_eq]
    tauto
  have hempty : ∀ (v : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (X : C), bandFigure ∅ v X = ∅ := fun v X => by
    ext z
    simp [bandFigure]
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · show {z ∈ (modifiedDiagram f g).figure.1 | z.1 ∈ tubeImage} = _
    rw [hsplit, figure_bigon_map_tube_fst, outerArc_inter_tubeImage,
      inter_eq_left.2 (hc _ (by simp)), inter_eq_left.2 (hc _ (by simp))]
  · rw [← modifiedDiagram_figure_snd]
    ext w
    exact ⟨fun h => h.1, fun h => ⟨h, w.1 ⟨_, h0⟩, mem_range_self _, hw w h (mem_range_self _)⟩⟩
  · show {z ∈ (modifiedDiagram f g).figure.1 | z.1 ∈ tubeImageᶜ} = _
    have he : ∀ c : ℝ, |c| ≤ 1 → tube '' (line c '' Icc (1 / 3) (2 / 3)) ∩ tubeImageᶜ = ∅ :=
      fun c hc' => sdiff_eq_empty.2 (hc c hc')
    rw [hsplit, outerArc_sdiff_tubeImage, he _ (by simp), he _ (by simp), hempty, hempty,
      union_empty, union_empty]
  · ext w
    simp only [figurePart, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    rintro h ⟨x, hx, hK⟩
    exact hK (hw w h hx)

/-- The zeros of the functions of the two curves are points of the modified unknot. -/
theorem mem_support_modifiedDiagram {c : ℝ} (hc : c = -1 ∨ c = 1) {p : ℝ × ℝ × ℝ}
    (h : curveFunction c p = 0) : p ∈ (modifiedDiagram f g).support := by
  have hc' : |c| ≤ 1 := by rcases hc with rfl | rfl <;> simp
  rw [Diagram.support_eq_figure, modifiedDiagram_figure_fst, image_union, image_union,
    image_fst_bandFigure, image_fst_bandFigure, image_fst_bandFigure]
  rcases mem_of_curveFunction_eq_zero hc' h with hp | ⟨t, ht, rfl⟩ | ⟨y, hy, t, ht, rfl⟩
  · exact Or.inl (Or.inl hp)
  · refine Or.inl (Or.inr ?_)
    rcases hc with rfl | rfl
    exacts [Or.inl ⟨_, ⟨t, ht, rfl⟩, rfl⟩, Or.inr ⟨_, ⟨t, ht, rfl⟩, rfl⟩]
  · refine Or.inr ?_
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine mem_iUnion₂.2 ⟨_, ⟨(0 : Fin 2), rfl⟩, ⟨(2 * y - 1 / 2, 6 * t - 1),
        ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, ⟨by linarith, by linarith⟩⟩⟩, ?_⟩
      show tube (halfSquare false (2 * y - 1 / 2, 6 * t - 1)) = _
      refine congrArg tube ?_
      simp [halfSquare, flatPlaque]
      constructor <;> ring
    · refine mem_iUnion₂.2 ⟨_, ⟨(1 : Fin 2), rfl⟩, ⟨(2 * y - 1 / 2, 6 * t - 4),
        ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, ⟨by linarith, by linarith⟩⟩⟩, ?_⟩
      show tube (halfSquare true (2 * y - 1 / 2, 6 * t - 4)) = _
      refine congrArg tube ?_
      simp [halfSquare, flatPlaque]
      constructor <;> ring

end CGP.StandingUnknot
