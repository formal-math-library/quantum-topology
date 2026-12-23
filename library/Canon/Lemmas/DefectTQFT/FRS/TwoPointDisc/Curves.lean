/-
The curves and squares of the two-point drawing on the disc.
-/
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Turn
import Canon.RibbonGraph.Boundary
import Mathlib.Data.Fin.VecNotation

/-!
# The curves of the two-point drawing

Two squares sit on the straight part of the loop.  The loop is cut into the arc between them and
the arc around the back, and two legs run from the fibres of the poles to the squares, each
started at a parameter `L` of the collar, `L = 1` being the circle.

## Main definitions

* `DefectTQFT.TwoPointDisc.stroke L`: the four curves.
* `DefectTQFT.TwoPointDisc.squarePt`: the two squares.

## Main results

* `DefectTQFT.TwoPointDisc.polarPt_arctan`: the straight part of the collar.
* `DefectTQFT.TwoPointDisc.stroke_zero`, `DefectTQFT.TwoPointDisc.stroke_one`: the ends.
* `DefectTQFT.TwoPointDisc.deriv_stroke_snd_neg`: the velocities where the curves are attached.
-/

open Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.TwoPointDisc

/-- The parameter at which the straight leg of slope `t` meets the bottom of its square. -/
def attachParam (t : ℝ) : ℝ :=
  ((21 / 400) ^ 2 * (1 + t ^ 2) - (1 + t ^ 2) / 400) / (1 - (1 + t ^ 2) / 400)

/-- The parameter of a leg that runs from `L` to `δ₀`. -/
def legParam (L δ₀ s : ℝ) : ℝ := L * exp (s * log (δ₀ / L))

/-- The directions of the two legs: `true` is the upper one. -/
def legAngle (b : Bool) : ℝ → ℝ := if b then northAngle else southAngle

/-- The slopes of the straight ends of the legs. -/
def legSlope (b : Bool) : ℝ := if b then 26 / 21 else 2 / 21

/-- A leg started at the parameter `L`. -/
def legPt (L : ℝ) (b : Bool) (s : ℝ) : ℝ × ℝ :=
  polarPt (legParam L (attachParam (legSlope b)) s)
    (legAngle b (legParam L (attachParam (legSlope b)) s))

/-- The first and the last direction of the two arcs of the loop: `true` is the one between the
squares. -/
def arcEnds (b : Bool) : ℝ × ℝ :=
  if b then (arctan (11 / 10), arctan (1 / 10))
  else (arctan (-(1 / 10)), arctan (13 / 10) - 2 * π)

/-- The direction along an arc. -/
def arcAngle (b : Bool) (s : ℝ) : ℝ := (arcEnds b).1 + ((arcEnds b).2 - (arcEnds b).1) * s

/-- An arc of the loop. -/
def arcPt (b : Bool) (s : ℝ) : ℝ × ℝ := polarPt 0 (arcAngle b s)

/-- The four curves: the upper leg, the lower leg, the arc between the squares and the arc around
the back. -/
def stroke (L : ℝ) : Fin 4 → ℝ → ℝ × ℝ :=
  ![legPt L true, legPt L false, arcPt true, arcPt false]

/-- The height of the middle of a square. -/
def squareHeight : Fin 2 → ℝ := ![3 / 50, 0]

/-- A square, run to the right and downwards. -/
def squarePt (c : Fin 2) (q : ℝ × ℝ) : ℝ × ℝ :=
  (1 / 20 + (2 * q.1 - 1) / 200, squareHeight c + (1 - 2 * q.2) / 200)

/-- The parameter of the collar at which a vertical leg has the height `11/40`. -/
def capParam : ℝ := ((11 / 40) ^ 2 - loopSq 1) / (1 - loopSq 1)

theorem radiusSq_pos_of_nonneg {δ u : ℝ} (hδ : 0 ≤ δ) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < radiusSq δ u := by
  have h1 := le_loopSq hu.1 hu.2
  have h2 := loopSq_le hu.2
  unfold radiusSq
  nlinarith

theorem radiusSq_of_steep {δ t : ℝ} (ht : t ^ 2 ≤ 3) :
    radiusSq δ (t ^ 2 / (1 + t ^ 2)) = δ + (1 - δ) * ((1 + t ^ 2) / 400) := by
  have h : 0 < 1 + t ^ 2 := by positivity
  rw [radiusSq, loopSq_of_le (by rw [div_le_iff₀ h]; linarith)]
  congr 2
  field_simp
  ring

/-- On the straight part of the collar the points are explicit. -/
theorem polarPt_arctan {t : ℝ} (δ : ℝ) (ht : t ^ 2 ≤ 3) :
    polarPt δ (arctan t) =
      √((δ + (1 - δ) * ((1 + t ^ 2) / 400)) / (1 + t ^ 2)) • ((1, t) : ℝ × ℝ) := by
  have h : 0 < 1 + t ^ 2 := by positivity
  have hs : sin (arctan t) ^ 2 = t ^ 2 / (1 + t ^ 2) := by
    rw [sin_arctan, div_pow, sq_sqrt h.le]
  show √(radiusSq δ (sin (arctan t) ^ 2)) • (cos (arctan t), sin (arctan t)) = _
  rw [hs, radiusSq_of_steep ht, cos_arctan, sin_arctan, sqrt_div' _ h.le]
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  constructor <;> field_simp

theorem polarPt_sub_two_pi (δ t : ℝ) : polarPt δ (t - 2 * π) = polarPt δ t := by
  rw [polarPt, polarPt, cos_sub_two_pi, sin_sub_two_pi]

theorem legSlope_sq_le (b : Bool) : legSlope b ^ 2 ≤ 3 := by
  cases b <;> norm_num [legSlope]

theorem legAngle_of_le (b : Bool) {δ : ℝ} (h : δ ≤ 1 / 500) :
    legAngle b δ = arctan (legSlope b) := by
  cases b
  · exact southAngle_of_le h
  · exact northAngle_of_le h

theorem legAngle_of_ge (b : Bool) {δ : ℝ} (h : 1 / 25 ≤ δ) :
    legAngle b δ = if b then π / 2 else -(π / 2) := by
  cases b
  · exact southAngle_of_ge h
  · exact northAngle_of_ge h

theorem contDiff_legAngle (b : Bool) : ContDiff ℝ ∞ (legAngle b) := by
  cases b
  · exact contDiff_southAngle
  · exact contDiff_northAngle

theorem attachParam_mem (b : Bool) : attachParam (legSlope b) ∈ Ioo (0 : ℝ) (1 / 500) := by
  cases b <;> norm_num [attachParam, legSlope]

theorem attachParam_spec (b : Bool) :
    √((attachParam (legSlope b) + (1 - attachParam (legSlope b)) *
      ((1 + legSlope b ^ 2) / 400)) / (1 + legSlope b ^ 2)) = 21 / 400 := by
  rw [sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
  cases b <;> norm_num [attachParam, legSlope]

theorem capParam_mem : capParam ∈ Ioo (1 / 25 : ℝ) (1 / 10) := by
  have h1 := loopSq_one_lt
  have h0 := loopSq_pos (le_refl (1 : ℝ))
  have hd : 0 < 1 - loopSq 1 := by linarith
  constructor
  · rw [capParam, lt_div_iff₀ hd]
    linarith
  · rw [capParam, div_lt_iff₀ hd]
    linarith

theorem radiusSq_capParam : radiusSq capParam 1 = (11 / 40) ^ 2 := by
  have hd : 0 < 1 - loopSq 1 := by linarith [loopSq_one_lt]
  rw [radiusSq, capParam]
  field_simp
  ring

section LegParam

variable {L δ₀ : ℝ}

theorem legParam_zero (L δ₀ : ℝ) : legParam L δ₀ 0 = L := by simp [legParam]

theorem legParam_one (hL : 0 < L) (hδ₀ : 0 < δ₀) : legParam L δ₀ 1 = δ₀ := by
  rw [legParam, one_mul, exp_log (div_pos hδ₀ hL), mul_div_cancel₀ _ hL.ne']

theorem legParam_pos (hL : 0 < L) (s : ℝ) : 0 < legParam L δ₀ s := mul_pos hL (exp_pos _)

theorem contDiff_legParam (L δ₀ : ℝ) : ContDiff ℝ ∞ (legParam L δ₀) := by
  unfold legParam
  fun_prop

theorem strictAnti_legParam (hδ₀ : 0 < δ₀) (hlt : δ₀ < L) : StrictAnti (legParam L δ₀) := by
  intro s t hst
  have hL : 0 < L := hδ₀.trans hlt
  refine mul_lt_mul_of_pos_left (exp_lt_exp.2 ?_) hL
  exact mul_lt_mul_of_neg_right hst (log_neg (div_pos hδ₀ hL) ((div_lt_one hL).2 hlt))

theorem legParam_mem (hδ₀ : 0 < δ₀) (hlt : δ₀ < L) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    legParam L δ₀ s ∈ Icc δ₀ L := by
  have h := (strictAnti_legParam hδ₀ hlt).antitone
  exact ⟨(legParam_one (hδ₀.trans hlt) hδ₀).ge.trans (h hs.2),
    (h hs.1).trans (legParam_zero L δ₀).le⟩

theorem hasDerivAt_legParam (L δ₀ s : ℝ) :
    HasDerivAt (legParam L δ₀) (legParam L δ₀ s * log (δ₀ / L)) s := by
  refine ((((hasDerivAt_id s).mul_const _).exp).const_mul L).congr_deriv ?_
  simp only [legParam, id, one_mul]
  ring

theorem legParam_deriv_neg (hδ₀ : 0 < δ₀) (hlt : δ₀ < L) (s : ℝ) :
    legParam L δ₀ s * log (δ₀ / L) < 0 :=
  mul_neg_of_pos_of_neg (legParam_pos (hδ₀.trans hlt) s)
    (log_neg (div_pos hδ₀ (hδ₀.trans hlt)) ((div_lt_one (hδ₀.trans hlt)).2 hlt))

end LegParam

theorem contDiffAt_polarPt {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {s : ℝ}
    (hpos : 0 ≤ f s) : ContDiffAt ℝ ∞ (fun s => polarPt (f s) (g s)) s := by
  have hs : ContDiffAt ℝ ∞ (fun x => sin (g x)) s := (contDiff_sin.comp hg).contDiffAt
  have hc : ContDiffAt ℝ ∞ (fun x => cos (g x)) s := (contDiff_cos.comp hg).contDiffAt
  refine ContDiffAt.smul
    (f := fun x => √(radiusSq (f x) (sin (g x) ^ 2))) (g := fun x => (cos (g x), sin (g x)))
    (ContDiffAt.sqrt ?_ (radiusSq_pos_of_nonneg hpos (sin_sq_mem _)).ne') (hc.prodMk hs)
  exact hf.contDiffAt.add ((contDiffAt_const.sub hf.contDiffAt).mul
    ((contDiff_gauge.contDiffAt.comp s (hs.pow 2)).inv (gauge_pos (sin_sq_mem (g s)).2).ne'))

theorem contDiff_legPt {L : ℝ} (hL : 0 < L) (b : Bool) : ContDiff ℝ ∞ (legPt L b) :=
  contDiff_iff_contDiffAt.2 fun _ => contDiffAt_polarPt (contDiff_legParam _ _)
    ((contDiff_legAngle b).comp (contDiff_legParam _ _)) (legParam_pos hL _).le

theorem contDiff_arcPt (b : Bool) : ContDiff ℝ ∞ (arcPt b) :=
  contDiff_iff_contDiffAt.2 fun _ =>
    contDiffAt_polarPt contDiff_const (by unfold arcAngle; fun_prop) le_rfl

theorem contDiff_stroke {L : ℝ} (hL : 0 < L) (i : Fin 4) : ContDiff ℝ ∞ (stroke L i) := by
  fin_cases i
  exacts [contDiff_legPt hL true, contDiff_legPt hL false, contDiff_arcPt true,
    contDiff_arcPt false]

theorem contDiff_squarePt (c : Fin 2) : ContDiff ℝ ∞ (squarePt c) := by
  unfold squarePt
  fun_prop

theorem fderiv_squarePt (c : Fin 2) (q v : ℝ × ℝ) :
    fderiv ℝ (squarePt c) q v = (v.1 / 100, -(v.2 / 100)) := by
  have h : HasFDerivAt (squarePt c)
      ((((1 : ℝ) / 100) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((-(1 : ℝ) / 100) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
    refine HasFDerivAt.prodMk ?_ ?_
    · exact (((hasFDerivAt_fst (p := q)).const_mul 2).sub_const 1 |>.mul_const
        ((200 : ℝ)⁻¹) |>.const_add (1 / 20)).congr_fderiv (by (ext <;> simp); norm_num)
    · exact (((hasFDerivAt_snd (p := q)).const_mul 2).const_sub 1 |>.mul_const
        ((200 : ℝ)⁻¹) |>.const_add (squareHeight c)).congr_fderiv (by (ext <;> simp); norm_num)
  rw [h.fderiv]
  simp
  constructor <;> ring

/-- The upper leg starts at the height `y` on the vertical, the lower one at `-y`. -/
theorem legPt_zero {L : ℝ} (hL : 1 / 25 ≤ L) (b : Bool) :
    legPt L b 0 = (0, (if b then 1 else -1) * √(radiusSq L 1)) := by
  rw [legPt, legParam_zero, legAngle_of_ge b hL]
  cases b <;> simp [polarPt, radial]

theorem legPt_one {L : ℝ} (hL : 1 / 500 ≤ L) (b : Bool) :
    legPt L b 1 = (21 / 400, 21 / 400 * legSlope b) := by
  obtain ⟨h0, h1⟩ := attachParam_mem b
  rw [legPt, legParam_one (by linarith) h0, legAngle_of_le b h1.le,
    polarPt_arctan _ (legSlope_sq_le b), attachParam_spec]
  simp

theorem loopPt_arctan {t : ℝ} (ht : t ^ 2 ≤ 3) :
    polarPt 0 (arctan t) = (1 / 20, t / 20) := by
  have h : 0 < 1 + t ^ 2 := by positivity
  rw [polarPt_arctan _ ht, show (0 + (1 - 0) * ((1 + t ^ 2) / 400)) / (1 + t ^ 2) = (1 / 20) ^ 2 by
    field_simp; ring, sqrt_sq (by norm_num)]
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  constructor <;> ring

theorem arcAngle_zero (b : Bool) : arcAngle b 0 = (arcEnds b).1 := by simp [arcAngle]

theorem arcAngle_one (b : Bool) : arcAngle b 1 = (arcEnds b).2 := by simp [arcAngle]

theorem arcPt_zero (b : Bool) : arcPt b 0 = (1 / 20, if b then 11 / 200 else -(1 / 200)) := by
  cases b <;>
    · rw [arcPt, arcAngle_zero]
      simp only [arcEnds, Bool.false_eq_true, if_true, if_false]
      rw [loopPt_arctan (by norm_num)]
      norm_num

theorem arcPt_one (b : Bool) : arcPt b 1 = (1 / 20, if b then 1 / 200 else 13 / 200) := by
  cases b <;> rw [arcPt, arcAngle_one] <;>
    simp only [arcEnds, Bool.false_eq_true, if_true, if_false]
  · rw [polarPt_sub_two_pi, loopPt_arctan (by norm_num)]
    norm_num
  · rw [loopPt_arctan (by norm_num)]
    norm_num

/-- The curves start: the legs on the vertical, the arcs at the middle of the lower sides. -/
theorem stroke_zero {L : ℝ} (hL : 1 / 25 ≤ L) :
    stroke L 0 0 = (0, √(radiusSq L 1)) ∧ stroke L 1 0 = (0, -√(radiusSq L 1)) ∧
      stroke L 2 0 = squarePt 0 (1 / 2, 1) ∧ stroke L 3 0 = squarePt 1 (1 / 2, 1) := by
  simp only [stroke, Matrix.cons_val, legPt_zero hL, arcPt_zero]
  norm_num [squarePt, squareHeight]

/-- The curves end at the upper sides of the squares. -/
theorem stroke_one {L : ℝ} (hL : 1 / 500 ≤ L) :
    stroke L 0 1 = squarePt 0 (3 / 4, 0) ∧ stroke L 1 1 = squarePt 1 (3 / 4, 0) ∧
      stroke L 2 1 = squarePt 1 (1 / 2, 0) ∧ stroke L 3 1 = squarePt 0 (1 / 2, 0) := by
  simp only [stroke, Matrix.cons_val, legPt_one hL, arcPt_one]
  norm_num [squarePt, squareHeight, legSlope]

/-- A leg falls where it meets its square. -/
theorem deriv_legPt_snd_one_neg {L : ℝ} (hL : 1 / 500 ≤ L) (b : Bool) :
    (deriv (legPt L b) 1).2 < 0 := by
  obtain ⟨h0, h1⟩ := attachParam_mem b
  set δ₀ := attachParam (legSlope b) with hδ₀
  set t := legSlope b with ht
  set A := (1 + t ^ 2) / 400 with hA
  have hA1 : A < 1 := by
    have := legSlope_sq_le b
    rw [hA]
    linarith
  have ht0 : 0 < t := by cases b <;> norm_num [ht, legSlope]
  have hL0 : 0 < L := by linarith
  have hev : ∀ᶠ s in 𝓝 (1 : ℝ), legParam L δ₀ s < 1 / 500 :=
    (contDiff_legParam L δ₀).continuous.continuousAt.eventually
      (gt_mem_nhds (by rwa [legParam_one hL0 h0]))
  have heq : (fun s => (legPt L b s).2) =ᶠ[𝓝 1] fun s =>
      √((legParam L δ₀ s + (1 - legParam L δ₀ s) * A) / (1 + t ^ 2)) * t := by
    filter_upwards [hev] with s hs
    rw [legPt, legAngle_of_le b hs.le, polarPt_arctan _ (legSlope_sq_le b)]
    rfl
  have hp := hasDerivAt_legParam L δ₀ 1
  have hin : HasDerivAt (fun s => (legParam L δ₀ s + (1 - legParam L δ₀ s) * A) / (1 + t ^ 2))
      ((legParam L δ₀ 1 * log (δ₀ / L)) * (1 - A) / (1 + t ^ 2)) 1 :=
    (hp.add ((hp.const_sub 1).mul_const A)).div_const _ |>.congr_deriv (by ring)
  have hval : 0 < (legParam L δ₀ 1 + (1 - legParam L δ₀ 1) * A) / (1 + t ^ 2) := by
    rw [legParam_one hL0 h0]
    have : 0 < A := by positivity
    exact div_pos (add_pos h0 (mul_pos (by linarith) this)) (by positivity)
  have hd := ((hin.sqrt hval.ne').mul_const t).congr_of_eventuallyEq heq
  have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (1 : ℝ)
    ((contDiff_legPt hL0 b).differentiable (by simp) 1).hasDerivAt
  rw [show (deriv (legPt L b) 1).2 = _ from h2.unique hd]
  refine mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (div_neg_of_neg_of_pos ?_ (by positivity))
    (by positivity)) ht0
  exact mul_neg_of_neg_of_pos (legParam_deriv_neg h0 (by linarith) 1) (by linarith)

theorem arcEnds_lt (b : Bool) : (arcEnds b).2 < (arcEnds b).1 := by
  cases b
  · simp only [arcEnds, Bool.false_eq_true, if_false]
    linarith [arctan_lt_pi_div_two (13 / 10), neg_pi_div_two_lt_arctan (-(1 / 10)), pi_pos]
  · exact arctan_strictMono (by norm_num)

theorem hasDerivAt_arcAngle (b : Bool) (s : ℝ) :
    HasDerivAt (arcAngle b) ((arcEnds b).2 - (arcEnds b).1) s := by
  exact (((hasDerivAt_id s).const_mul ((arcEnds b).2 - (arcEnds b).1)).const_add
    (arcEnds b).1).congr_deriv (mul_one _)

/-- An arc falls where it meets a square. -/
theorem deriv_arcPt_snd_neg (b e : Bool) :
    (deriv (arcPt b) (RibbonGraphB.level e)).2 < 0 := by
  obtain ⟨s, hs⟩ : ∃ s, s = RibbonGraphB.level e := ⟨_, rfl⟩
  rw [← hs]
  obtain ⟨t, n, ht, hθ⟩ : ∃ (t : ℝ) (n : ℝ), t ^ 2 ≤ 2 ∧ (n = 0 ∨ n = 2 * π) ∧
      arcAngle b s = arctan t - n := by
    subst hs
    cases b <;> cases e <;>
      simp only [RibbonGraphB.level, Bool.false_eq_true, if_true, if_false, arcAngle_zero,
        arcAngle_one, arcEnds]
    · exact ⟨-(1 / 10), 0, by norm_num, Or.inl rfl, (sub_zero _).symm⟩
    · exact ⟨13 / 10, 2 * π, by norm_num, Or.inr rfl, rfl⟩
    · exact ⟨11 / 10, 0, by norm_num, Or.inl rfl, (sub_zero _).symm⟩
    · exact ⟨1 / 10, 0, by norm_num, Or.inl rfl, (sub_zero _).symm⟩
  obtain ⟨hn, hθ⟩ := hθ
  have hper : ∀ x, polarPt 0 (x - n) = polarPt 0 x := fun x => by
    rcases hn with rfl | rfl
    · rw [sub_zero]
    · exact polarPt_sub_two_pi 0 x
  have hφ : arcAngle b s + n = arctan t := by linarith
  have hmem : ∀ᶠ x in 𝓝 s, arcAngle b x + n ∈ Ioo (-(π / 2)) (π / 2) ∧
      tan (arcAngle b x + n) ^ 2 < 3 := by
    have hc : ContinuousAt (fun x => arcAngle b x + n) s := by
      unfold arcAngle
      fun_prop
    have hm : arcAngle b s + n ∈ Ioo (-(π / 2)) (π / 2) := hφ ▸ arctan_mem_Ioo t
    refine (hc.eventually (isOpen_Ioo.mem_nhds hm)).and (ContinuousAt.eventually_lt ?_
      continuousAt_const (by rw [hφ, tan_arctan]; linarith))
    exact (ContinuousAt.comp (g := tan) (f := fun x => arcAngle b x + n)
      (continuousAt_tan.2 (cos_pos_of_mem_Ioo hm).ne') hc).pow 2
  have heq : (fun x => (arcPt b x).2) =ᶠ[𝓝 s] fun x => tan (arcAngle b x + n) / 20 := by
    filter_upwards [hmem] with x hx
    rw [arcPt, ← add_sub_cancel_right (arcAngle b x) n, hper, add_sub_cancel_right,
      ← arctan_tan hx.1.1 hx.1.2, loopPt_arctan hx.2.le, arctan_tan hx.1.1 hx.1.2]
  have hd : HasDerivAt (fun x => tan (arcAngle b x + n) / 20)
      ((1 / cos (arcAngle b s + n) ^ 2 * ((arcEnds b).2 - (arcEnds b).1)) / 20) s :=
    ((hasDerivAt_tan (cos_pos_of_mem_Ioo (hφ ▸ arctan_mem_Ioo t)).ne').comp s
      ((hasDerivAt_arcAngle b s).add_const n)).div_const 20
  have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
    ((contDiff_arcPt b).differentiable (by simp) s).hasDerivAt
  rw [show (deriv (arcPt b) s).2 = _ from h2.unique (hd.congr_of_eventuallyEq heq)]
  refine div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ?_ (by linarith [arcEnds_lt b])) (by norm_num)
  have := cos_pos_of_mem_Ioo (hφ ▸ arctan_mem_Ioo t : arcAngle b s + n ∈ Ioo (-(π / 2)) (π / 2))
  positivity

/-- **The attached ends of the curves run downwards.** -/
theorem deriv_stroke_snd_neg {L : ℝ} (hL : 1 / 500 ≤ L) :
    (deriv (stroke L 0) 1).2 < 0 ∧ (deriv (stroke L 1) 1).2 < 0 ∧
      ∀ e, (deriv (stroke L 2) (RibbonGraphB.level e)).2 < 0 ∧
        (deriv (stroke L 3) (RibbonGraphB.level e)).2 < 0 :=
  ⟨deriv_legPt_snd_one_neg hL true, deriv_legPt_snd_one_neg hL false,
    fun e => ⟨deriv_arcPt_snd_neg true e, deriv_arcPt_snd_neg false e⟩⟩

end DefectTQFT.TwoPointDisc

end
