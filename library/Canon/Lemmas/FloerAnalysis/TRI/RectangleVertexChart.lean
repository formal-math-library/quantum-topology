/-
Exact coordinates at the two middle vertices of a rectangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleCorners

/-!
# The chart at a middle vertex

At the vertex `heightPoint c` of a rectangle a family has the abscissa
`vertexCoordinate δ (I * stripShift (-c) x)`.  The chart of that coordinate sends `w` to the point
`x` with `halfPlanePoint (I * stripShift (-c) x) + δ = e^{iπw}`, so that there the family is
exactly a path of `Re w`.  It maps the strip into the disc, holomorphically and smoothly in the
vertex, the translation and the point; far down it is near the vertex, avoids the other vertices
and carries the two lines into the two edges next to the vertex, and it covers a neighbourhood of
the vertex, all uniformly for bounded parameters.

## Main definitions

* `FloerAnalysis.vertexChart`: the chart.
* `FloerAnalysis.vertexForm`: a map in this chart.

## Main results

* `FloerAnalysis.vertexCoordinate_vertexChart`: the abscissa in the chart.
* `FloerAnalysis.exists_dist_vertexChart_lt`, `FloerAnalysis.exists_eq_vertexChart_of_near`: the
  deep points of the chart and the points near the vertex.
* `FloerAnalysis.IsHolomorphicRectangle.isStripSolution_vertexForm`: rectangles in the chart.
-/

open Complex Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

/-- The point whose coordinate at the vertex `heightPoint c`, moved by `δ`, is `w`. -/
def vertexChart (c δ : ℝ) (w : ℂ) : ℂ :=
  stripShift c (-((cexp (π * I * w) - δ - I) / (cexp (π * I * w) - δ + I)))

/-- The map `f` of the disc in the chart at a vertex. -/
def vertexForm {X : Type*} (c δ : ℝ) (f : ℂ → X) (p : ℝ × ℝ) : X :=
  f (vertexChart c δ (p.1 + p.2 * I))

/-- The turned point of the half plane lies in the closed disc. -/
theorem norm_neg_cayley_le {q : ℂ} (hq : 0 ≤ q.im) : ‖-((q - I) / (q + I))‖ ≤ 1 := by
  rw [norm_neg, norm_div]
  refine div_le_one_of_le₀ ?_ (norm_nonneg _)
  rw [norm_def, norm_def]
  refine Real.sqrt_le_sqrt ?_
  simp only [normSq_apply, sub_re, sub_im, add_re, add_im, I_re, I_im]
  linarith

/-- The turned point of the open half plane lies in the open disc. -/
theorem norm_neg_cayley_lt {q : ℂ} (hq : 0 < q.im) : ‖-((q - I) / (q + I))‖ < 1 := by
  have hne : q + I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    exact hq.not_ge ((le_add_of_nonneg_right zero_le_one).trans_eq this)
  rw [norm_neg, norm_div, div_lt_one (norm_pos_iff.2 hne), norm_def, norm_def]
  refine Real.sqrt_lt_sqrt (normSq_nonneg _) ?_
  simp only [normSq_apply, sub_re, sub_im, add_re, add_im, I_re, I_im]
  linarith

/-- The moved exponential of a point of the closed strip lies in the closed half plane. -/
theorem im_exp_sub_nonneg (δ : ℝ) {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) :
    0 ≤ (cexp (π * I * w) - δ).im := by
  simpa using im_exp_pi_I_mul_nonneg hw

/-- The denominator of the chart does not vanish on the strip. -/
theorem vertexChart_den_ne_zero (δ : ℝ) {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) :
    cexp (π * I * w) - δ + I ≠ 0 := fun h => by
  have h' := congrArg Complex.im h
  rw [add_im, I_im, zero_im] at h'
  linarith [im_exp_sub_nonneg δ hw]

/-- The chart maps the closed strip into the closed disc. -/
theorem norm_vertexChart_le (c δ : ℝ) {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) :
    ‖vertexChart c δ w‖ ≤ 1 :=
  norm_stripShift_le _ (norm_neg_cayley_le (im_exp_sub_nonneg δ hw))

/-- The chart maps the open strip into the open disc. -/
theorem norm_vertexChart_lt (c δ : ℝ) {w : ℂ} (hw : w.re ∈ Ioo (0 : ℝ) 1) :
    ‖vertexChart c δ w‖ < 1 := by
  refine norm_stripShift_lt _ (norm_neg_cayley_lt ?_)
  rw [sub_im, ofReal_im, sub_zero, im_exp_pi_I_mul]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hw.1)
    (mul_lt_of_lt_one_right Real.pi_pos hw.2))

/-- The chart is holomorphic on the closed strip. -/
theorem differentiableAt_vertexChart (c δ : ℝ) {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) :
    DifferentiableAt ℂ (vertexChart c δ) w := by
  obtain ⟨a, -, ha⟩ := exists_hasDerivAt_stripShift c
    (norm_neg_cayley_le (im_exp_sub_nonneg δ hw))
  have h := vertexChart_den_ne_zero δ hw
  exact ha.differentiableAt.comp w
    (f := fun w : ℂ => -((cexp (π * I * w) - δ - I) / (cexp (π * I * w) - δ + I)))
    (by fun_prop (disch := exact h))

/-- The chart is smooth in the vertex, the translation and the point together. -/
theorem contDiffOn_vertexChart :
    ContDiffOn ℝ ∞ (fun a : (ℝ × ℝ) × ℝ × ℝ => vertexChart a.1.1 a.1.2 (a.2.1 + a.2.2 * I))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) := by
  refine ContDiffOn.comp (g := fun q : ℝ × ℂ => stripShift q.1 q.2)
    (f := fun a : (ℝ × ℝ) × ℝ × ℝ => (a.1.1,
      -((cexp (π * I * (a.2.1 + a.2.2 * I)) - a.1.2 - I) /
        (cexp (π * I * (a.2.1 + a.2.2 * I)) - a.1.2 + I))))
    contDiffOn_stripShift_prod ((contDiff_fst.comp contDiff_fst).contDiffOn.prodMk fun a ha => ?_)
    fun a ha => ⟨mem_univ _, mem_closedBall_zero_iff.2
      (norm_neg_cayley_le (im_exp_sub_nonneg _ (by rw [re_coord]; exact ha.2.1)))⟩
  have hne := vertexChart_den_ne_zero a.1.2 (w := (a.2.1 : ℂ) + a.2.2 * I)
    (by rw [re_coord]; exact ha.2.1)
  have hw : ContDiff ℝ ∞ fun a : (ℝ × ℝ) × ℝ × ℝ => (a.2.1 : ℂ) + a.2.2 * I :=
    (ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).add
      ((ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)).mul contDiff_const)
  have hq : ContDiff ℝ ∞
      fun a : (ℝ × ℝ) × ℝ × ℝ => cexp (π * I * (a.2.1 + a.2.2 * I)) - (a.1.2 : ℂ) :=
    (contDiff_const.mul hw).cexp.sub (ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst))
  simp only [div_eq_mul_inv]
  exact (((hq.sub contDiff_const).contDiffAt.mul
    ((hq.add contDiff_const).contDiffAt.inv hne)).neg).contDiffWithinAt

/-- Moved back, the chart is the turned point of the moved exponential. -/
theorem halfPlanePoint_vertexChart (c δ : ℝ) {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) :
    halfPlanePoint (I * stripShift (-c) (vertexChart c δ w)) = cexp (π * I * w) - δ := by
  rw [vertexChart, stripShift_neg_stripShift _ (norm_neg_cayley_le (im_exp_sub_nonneg δ hw))]
  have hne := vertexChart_den_ne_zero δ hw
  generalize cexp (π * I * w) - δ = q at hne ⊢
  have h1 : 1 + I * (I * -((q - I) / (q + I))) = 2 * q / (q + I) := by
    rw [eq_div_iff hne]
    field_simp
    linear_combination -(q - I) * I_mul_I
  have h2 : 1 - I * (I * -((q - I) / (q + I))) = 2 * I / (q + I) := by
    rw [eq_div_iff hne]
    field_simp
    linear_combination (q - I) * I_mul_I
  rw [halfPlanePoint, h1, h2, mul_div_assoc, div_div_div_cancel_right₀ hne, mul_div_assoc',
    div_eq_iff (by simp)]
  ring

/-- In the chart the abscissa is the real part. -/
theorem vertexCoordinate_vertexChart (c δ : ℝ) {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) :
    vertexCoordinate δ (I * stripShift (-c) (vertexChart c δ w)) = w.re := by
  rw [vertexCoordinate, halfPlanePoint_vertexChart c δ hw, sub_add_cancel,
    arg_exp_pi_I_mul (lt_of_lt_of_le (by norm_num) hw.1) hw.2]
  field_simp

/-- Without a translation it is the turned chart moved to the vertex. -/
theorem vertexChart_zero (c : ℝ) (w : ℂ) :
    vertexChart c 0 w = stripShift c (discChart (-I) w) := by
  rw [vertexChart, discChart, stripMap, ofReal_zero, sub_zero, mul_div_assoc, ← mul_assoc]
  congr 1
  simp

/-- A translate of `-1` moved back is `-1` only at the translate of `-1` by as much. -/
theorem eq_heightPoint_of_stripShift_eq_neg_one {c : ℝ} {x : ℂ} (hx : ‖x‖ ≤ 1)
    (h : stripShift (-c) x = -1) : x = (heightPoint c : ℂ) := by
  rw [heightPoint_eq_stripShift, ← h]
  nth_rewrite 1 [← stripShift_neg_stripShift (-c) hx]
  rw [neg_neg]

/-- **The chart is the inverse of the coordinate.** -/
theorem eq_vertexChart {c δ : ℝ} {w x : ℂ} (hx : ‖x‖ ≤ 1) (hne : x ≠ (heightPoint c : ℂ))
    (h : halfPlanePoint (I * stripShift (-c) x) = cexp (π * I * w) - δ) :
    vertexChart c δ w = x := by
  have hI : I * stripShift (-c) x ≠ -I := fun e => hne
    (eq_heightPoint_of_stripShift_eq_neg_one hx (mul_left_cancel₀ I_ne_zero (by simpa using e)))
  have e := eq_of_halfPlanePoint hI
  rw [h] at e
  have e' : -((cexp (π * I * w) - δ - I) / (cexp (π * I * w) - δ + I)) = stripShift (-c) x := by
    refine mul_left_cancel₀ I_ne_zero ?_
    rw [e]
    ring
  rw [vertexChart, e']
  nth_rewrite 2 [← stripShift_neg_stripShift (-c) hx]
  rw [neg_neg]

/-- The turned point at the height `b` of the edge through `-1`, in the half plane. -/
theorem halfPlanePoint_I_mul_stripMap (b : ℝ) :
    halfPlanePoint (I * stripMap (b * I)) =
      (((1 + Real.exp (-(π * b))) / (1 - Real.exp (-(π * b))) : ℝ) : ℂ) := by
  have he : cexp (π * I * (b * I)) = (Real.exp (-(π * b)) : ℂ) := by
    rw [ofReal_exp]
    congr 1
    push_cast
    linear_combination (b : ℂ) * π * I_mul_I
  have hne := exp_pi_I_mul_add_I_ne_zero (w := (b : ℂ) * I) (by simp) (by simp)
  rw [he] at hne
  rw [stripMap, he, ofReal_div, ofReal_add, ofReal_sub, ofReal_one]
  generalize (Real.exp (-(π * b)) : ℂ) = a at hne ⊢
  have h0 : I * (-I * (a - I) / (a + I)) = (a - I) / (a + I) := by
    rw [mul_div_assoc, ← mul_assoc]
    simp
  have h1 : 1 + I * ((a - I) / (a + I)) = (1 + a) * (1 + I) / (a + I) := by
    rw [eq_div_iff hne, add_mul, mul_assoc, div_mul_cancel₀ _ hne]
    linear_combination -(1 : ℂ) * I_mul_I
  have h2 : 1 - I * ((a - I) / (a + I)) = -((1 - a) * (1 - I)) / (a + I) := by
    rw [eq_div_iff hne, sub_mul, mul_assoc, div_mul_cancel₀ _ hne]
    linear_combination (1 : ℂ) * I_mul_I
  have hI : (1 : ℂ) - I ≠ 0 := fun h => by simpa using congrArg Complex.re h
  rw [h0, halfPlanePoint, h1, h2, mul_div_assoc, div_div_div_cancel_right₀ hne]
  rcases eq_or_ne (1 - a) 0 with h | h
  · simp [h]
  · field_simp
    linear_combination -(1 + a) * I_mul_I

/-- What the abscissa of a vertex of the rectangle at a middle vertex is at most. -/
theorem norm_halfPlanePoint_rectangleCorners_le {c h : ℝ} (hh : 0 < h) (hc : c = 0 ∨ c = h)
    {v : ℂ} (hv : v ∈ rectangleCorners h) :
    ‖halfPlanePoint (I * stripShift (-c) v)‖ ≤ 2 / (1 - Real.exp (-(π * h))) := by
  have hπ := mul_pos Real.pi_pos hh
  have he : 0 < 1 - Real.exp (-(π * h)) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have h1 : (1 : ℝ) ≤ 2 / (1 - Real.exp (-(π * h))) :=
    (le_div_iff₀ he).2 (by linarith [Real.exp_pos (-(π * h))])
  have hne : (1 : ℂ) - I ≠ 0 ∧ (1 : ℂ) + I ≠ 0 :=
    ⟨fun h => by simpa using congrArg Complex.re h, fun h => by simpa using congrArg Complex.re h⟩
  have hd : ∀ d : ℝ, (d - c = 0 ∨ d - c = h ∨ d - c = -h) →
      ‖halfPlanePoint (I * stripShift (-c) (heightPoint d : ℂ))‖ ≤
        2 / (1 - Real.exp (-(π * h))) := by
    intro d hd
    have e : stripShift (-c) (heightPoint d : ℂ) = stripMap ((d - c : ℝ) * I) := by
      rw [heightPoint_eq_stripShift, stripShift_add _ _ (by simp), ← sub_eq_neg_add,
        ← heightPoint_eq_stripShift]
      rfl
    rw [e, halfPlanePoint_I_mul_stripMap, norm_real, Real.norm_eq_abs, abs_div]
    rcases hd with e' | e' | e' <;> rw [e']
    · simp [(zero_le_one.trans h1)]
    · rw [abs_of_nonneg (by positivity : 0 ≤ 1 + Real.exp (-(π * h))), abs_of_pos he]
      exact div_le_div_of_nonneg_right (by linarith) he.le
    · rw [mul_neg, neg_neg]
      have hinv : Real.exp (π * h) * Real.exp (-(π * h)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hgt : 1 < Real.exp (π * h) := Real.one_lt_exp_iff.2 hπ
      rw [abs_of_nonneg (by positivity : 0 ≤ 1 + Real.exp (π * h)), abs_of_neg (sub_neg.2 hgt),
        neg_sub, div_le_div_iff₀ (by linarith) he]
      nlinarith
  rcases hv with rfl | rfl | rfl | hv
  · rw [stripShift_neg_I, show I * -I = (1 : ℂ) by simp, halfPlanePoint, mul_one, norm_div,
      norm_mul, norm_I, one_mul, div_le_iff₀ (norm_pos_iff.2 hne.1)]
    calc ‖(1 : ℂ) + I‖ = 1 * ‖(1 : ℂ) - I‖ := by simp [norm_def, normSq_apply]
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  · exact hd 0 (by rcases hc with rfl | rfl <;> simp)
  · exact hd h (by rcases hc with rfl | rfl <;> simp)
  · rw [mem_singleton_iff.1 hv, stripShift_I, I_mul_I, halfPlanePoint, mul_neg_one, norm_div,
      norm_mul, norm_I, one_mul, sub_neg_eq_add, ← sub_eq_add_neg,
      div_le_iff₀ (norm_pos_iff.2 hne.2)]
    calc ‖(1 : ℂ) - I‖ = 1 * ‖(1 : ℂ) + I‖ := by simp [norm_def, normSq_apply]
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- One time after which the charts are defined, for heights from `a` on and bounded
translations. -/
theorem exists_vertexTime {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∃ τ : ℝ, 0 ≤ τ ∧ ∀ h, a ≤ h → ∀ δ : ℝ, |δ| ≤ C →
      |δ| + 2 / (1 - Real.exp (-(π * h))) ≤ Real.exp (π * τ) := by
  set A := max C 0 + 2 / (1 - Real.exp (-(π * a))) with hA
  have he : 0 < 1 - Real.exp (-(π * a)) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos]))
  have hA1 : 1 ≤ A := by
    have : (1 : ℝ) ≤ 2 / (1 - Real.exp (-(π * a))) :=
      (le_div_iff₀ he).2 (by linarith [Real.exp_pos (-(π * a))])
    exact le_add_of_nonneg_of_le (le_max_right C 0) this
  refine ⟨Real.log A / π, div_nonneg (Real.log_nonneg hA1) Real.pi_pos.le, fun h hh δ hδ => ?_⟩
  rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.exp_log (one_pos.trans_le hA1), hA]
  refine add_le_add (hδ.trans (le_max_left _ _)) (div_le_div_of_nonneg_left two_pos.le he ?_)
  gcongr

variable {c δ h τ : ℝ} {w : ℂ}

/-- Deep in the end the moved exponential is large. -/
theorem lt_norm_exp_sub (hτ : |δ| + 2 / (1 - Real.exp (-(π * h))) ≤ Real.exp (π * τ))
    (him : w.im < -τ) :
    2 / (1 - Real.exp (-(π * h))) < ‖cexp (π * I * w) - δ‖ := by
  have h1 : ‖cexp (π * I * w)‖ = Real.exp (-(π * w.im)) := by rw [norm_exp]; simp
  have h2 : Real.exp (π * τ) < Real.exp (-(π * w.im)) :=
    Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  have h3 := norm_sub_norm_le (cexp (π * I * w)) (δ : ℂ)
  rw [norm_real, Real.norm_eq_abs] at h3
  linarith

/-- Deep in its end the chart avoids all vertices. -/
theorem vertexChart_notMem_rectangleCorners (hh : 0 < h) (hc : c = 0 ∨ c = h)
    (hτ : |δ| + 2 / (1 - Real.exp (-(π * h))) ≤ Real.exp (π * τ))
    (hw : w.re ∈ Icc (0 : ℝ) 1) (him : w.im < -τ) : vertexChart c δ w ∉ rectangleCorners h :=
  fun hv => by
    have h1 := norm_halfPlanePoint_rectangleCorners_le hh hc hv
    rw [halfPlanePoint_vertexChart c δ hw] at h1
    exact (lt_norm_exp_sub hτ him).not_ge h1

/-- Where the moved exponential is real and large the chart is on the edge next to the vertex, on
the side of its sign. -/
theorem exists_stripMap_eq_vertexChart (hh : 0 < h) {q : ℝ} (hq : cexp (π * I * w) - δ = q)
    (hlt : 2 / (1 - Real.exp (-(π * h))) < |q|) :
    ∃ b ∈ Icc (-h) h, vertexChart c δ w = stripMap ((c + b : ℝ) * I) ∧
      (0 < q → 0 ≤ b) ∧ (q < 0 → b ≤ 0) := by
  have hπ := Real.pi_pos
  set e := Real.exp (-(π * h)) with he_def
  have he : 0 < 1 - e := sub_pos.2 (Real.exp_lt_one_iff.2 (by nlinarith))
  have he0 : 0 < e := Real.exp_pos _
  rw [div_lt_iff₀ he] at hlt
  have hq1 : 1 < |q| := by nlinarith [abs_nonneg q]
  have hpos : 0 < (q - 1) / (q + 1) := by
    rcases lt_abs.1 hq1 with h' | h'
    · exact div_pos (sub_pos.2 h') (add_pos (zero_le_one.trans_lt h') zero_lt_one)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  set b := -Real.log ((q - 1) / (q + 1)) / π with hb
  have hEb : Real.exp (-(π * b)) = (q - 1) / (q + 1) := by
    rw [hb, show -(π * (-Real.log ((q - 1) / (q + 1)) / π)) = Real.log ((q - 1) / (q + 1)) by
      field_simp, Real.exp_log hpos]
  have hq0 : q + 1 ≠ 0 := fun h0 => by
    rw [h0, div_zero] at hpos
    exact hpos.false
  have hmono : ∀ r : ℝ, (Real.exp (-(π * r)) ≤ Real.exp (-(π * b)) ↔ b ≤ r) := fun r => by
    rw [Real.exp_le_exp]
    constructor <;> intro h' <;> nlinarith
  have hmono' : ∀ r : ℝ, (Real.exp (-(π * b)) ≤ Real.exp (-(π * r)) ↔ r ≤ b) := fun r => by
    rw [Real.exp_le_exp]
    constructor <;> intro h' <;> nlinarith
  have hbounds : b ∈ Icc (-h) h ∧ (0 < q → 0 ≤ b) ∧ (q < 0 → b ≤ 0) := by
    have hinv : Real.exp (-(π * -h)) * e = 1 := by
      rw [he_def, ← Real.exp_add, show -(π * -h) + -(π * h) = (0 : ℝ) by ring, Real.exp_zero]
    rw [mem_Icc, ← hmono' (-h), ← hmono h, ← hmono 0, ← hmono' 0, hEb, mul_zero, neg_zero,
      Real.exp_zero, ← he_def]
    have hgt : 1 ≤ Real.exp (-(π * -h)) := Real.one_le_exp (by nlinarith)
    rcases lt_abs.1 hq1 with h' | h'
    · rw [abs_of_pos (zero_le_one.trans_lt h')] at hlt
      have hle : (q - 1) / (q + 1) ≤ 1 := (div_le_one
          (add_pos (zero_le_one.trans_lt h') zero_lt_one)).2
          (le_add_of_le_of_nonneg (sub_le_self _ zero_le_one) zero_le_one)
      exact ⟨⟨hle.trans hgt, (le_div_iff₀ (add_pos (zero_le_one.trans_lt h') zero_lt_one)).2
          (by nlinarith)⟩, fun _ => hle,
        fun hq' => absurd hq' ((zero_le_one.trans h'.le).not_gt)⟩
    · rw [abs_of_neg (by linarith)] at hlt
      have hle : 1 ≤ (q - 1) / (q + 1) := (one_le_div_of_neg (by linarith)).2
          (le_add_of_le_of_nonneg (sub_le_self _ zero_le_one) zero_le_one)
      refine ⟨⟨(div_le_iff_of_neg (by linarith)).2 ?_, le_trans (sub_nonneg.1 he.le) hle⟩,
        fun hq' => absurd hq' (by linarith), fun _ => hle⟩
      nlinarith
  have hb0 : b ≠ 0 := fun h0 => by
    rw [h0, mul_zero, neg_zero, Real.exp_zero, eq_comm, div_eq_one_iff_eq hq0] at hEb
    linarith
  refine ⟨b, hbounds.1, eq_vertexChart (norm_stripMap_of_re_eq_zero (by simp)).le ?_ ?_,
    hbounds.2⟩
  · intro e'
    have := congrArg stripInv e'
    rw [heightPoint, stripInv_stripMap (by simp), stripInv_stripMap (by simp)] at this
    simpa [hb0] using congrArg Complex.im this
  · have e' : stripShift (-c) (stripMap ((c + b : ℝ) * I)) = stripMap (b * I) := by
      show stripShift (-c) (heightPoint (c + b) : ℂ) = (heightPoint b : ℂ)
      rw [heightPoint_eq_stripShift, heightPoint_eq_stripShift, stripShift_add _ _ (by simp),
        neg_add_cancel_left]
    rw [e', halfPlanePoint_I_mul_stripMap, hEb, hq]
    congr 1
    field_simp
    ring

/-- **Deep in its end the chart is near the vertex,** uniformly. -/
theorem exists_dist_vertexChart_lt (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, ∀ c δ : ℝ, |c| ≤ C → |δ| ≤ C → ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → w.im < -τ →
      dist (vertexChart c δ w) (heightPoint c : ℂ) < ε := by
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) 1)).uniformContinuousOn_of_continuous
      ((contDiffOn_stripShift_prod).continuousOn.mono
        (prod_mono (subset_univ (Icc (-C) C)) subset_rfl))) ε hε
  set A := |C| + 1 + 2 / η with hA
  have hA0 : 0 < A := by positivity
  refine ⟨Real.log A / π, fun c δ hc hδ w hw him => ?_⟩
  have hq := norm_neg_cayley_le (im_exp_sub_nonneg δ hw)
  rw [vertexChart, heightPoint_eq_stripShift]
  refine huc (c, _) ⟨abs_le.1 hc, mem_closedBall_zero_iff.2 hq⟩ (c, -1)
    ⟨abs_le.1 hc, by simp⟩ ?_
  rw [Prod.dist_eq, dist_self, dist_eq_norm]
  refine max_lt hη ?_
  have hne := vertexChart_den_ne_zero δ hw
  have hbig : A - |δ| - 1 < ‖cexp (π * I * w) - δ + I‖ := by
    have h1 : A < ‖cexp (π * I * w)‖ := by
      rw [norm_exp, ← Real.exp_log hA0]
      refine Real.exp_lt_exp.2 ?_
      have := mul_lt_mul_of_pos_left him Real.pi_pos
      rw [mul_neg, mul_div_cancel₀ _ Real.pi_ne_zero] at this
      simp
      exact lt_neg.2 this
    have h2 := norm_sub_norm_le (cexp (π * I * w)) (δ - I : ℂ)
    have h3 : ‖(δ : ℂ) - I‖ ≤ |δ| + 1 := (norm_sub_le _ _).trans (by simp)
    rw [← sub_add] at h2
    linarith
  have hlt : 2 / η < ‖cexp (π * I * w) - δ + I‖ := by
    linarith [le_abs_self C]
  generalize cexp (π * I * w) - δ = q at hne hlt ⊢
  rw [show -((q - I) / (q + I)) - -1 = 2 * I / (q + I) by field_simp; ring, norm_div, norm_mul,
    norm_I, mul_one, Complex.norm_ofNat, div_lt_iff₀ (norm_pos_iff.2 hne), mul_comm,
    ← div_lt_iff₀ hη]
  exact hlt

/-- **Near the vertex every point is the vertex or deep in the chart,** uniformly. -/
theorem exists_eq_vertexChart_of_near (C T : ℝ) :
    ∃ ε > (0 : ℝ), ∀ c δ : ℝ, |c| ≤ C → |δ| ≤ C → ∀ x : ℂ, ‖x‖ ≤ 1 →
      dist x (heightPoint c : ℂ) < ε → x = (heightPoint c : ℂ) ∨
        ∃ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 ∧ w.im < -T ∧ vertexChart c δ w = x := by
  set η := 1 / (Real.exp (π * T) + |C| + 1) with hη
  have hA : 0 < Real.exp (π * T) + |C| + 1 := by positivity
  obtain ⟨ε, hε, hnear⟩ := exists_radius_turned_stripShift (K := Icc (-C) C) isCompact_Icc
    (σ := fun R => -R) continuousOn_id.neg (v := fun R => (heightPoint R : ℂ))
    (fun R _ => mem_closedBall_zero_iff.1 (heightPoint R).2)
    (fun R _ => stripShift_neg_rectangleCorner R) (η := η) (by positivity)
  refine ⟨ε, hε, fun c δ hc hδ x hx hd => or_iff_not_imp_left.2 fun hne => ?_⟩
  have hz := hnear c (abs_le.1 hc) x hx (by rwa [← dist_eq_norm])
  obtain ⟨hzle, hzne, -⟩ := turned_stripShift_ne hx
    (σ := -c) (by rwa [neg_neg, ← heightPoint_eq_stripShift])
    (hz.trans_le (by
      rw [hη, div_le_one hA]
      exact le_add_of_nonneg_left (add_nonneg (Real.exp_pos (π * T)).le (abs_nonneg C))))
  set z := I * stripShift (-c) x with hzdef
  have hdpos : 0 < ‖z + I‖ := norm_pos_iff.2 fun h0 => hzne (eq_neg_of_add_eq_zero_left h0)
  have hq : Real.exp (π * T) + |C| < ‖halfPlanePoint z‖ := by
    have e1 : (1 : ℂ) - I * z = -I * (z + I) := by linear_combination I_mul_I
    have e2 : (2 : ℂ) = (1 + I * z) - I * (z + I) := by linear_combination I_mul_I
    have h2 : 2 - ‖z + I‖ ≤ ‖1 + I * z‖ := by
      have := congrArg norm e2
      rw [Complex.norm_ofNat] at this
      have h' := norm_sub_le (1 + I * z) (I * (z + I))
      rw [norm_mul, norm_I, one_mul] at h'
      linarith
    rw [halfPlanePoint, norm_div, norm_mul, norm_I, one_mul, e1, norm_mul, norm_neg, norm_I,
      one_mul, lt_div_iff₀ hdpos]
    rw [hη, lt_div_iff₀ hA] at hz
    nlinarith [Real.exp_pos (π * T), abs_nonneg C]
  have hZ : Real.exp (π * T) < ‖halfPlanePoint z + δ‖ := by
    have h3 := norm_sub_le (halfPlanePoint z + δ) (δ : ℂ)
    rw [add_sub_cancel_right, norm_real, Real.norm_eq_abs] at h3
    linarith [le_abs_self C]
  have hZ0 : halfPlanePoint z + δ ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hZ)
  have him : 0 ≤ (halfPlanePoint z + δ).im := by simpa using im_halfPlanePoint_nonneg hzle
  refine ⟨Complex.log (halfPlanePoint z + δ) / (π * I), ?_, ?_, eq_vertexChart hx hne ?_⟩
  · have e : (Complex.log (halfPlanePoint z + δ) / (π * I)).re =
        arg (halfPlanePoint z + δ) / π := by
      rw [← log_im, ← div_div, div_I, ← neg_mul]
      simp
    rw [e]
    exact ⟨div_nonneg (arg_nonneg_iff.2 him) Real.pi_pos.le,
      (div_le_one Real.pi_pos).2 (arg_le_pi _)⟩
  · have e : (Complex.log (halfPlanePoint z + δ) / (π * I)).im =
        -Real.log ‖halfPlanePoint z + δ‖ / π := by
      rw [← log_re, ← div_div, div_I]
      simp [neg_div]
    have hlog : π * T < Real.log ‖halfPlanePoint z + δ‖ :=
      (Real.lt_log_iff_exp_lt (norm_pos_iff.2 hZ0)).2 hZ
    rw [e, div_lt_iff₀ Real.pi_pos]
    linarith
  · rw [mul_div_cancel₀ _ (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero), exp_log hZ0,
      add_sub_cancel_right]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {Ta Tb Tc Td : Set X}
  {J : ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {f : ℂ → X}

namespace IsHolomorphicRectangle

/-- **A rectangle in the chart at a middle vertex,** deep enough in the end there. -/
theorem isStripSolution_vertexForm (hf : IsHolomorphicRectangle Ta Tb Tc Td h J f) (hh : 0 < h)
    (hc : c = 0 ∨ c = h) (hτ : |δ| + 2 / (1 - Real.exp (-(π * h))) ≤ Real.exp (π * τ))
    {T₀ T₁ : Set X} (h0 : ∀ b : ℝ, c ≤ b → b ≤ c + h → f (stripMap (b * I)) ∈ T₀)
    (h1 : ∀ b : ℝ, c - h ≤ b → b ≤ c → f (stripMap (b * I)) ∈ T₁) :
    IsStripSolution T₀ T₁ (fun p => J (vertexChart c δ (p.1 + p.2 * I))) (endDomain τ)
      (vertexForm c δ f) := by
  have hκ : ∀ {t : ℝ} (s : ℝ), t < -τ → 2 / (1 - Real.exp (-(π * h))) <
      ‖cexp (π * I * ((s : ℂ) + t * I)) - δ‖ := fun s ht => lt_norm_exp_sub hτ (by simpa using ht)
  refine isStripSolution_comp_chart (κ := vertexChart c δ) (disjoint_ball_rectangleCorners h)
    hf.sq hf.smooth hf.holomorphic (isOpen_endDomain τ) ?_ (fun p hp => ?_) (fun p hp => ?_)
    (fun t ht => ?_) fun t ht => ?_
  · exact contDiffOn_vertexChart.comp (f := fun p : ℝ × ℝ => ((c, δ), p))
      (contDiff_const.prodMk contDiff_id).contDiffOn fun p hp => ⟨mem_univ _, hp.2⟩
  · have hre : ((p.1 : ℂ) + p.2 * I).re ∈ Icc (0 : ℝ) 1 := by rw [re_coord]; exact hp.2.1
    exact ⟨mem_closedBall_zero_iff.2 (norm_vertexChart_le c δ hre),
      vertexChart_notMem_rectangleCorners hh hc hτ hre (by rw [im_coord]; exact hp.1)⟩
  · have hre : ((p.1 : ℂ) + p.2 * I).re ∈ Ioo (0 : ℝ) 1 := by rw [re_coord]; exact hp.2.1
    exact ⟨mem_ball_zero_iff.2 (norm_vertexChart_lt c δ hre),
      differentiableAt_vertexChart c δ (Ioo_subset_Icc_self hre)⟩
  · replace ht : t < -τ := ht
    have e : cexp (π * I * (((0 : ℝ) : ℂ) + t * I)) - δ =
        ((Real.exp (-(π * t)) - δ : ℝ) : ℂ) := by
      rw [ofReal_sub, ofReal_exp]
      congr 2
      push_cast
      linear_combination (t : ℂ) * π * I_mul_I
    have hlt := hκ 0 ht
    rw [e, norm_real, Real.norm_eq_abs] at hlt
    obtain ⟨b, hb, hx, hpos, -⟩ := exists_stripMap_eq_vertexChart (c := c) hh e hlt
    have hq : 0 < Real.exp (-(π * t)) - δ := by
      have := Real.exp_lt_exp.2 (show π * τ < -(π * t) by nlinarith [Real.pi_pos])
      have : 0 ≤ 2 / (1 - Real.exp (-(π * h))) :=
        div_nonneg two_pos.le (sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])))
      linarith [le_abs_self δ]
    rw [hx]
    exact h0 _ (le_add_of_nonneg_right (hpos hq)) (add_le_add le_rfl hb.2)
  · replace ht : t < -τ := ht
    have e : cexp (π * I * (((1 : ℝ) : ℂ) + t * I)) - δ =
        ((-Real.exp (-(π * t)) - δ : ℝ) : ℂ) := by
      rw [show π * I * (((1 : ℝ) : ℂ) + t * I) = π * I + ((-(π * t) : ℝ) : ℂ) by
        push_cast
        linear_combination (t : ℂ) * π * I_mul_I, Complex.exp_add, exp_pi_mul_I, ← ofReal_exp]
      push_cast
      ring
    have hlt := hκ 1 ht
    rw [e, norm_real, Real.norm_eq_abs] at hlt
    obtain ⟨b, hb, hx, -, hneg⟩ := exists_stripMap_eq_vertexChart (c := c) hh e hlt
    have hq : -Real.exp (-(π * t)) - δ < 0 := by
      have := Real.exp_lt_exp.2 (show π * τ < -(π * t) by nlinarith [Real.pi_pos])
      have : 0 ≤ 2 / (1 - Real.exp (-(π * h))) :=
        div_nonneg two_pos.le (sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])))
      linarith [neg_abs_le δ]
    rw [hx]
    exact h1 _ (by linarith [hb.1]) (add_le_of_le_of_nonpos le_rfl (hneg hq))

/-- At the first middle vertex. -/
theorem isStripSolution_vertex_first (hf : IsHolomorphicRectangle Ta Tb Tc Td h J f) (hh : 0 < h)
    (hτ : |δ| + 2 / (1 - Real.exp (-(π * h))) ≤ Real.exp (π * τ)) :
    IsStripSolution Tc Tb (fun p => J (vertexChart 0 δ (p.1 + p.2 * I))) (endDomain τ)
      (vertexForm 0 δ f) :=
  hf.isStripSolution_vertexForm hh (Or.inl rfl) hτ
    (fun b hb hb' => hf.edge_middle b hb (sub_nonpos.1 (sub_le_iff_le_add.2 hb'))) fun b _ hb' =>
        hf.edge_lower b hb'

/-- At the second middle vertex. -/
theorem isStripSolution_vertex_second (hf : IsHolomorphicRectangle Ta Tb Tc Td h J f) (hh : 0 < h)
    (hτ : |δ| + 2 / (1 - Real.exp (-(π * h))) ≤ Real.exp (π * τ)) :
    IsStripSolution Td Tc (fun p => J (vertexChart h δ (p.1 + p.2 * I))) (endDomain τ)
      (vertexForm h δ f) :=
  hf.isStripSolution_vertexForm hh (Or.inr rfl) hτ (fun b hb _ => hf.edge_upper b hb)
    fun b hb hb' => hf.edge_middle b (by linarith) hb'

end IsHolomorphicRectangle

end FloerAnalysis
