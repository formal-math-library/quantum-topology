/-
Holomorphic rectangles read in a chart family along the strip are sections solving the equation.
-/
import Canon.Lemmas.FloerAnalysis.TR.Pieces
import Canon.Lemmas.FloerAnalysis.TRI.GaugeTransfer
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedEnds
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartData
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexChart
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartDerivative
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePieces

/-!
# Rectangles as sections

A holomorphic rectangle that converges exponentially at its four vertices and stays in the tube
of a chart family along its strip is a section of the family, which solves the equation of the
strip without the punctures.  At a puncture the coordinate of the strip and the exact chart of
the vertex differ by the change of variable `cornerShift`, of bounded differential deep in the
end, so the convergence there gives decay in the coordinate of the strip.

## Main definitions

* `FloerAnalysis.cornerShift`: the change of variable at a middle vertex.

## Main results

* `FloerAnalysis.vertexChart_cornerShift`: it compares the two coordinates.
* `FloerAnalysis.IsRectangleChart.exists_decay_of_form`,
  `FloerAnalysis.IsRectangleChart.exists_reading_decay`: the reading decays.
* `FloerAnalysis.IsRectangleChart.exists_rectangleSection`: the rectangle is a section.
* `FloerAnalysis.IsRectangleChart.puncturedMap_eq_zero`: the section solves the equation.
-/

open Complex Set Metric Filter MeasureTheory Topology HeegaardFloer
open scoped Manifold ContDiff Real ENNReal

noncomputable section

namespace FloerAnalysis

/-- The change from the coordinate of the strip at a puncture to the exact chart of the vertex
with translation `δ`. -/
def cornerShift (δ : ℝ) (w : ℂ) : ℂ :=
  w + log (2 + ((δ - 1 : ℝ) : ℂ) * cexp (-(π * I * w))) / (π * I)

/-- Deep in the end the moved exponential stays in the unit disc. -/
theorem norm_cornerShift_arg_le {δ : ℝ} {w : ℂ} (hw : |δ - 1| * Real.exp (π * w.im) ≤ 1) :
    ‖((δ - 1 : ℝ) : ℂ) * cexp (-(π * I * w))‖ ≤ 1 := by
  rw [norm_mul, norm_real, Real.norm_eq_abs, Complex.norm_exp]
  simpa using hw

/-- A translate of the unit disc by two avoids the cut and the open unit disc. -/
theorem two_add_mem_slitPlane {a : ℂ} (ha : ‖a‖ ≤ 1) :
    2 + a ∈ slitPlane ∧ 1 ≤ ‖2 + a‖ := by
  have h := abs_le.1 ((abs_re_le_norm a).trans ha)
  have hre : 1 ≤ (2 + a).re := by
    simp only [add_re, re_ofNat]
    linarith [h.1]
  exact ⟨Or.inl (zero_lt_one.trans_le hre), hre.trans (re_le_norm _)⟩

/-- The change of variable is holomorphic deep in the end, of derivative bounded by two. -/
theorem exists_hasDerivAt_cornerShift {δ : ℝ} {w : ℂ}
    (hw : |δ - 1| * Real.exp (π * w.im) ≤ 1) :
    ∃ k : ℂ, HasDerivAt (cornerShift δ) k w ∧ ‖k‖ ≤ 2 := by
  obtain ⟨hs, h1⟩ := two_add_mem_slitPlane (norm_cornerShift_arg_le hw)
  set a := ((δ - 1 : ℝ) : ℂ) * cexp (-(π * I * w))
  have hd : HasDerivAt (fun w : ℂ => 2 + ((δ - 1 : ℝ) : ℂ) * cexp (-(π * I * w)))
      (-(π * I) * a) w := by
    have h := ((((hasDerivAt_id w).const_mul ((π : ℂ) * I)).fun_neg).cexp.const_mul
      ((δ - 1 : ℝ) : ℂ)).const_add (2 : ℂ)
    refine h.congr_deriv ?_
    simp only [a, id_eq, mul_one]
    ring
  have hne : (2 : ℂ) + a ≠ 0 := slitPlane_ne_zero hs
  refine ⟨2 / (2 + a), ?_, ?_⟩
  · refine ((hasDerivAt_id w).add ((hd.clog hs).div_const (π * I))).congr_deriv ?_
    simp only [a] at hne ⊢
    field_simp
    ring
  · rw [norm_div, Complex.norm_two, div_le_iff₀ (zero_lt_one.trans_le h1)]
    exact le_mul_of_one_le_right zero_le_two h1

/-- The exponential of the changed variable. -/
theorem cexp_cornerShift {δ : ℝ} {w : ℂ} (hw : |δ - 1| * Real.exp (π * w.im) ≤ 1) :
    cexp (π * I * cornerShift δ w) = 2 * cexp (π * I * w) + ((δ - 1 : ℝ) : ℂ) := by
  obtain ⟨hs, -⟩ := two_add_mem_slitPlane (norm_cornerShift_arg_le hw)
  have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  rw [cornerShift, mul_add, mul_div_cancel₀ _ hπ, Complex.exp_add, exp_log (slitPlane_ne_zero hs),
    Complex.exp_neg]
  field_simp

/-- Deep in the end the change of variable keeps the strip and does not go up. -/
theorem cornerShift_mem {δ : ℝ} {w : ℂ} (hre : w.re ∈ Icc (0 : ℝ) 1)
    (hw : |δ - 1| * Real.exp (π * w.im) ≤ 1) :
    (cornerShift δ w).re ∈ Icc (0 : ℝ) 1 ∧ (cornerShift δ w).im ≤ w.im := by
  obtain ⟨hs, h1⟩ := two_add_mem_slitPlane (norm_cornerShift_arg_le hw)
  have him := congrArg Complex.im (cexp_cornerShift hw)
  simp only [add_im, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, ofReal_im] at him
  set a := ((δ - 1 : ℝ) : ℂ) * cexp (-(π * I * w))
  have harg : |arg (2 + a)| ≤ π / 2 := abs_arg_le_pi_div_two_iff.2 (by
    have h := abs_le.1 ((abs_re_le_norm a).trans (norm_cornerShift_arg_le hw))
    simp only [add_re, re_ofNat]
    linarith [h.1])
  have key : cornerShift δ w = w + log (2 + a) / (π * I) := rfl
  clear_value a
  have hr : (cornerShift δ w).re = w.re + arg (2 + a) / π := by
    simp [key, div_re, log_re, log_im, normSq_apply]
    field_simp
  have hi : (cornerShift δ w).im = w.im - Real.log ‖2 + a‖ / π := by
    simp [key, div_im, log_re, log_im, normSq_apply]
    field_simp
    exact rfl
  refine ⟨?_, hi ▸ sub_le_self _ (div_nonneg (Real.log_nonneg h1) Real.pi_pos.le)⟩
  have hnonneg : 0 ≤ (cexp (π * I * cornerShift δ w)).im := by
    rw [him]
    exact mul_nonneg two_pos.le (im_exp_pi_I_mul_nonneg hre)
  rw [im_exp_pi_I_mul] at hnonneg
  have hsin := nonneg_of_mul_nonneg_right hnonneg (Real.exp_pos _)
  obtain ⟨hlo, hhi⟩ : -(1 / 2) ≤ (cornerShift δ w).re ∧ (cornerShift δ w).re ≤ 3 / 2 := by
    have h := abs_le.1 harg
    have e1 : -(1 / 2) ≤ arg (2 + a) / π := by rw [le_div_iff₀ Real.pi_pos]; linarith [h.1]
    have e2 : arg (2 + a) / π ≤ 1 / 2 := by rw [div_le_iff₀ Real.pi_pos]; linarith [h.2]
    constructor <;> linarith [hre.1, hre.2]
  constructor
  · by_contra hc
    exact (Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])).not_ge hsin
  · by_contra hc
    have := Real.sin_pos_of_pos_of_lt_pi
      (show 0 < π * (cornerShift δ w).re - π by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
    rw [Real.sin_sub_pi] at this
    exact this.not_ge (neg_nonpos.2 hsin)

/-- The turned point of a point of the strip moved to a puncture, in the half plane. -/
theorem halfPlanePoint_cornerExp (c : ℝ) {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1)
    (hne : cornerExp c z ≠ 1) :
    halfPlanePoint (I * stripShift (-c) (stripMap z)) =
      (1 + cornerExp c z) / (1 - cornerExp c z) := by
  have hden := exp_pi_I_mul_add_I_ne_zero (w := z - c * I) (by simpa using hz.1)
    (by simpa using hz.2)
  rw [stripShift, ← stripMap_add_mul_I (-c) hz.1 hz.2,
    show z + ((-c : ℝ) : ℂ) * I = z - c * I by push_cast; ring, stripMap]
  change cornerExp c z + I ≠ 0 at hden
  rw [show cexp (π * I * (z - c * I)) = cornerExp c z from rfl]
  generalize cornerExp c z = E at hne hden
  have hne' : 1 - E ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hI : (1 : ℂ) - I ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have e1 : 1 + I * (I * (-I * (E - I) / (E + I))) = (E + 1) * (1 + I) / (E + I) := by
    rw [eq_div_iff hden]
    field_simp
    linear_combination (I ^ 2 - E * I - 1) * I_mul_I
  have e2 : 1 - I * (I * (-I * (E - I) / (E + I))) = (E - 1) * (1 - I) / (E + I) := by
    rw [eq_div_iff hden]
    field_simp
    linear_combination (E * I - I ^ 2 + 1) * I_mul_I
  rw [halfPlanePoint, e1, e2, ← mul_div_assoc, div_div_div_cancel_right₀ hden]
  rw [div_eq_div_iff (mul_ne_zero (sub_ne_zero.2 hne) hI) hne']
  linear_combination (1 - E) * (E + 1) * I_mul_I

/-- Deep in the end the coordinate at a puncture is the exact chart of the changed variable. -/
theorem vertexChart_cornerShift (c : ℝ) {δ : ℝ} {w : ℂ} (hre : w.re ∈ Icc (0 : ℝ) 1)
    (him : w.im < 0) (hw : |δ - 1| * Real.exp (π * w.im) ≤ 1) :
    vertexChart c δ (cornerShift δ w) = stripMap (cornerInv c w) := by
  have hlt : ‖cexp (-(π * I * w))‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    simpa using mul_neg_of_pos_of_neg Real.pi_pos him
  have hne : cexp (-(π * I * w)) ≠ 1 := fun h => by simp [h] at hlt
  have hz := (re_cornerInv (c := c) hre).1
  have hE := cornerExp_cornerInv (c := c) hne
  have hz0 : cornerExp c (cornerInv c w) ≠ 1 := by
    rw [hE]
    simp [Complex.exp_ne_zero]
  refine eq_vertexChart (norm_stripMap_le hz.1 hz.2) (fun e => hz0 ?_) ?_
  · have e' := congrArg stripInv e
    simp only [heightPoint] at e'
    rw [stripInv_stripMap hz, stripInv_stripMap (by simp)] at e'
    rw [cornerExp, e', sub_self, mul_zero, Complex.exp_zero]
  · rw [halfPlanePoint_cornerExp c hz hz0, hE, cexp_cornerShift hw, Complex.exp_neg]
    field_simp
    push_cast
    ring

/-- The moved exponential tends to the unit disc down the end. -/
theorem exists_deep_time (δ : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, t ≤ -R →
      |δ - 1| * Real.exp (π * t) ≤ 1 ∧ Real.exp (2 * π * t) < 1 / 12 := by
  refine ⟨|δ - 1| + 3, by positivity, fun t ht => ⟨?_, ?_⟩⟩
  · have h1 : |δ - 1| ≤ Real.exp (|δ - 1|) := (le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp |δ - 1|)
    calc |δ - 1| * Real.exp (π * t) ≤ Real.exp (|δ - 1|) * Real.exp (π * t) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ 1 := by
          rw [← Real.exp_add, Real.exp_le_one_iff]
          nlinarith [Real.pi_gt_three, abs_nonneg (δ - 1)]
  · have h3 : Real.exp (2 * π * t) * Real.exp (-(2 * π * t)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h4 := Real.add_one_le_exp (-(2 * π * t))
    have h5 : 18 ≤ -(2 * π * t) := by nlinarith [Real.pi_gt_three, abs_nonneg (δ - 1)]
    nlinarith [Real.pi_gt_three, abs_nonneg (δ - 1), Real.exp_pos (2 * π * t)]

section End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- A map that converges exponentially in the exact chart of a middle vertex converges
exponentially, with its differential, in the coordinate of the strip at the puncture. -/
theorem exists_corner_end_bound {f : ℂ → X} {e : X → W}
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) {c δ τ : ℝ} {y : X}
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (vertexForm c δ f)
      (endDomain τ ∩ Icc (0 : ℝ) 1 ×ˢ univ))
    (hy : ConvergesExponentially 𝓘(ℝ, E) (fun p => vertexForm c δ f (p.1, -p.2)) y) :
    ∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ p ∈ strip, R₀ ≤ (-1) * p.2 →
      ContinuousWithinAt (fun q => cornerForm 1 f (holoMap (cornerInv c) q)) strip p ∧
      DifferentiableWithinAt ℝ (e ∘ fun q => cornerForm 1 f (holoMap (cornerInv c) q)) strip p ∧
      dist (e (cornerForm 1 f (holoMap (cornerInv c) p))) (e y) ≤
        C₀ * Real.exp (-η * ((-1) * p.2)) ∧
      ‖fderivWithin ℝ (e ∘ fun q => cornerForm 1 f (holoMap (cornerInv c) q)) strip p‖ ≤
        C₀ * Real.exp (-η * ((-1) * p.2)) := by
  obtain ⟨η, hη, C, R, hC, -, hb⟩ := exists_end_bound_neg he hy
  obtain ⟨R₁, hR₁, hdeep⟩ := exists_deep_time δ
  set R₀ := max (max R R₁) (max τ 0) + 1 with hR₀
  have hbig : R < R₀ ∧ R₁ < R₀ ∧ τ < R₀ := by
    have := le_max_left (max R R₁) (max τ 0)
    have := le_max_right (max R R₁) (max τ 0)
    have := le_max_left R R₁
    have := le_max_right R R₁
    have := le_max_left τ 0
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  set O : Set (ℝ × ℝ) := strip ∩ {q | q.2 < -(R₀ - 1 / 2)}
  refine ⟨η, hη, 4 * C, R₀, fun p hp hpR => ?_⟩
  have hpO : p ∈ O := ⟨hp, show p.2 < -(R₀ - 1 / 2) by linarith⟩
  have hnh : O ∈ 𝓝[strip] p :=
    mem_nhdsWithin.2 ⟨_, isOpen_lt continuous_snd continuous_const, hpO.2,
      fun q hq => ⟨hq.2, hq.1⟩⟩
  set φ := holoMap (cornerShift δ) with hφ
  have hO : ∀ q ∈ O, (|δ - 1| * Real.exp (π * (Complex.equivRealProdCLM.symm q).im) ≤ 1) ∧
      (φ q ∈ endDomain τ ∩ Icc (0 : ℝ) 1 ×ˢ univ) ∧ (φ q).2 ≤ q.2 ∧
      cornerForm 1 f (holoMap (cornerInv c) q) = vertexForm c δ f (φ q) := by
    intro q hq
    have hq2 : q.2 < -(R₀ - 1 / 2) := hq.2
    have hmax : R₁ + 1 ≤ R₀ ∧ τ + 1 ≤ R₀ := by
      have := le_max_left (max R R₁) (max τ 0)
      have := le_max_right (max R R₁) (max τ 0)
      have := le_max_right R R₁
      have := le_max_left τ 0
      constructor <;> linarith
    have hre : (Complex.equivRealProdCLM.symm q).re ∈ Icc (0 : ℝ) 1 := by
      simpa [Complex.equivRealProdCLM_symm_apply] using hq.1.1
    have him : (Complex.equivRealProdCLM.symm q).im = q.2 := by
      simp [Complex.equivRealProdCLM_symm_apply]
    have hd := (hdeep q.2 (by linarith)).1
    rw [← him] at hd
    obtain ⟨hm1, hm2⟩ := cornerShift_mem hre hd
    refine ⟨hd, ⟨show (φ q).2 < -τ from ?_, ⟨hm1, mem_univ _⟩⟩, hm2.trans_eq him, ?_⟩
    · show (cornerShift δ _).im < -τ
      linarith
    · have hv := vertexChart_cornerShift c hre (by linarith) hd
      show f (discChart 1 _) = f (vertexChart c δ _)
      simp only [discChart, one_mul, hφ, holoMap, Complex.equivRealProdCLM_apply,
        re_add_im, hv]
  obtain ⟨hd, ⟨hφD, hφS⟩, hφle, -⟩ := hO p hpO
  obtain ⟨k, hk, hk2⟩ := exists_hasDerivAt_cornerShift hd
  have hF : HasFDerivAt φ (planeMul k) p := hasFDerivAt_holoMap hk
  have hD : endDomain τ ∩ Icc (0 : ℝ) 1 ×ˢ univ ∈ 𝓝[strip] φ p :=
    mem_nhdsWithin.2 ⟨_, isOpen_endDomain τ, hφD, subset_rfl⟩
  have hmaps : MapsTo φ O (endDomain τ ∩ Icc (0 : ℝ) 1 ×ˢ univ) := fun q hq => (hO q hq).2.1
  have hG : DifferentiableWithinAt ℝ (e ∘ vertexForm c δ f) strip (φ p) :=
    ((contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn hsm)).differentiableOn (by simp) _
      ⟨hφD, hφS⟩).mono_of_mem_nhdsWithin hD
  have hcomp : HasFDerivWithinAt (e ∘ fun q => cornerForm 1 f (holoMap (cornerInv c) q))
      ((fderivWithin ℝ (e ∘ vertexForm c δ f) strip (φ p)).comp (planeMul k)) strip p := by
    refine (((hG.hasFDerivWithinAt.comp p hF.hasFDerivWithinAt
      fun q hq => (hmaps hq).2).congr (fun q hq => ?_) ?_).mono_of_mem_nhdsWithin hnh)
    · simp only [Function.comp_apply, (hO q hq).2.2.2]
    · simp only [Function.comp_apply, (hO p hpO).2.2.2]
  have hφR : φ p ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R) :=
    ⟨hφS.1, show (φ p).2 ≤ -R by linarith [hφle]⟩
  obtain ⟨hb0, hb1⟩ := hb _ hφR
  have hexp : Real.exp (η * (φ p).2) ≤ Real.exp (-η * ((-1) * p.2)) := by
    refine Real.exp_le_exp.2 ?_
    nlinarith
  refine ⟨?_, hcomp.differentiableWithinAt, ?_, ?_⟩
  · refine ((((hsm.continuousOn _ ⟨hφD, hφS⟩).comp hF.continuousAt.continuousWithinAt
      hmaps).congr (fun q hq => ?_) ?_).mono_of_mem_nhdsWithin hnh)
    · exact (hO q hq).2.2.2
    · exact (hO p hpO).2.2.2
  · rw [(hO p hpO).2.2.2]
    exact hb0.trans ((mul_le_mul_of_nonneg_left hexp hC).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le))
  · rw [hcomp.fderivWithin (TR.uniqueDiffOn_strip p hp)]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖fderivWithin ℝ (e ∘ vertexForm c δ f) strip (φ p)‖ * ‖planeMul k‖
        ≤ C * Real.exp (-η * ((-1) * p.2)) * 4 :=
          mul_le_mul (hb1.trans (mul_le_mul_of_nonneg_left hexp hC))
            ((Punctured.norm_planeMul_le k).trans (by linarith)) (norm_nonneg _) (by positivity)
      _ = 4 * C * Real.exp (-η * ((-1) * p.2)) := by ring

end End

namespace IsRectangleChart

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Ta Tb Tc Td : Set X} {h : ℝ} {x y z v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R)

include H

/-- High in the strip the inverse chart depends only on the abscissa. -/
theorem inverse_static_pos {q : (ℝ × ℝ) × X} {t : ℝ} (hq : q ∈ W) (hR : R < q.1.2) (ht : R < t) :
    ((q.1.1, t), q.2) ∈ W ∧ Ψ ((q.1.1, t), q.2) = Ψ q := by
  obtain ⟨hV, hΦ⟩ := H.right_inv q hq
  obtain ⟨hV', hΦ'⟩ := H.static_pos (q.1, Ψ q) t hV hR ht
  have := H.left_inv _ hV'
  rwa [← hΦ', hΦ] at this

/-- Low in the strip the inverse chart depends only on the abscissa. -/
theorem inverse_static_neg {q : (ℝ × ℝ) × X} {t : ℝ} (hq : q ∈ W) (hR : q.1.2 < -R)
    (ht : t < -R) : ((q.1.1, t), q.2) ∈ W ∧ Ψ ((q.1.1, t), q.2) = Ψ q := by
  obtain ⟨hV, hΦ⟩ := H.right_inv q hq
  obtain ⟨hV', hΦ'⟩ := H.static_neg (q.1, Ψ q) t hV hR ht
  have := H.left_inv _ hV'
  rwa [← hΦ', hΦ] at this

/-- Deep at a puncture the inverse chart depends only on the abscissa of the coordinate there. -/
theorem inverse_static_puncture {c : ℝ} (hc : c ∈ ({0, h} : Finset ℝ)) {q : (ℝ × ℝ) × X}
    {a : ℝ × ℝ} (hq : q ∈ W) (hqS : q.1 ∈ rectangleStrip h) (ha : a ∈ rectangleStrip h)
    (hR : (holoMap (cornerMap c) q.1).2 < -R) (hRa : (holoMap (cornerMap c) a).2 < -R)
    (heq : (holoMap (cornerMap c) q.1).1 = (holoMap (cornerMap c) a).1) :
    (a, q.2) ∈ W ∧ Ψ (a, q.2) = Ψ q := by
  obtain ⟨hV, hΦ⟩ := H.right_inv q hq
  obtain ⟨hV', hΦ'⟩ := H.static_puncture c hc (q.1, Ψ q) a hV hqS ha hR hRa heq
  have := H.left_inv _ hV'
  rwa [← hΦ', hΦ] at this

omit H

/-- The strip without the punctures is carried into the disc without the vertices. -/
theorem _root_.FloerAnalysis.stripMap_mem_of_mem_rectangleStrip {p : ℝ × ℝ}
    (hp : p ∈ rectangleStrip h) :
    stripMap (p.1 + p.2 * I) ∈ closedBall (0 : ℂ) 1 \ rectangleCorners h := by
  refine ⟨StripDisc.stripMap_mem_closedBall (by rw [re_coord]; exact hp.1.1),
    stripMap_notMem_rectangleCorners hp.1.1 fun h0 => ⟨fun h1 => hp.2 ?_, fun h1 => hp.2 ?_⟩⟩
  · exact Or.inl (Prod.ext h0 h1)
  · exact Or.inr (mem_singleton_iff.2 (Prod.ext h0 h1))

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {T₀ T₁ : Set X} {e : X → E}
  {J : ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
  {u : C(closedBall (0 : ℂ) 1, X)}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The form of a rectangle in the strip is smooth off the punctures. -/
theorem _root_.FloerAnalysis.IsHolomorphicRectangle.contMDiffOn_stripForm
    (hf : IsHolomorphicRectangle Ta Tb Tc Td h J (diskExtension u)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm u) (rectangleStrip h) := by
  rw [stripForm_eq_cornerForm]
  refine hf.smooth.comp
    (fun q hq => (contDiffAt_discChart_coord hq.1.1).contMDiffAt.contMDiffWithinAt) fun q hq => ?_
  simpa [discChart] using stripMap_mem_of_mem_rectangleStrip hq

include H in
/-- **A map in the tube of a chart family is read with exponential decay.**  A smooth map of the
strip without the punctures with the boundary values of a rectangle that converges exponentially,
with its differential, in the coordinates of the four ends is read with exponential decay. -/
theorem exists_decay_of_form (T : IsStripTarget (E := Fin d → ℂ) T₀ T₁ e)
    (hC : IsSpaced ({0, h} : Finset ℝ)) {g : ℝ × ℝ → X}
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ g (rectangleStrip h))
    (hTa : ∀ t : ℝ, g (1, t) ∈ Ta) (hTb : ∀ t : ℝ, t < 0 → g (0, t) ∈ Tb)
    (hTc : ∀ t : ℝ, 0 < t → t < h → g (0, t) ∈ Tc) (hTd : ∀ t : ℝ, h < t → g (0, t) ∈ Td)
    (hx : ∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ p ∈ strip, p.2 ≤ -R₀ →
      dist (e (g p)) (e x) ≤ C₀ * Real.exp (η * p.2) ∧
      ‖fderivWithin ℝ (e ∘ g) strip p‖ ≤ C₀ * Real.exp (η * p.2))
    (hv : ∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ p ∈ strip, R₀ ≤ p.2 →
      dist (e (g p)) (e v) ≤ C₀ * Real.exp (-η * p.2) ∧
      ‖fderivWithin ℝ (e ∘ g) strip p‖ ≤ C₀ * Real.exp (-η * p.2))
    (hy : ∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ p ∈ strip, R₀ ≤ (-1) * p.2 →
      ContinuousWithinAt (fun q => g (holoMap (cornerInv 0) q)) strip p ∧
      DifferentiableWithinAt ℝ (e ∘ fun q => g (holoMap (cornerInv 0) q)) strip p ∧
      dist (e (g (holoMap (cornerInv 0) p))) (e y) ≤ C₀ * Real.exp (-η * ((-1) * p.2)) ∧
      ‖fderivWithin ℝ (e ∘ fun q => g (holoMap (cornerInv 0) q)) strip p‖ ≤
        C₀ * Real.exp (-η * ((-1) * p.2)))
    (hz : ∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ p ∈ strip, R₀ ≤ (-1) * p.2 →
      ContinuousWithinAt (fun q => g (holoMap (cornerInv h) q)) strip p ∧
      DifferentiableWithinAt ℝ (e ∘ fun q => g (holoMap (cornerInv h) q)) strip p ∧
      dist (e (g (holoMap (cornerInv h) p))) (e z) ≤ C₀ * Real.exp (-η * ((-1) * p.2)) ∧
      ‖fderivWithin ℝ (e ∘ fun q => g (holoMap (cornerInv h) q)) strip p‖ ≤
        C₀ * Real.exp (-η * ((-1) * p.2)))
    {r : ℝ} (hr : r < ρ)
    (hread : ∀ p ∈ rectangleStrip h, (p, g p) ∈ W ∧ ‖Ψ (p, g p)‖ ≤ r) :
    ∃ K k, 0 ≤ K ∧ 0 < k ∧
      Punctured.HasPuncturedDecay ({0, h} : Finset ℝ) K k (fun p => Ψ (p, g p)) := by
  have hh := H.height_pos
  set f : ℝ × ℝ → Fin d → ℂ := fun p => Ψ (p, g p)
  have hS : rectangleStrip h = Punctured.puncturedStrip ({0, h} : Finset ℝ) := rectangleStrip_eq h
  have hfs : ContDiffOn ℝ 1 f (Punctured.puncturedStrip ({0, h} : Finset ℝ)) := by
    rw [← hS]
    exact (contMDiffOn_iff_contDiffOn.1 (H.contMDiffOn_inverse.comp (contMDiffOn_id.prodMk hsm)
      fun q hq => (hread q hq).1)).of_le (by simp)
  have hedge : ∀ p ∈ Punctured.puncturedStrip ({0, h} : Finset ℝ), p.1 = 0 ∨ p.1 = 1 →
      f p ∈ CR.realSubspace d := by
    rw [← hS]
    rintro ⟨s, t⟩ hp hst
    obtain ⟨hW, hle⟩ := hread _ hp
    have hball : f (s, t) ∈ ball (0 : Fin d → ℂ) ρ := mem_ball_zero_iff.2 (hle.trans_lt hr)
    have hback : Φ ((s, t), f (s, t)) = g (s, t) :=
      (H.right_inv _ hW).2
    rcases hst with h0 | h1
    · have hs0 : s = 0 := h0
      subst hs0
      have hne : t ≠ 0 ∧ t ≠ h := ⟨fun e => hp.2 (Or.inl (by rw [e]; rfl)),
        fun e => hp.2 (Or.inr (mem_singleton_iff.2 (by rw [e])))⟩
      rcases hne.1.lt_or_gt with ht | ht
      · exact (H.edge_lower t ht _ hball).1 (hback ▸ hTb t ht)
      rcases hne.2.lt_or_gt with ht' | ht'
      · exact (H.edge_middle t ht ht' _ hball).1 (hback ▸ hTc t ht ht')
      · exact (H.edge_upper t ht' _ hball).1 (hback ▸ hTd t ht')
    · have hs1 : s = 1 := h1
      subst hs1
      exact (H.edge_one t _ hball).1 (hback ▸ hTa t)
  -- the times
  set T₁' := max R h + 1 with hT₁'
  have hT : R < T₁' ∧ h < T₁' := by
    constructor <;> linarith [le_max_left R h, le_max_right R h]
  obtain ⟨R₂, hR₂, hdeep⟩ := exists_deep_time 1
  set T₂ := max R₂ R + 1 with hT₂
  have hT2 : R₂ < T₂ ∧ R < T₂ := by
    constructor <;> linarith [le_max_left R₂ R, le_max_right R₂ R]
  have hmem : ∀ (s t : ℝ), s ∈ Icc (0 : ℝ) 1 → t ≠ 0 → t ≠ h → (s, t) ∈ rectangleStrip h :=
    fun s t hs h0 h1 => ⟨⟨hs, mem_univ _⟩, by simp [h0, h1]⟩
  have hcont : ∀ p ∈ rectangleStrip h, rectangleStrip h ∈ 𝓝[strip] p := fun p hp => by
    rw [hS] at hp ⊢
    exact Punctured.puncturedStrip_mem_nhdsWithin hp
  have hsmE := contMDiffOn_iff_contDiffOn.1 (T.contMDiff.comp_contMDiffOn hsm)
  have hlocal : ∀ p ∈ rectangleStrip h, ContinuousWithinAt g strip p ∧
      DifferentiableWithinAt ℝ (e ∘ g) strip p := fun p hp =>
    ⟨(hsm.continuousOn p hp).mono_of_mem_nhdsWithin (hcont p hp),
      ((hsmE.differentiableOn (by simp)) p hp).mono_of_mem_nhdsWithin (hcont p hp)⟩
  -- the two ends of the strip
  obtain ⟨η₃, hη₃, C₃, R₃, hb₃⟩ := hv
  obtain ⟨η₀, hη₀, C₀, R₀, hb₀⟩ := hx
  obtain ⟨R₃', K₃, -, hd₃⟩ := T.exists_reading_end_bound H.isOpen_target H.contMDiffOn_inverse
    (τ := fun s => (s, T₁')) (contDiff_id.prodMk contDiff_const) (v := v)
    (fun s hs => by
      have hp := hmem s T₁' hs ((hh.trans_le hT.2.le).ne') (by linarith)
      obtain ⟨h1, h2⟩ := H.left_inv _ (H.zero_mem hp)
      rw [H.zero_pos _ (H.zero_mem hp) hT.1] at h1 h2
      exact ⟨h1, h2⟩)
    (g := g) (f := f) (σ := 1) (δ := η₃) (R₀ := max R₃ T₁') (C₀ := C₃) hη₃
    (fun p hp hpR => by
      rw [one_mul] at hpR
      have hpS := hmem p.1 p.2 hp.1 (by linarith [le_max_right R₃ T₁'])
        ((hT.2.trans_le ((le_max_right R₃ T₁').trans hpR)).ne')
      obtain ⟨k₀, k₁⟩ := hlocal p hpS
      obtain ⟨l₀, l₁⟩ := hb₃ p hp (le_of_max_le_left hpR)
      rw [one_mul]
      exact ⟨k₀, k₁, l₀, l₁⟩)
    fun p hp hpR => by
      rw [one_mul] at hpR
      refine mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const continuous_snd).mem_nhds
          (show max R h < p.2 by linarith [le_max_right R₃ T₁'])))) fun q hq => ?_
      have hq2 : max R h < q.2 := hq.2
      have hqS := hmem q.1 q.2 hq.1.1 ((hh.trans_le ((le_max_right R h).trans hq2.le)).ne')
        (((le_max_right R h).trans_lt hq2).ne')
      exact (H.inverse_static_pos (hread q hqS).1 ((le_max_left R h).trans_lt hq2) hT.1).2.symm
  obtain ⟨R₀', K₀, -, hd₀⟩ := T.exists_reading_end_bound H.isOpen_target H.contMDiffOn_inverse
    (τ := fun s => (s, -T₁')) (contDiff_id.prodMk contDiff_const) (v := x)
    (fun s hs => by
      have hp := hmem s (-T₁') hs ((neg_lt_zero.2 (hh.trans_le hT.2.le)).ne) (by linarith)
      obtain ⟨h1, h2⟩ := H.left_inv _ (H.zero_mem hp)
      rw [H.zero_neg _ (H.zero_mem hp) (neg_lt_neg hT.1)] at h1 h2
      exact ⟨h1, h2⟩)
    (g := g) (f := f) (σ := -1) (δ := η₀) (R₀ := max R₀ T₁') (C₀ := C₀) hη₀
    (fun p hp hpR => by
      have hpS := hmem p.1 p.2 hp.1 (by linarith [le_max_right R₀ T₁'])
        (by linarith [le_max_right R₀ T₁'])
      obtain ⟨k₀, k₁⟩ := hlocal p hpS
      obtain ⟨l₀, l₁⟩ := hb₀ p hp (by linarith [le_max_left R₀ T₁'])
      rw [show -η₀ * ((-1) * p.2) = η₀ * p.2 by ring]
      exact ⟨k₀, k₁, l₀, l₁⟩)
    fun p hp hpR => by
      refine mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_snd continuous_const).mem_nhds
          (show p.2 < -(max R h) by linarith [le_max_right R₀ T₁'])))) fun q hq => ?_
      have hq2 : q.2 < -(max R h) := hq.2
      have hqS := hmem q.1 q.2 hq.1.1
          ((hq2.trans_le (neg_nonpos.2 (hh.le.trans (le_max_right R h)))).ne)
        (by linarith [le_max_right R h])
      exact (H.inverse_static_neg (hread q hqS).1 (hq2.trans_le (neg_le_neg (le_max_left R h)))
        (neg_lt_neg hT.1)).2.symm
  -- the punctures
  have hcorner : ∀ (c : ℝ) (w : X), c ∈ ({0, h} : Finset ℝ) →
      (∀ a ∈ rectangleStrip h, (holoMap (cornerMap c) a).2 < -R → Φ (a, 0) = w) →
      (∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ p ∈ strip, R₀ ≤ (-1) * p.2 →
        ContinuousWithinAt (fun q => g (holoMap (cornerInv c) q)) strip p ∧
        DifferentiableWithinAt ℝ (e ∘ fun q => g (holoMap (cornerInv c) q)) strip p ∧
        dist (e (g (holoMap (cornerInv c) p))) (e w) ≤ C₀ * Real.exp (-η * ((-1) * p.2)) ∧
        ‖fderivWithin ℝ (e ∘ fun q => g (holoMap (cornerInv c) q)) strip p‖ ≤
          C₀ * Real.exp (-η * ((-1) * p.2))) →
      ∃ η > 0, ∃ R' K : ℝ, ∀ p ∈ strip, R' ≤ (-1) * p.2 →
        ‖(fun q => f (holoMap (cornerInv c) q)) p‖ ≤ K * Real.exp (-η * ((-1) * p.2)) ∧
        ‖fderivWithin ℝ (fun q => f (holoMap (cornerInv c) q)) strip p‖ ≤
          K * Real.exp (-η * ((-1) * p.2)) := by
    intro c w hc hzero hw
    obtain ⟨η, hη, C, R', hb⟩ := hw
    have hcor : ∀ q ∈ strip, q.2 ≤ -R₂ → holoMap (cornerInv c) q ∈ rectangleStrip h ∧
        (holoMap (cornerMap c) (holoMap (cornerInv c) q)) = q := by
      intro q hq hqR
      have hd' := (hdeep _ hqR).2
      refine ⟨hS ▸ (Punctured.cornerInv_mem hC hc hq hd').1, ?_⟩
      have hre : (Complex.equivRealProdCLM.symm q).re ∈ Icc (0 : ℝ) 1 := by
        simpa [Complex.equivRealProdCLM_symm_apply] using hq.1
      have hne : cexp (-(π * I * Complex.equivRealProdCLM.symm q)) ≠ 1 := fun e => by
        have e' := congrArg (‖·‖) e
        simp [Complex.norm_exp, Complex.equivRealProdCLM_symm_apply, Real.pi_ne_zero] at e'
        exact hqR.not_gt (neg_lt_iff_pos_add.2 (add_pos_of_nonneg_of_pos e'.ge hR₂))
      simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply,
        (Punctured.cornerMap_cornerInv_closed hre hne).1, ContinuousLinearEquiv.apply_symm_apply]
    obtain ⟨R'', K, -, hd⟩ := T.exists_reading_end_bound H.isOpen_target H.contMDiffOn_inverse
      (τ := fun s => holoMap (cornerInv c) (s, -T₂))
      (contDiff_iff_contDiffAt.2 fun s => ContDiffAt.comp (g := holoMap (cornerInv c))
        (f := fun s : ℝ => (s, -T₂)) s (Punctured.contDiffAt_cornerInv
          (y := (s, -T₂)) (show -T₂ < 0 from neg_lt_zero.2 (hR₂.trans_le hT2.1.le)))
          (contDiffAt_id.prodMk contDiffAt_const)) (v := w)
      (fun s hs => by
        obtain ⟨hp, heq⟩ := hcor (s, -T₂) ⟨hs, mem_univ _⟩ (neg_le_neg hT2.1.le)
        obtain ⟨h1, h2⟩ := H.left_inv _ (H.zero_mem hp)
        rw [hzero _ hp (by rw [heq]; exact neg_lt_neg hT2.2)] at h1 h2
        exact ⟨h1, h2⟩)
      (g := fun q => g (holoMap (cornerInv c) q))
      (f := fun q => f (holoMap (cornerInv c) q)) (σ := -1) (δ := η) (R₀ := max R' T₂)
      (C₀ := C) hη (fun p hp hpR => hb p hp (le_of_max_le_left hpR))
      fun p hp hpR => by
        refine mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_snd continuous_const).mem_nhds
            (show p.2 < -(max R₂ R) by linarith [le_max_right R' T₂])))) fun q hq => ?_
        have hq2 : q.2 < -(max R₂ R) := hq.2
        obtain ⟨hqS, hqe⟩ := hcor q hq.1 (hq2.le.trans (neg_le_neg (le_max_left R₂ R)))
        obtain ⟨hpS, hpe⟩ := hcor (q.1, -T₂) ⟨hq.1.1, mem_univ _⟩
          (show -T₂ ≤ -R₂ from neg_le_neg hT2.1.le)
        have := H.inverse_static_puncture hc (q := (holoMap (cornerInv c) q, g _))
          (a := holoMap (cornerInv c) (q.1, -T₂)) (hread _ hqS).1 hqS hpS
          (by rw [hqe]; exact hq2.trans_le (neg_le_neg (le_max_right R₂ R)))
              (by rw [hpe]; exact neg_lt_neg hT2.2)
          (by rw [hqe, hpe])
        exact this.2.symm
    exact ⟨η, hη, R'', K, hd⟩
  obtain ⟨η₁, hη₁, R₁', K₁, hd₁⟩ := hcorner 0 y (by simp) H.zero_origin hy
  obtain ⟨η₂, hη₂, R₂', K₂, hd₂⟩ := hcorner h z (by simp) H.zero_height hz
  -- one constant
  set k := min (min η₀ η₁) (min η₂ η₃) with hk
  have hkpos : 0 < k := lt_min (lt_min hη₀ hη₁) (lt_min hη₂ hη₃)
  have hk' : k ≤ η₀ ∧ k ≤ η₁ ∧ k ≤ η₂ ∧ k ≤ η₃ :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  set K' := |K₀| + |K₁| + |K₂| + |K₃| with hK'
  set R' := |R₀'| + |R₁'| + |R₂'| + |R₃'| + 1 with hR'
  have hweak : ∀ {η K t a : ℝ}, k ≤ η → |K| ≤ K' → 0 ≤ t → a ≤ K * Real.exp (-η * t) →
      a ≤ K' * Real.exp (-k * t) := fun hle hK ht ha =>
    ha.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
      (mul_le_mul hK (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hle) ht))
          (Real.exp_pos _).le (by positivity)))
  suffices hends : (∀ p ∈ Punctured.puncturedStrip ({0, h} : Finset ℝ), R' ≤ |p.2| →
        ‖f p‖ ≤ K' * Real.exp (-k * |p.2|) ∧
          ‖fderivWithin ℝ f strip p‖ ≤ K' * Real.exp (-k * |p.2|)) ∧
      ∀ c ∈ ({0, h} : Finset ℝ), ∀ p ∈ strip, p.2 ≤ -R' →
        ‖f (holoMap (cornerInv c) p)‖ ≤ K' * Real.exp (k * p.2) ∧
          ‖fderivWithin ℝ (fun q => f (holoMap (cornerInv c) q)) strip p‖ ≤
            K' * Real.exp (k * p.2) by
    obtain ⟨K, hK, hdec⟩ :=
      Punctured.exists_hasPuncturedDecay_of_ends hC hfs hedge hkpos hends.1 hends.2
    exact ⟨K, k, hK, hkpos, hdec⟩
  refine ⟨fun p hp hpR => ?_, fun c hc p hp hpR => ?_⟩
  · have := le_abs_self R₀'
    have := le_abs_self R₃'
    have := abs_nonneg R₁'
    have := abs_nonneg R₂'
    have := abs_nonneg R₀'
    have := abs_nonneg R₃'
    rcases le_or_gt 0 p.2 with ht | ht
    · rw [abs_of_nonneg ht] at hpR ⊢
      obtain ⟨a, b⟩ := hd₃ p hp.1 (by linarith)
      rw [one_mul] at a b
      have hK3 : |K₃| ≤ K' := by
        linarith [abs_nonneg K₀, abs_nonneg K₁, abs_nonneg K₂]
      exact ⟨hweak hk'.2.2.2 hK3 ht a, hweak hk'.2.2.2 hK3 ht b⟩
    · rw [abs_of_neg ht] at hpR ⊢
      obtain ⟨a, b⟩ := hd₀ p hp.1 (by linarith)
      rw [neg_one_mul] at a b
      have hK0 : |K₀| ≤ K' := by
        linarith [abs_nonneg K₃, abs_nonneg K₁, abs_nonneg K₂]
      exact ⟨hweak hk'.1 hK0 (by linarith) a, hweak hk'.1 hK0 (by linarith) b⟩
  · have := le_abs_self R₁'
    have := le_abs_self R₂'
    have := abs_nonneg R₀'
    have := abs_nonneg R₃'
    have := abs_nonneg R₁'
    have := abs_nonneg R₂'
    have := abs_nonneg K₀
    have := abs_nonneg K₁
    have := abs_nonneg K₂
    have := abs_nonneg K₃
    have hneg : 0 ≤ (-1) * p.2 := by linarith
    rw [show k * p.2 = -k * ((-1) * p.2) by ring]
    rcases Finset.mem_insert.1 hc with rfl | hc'
    · obtain ⟨a, b⟩ := hd₁ p hp (by linarith)
      exact ⟨hweak hk'.2.1 (by linarith) hneg a, hweak hk'.2.1 (by linarith) hneg b⟩
    · obtain rfl := Finset.mem_singleton.1 hc'
      obtain ⟨a, b⟩ := hd₂ p hp (by linarith)
      exact ⟨hweak hk'.2.2.1 (by linarith) hneg a, hweak hk'.2.2.1 (by linarith) hneg b⟩

include H in
/-- **The reading decays.**  A rectangle in the tube of a chart family along its strip, converging
exponentially at the four vertices, is read with exponential decay. -/
theorem exists_reading_decay (T : IsStripTarget (E := Fin d → ℂ) T₀ T₁ e)
    (hC : IsSpaced ({0, h} : Finset ℝ))
    (hf : IsHolomorphicRectangle Ta Tb Tc Td h J (diskExtension u)) {δ₀ δ₁ : ℝ}
    (hx : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ)
      (fun p => cornerForm 1 (diskExtension u) (p.1, -p.2)) x)
    (hy : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ)
      (fun p => vertexForm 0 δ₀ (diskExtension u) (p.1, -p.2)) y)
    (hz : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ)
      (fun p => vertexForm h δ₁ (diskExtension u) (p.1, -p.2)) z)
    (hv : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ) (cornerForm 1 (diskExtension u)) v) {r : ℝ}
    (hr : r < ρ)
    (hread : ∀ p ∈ rectangleStrip h,
      (p, stripForm u p) ∈ W ∧ ‖Ψ (p, stripForm u p)‖ ≤ r) :
    ∃ K k, 0 ≤ K ∧ 0 < k ∧
      Punctured.HasPuncturedDecay ({0, h} : Finset ℝ) K k (fun p => Ψ (p, stripForm u p)) := by
  have hh := H.height_pos
  have hgc : stripForm u = cornerForm 1 (diskExtension u) := stripForm_eq_cornerForm u
  obtain ⟨τ₀, -, hτ₀⟩ := exists_vertexTime hh |δ₀|
  obtain ⟨τ₁, -, hτ₁⟩ := exists_vertexTime hh |δ₁|
  obtain ⟨η₀, hη₀, C₀, R₀, -, -, hb₀⟩ := exists_end_bound_neg T.contMDiff hx
  obtain ⟨η₃, hη₃, C₃, R₃, -, -, hb₃⟩ := exists_end_bound T.contMDiff hv
  refine H.exists_decay_of_form T hC hf.contMDiffOn_stripForm
    (fun t => hf.edge_right _ (norm_stripMap_of_re_eq_one (by simp))
      (re_stripMap_pos_of_re_eq_one (by simp)).le)
    (fun t ht => by simpa [stripForm] using hf.edge_lower t ht.le)
    (fun t ht ht' => by simpa [stripForm] using hf.edge_middle t ht.le ht'.le)
    (fun t ht => by simpa [stripForm] using hf.edge_upper t ht.le)
    ⟨η₀, hη₀, C₀, R₀, fun p hp hpR => hgc ▸ hb₀ p ⟨hp.1, hpR⟩⟩
    ⟨η₃, hη₃, C₃, R₃, fun p hp hpR => hgc ▸ hb₃ p ⟨hp.1, hpR⟩⟩ ?_ ?_ hr hread
  · rw [hgc]
    exact exists_corner_end_bound T.contMDiff
      (hf.isStripSolution_vertex_first hh (hτ₀ h le_rfl δ₀ le_rfl)).contMDiffOn hy
  · rw [hgc]
    exact exists_corner_end_bound T.contMDiff
      (hf.isStripSolution_vertex_second hh (hτ₁ h le_rfl δ₁ le_rfl)).contMDiffOn hz

include H in
/-- **A rectangle in the tube of a chart family along its strip is a section of it.** -/
theorem exists_rectangleSection {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤)
    (T : IsStripTarget (E := Fin d → ℂ) T₀ T₁ e) (hC : IsSpaced ({0, h} : Finset ℝ))
    (hf : IsHolomorphicRectangle Ta Tb Tc Td h J (diskExtension u)) {δ₀ δ₁ : ℝ}
    (hx : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ)
      (fun p => cornerForm 1 (diskExtension u) (p.1, -p.2)) x)
    (hy : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ)
      (fun p => vertexForm 0 δ₀ (diskExtension u) (p.1, -p.2)) y)
    (hz : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ)
      (fun p => vertexForm h δ₁ (diskExtension u) (p.1, -p.2)) z)
    (hv : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ) (cornerForm 1 (diskExtension u)) v) {r : ℝ}
    (hr : r < ρ)
    (hread : ∀ q ∈ rectangleStrip h,
      (q, stripForm u q) ∈ W ∧ ‖Ψ (q, stripForm u q)‖ ≤ r) :
    ∃ ξ : Punctured.PuncturedSections d hC p,
      EqOn (Punctured.rep ξ) (fun q => Ψ (q, stripForm u q)) (rectangleStrip h) ∧
        IsRectangleSection h Φ ρ (Punctured.rep ξ) u := by
  obtain ⟨K, k, hK, hk, hdec⟩ := H.exists_reading_decay T hC hf hx hy hz hv hr hread
  obtain ⟨ξ, hξ⟩ := Punctured.exists_section_of_decay (hC := hC) hp' hK hk hdec
  rw [← rectangleStrip_eq] at hξ
  exact ⟨ξ, hξ, ⟨r, hr, fun q hq => (hξ hq).symm ▸ (hread q hq).2⟩, fun q hq => by
    rw [hξ hq]
    exact (H.right_inv _ (hread q hq).1).2.symm⟩

include H in
omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The section of a holomorphic rectangle solves the equation of the strip without the
punctures.** -/
theorem puncturedMap_eq_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] {Q : Type*}
    {P : Q → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {c : Q}
    (hf : IsHolomorphicRectangle Ta Tb Tc Td h (P c) (diskExtension u))
    {hC : IsSpaced ({0, h} : Finset ℝ)} {ξ : Punctured.PuncturedSections d hC p}
    (hξ : IsRectangleSection h Φ ρ (Punctured.rep ξ) u) :
    Punctured.puncturedMap (triangleLead Φ P) (triangleZero Φ P) (c, ξ) = 0 := by
  have hsub : openStrip ⊆ rectangleStrip h :=
    (rectangleStrip_eq h).symm ▸ Punctured.openStrip_subset_puncturedStrip
  have hsm := hf.contMDiffOn_stripForm.mono hsub
  have hξs : ContDiffOn ℝ ∞ (Punctured.rep ξ) openStrip :=
    contMDiffOn_iff_contDiffOn.1 ((H.contMDiffOn_inverse.comp (contMDiffOn_id.prodMk hsm)
      fun q hq => (H.inverse_stripForm hξ (hsub hq)).1).congr
        fun q hq => (H.inverse_stripForm hξ (hsub hq)).2.symm)
  have hball : ball (0 : ℂ) 1 ⊆ closedBall 0 1 \ rectangleCorners h := fun w hw =>
    ⟨ball_subset_closedBall hw, disjoint_left.1 (disjoint_ball_rectangleCorners h) hw⟩
  have hzero : (fun q => TR.jetExpr (triangleLead Φ P)
      (Punctured.scaledZero ({0, h} : Finset ℝ) (triangleZero Φ P))
      q (c, (ξ : Lp (TR.Jet d) p (puncturedMeasure ({0, h} : Finset ℝ))) q))
      =ᵐ[puncturedMeasure ({0, h} : Finset ℝ)] 0 := by
    filter_upwards [Punctured.jet_ae_eq_fderiv ξ (hξs.of_le (by simp)),
      Punctured.ae_mem_interior ({0, h} : Finset ℝ)] with q hq hqi
    have hqo : q ∈ openStrip := Punctured.interior_strip_eq_openStrip ▸ hqi
    have hqV : (q, Punctured.rep ξ q) ∈ V := by
      obtain ⟨r, hr, hle⟩ := hξ.1
      exact H.subset_source
        ⟨hsub hqo, mem_ball_zero_iff.2 ((hle q (hsub hqo)).trans_lt hr)⟩
    have hev : cornerForm 1 (diskExtension u) =ᶠ[𝓝 q] fun q => Φ (q, Punctured.rep ξ q) :=
      mem_of_superset (isOpen_openStrip.mem_nhds hqo) fun w hw =>
        (congrFun (stripForm_eq_cornerForm u).symm w).trans (hξ.2 w (hsub hw))
    have key := mfderiv_cornerForm_equation norm_one hf.sq (hf.smooth.mono hball) hf.holomorphic
      hqo.1
    rw [hev.mfderiv_eq, hev.eq_of_nhds] at key
    have hchart := (GLUB.equation_iff_chart_equation
      (J := fun _ : ℝ => P c (discChart 1 (q.1 + q.2 * Complex.I)))
      ((H.contMDiffOn.contMDiffAt (H.isOpen_source.mem_nhds hqV)).mdifferentiableAt (by simp))
      ((hξs.contDiffAt (isOpen_openStrip.mem_nhds hqo)).differentiableAt (by simp))
      (H.isInvertible _ hqV)).1 key
    simp only [discChart, one_mul] at hchart
    simp only [TR.jetExpr, hq, Punctured.scaledZero, Pi.zero_apply, triangleLead, triangleZero,
      trianglePoint, map_smul, ← smul_add]
    rw [hchart, smul_zero]
  unfold Punctured.puncturedMap
  rw [dif_pos ((memLp_congr_ae hzero).2 MemLp.zero)]
  exact Lp.ext ((MemLp.coeFn_toLp _).trans (hzero.trans (Lp.coeFn_zero _ _ _).symm))

end IsRectangleChart

end FloerAnalysis
