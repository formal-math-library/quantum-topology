/-
Ends of rectangles of families with moved coordinates.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleReading
import Canon.Lemmas.FloerAnalysis.TRI.RectangleRegularity
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedFamily

/-!
# The ends of rectangles of families with moved coordinates

At `±i` such a family is the path of the vertex in the strip coordinate moved by a translation of
the half plane.  The change of variable `endTranslate σ`, with `e^{iπ w'} = e^{iπ w} + σ`, leads to
that coordinate and tends to the identity down the end.  So in the coordinates of the strip, and
in those at the two punctures, holomorphic rectangles of such families tend exponentially to
their four vertices with their differentials.

## Main definitions

* `FloerAnalysis.endTranslate`, `FloerAnalysis.endForm`: the moved coordinate at an end.

## Main results

* `FloerAnalysis.MultiAnalyticData.rectangle_moved_bounds`: the bounds at the four ends.
-/

open Complex Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

/-! ### The change of variable -/

/-- The change from the coordinate of the strip at its lower end to that moved by `σ` in the half
plane. -/
def endTranslate (σ : ℝ) (w : ℂ) : ℂ :=
  cornerShift (2 * σ + 1) w + (Real.log 2 / π : ℝ) * I

/-- It is defined where the moved exponential is nearly that of the point. -/
def IsEndDeep (σ : ℝ) (w : ℂ) : Prop :=
  |2 * σ + 1 - 1| * Real.exp (π * w.im) ≤ 1

variable {σ : ℝ} {w : ℂ}

/-- The defining equation. -/
theorem cexp_endTranslate (hw : IsEndDeep σ w) :
    cexp (π * I * endTranslate σ w) = cexp (π * I * w) + σ := by
  have e : cexp (π * I * ((Real.log 2 / π : ℝ) * I)) = (1 / 2 : ℂ) := by
    rw [show (π : ℂ) * I * ((Real.log 2 / π : ℝ) * I) = ((-Real.log 2 : ℝ) : ℂ) by
      push_cast
      field_simp
      linear_combination (Real.log 2 : ℂ) * I_sq, ← ofReal_exp, Real.exp_neg,
      Real.exp_log two_pos]
    simp
  rw [endTranslate, mul_add, Complex.exp_add, cexp_cornerShift hw, e]
  push_cast
  ring

/-- It keeps the strip and goes up at most by a constant. -/
theorem endTranslate_mem (hre : w.re ∈ Icc (0 : ℝ) 1) (hw : IsEndDeep σ w) :
    (endTranslate σ w).re ∈ Icc (0 : ℝ) 1 ∧ (endTranslate σ w).im ≤ w.im + 1 := by
  obtain ⟨h1, h2⟩ := cornerShift_mem hre hw
  have h3 : Real.log 2 / π ≤ 1 := (div_le_one Real.pi_pos).2 (by
    linarith [Real.log_le_sub_one_of_pos two_pos, Real.pi_gt_three])
  simp only [endTranslate, add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, mul_im]
  exact ⟨h1, by linarith⟩

/-- On the lines `s = 0` and `s = 1` it keeps the abscissa. -/
theorem re_endTranslate_eq (hw : IsEndDeep σ w) (hre : w.re = 0 ∨ w.re = 1) :
    (endTranslate σ w).re = w.re := by
  obtain ⟨hs, -⟩ := two_add_mem_slitPlane (norm_cornerShift_arg_le hw)
  set a := ((2 * σ + 1 - 1 : ℝ) : ℂ) * cexp (-(π * I * w))
  have ha : a.im = 0 := by
    have : Real.sin (-(π * w.re)) = 0 := by rcases hre with e | e <;> simp [e]
    simp [a, Complex.exp_im, this]
  have harg : arg (2 + a) = 0 := by
    refine arg_eq_zero_iff.2 ⟨?_, by simp [ha]⟩
    rcases hs with h | h
    · exact h.le
    · exact absurd (by simp [ha]) h
  have key : endTranslate σ w = w + log (2 + a) / (π * I) + (Real.log 2 / π : ℝ) * I := rfl
  clear_value a
  simp [key, div_re, log_re, log_im, harg]

/-- It is smooth where it is defined. -/
theorem contDiffAt_endTranslate (hw : IsEndDeep σ w) : ContDiffAt ℂ ∞ (endTranslate σ) w := by
  obtain ⟨hs, -⟩ := two_add_mem_slitPlane (norm_cornerShift_arg_le hw)
  exact (contDiffAt_id.add (((Complex.contDiffAt_log hs).comp w
    (contDiffAt_const.add (contDiffAt_const.mul
      (contDiffAt_const.mul contDiffAt_id).neg.cexp))).div_const _)).add contDiffAt_const

/-- It is holomorphic there, of derivative bounded by two. -/
theorem exists_hasDerivAt_endTranslate (hw : IsEndDeep σ w) :
    ∃ k : ℂ, HasDerivAt (endTranslate σ) k w ∧ ‖k‖ ≤ 2 := by
  obtain ⟨k, hk, hk2⟩ := exists_hasDerivAt_cornerShift hw
  exact ⟨k, hk.add_const _, hk2⟩

/-- Low enough in the strip it is defined for a translation and its opposite. -/
theorem exists_endTranslate_time (σ : ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∀ w : ℂ, w.im ≤ -T → IsEndDeep σ w ∧ IsEndDeep (-σ) w := by
  obtain ⟨R₁, hR₁, h₁⟩ := exists_deep_time (2 * σ + 1)
  obtain ⟨R₂, hR₂, h₂⟩ := exists_deep_time (2 * -σ + 1)
  exact ⟨R₁ + R₂, by positivity, fun w hw => ⟨(h₁ _ (by linarith)).1, (h₂ _ (by linarith)).1⟩⟩

/-- The map `f` of the disc in the moved coordinate at the lower end of the strip turned by `r`. -/
def endForm {X : Type*} (r : ℂ) (σ : ℝ) (f : ℂ → X) (p : ℝ × ℝ) : X :=
  f (discChart r (endTranslate (-σ) (p.1 + p.2 * I)))

/-- The two coordinates agree. -/
theorem discChart_endTranslate (r : ℂ) (hw : IsEndDeep σ w)
    (hw' : IsEndDeep (-σ) (endTranslate σ w)) :
    discChart r (endTranslate (-σ) (endTranslate σ w)) = discChart r w := by
  simp only [discChart, stripMap, cexp_endTranslate hw', cexp_endTranslate hw, ofReal_neg,
    add_neg_cancel_right]

/-- Turned half around, the chart of the strip is that of the reflected point. -/
theorem discChart_neg_one (v : ℂ) : discChart (-1) v = discChart 1 (1 - v) := by
  have hne : cexp (π * I * v) ≠ 0 := Complex.exp_ne_zero _
  have e : cexp (π * I * (1 - v)) = -1 / cexp (π * I * v) := by
    rw [mul_sub, mul_one, Complex.exp_sub, exp_pi_mul_I]
  simp only [discChart, stripMap, e, one_mul, neg_one_mul]
  generalize cexp (π * I * v) = q at hne ⊢
  rcases eq_or_ne (q + I) 0 with h | h
  · have hq : q = -I := eq_neg_of_add_eq_zero_left h
    subst hq
    simp
  have h' : -1 / q + I = I * (q + I) / q := by
    field_simp
    linear_combination -I_sq
  have h'' : -1 / q - I = -(I * (q - I)) / q := by
    field_simp
    linear_combination -I_sq
  rw [h', h'', mul_div_assoc, mul_div_assoc, div_div_div_cancel_right₀ hne, neg_div,
    mul_div_mul_left _ _ I_ne_zero]
  ring

/-! ### Transfer of bounds -/

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- A map that converges exponentially in a coordinate `φ` of an end `ς t → +∞`, which differs
from the coordinate of the strip by a bounded translation and has bounded derivative, converges
exponentially with its differential in the coordinate of the strip. -/
theorem exists_bound_of_shift {G g : ℝ × ℝ → X} {e : X → W}
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) {τ R₁ ς : ℝ} {y : X}
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ G (endDomain τ ∩ Icc (0 : ℝ) 1 ×ˢ univ))
    (hy : ConvergesExponentially 𝓘(ℝ, E) (fun p => G (p.1, -p.2)) y) {φ : ℂ → ℂ}
    (hφ : ∀ q ∈ strip, R₁ ≤ ς * q.2 →
      (φ (q.1 + q.2 * I)).re ∈ Icc (0 : ℝ) 1 ∧ (φ (q.1 + q.2 * I)).im ≤ -(ς * q.2) + 1 ∧
        (∃ k : ℂ, HasDerivAt φ k (q.1 + q.2 * I) ∧ ‖k‖ ≤ 2) ∧
        g q = G (holoMap φ q)) :
    ∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ p ∈ strip, R₀ ≤ ς * p.2 →
      dist (e (g p)) (e y) ≤ C₀ * Real.exp (-η * (ς * p.2)) ∧
        ‖fderivWithin ℝ (e ∘ g) strip p‖ ≤ C₀ * Real.exp (-η * (ς * p.2)) := by
  obtain ⟨η, hη, C, R, hC, -, hb⟩ := exists_end_bound_neg he hy
  set R₀ := max (max R R₁) τ + 2 with hR₀
  have hbig : R + 2 ≤ R₀ ∧ R₁ + 2 ≤ R₀ ∧ τ + 2 ≤ R₀ := by
    refine ⟨?_, ?_, ?_⟩ <;>
      linarith [le_max_left (max R R₁) τ, le_max_right (max R R₁) τ, le_max_left R R₁,
        le_max_right R R₁]
  refine ⟨η, hη, 4 * C * Real.exp η, R₀, fun p hp hpR => ?_⟩
  set O : Set (ℝ × ℝ) := strip ∩ {q | R₀ - 1 / 2 < ς * q.2}
  have hpO : p ∈ O := ⟨hp, show R₀ - 1 / 2 < ς * p.2 by linarith⟩
  have hnh : O ∈ 𝓝[strip] p := mem_nhdsWithin.2 ⟨_,
    isOpen_lt continuous_const (continuous_const.mul continuous_snd), hpO.2,
    fun q hq => ⟨hq.2, hq.1⟩⟩
  have hO : ∀ q ∈ O, holoMap φ q ∈ endDomain τ ∩ Icc (0 : ℝ) 1 ×ˢ univ ∧
      (holoMap φ q).2 ≤ -(ς * q.2) + 1 ∧ g q = G (holoMap φ q) := by
    intro q hq
    have hq2 : R₀ - 1 / 2 < ς * q.2 := hq.2
    obtain ⟨h1, h2, -, h4⟩ := hφ q hq.1 (by linarith)
    have hz : Complex.equivRealProdCLM.symm q = q.1 + q.2 * I := by
      simp [Complex.equivRealProdCLM_symm_apply]
    have hi : (holoMap φ q).2 = (φ (q.1 + q.2 * I)).im := by
      simp [holoMap, hz, Complex.equivRealProdCLM_apply]
    refine ⟨⟨show (holoMap φ q).2 < -τ by rw [hi]; linarith,
      ⟨by simpa [holoMap, hz, Complex.equivRealProdCLM_apply] using h1, mem_univ _⟩⟩, hi ▸ h2,
      h4⟩
  obtain ⟨⟨hD₀, hS₀⟩, hle, hval⟩ := hO p hpO
  obtain ⟨-, -, ⟨k, hk, hk2⟩, -⟩ := hφ p hp (by linarith)
  have hF : HasFDerivAt (holoMap φ) (planeMul k) p :=
    hasFDerivAt_holoMap (by simpa [Complex.equivRealProdCLM_symm_apply] using hk)
  have hG : DifferentiableWithinAt ℝ (e ∘ G) strip (holoMap φ p) :=
    ((contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn hsm)).differentiableOn (by simp) _
      ⟨hD₀, hS₀⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨_, isOpen_endDomain τ, hD₀, subset_rfl⟩)
  have hcomp : HasFDerivWithinAt (e ∘ g)
      ((fderivWithin ℝ (e ∘ G) strip (holoMap φ p)).comp (planeMul k)) strip p := by
    refine ((hG.hasFDerivWithinAt.comp p hF.hasFDerivWithinAt
      fun q hq => ((hO q hq).1).2).congr (fun q hq => ?_) ?_).mono_of_mem_nhdsWithin hnh
    · simp only [Function.comp_apply, (hO q hq).2.2]
    · simp only [Function.comp_apply, hval]
  obtain ⟨hb0, hb1⟩ := hb (holoMap φ p) ⟨hS₀.1, show (holoMap φ p).2 ≤ -R by linarith⟩
  have hexp : Real.exp (η * (holoMap φ p).2) ≤ Real.exp η * Real.exp (-η * (ς * p.2)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  refine ⟨?_, ?_⟩
  · rw [hval]
    refine hb0.trans ((mul_le_mul_of_nonneg_left hexp hC).trans ?_)
    have : 0 ≤ C * (Real.exp η * Real.exp (-η * (ς * p.2))) := by positivity
    linarith
  · rw [hcomp.fderivWithin (TR.uniqueDiffOn_strip p hp)]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖fderivWithin ℝ (e ∘ G) strip (holoMap φ p)‖ * ‖planeMul k‖
        ≤ C * (Real.exp η * Real.exp (-η * (ς * p.2))) * 4 :=
          mul_le_mul (hb1.trans (mul_le_mul_of_nonneg_left hexp hC))
            ((Punctured.norm_planeMul_le k).trans (by linarith)) (norm_nonneg _) (by positivity)
      _ = _ := by ring

end Transfer

namespace IsHolomorphicRectangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {Ta Tb Tc Td : Set X} {h τ : ℝ}
  {J : ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {f : ℂ → X}

/-- Deep at `-i` a rectangle solves the equation of the strip in a moved coordinate. -/
theorem isStripSolution_endForm_bottom (hf : IsHolomorphicRectangle Ta Tb Tc Td h J f)
    (hτ : ∀ w : ℂ, w.im < -τ → IsEndDeep (-σ) w ∧ w.im < -1) :
    IsStripSolution Tb Ta (fun p => J (discChart 1 (endTranslate (-σ) (p.1 + p.2 * I))))
      (endDomain τ) (endForm 1 σ f) := by
  have hmem : ∀ p ∈ endDomain τ ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      IsEndDeep (-σ) (p.1 + p.2 * I) ∧ (endTranslate (-σ) (p.1 + p.2 * I)).re ∈ Icc (0 : ℝ) 1 ∧
        (endTranslate (-σ) (p.1 + p.2 * I)).im < 0 := by
    intro p hp
    obtain ⟨h1, h2⟩ := hτ (p.1 + p.2 * I) (by rw [im_coord]; exact hp.1)
    obtain ⟨h3, h4⟩ := endTranslate_mem (by rw [re_coord]; exact hp.2.1) h1
    exact ⟨h1, h3, by linarith⟩
  refine isStripSolution_comp_chart (κ := fun w => discChart 1 (endTranslate (-σ) w))
    (disjoint_ball_rectangleCorners h) hf.sq hf.smooth hf.holomorphic (isOpen_endDomain τ)
    (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) (fun t ht => ?_) fun t ht => ?_
  · obtain ⟨h1, h2, -⟩ := hmem p hp
    exact ((contDiffAt_const.mul ((StripDisc.contDiffAt_stripMap
      (exp_pi_I_mul_add_I_ne_zero h2.1 h2.2)).comp p
        (((contDiffAt_endTranslate h1).restrict_scalars ℝ).comp p
          ((ofRealCLM.contDiff.comp contDiff_fst).add
            ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).contDiffAt)))
      |>.contDiffWithinAt)
  · obtain ⟨-, h2, h3⟩ := hmem p hp
    refine ⟨mem_closedBall_zero_iff.2 (norm_discChart_le norm_one h2), ?_⟩
    have e := stripMap_notMem_rectangleCorners (h := h)
      (p := ((endTranslate (-σ) (p.1 + p.2 * I)).re, (endTranslate (-σ) (p.1 + p.2 * I)).im)) h2
      fun _ => ⟨h3.ne, (h3.trans_le hf.height_nonneg).ne⟩
    simpa [discChart, re_add_im] using e
  · obtain ⟨h1, h2, -⟩ := hmem p ⟨hp.1, Ioo_subset_Icc_self hp.2.1, mem_univ _⟩
    obtain ⟨k, hk, -⟩ := exists_hasDerivAt_endTranslate h1
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_discChart (r := 1) norm_one h2
    refine ⟨mem_ball_zero_iff.2 (norm_discChart_lt norm_one ?_),
      (hc.comp _ hk).differentiableAt⟩
    have hpos : 0 < (cexp (π * I * endTranslate (-σ) (p.1 + p.2 * I))).im := by
      rw [cexp_endTranslate h1, add_im, ofReal_im, add_zero, im_exp_pi_I_mul, re_coord]
      exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hp.2.1.1)
        (mul_lt_of_lt_one_right Real.pi_pos hp.2.1.2))
    rw [im_exp_pi_I_mul] at hpos
    have hsin := (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 hpos
    refine ⟨h2.1.lt_of_ne fun e => ?_, h2.2.lt_of_ne fun e => ?_⟩
    · rw [← e, mul_zero, Real.sin_zero] at hsin
      exact lt_irrefl _ hsin
    · rw [e, mul_one, Real.sin_pi] at hsin
      exact lt_irrefl _ hsin
  · obtain ⟨h1, -, h3⟩ := hmem (0, t) ⟨ht, by simp⟩
    have e : endTranslate (-σ) ((0 : ℝ) + t * I) = (endTranslate (-σ) ((0 : ℝ) + t * I)).im * I :=
      Complex.ext (by rw [re_endTranslate_eq h1 (by simp)]; simp) (by simp)
    show f (discChart 1 (endTranslate (-σ) _)) ∈ Tb
    rw [discChart, one_mul, e]
    exact hf.edge_lower _ h3.le
  · obtain ⟨h1, h2, -⟩ := hmem (1, t) ⟨ht, by simp⟩
    have e : (endTranslate (-σ) ((1 : ℝ) + t * I)).re = 1 := by
      rw [re_endTranslate_eq h1 (by simp)]; simp
    show f (discChart 1 (endTranslate (-σ) _)) ∈ Ta
    rw [discChart, one_mul]
    exact hf.edge_right _ (norm_stripMap_of_re_eq_one e) (re_stripMap_pos_of_re_eq_one e).le

/-- Deep at `i` it does so in a moved coordinate of the strip turned half around. -/
theorem isStripSolution_endForm_top (hf : IsHolomorphicRectangle Ta Tb Tc Td h J f)
    (hτ : ∀ w : ℂ, w.im < -τ → IsEndDeep (-σ) w ∧ w.im < -(h + 1)) :
    IsStripSolution Ta Td (fun p => J (discChart (-1) (endTranslate (-σ) (p.1 + p.2 * I))))
      (endDomain τ) (endForm (-1) σ f) := by
  have hmem : ∀ p ∈ endDomain τ ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      IsEndDeep (-σ) (p.1 + p.2 * I) ∧ (endTranslate (-σ) (p.1 + p.2 * I)).re ∈ Icc (0 : ℝ) 1 ∧
        (endTranslate (-σ) (p.1 + p.2 * I)).im < -h := by
    intro p hp
    obtain ⟨h1, h2⟩ := hτ (p.1 + p.2 * I) (by rw [im_coord]; exact hp.1)
    obtain ⟨h3, h4⟩ := endTranslate_mem (by rw [re_coord]; exact hp.2.1) h1
    exact ⟨h1, h3, by linarith⟩
  have hnorm : ‖(-1 : ℂ)‖ = 1 := by simp
  refine isStripSolution_comp_chart (κ := fun w => discChart (-1) (endTranslate (-σ) w))
    (disjoint_ball_rectangleCorners h) hf.sq hf.smooth hf.holomorphic (isOpen_endDomain τ)
    (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) (fun t ht => ?_) fun t ht => ?_
  · obtain ⟨h1, h2, -⟩ := hmem p hp
    exact ((contDiffAt_const.mul ((StripDisc.contDiffAt_stripMap
      (exp_pi_I_mul_add_I_ne_zero h2.1 h2.2)).comp p
        (((contDiffAt_endTranslate h1).restrict_scalars ℝ).comp p
          ((ofRealCLM.contDiff.comp contDiff_fst).add
            ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).contDiffAt)))
      |>.contDiffWithinAt)
  · obtain ⟨-, h2, h3⟩ := hmem p hp
    refine ⟨mem_closedBall_zero_iff.2 (norm_discChart_le hnorm h2), ?_⟩
    have e := stripMap_notMem_rectangleCorners (h := h)
      (p := (1 - (endTranslate (-σ) (p.1 + p.2 * I)).re, -(endTranslate (-σ) (p.1 + p.2 * I)).im))
      ⟨by linarith [h2.2], by linarith [h2.1]⟩
      fun _ => ⟨by intro e; linarith [hf.height_nonneg], by intro e; linarith⟩
    rw [discChart_neg_one, discChart, one_mul]
    convert e using 3
    exact Complex.ext (by simp) (by simp)
  · obtain ⟨h1, h2, -⟩ := hmem p ⟨hp.1, Ioo_subset_Icc_self hp.2.1, mem_univ _⟩
    obtain ⟨k, hk, -⟩ := exists_hasDerivAt_endTranslate h1
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_discChart (r := -1) hnorm h2
    refine ⟨mem_ball_zero_iff.2 (norm_discChart_lt hnorm ?_), (hc.comp _ hk).differentiableAt⟩
    have hpos : 0 < (cexp (π * I * endTranslate (-σ) (p.1 + p.2 * I))).im := by
      rw [cexp_endTranslate h1, add_im, ofReal_im, add_zero, im_exp_pi_I_mul, re_coord]
      exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hp.2.1.1)
        (mul_lt_of_lt_one_right Real.pi_pos hp.2.1.2))
    rw [im_exp_pi_I_mul] at hpos
    have hsin := (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 hpos
    refine ⟨h2.1.lt_of_ne fun e => ?_, h2.2.lt_of_ne fun e => ?_⟩
    · rw [← e, mul_zero, Real.sin_zero] at hsin
      exact lt_irrefl _ hsin
    · rw [e, mul_one, Real.sin_pi] at hsin
      exact lt_irrefl _ hsin
  · obtain ⟨h1, -, -⟩ := hmem (0, t) ⟨ht, by simp⟩
    have e : (1 - endTranslate (-σ) ((0 : ℝ) + t * I)).re = 1 := by
      rw [sub_re, re_endTranslate_eq h1 (by simp)]; simp
    show f (discChart (-1) (endTranslate (-σ) _)) ∈ Ta
    rw [discChart_neg_one, discChart, one_mul]
    exact hf.edge_right _ (norm_stripMap_of_re_eq_one e) (re_stripMap_pos_of_re_eq_one e).le
  · obtain ⟨h1, -, h3⟩ := hmem (1, t) ⟨ht, by simp⟩
    have e : 1 - endTranslate (-σ) ((1 : ℝ) + t * I) =
        ((-(endTranslate (-σ) ((1 : ℝ) + t * I)).im : ℝ) : ℂ) * I :=
      Complex.ext (by rw [sub_re, re_endTranslate_eq h1 (by simp)]; simp) (by simp)
    show f (discChart (-1) (endTranslate (-σ) _)) ∈ Td
    rw [discChart_neg_one, discChart, one_mul, e]
    exact hf.edge_upper _ (by linarith)

end IsHolomorphicRectangle

/-! ### The paths and the bounds -/

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
  {P : Fin 4 → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {ς : Fin 4 → ℝ → ℝ} {J : ℝ × ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P ς J) {h : ℝ} (hh : 0 < h)
  {x y z v : SymmetricProductSpace D.Surface D.d}
  {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h)) (torus (range ∘ D.curve i))
    (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))
    x y z v) u)

include hij hlo hio hJ hh hu

/-- A map with the boundary of a rectangle that is smooth and holomorphic inside for a family with
moved coordinates is a holomorphic rectangle. -/
theorem isHolomorphicRectangle_of_moved
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u) (Metric.ball 0 1))
    (heq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) (diskExtension u) w I =
        J (h, w) (diskExtension u w)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) (diskExtension u) w (1 : ℂ))) :
    IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h (fun w => J (h, w))
      (diskExtension u) :=
  Δ.isHolomorphicRectangle_of_fields hij hlo hio hh hu hJ.smooth hJ.nearlySymmetric hsm heq

include hjl in
/-- **Rectangles tend exponentially to their vertices,** with their differentials, in the
coordinates of the strip at `±i` and at the punctures in the coordinates there.

Route: in the moved coordinates the family is the path of the vertex, and straightenings at the
generators give the convergence; the changes of coordinates have bounded derivatives. -/
theorem rectangle_moved_bounds
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    (hf : IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h (fun w => J (h, w))
      (diskExtension u))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e) :
    (∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ p ∈ strip, p.2 ≤ -R₀ →
      dist (e (stripForm u p)) (e x) ≤ C₀ * Real.exp (η * p.2) ∧
      ‖fderivWithin ℝ (e ∘ stripForm u) strip p‖ ≤ C₀ * Real.exp (η * p.2)) ∧
    (∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ p ∈ strip, R₀ ≤ p.2 →
      dist (e (stripForm u p)) (e v) ≤ C₀ * Real.exp (-η * p.2) ∧
      ‖fderivWithin ℝ (e ∘ stripForm u) strip p‖ ≤ C₀ * Real.exp (-η * p.2)) ∧
    (∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ p ∈ strip, R₀ ≤ (-1) * p.2 →
      ContinuousWithinAt (fun q => stripForm u (holoMap (cornerInv 0) q)) strip p ∧
      DifferentiableWithinAt ℝ (e ∘ fun q => stripForm u (holoMap (cornerInv 0) q)) strip p ∧
      dist (e (stripForm u (holoMap (cornerInv 0) p))) (e y) ≤
        C₀ * Real.exp (-η * ((-1) * p.2)) ∧
      ‖fderivWithin ℝ (e ∘ fun q => stripForm u (holoMap (cornerInv 0) q)) strip p‖ ≤
        C₀ * Real.exp (-η * ((-1) * p.2))) ∧
    ∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ p ∈ strip, R₀ ≤ (-1) * p.2 →
      ContinuousWithinAt (fun q => stripForm u (holoMap (cornerInv h) q)) strip p ∧
      DifferentiableWithinAt ℝ (e ∘ fun q => stripForm u (holoMap (cornerInv h) q)) strip p ∧
      dist (e (stripForm u (holoMap (cornerInv h) p))) (e z) ≤
        C₀ * Real.exp (-η * ((-1) * p.2)) ∧
      ‖fderivWithin ℝ (e ∘ fun q => stripForm u (holoMap (cornerInv h) q)) strip p‖ ≤
        C₀ * Real.exp (-η * ((-1) * p.2)) := by
  have hgc : stripForm u = cornerForm 1 (diskExtension u) := stripForm_eq_cornerForm u
  rw [hgc]
  set f := diskExtension u with hfdef
  have hfc : ContinuousOn f (Metric.closedBall 0 1) := StripDisc.continuousOn_diskExtension
  have hval : ∀ m : Fin 4, f (rectangleVertex h m) = ![x, y, z, v] m := fun m => by
    rw [hfdef, StripDisc.diskExtension_apply (rectangleVertex h m).2]
    exact apply_rectangleVertex hu m
  obtain ⟨ε, hε, hcor⟩ := hJ.corners h h hh
  have hhI : h ∈ Icc h h := ⟨le_rfl, le_rfl⟩
  -- the data at a generator
  have hend : ∀ (k k' : Fin N) (hk : k ≠ k') (L : ℝ → ∀ q : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q)
      {K : ℝ × ℝ → ∀ q : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q}
      {τ : ℝ} {g : ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
      (w : SymmetricProductSpace D.Surface D.d),
      w ∈ torus (range ∘ D.curve k) ∩ torus (range ∘ D.curve k') →
      IsStripSolution (torus (range ∘ D.curve k')) (torus (range ∘ D.curve k)) K (endDomain τ) g →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric L →
      ∀ R₀ : ℝ, τ < R₀ →
      (∀ q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 → q.2 < -R₀ → K q = L q.1) →
      (∀ U ∈ 𝓝 w, ∃ R, MapsTo (fun p : ℝ × ℝ => g (p.1, (-1) * p.2)) (halfStrip R) U) →
      ConvergesExponentially 𝓘(ℝ, Fin D.d → ℂ) (fun p => g (p.1, -p.2)) w := by
    intro k k' hk L K τ g w hw hsol hL R₀ hR₀ hKL hnear
    obtain ⟨G, form, κ, hGa, hGb, hself, hfa, hfb, hκ, htame⟩ :=
      TorusChart.exists_straightening_generator (Δ.pairData k k' hk).toNearlySymmetricData hL
        ⟨w, hw⟩
    have := hsol.convergesExponentially_end (τ := -1) (by norm_num) (R₀ := R₀)
      (fun p hp => show (-1) * p.2 < -τ by linarith [show R₀ ≤ p.2 from hp.2]) hL.1
      (fun p hp => hKL (p.1, (-1) * p.2) hp.1
        (show (-1) * p.2 < -R₀ by linarith [show R₀ < p.2 from hp.2]))
      hnear hGb hGa ?_ (fun a b => ?_) hfb hfa hκ htame
    · simpa [neg_one_mul] using this
    · rw [Submodule.disjoint_def]
      intro a hre him
      funext m
      exact Complex.ext (TorusChart.coordRe_eq_zero_iff.1 hre m)
        (TorusChart.coordIm_eq_zero_iff.1 him m)
    · have h := hself (a + b)
      simp only [map_add, add_apply, hself a, hself b] at h
      linarith
  have hT : ∀ m : Fin 4, ![x, y, z, v] m ∈ ![torus (range ∘ D.curve i) ∩
      torus (range ∘ D.curve j), torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve l),
      torus (range ∘ D.curve l) ∩ torus (range ∘ D.curve o),
      torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve o)] m := by
    intro m
    rw [← hval m]
    fin_cases m
    · refine ⟨hf.edge_right _ (by simp [rectangleVertex, endVertex])
        (by simp [rectangleVertex, endVertex]), ?_⟩
      have hb' := (hu (rectangleVertex h 0) (by simp [rectangleVertex, endVertex])).2.2.2.2.2.1
        (by simp [rectangleVertex, endVertex]) (by simp [rectangleVertex, endVertex])
      rwa [← StripDisc.diskExtension_apply (rectangleVertex h 0).2] at hb'
    · exact ⟨hf.edge_lower 0 le_rfl, hf.edge_middle 0 le_rfl hh.le⟩
    · exact ⟨hf.edge_middle h hh.le le_rfl, hf.edge_upper h le_rfl⟩
    · refine ⟨hf.edge_right _ (by simp [rectangleVertex, endVertex])
        (by simp [rectangleVertex, endVertex]), ?_⟩
      have hb' := (hu (rectangleVertex h 3) (by simp [rectangleVertex, endVertex])).2.2.2.2.2.2.2
        (by simp [rectangleVertex, endVertex])
        (by simpa [rectangleVertex, endVertex] using (Real.tanh_lt_one (π * h)).le)
      rwa [← StripDisc.diskExtension_apply (rectangleVertex h 3).2] at hb'
  have h₀ := hval 0
  have h₁ := hval 1
  have h₂ := hval 2
  have h₃ := hval 3
  have k₀ := hT 0
  have k₁ := hT 1
  have k₂ := hT 2
  have k₃ := hT 3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h₀ h₁ h₂ h₃ k₀ k₁ k₂ k₃
  -- deep points of the turned strips
  have hnear : ∀ r : ℂ, ‖r‖ = 1 → ∀ U ∈ 𝓝 (r * -I), ∃ R : ℝ, ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 →
      w.im ≤ -R → discChart r w ∈ U := by
    intro r hr U hU
    obtain ⟨R, hR⟩ := exists_mapsTo_cornerForm (f := id) hr (Or.inr rfl)
      continuousOn_id (by simpa using hU : U ∈ 𝓝 (id (r * (((-1 : ℝ) : ℂ) * I))))
    refine ⟨R, fun w hre him => ?_⟩
    have := hR (show (w.re, -w.im) ∈ halfStrip R from ⟨hre, show R ≤ -w.im by linarith⟩)
    simpa [cornerForm, re_add_im] using this
  -- the moved coordinates at the two outer vertices
  have houter : ∀ r : ℂ, ‖r‖ = 1 → ∀ σ : ℝ, ∃ T : ℝ, max 1 (h + 1) < T ∧
      (∀ w : ℂ, w.im ≤ -(T - 1) → IsEndDeep σ w ∧ IsEndDeep (-σ) w) ∧
      ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → w.im < -T →
        (endTranslate (-σ) w).im ≤ w.im + 1 ∧
        dist (discChart r (endTranslate (-σ) w)) (r * -I) < ε := by
    intro r hr σ
    obtain ⟨T₁, -, hT₁⟩ := exists_endTranslate_time σ
    obtain ⟨T₂, hT₂⟩ := hnear r hr _ (ball_mem_nhds _ hε)
    refine ⟨max (max (T₁ + 1) (T₂ + 1)) (max 1 (h + 1) + 1),
      by linarith [le_max_right (max (T₁ + 1) (T₂ + 1)) (max 1 (h + 1) + 1)],
      fun w hw => hT₁ w ?_, fun w hre him => ?_⟩
    · linarith [le_max_left (max (T₁ + 1) (T₂ + 1)) (max 1 (h + 1) + 1),
        le_max_left (T₁ + 1) (T₂ + 1)]
    · have hl := le_max_left (max (T₁ + 1) (T₂ + 1)) (max 1 (h + 1) + 1)
      have hl₁ := le_max_left (T₁ + 1) (T₂ + 1)
      have hl₂ := le_max_right (T₁ + 1) (T₂ + 1)
      obtain ⟨h1, h2⟩ := endTranslate_mem hre (hT₁ w (by linarith)).2
      exact ⟨h2, hT₂ _ h1 (by linarith)⟩
  have hback : ∀ r : ℂ, ‖r‖ = 1 → ∀ (σ : ℝ) (w : SymmetricProductSpace D.Surface D.d),
      f (r * -I) = w → ∀ U ∈ 𝓝 w,
        ∃ R, MapsTo (fun p : ℝ × ℝ => endForm r σ f (p.1, (-1) * p.2)) (halfStrip R) U := by
    intro r hr σ w hw U hU
    obtain ⟨T₁, -, hT₁⟩ := exists_endTranslate_time σ
    obtain ⟨R, hR⟩ := exists_mapsTo_cornerForm (f := f) hr (Or.inr rfl) hfc
      (show U ∈ 𝓝 (f (r * (((-1 : ℝ) : ℂ) * I))) by
        rw [ofReal_neg, ofReal_one, neg_one_mul, hw]; exact hU)
    refine ⟨max T₁ (R + 1), fun p hp => ?_⟩
    have h2 : max T₁ (R + 1) ≤ p.2 := hp.2
    have hre : ((p.1 : ℂ) + ((-1) * p.2 : ℝ) * I).re ∈ Icc (0 : ℝ) 1 := by simpa using hp.1
    obtain ⟨h3, h4⟩ := endTranslate_mem hre (hT₁ _ (by
      simp; linarith [le_max_left T₁ (R + 1)])).2
    simp only [ofReal_re, mul_im, ofReal_im, add_im, I_re, I_im] at h4
    have := hR (show ((endTranslate (-σ) ((p.1 : ℂ) + ((-1) * p.2 : ℝ) * I)).re,
      -(endTranslate (-σ) ((p.1 : ℂ) + ((-1) * p.2 : ℝ) * I)).im) ∈ halfStrip R from
        ⟨h3, show R ≤ -_ by linarith [le_max_right T₁ (R + 1)]⟩)
    show endForm r σ f (p.1, (-1) * p.2) ∈ U
    simpa [endForm, cornerForm, re_add_im] using this
  -- the middle vertices
  have hmid : ∀ {c e : ℝ} {w : SymmetricProductSpace D.Surface D.d},
      f (heightPoint c : ℂ) = w → ∀ U ∈ 𝓝 w,
        ∃ R, MapsTo (fun p : ℝ × ℝ => vertexForm c e f (p.1, (-1) * p.2)) (halfStrip R) U := by
    intro c e w hw U hU
    obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hfc _ (heightPoint c).2 (hw.symm ▸ hU))
    obtain ⟨R, hR'⟩ := exists_dist_vertexChart_lt (max |c| |e|) hη
    refine ⟨R + 1, fun p hp => hsub ⟨?_, ?_⟩⟩
    · refine hR' c e (le_max_left _ _) (le_max_right _ _) _ (by rw [re_coord]; exact hp.1) ?_
      rw [im_coord]
      linarith [show R + 1 ≤ p.2 from hp.2]
    · exact mem_closedBall_zero_iff.2 (norm_vertexChart_le c e (by rw [re_coord]; exact hp.1))
  have hvert : ∀ (c δ : ℝ) (k : Fin 4), (c = 0 ∨ c = h) →
      rectangleCorner h k = (heightPoint c : ℂ) →
      (∀ w, movedAbscissa ς h k w = vertexCoordinate δ (I * stripShift (-c) w)) →
      ∃ τ R₀ : ℝ, τ < R₀ ∧ |δ| + 2 / (1 - Real.exp (-(π * h))) ≤ Real.exp (π * τ) ∧
        ∀ q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 → q.2 < -R₀ →
          J (h, vertexChart c δ (q.1 + q.2 * I)) = P k q.1 := by
    intro c δ k hc hk habs
    obtain ⟨τ, -, hτ⟩ := exists_vertexTime hh |δ|
    obtain ⟨T, hT⟩ := exists_dist_vertexChart_lt (max |c| |δ|) hε
    refine ⟨τ, max τ T + 1, by linarith [le_max_left τ T], hτ h le_rfl δ le_rfl,
      fun q hq1 hq2 => ?_⟩
    have hre : ((q.1 : ℂ) + q.2 * I).re ∈ Icc (0 : ℝ) 1 := by
      rw [re_coord]; exact Ioo_subset_Icc_self hq1
    have hd := hT c δ (le_max_left _ _) (le_max_right _ _) _ hre
      (by rw [im_coord]; linarith [le_max_right τ T])
    rw [dist_eq_norm, ← hk] at hd
    rw [hcor h hhI k _ (vertexChart_mem_rectangleDomain hh hc (hτ h le_rfl δ le_rfl)
      ⟨Ioo_subset_Icc_self hq1, mem_univ _⟩ (by linarith [le_max_left τ T])) hd, habs,
      vertexCoordinate_vertexChart _ _ hre, re_coord]
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨T, hT1, hdeep, hclose⟩ := houter 1 norm_one (ς 0 h)
    have hTb : 1 < T := (le_max_left _ _).trans_lt hT1
    have hτ : ∀ w : ℂ, w.im < -T → IsEndDeep (-(ς 0 h)) w ∧ w.im < -1 := fun w hw =>
      ⟨(hdeep w (by linarith)).2, by linarith⟩
    have hsol := hf.isStripSolution_endForm_bottom hτ
    have hconv := hend i j hij (P 0) x k₀ hsol (hP 0) (T + 1) (by linarith) (fun q hq1 hq2 => ?_)
      (hback 1 norm_one (ς 0 h) x (by simpa [rectangleVertex, endVertex] using h₀))
    · obtain ⟨η, hη, C₀, R₀, hb⟩ := exists_bound_of_shift (g := cornerForm 1 f) (ς := -1)
        (R₁ := T + 1) he hsol.contMDiffOn hconv (φ := endTranslate (ς 0 h)) fun q hq hqR => by
        have hre : ((q.1 : ℂ) + q.2 * I).re ∈ Icc (0 : ℝ) 1 := by rw [re_coord]; exact hq.1
        obtain ⟨hd1, -⟩ := hdeep (q.1 + q.2 * I) (by rw [im_coord]; linarith)
        obtain ⟨h3, h4⟩ := endTranslate_mem hre hd1
        rw [im_coord] at h4
        refine ⟨h3, by linarith, exists_hasDerivAt_endTranslate hd1, ?_⟩
        have e := discChart_endTranslate 1 hd1 (hdeep _ (by linarith)).2
        simp only [cornerForm, endForm, holoMap, Complex.equivRealProdCLM_apply, re_add_im,
          Complex.equivRealProdCLM_symm_apply, e]
      refine ⟨η, hη, C₀, R₀, fun p hp hpR => ?_⟩
      have := hb p hp (by linarith)
      rwa [show -η * ((-1) * p.2) = η * p.2 by ring] at this
    · have hre : ((q.1 : ℂ) + q.2 * I).re ∈ Icc (0 : ℝ) 1 := by
        rw [re_coord]; exact Ioo_subset_Icc_self hq1
      obtain ⟨him, hd⟩ := hclose (q.1 + q.2 * I) hre (by rw [im_coord]; linarith)
      obtain ⟨-, hd2⟩ := hdeep (q.1 + q.2 * I) (by rw [im_coord]; linarith)
      obtain ⟨h3, -⟩ := endTranslate_mem hre hd2
      rw [im_coord] at him
      rw [hcor h hhI 0 (discChart 1 (endTranslate (-(ς 0 h)) (q.1 + q.2 * I))) ?_
        (by simpa [rectangleCorner, dist_eq_norm] using hd)]
      · show P 0 (vertexCoordinate (ς 0 h) (discChart 1 _)) = P 0 q.1
        rw [vertexCoordinate, discChart, one_mul,
          halfPlanePoint_stripMap (exp_pi_I_mul_add_I_ne_zero h3.1 h3.2), cexp_endTranslate hd2,
          ofReal_neg, neg_add_cancel_right, arg_exp_pi_I_mul (by linarith [hre.1]) hre.2,
          re_coord]
        field_simp
      · have := discChart_mem_rectangleDomain hh
          (p := ((endTranslate (-(ς 0 h)) (q.1 + q.2 * I)).re,
            (endTranslate (-(ς 0 h)) (q.1 + q.2 * I)).im)) ⟨h3, mem_univ _⟩
          fun _ => ⟨by intro e; linarith, by intro e; linarith⟩
        simpa [re_add_im] using this
  · obtain ⟨T, hT1, hdeep, hclose⟩ := houter (-1) (by simp) (ς 3 h)
    have hTb : 1 < T ∧ h + 1 < T :=
      ⟨(le_max_left _ _).trans_lt hT1, (le_max_right _ _).trans_lt hT1⟩
    have hτ : ∀ w : ℂ, w.im < -T → IsEndDeep (-(ς 3 h)) w ∧ w.im < -(h + 1) := fun w hw =>
      ⟨(hdeep w (by linarith)).2, by linarith⟩
    have hsol := hf.isStripSolution_endForm_top hτ
    have hrev : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
        fun s => P 3 (1 - s) :=
      have hmem : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 :=
        fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
      ⟨Duality.isAlmostComplexPath_reversePath _ (hP 3).1,
        fun s hs => (hP 3).2.1 _ (hmem s hs), fun s hs => (hP 3).2.2 _ (hmem s hs)⟩
    have hconv := hend o i hio.symm (fun s => P 3 (1 - s)) v ⟨k₃.2, k₃.1⟩ hsol hrev (T + 1)
      (by linarith [hTb.1]) (fun q hq1 hq2 => ?_)
      (hback (-1) (by simp) (ς 3 h) v (by simpa [rectangleVertex, endVertex] using h₃))
    · obtain ⟨η, hη, C₀, R₀, hb⟩ := exists_bound_of_shift (g := cornerForm 1 f) (ς := 1)
        (R₁ := T + 1) he hsol.contMDiffOn hconv (φ := fun w => endTranslate (ς 3 h) (1 - w))
        fun q hq hqR => by
        have hre : ((1 : ℂ) - (q.1 + q.2 * I)).re ∈ Icc (0 : ℝ) 1 := by
          simp only [sub_re, one_re, re_coord]
          exact ⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩
        have him : ((1 : ℂ) - (q.1 + q.2 * I)).im = -q.2 := by simp
        obtain ⟨hd1, -⟩ := hdeep ((1 : ℂ) - (q.1 + q.2 * I)) (by linarith)
        obtain ⟨h3, h4⟩ := endTranslate_mem hre hd1
        rw [him] at h4
        obtain ⟨k, hk, hk2⟩ := exists_hasDerivAt_endTranslate hd1
        refine ⟨h3, by linarith, ⟨-k, ?_, by rwa [norm_neg]⟩, ?_⟩
        · simpa [Function.comp_def] using
            hk.comp (q.1 + q.2 * I : ℂ) ((hasDerivAt_id (q.1 + q.2 * I : ℂ)).const_sub 1)
        have e := discChart_endTranslate (-1) hd1 (hdeep _ (by linarith [hTb.1])).2
        simp only [cornerForm, endForm, holoMap, Complex.equivRealProdCLM_apply, re_add_im,
          Complex.equivRealProdCLM_symm_apply, e, discChart_neg_one, sub_sub_cancel]
      refine ⟨η, hη, C₀, R₀, fun p hp hpR => ?_⟩
      simpa using hb p hp (by linarith)
    · have hre : ((q.1 : ℂ) + q.2 * I).re ∈ Icc (0 : ℝ) 1 := by
        rw [re_coord]; exact Ioo_subset_Icc_self hq1
      obtain ⟨him, hd⟩ := hclose (q.1 + q.2 * I) hre (by rw [im_coord]; linarith)
      obtain ⟨-, hd2⟩ := hdeep (q.1 + q.2 * I) (by rw [im_coord]; linarith)
      obtain ⟨h3, -⟩ := endTranslate_mem hre hd2
      rw [im_coord] at him
      rw [hcor h hhI 3 (discChart (-1) (endTranslate (-(ς 3 h)) (q.1 + q.2 * I))) ?_
        (by simpa [rectangleCorner, dist_eq_norm] using hd)]
      · show P 3 (1 - vertexCoordinate (ς 3 h) (-discChart (-1) _)) = P 3 (1 - q.1)
        rw [vertexCoordinate, discChart, neg_one_mul, neg_neg,
          halfPlanePoint_stripMap (exp_pi_I_mul_add_I_ne_zero h3.1 h3.2), cexp_endTranslate hd2,
          ofReal_neg, neg_add_cancel_right, arg_exp_pi_I_mul (by linarith [hre.1]) hre.2,
          re_coord]
        field_simp
      · have := discChart_mem_rectangleDomain hh
          (p := (1 - (endTranslate (-(ς 3 h)) (q.1 + q.2 * I)).re,
            -(endTranslate (-(ς 3 h)) (q.1 + q.2 * I)).im))
          ⟨⟨by linarith [h3.2], by linarith [h3.1]⟩, mem_univ _⟩
          fun _ => ⟨by intro e; linarith, by intro e; linarith⟩
        rw [discChart_neg_one]
        convert this using 3
        exact Complex.ext (by simp) (by simp)
  · obtain ⟨τ, R₀, hτR, hτ, hKL⟩ := hvert 0 (ς 1 h) 1 (Or.inl rfl)
      (by simp [rectangleCorner, coe_heightPoint_zero])
      (fun w => by simp [movedAbscissa, stripShift_zero])
    have hsol := hf.isStripSolution_vertex_first hh hτ
    exact exists_corner_end_bound he hsol.contMDiffOn
      (hend j l hjl (P 1) y k₁ hsol (hP 1) R₀ hτR hKL
        (hmid (by simpa [rectangleVertex] using h₁)))
  · obtain ⟨τ, R₀, hτR, hτ, hKL⟩ := hvert h (ς 2 h) 2 (Or.inr rfl)
      (by simp [rectangleCorner]) (fun w => by simp [movedAbscissa])
    have hsol := hf.isStripSolution_vertex_second hh hτ
    exact exists_corner_end_bound he hsol.contMDiffOn
      (hend l o hlo (P 2) z k₂ hsol (hP 2) R₀ hτR hKL
        (hmid (by simpa [rectangleVertex] using h₂)))

end MultiAnalyticData

end FloerAnalysis
