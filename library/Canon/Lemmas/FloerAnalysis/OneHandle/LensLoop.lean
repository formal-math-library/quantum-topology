/-
Holomorphic discs between the real axis and the lenses over it.
-/
import Canon.Lemmas.FloerAnalysis.OneHandle.Profile
import Canon.Lemmas.HeegaardFloer.Winding
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Discs between the real axis and the lenses

Let `F` be continuous on the closed unit disc and holomorphic inside, real on the arc of
non-negative real part and on the graph of `lensHeight` on the other arc.  Around a point `p` off both
curves the loop `F` winds by the difference, at the two corners, of the continuous arguments
about `p` along the axis and along the graph.  As a holomorphic function winds a non-negative
number of times, the two corners are equal, and then `F` is constant, or they are the two ends of
one lens, read in the direction that leaves an even multiple of `π`.  This is the computation of
the discs in the summand of a one-handle.

## Main results

* `FloerAnalysis.OneHandle.eqOn_const_of_lensLoop`: equal corners give a constant.
* `FloerAnalysis.OneHandle.corners_of_lensLoop`: different corners are those of one lens.
* `FloerAnalysis.OneHandle.abs_im_le_one_of_lensLoop`: the disc lies in the strip of half width
  one.
-/

open Set Metric Complex HeegaardFloer.ModelDisk
open scoped Real

noncomputable section

namespace FloerAnalysis.OneHandle

/-- The point of the graph of `s` over `x`, less the point `p`. -/
def graphVec (s : ℝ → ℝ) (p : ℂ) (x : ℝ) : ℂ :=
  ((x - p.re : ℝ) : ℂ) + ((s x - p.im : ℝ) : ℂ) * I

/-- The side of the graph of `s` on which the vertical line through `p` reaches it: one when `p`
lies below the graph and minus one otherwise. -/
def graphSide (s : ℝ → ℝ) (p : ℂ) : ℝ :=
  if p.im < s p.re then 1 else -1

/-- An argument of `graphVec s p`, cut along the vertical ray from `p` that misses the graph. -/
def graphArg (s : ℝ → ℝ) (p : ℂ) (x : ℝ) : ℝ :=
  Complex.arg (-(((graphSide s p : ℝ) : ℂ) * I) * graphVec s p x) + graphSide s p * (π / 2)

/-- The side is one or minus one. -/
theorem graphSide_eq (s : ℝ → ℝ) (p : ℂ) : graphSide s p = 1 ∨ graphSide s p = -1 := by
  unfold graphSide
  split_ifs <;> simp

/-- Turned to the side of the graph, the vectors from `p` avoid the negative real axis. -/
theorem turned_mem_slitPlane {s : ℝ → ℝ} {p : ℂ} (hp : s p.re ≠ p.im) (x : ℝ) :
    -(((graphSide s p : ℝ) : ℂ) * I) * graphVec s p x ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases hx : x = p.re
  · subst hx
    left
    simp only [graphVec, graphSide]
    split_ifs with h
    · simp
      linarith
    · simp
      exact lt_of_le_of_ne (not_lt.1 h) hp
  · right
    rcases graphSide_eq s p with h | h <;> simp [graphVec, h, sub_eq_zero, hx, Ne.symm hx]

/-- The vectors from a point off the graph do not vanish. -/
theorem graphVec_ne_zero {s : ℝ → ℝ} {p : ℂ} (hp : s p.re ≠ p.im) (x : ℝ) :
    graphVec s p x ≠ 0 := fun h => by
  simpa [h] using slitPlane_ne_zero (turned_mem_slitPlane hp x)

/-- The argument along the graph is continuous. -/
theorem continuous_graphArg {s : ℝ → ℝ} (hs : Continuous s) {p : ℂ} (hp : s p.re ≠ p.im) :
    Continuous (graphArg s p) := by
  have hc : Continuous fun x => -(((graphSide s p : ℝ) : ℂ) * I) * graphVec s p x := by
    unfold graphVec
    fun_prop
  have harg : ContinuousOn Complex.arg slitPlane := fun z hz =>
    (Complex.continuousAt_arg hz).continuousWithinAt
  exact (harg.comp_continuous hc (turned_mem_slitPlane hp)).add continuous_const

/-- It is an argument. -/
theorem exp_graphArg {s : ℝ → ℝ} {p : ℂ} (hp : s p.re ≠ p.im) (x : ℝ) :
    Complex.exp (graphArg s p x * I) = graphVec s p x / ‖graphVec s p x‖ := by
  have hv := graphVec_ne_zero hp x
  unfold graphArg
  push_cast
  rw [add_mul, Complex.exp_add, exp_arg_mul_I (slitPlane_ne_zero (turned_mem_slitPlane hp x))]
  rcases graphSide_eq s p with h | h
  · rw [h, ofReal_one, one_mul, one_mul, Complex.exp_pi_div_two_mul_I, norm_mul, norm_neg, norm_I,
      one_mul, div_mul_eq_mul_div]
    congr 1
    linear_combination (-(graphVec s p x)) * I_mul_I
  · simp only [h, ofReal_neg, ofReal_one, neg_mul, one_mul, neg_neg, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, inv_I, norm_mul, norm_I, mul_neg]
    rw [div_mul_eq_mul_div, ← neg_div]
    congr 1
    linear_combination (-(graphVec s p x)) * I_mul_I

/-- A function on the circle with values on the real axis on the right arc and on the graph of
`s` on the left winds about a point off both by the difference at the corners of the arguments
along the two. -/
theorem hasWinding_of_graph {s : ℝ → ℝ} (hs : Continuous s) {F : ℂ → ℂ}
    (hc : ContinuousOn F (sphere 0 1))
    (hα : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (F z).im = 0)
    (hβ : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → (F z).im = s (F z).re) {p : ℂ} (hp : p.im ≠ 0)
    (hp' : s p.re ≠ p.im) {n : ℤ}
    (hn : (graphArg (fun _ => 0) p (F I).re - graphArg (fun _ => 0) p (F (-I)).re) +
      (graphArg s p (F (-I)).re - graphArg s p (F I).re) = 2 * π * n) :
    HasWinding (fun z => F z - p) n := by
  have hp0 : (fun _ : ℝ => (0 : ℝ)) p.re ≠ p.im := Ne.symm hp
  have hFc : Continuous fun t : ℝ => (F (Complex.exp (t * I))).re :=
    continuous_re.comp (hc.comp_continuous (by fun_prop) fun t => by
      simp [Complex.norm_exp_ofReal_mul_I])
  have hvec : ∀ (r : ℝ → ℝ) (z : ℂ), (F z).im = r (F z).re →
      graphVec r p (F z).re = F z - p := fun r z h => by
    apply Complex.ext <;> simp [graphVec, h]
  refine ⟨fun t => graphArg (fun _ => 0) p (F (Complex.exp (t * I))).re,
    fun t => graphArg s p (F (Complex.exp (t * I))).re,
    ((continuous_graphArg continuous_const hp0).comp hFc).continuousOn,
    ((continuous_graphArg hs hp').comp hFc).continuousOn, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · rw [exp_graphArg hp0, hvec _ _ (hα _ (Complex.norm_exp_ofReal_mul_I t) (by
      rw [Complex.exp_ofReal_mul_I_re]; exact Real.cos_nonneg_of_mem_Icc ht))]
  · rw [exp_graphArg hp', hvec _ _ (hβ _ (Complex.norm_exp_ofReal_mul_I t) (by
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])))]
  · simp only [exp_pi_div_two_mul_I', exp_three_pi_div_two_mul_I,
      HeegaardFloer.ModelDisk.exp_neg_pi_div_two_mul_I]
    exact hn

/-- At a zero of the graph the arguments along the axis and along the graph agree, but for one
turn to the left of a point between the two, where the graph is above. -/
theorem graphArg_sub_graphArg_zero {s : ℝ → ℝ} {p : ℂ} (hp : 0 < p.im) (hp' : p.im < s p.re)
    {x : ℝ} (hx : s x = 0) (hne : x ≠ p.re) :
    graphArg s p x - graphArg (fun _ => 0) p x = if x < p.re then 2 * π else 0 := by
  have hR : graphSide (fun _ => 0) p = -1 := if_neg (not_lt.2 hp.le)
  have hL : graphSide s p = 1 := if_pos hp'
  set w : ℂ := ((p.im : ℝ) : ℂ) + ((x - p.re : ℝ) : ℂ) * I with hw
  have e1 : -(((1 : ℝ) : ℂ) * I) * graphVec s p x = -w := by
    apply Complex.ext <;> simp [graphVec, hw, hx]
  have e2 : -(((-1 : ℝ) : ℂ) * I) * graphVec (fun _ => 0) p x = w := by
    apply Complex.ext <;> simp [graphVec, hw]
  unfold graphArg
  rw [hR, hL, e1, e2]
  split_ifs with h
  · rw [arg_neg_eq_arg_add_pi_of_im_neg (by simp [hw, h])]
    ring
  · rw [arg_neg_eq_arg_sub_pi_of_im_pos
      (by simp [hw, lt_of_le_of_ne (not_lt.1 h) hne.symm])]
    ring

/-- The boundary conditions of a disc between the real axis and the graph of the height, with
corners on multiples of `π`. -/
structure IsLensLoop (F : ℂ → ℂ) : Prop where
  /-- Continuity on the closed disc. -/
  continuousOn : ContinuousOn F (closedBall 0 1)
  /-- Holomorphy inside. -/
  differentiableOn : DifferentiableOn ℂ F (ball 0 1)
  /-- The right arc is real. -/
  im_eq_zero : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (F z).im = 0
  /-- The left arc lies on the graph. -/
  im_eq_height : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → (F z).im = lensHeight (F z).re

namespace IsLensLoop

variable {F : ℂ → ℂ}

/-- The negative of a disc between the two curves is one. -/
theorem neg (h : IsLensLoop F) : IsLensLoop fun z => -F z where
  continuousOn := h.continuousOn.neg
  differentiableOn := h.differentiableOn.neg
  im_eq_zero z hz hre := by simp [h.im_eq_zero z hz hre]
  im_eq_height z hz hre := by simp [h.im_eq_height z hz hre, lensHeight_neg]

/-- The corners lie on the zeros of the sine. -/
theorem sin_corner (h : IsLensLoop F) {z : ℂ} (hz : ‖z‖ = 1) (hre : z.re = 0) :
    Real.sin (F z).re = 0 :=
  lensHeight_eq_zero_iff.1 ((h.im_eq_height z hz hre.le).symm.trans (h.im_eq_zero z hz hre.ge))

/-- The second corner lies before a maximum of the sine only if the first does. -/
theorem lt_of_lt (h : IsLensLoop F) {x₀ : ℝ} (hx₀ : Real.sin x₀ = 1) (hb : (F I).re < x₀) :
    (F (-I)).re < x₀ := by
  by_contra ha
  push Not at ha
  set p : ℂ := (x₀ : ℂ) + ((1 / 2 : ℝ) : ℂ) * I with hp
  have hpim : p.im = 1 / 2 := by simp [hp]
  have hpre : p.re = x₀ := by simp [hp]
  have hsa := h.sin_corner (z := -I) (by simp) (by simp)
  have hsb := h.sin_corner (z := I) (by simp) (by simp)
  have hpos : (0 : ℝ) < p.im := by rw [hpim]; norm_num
  have hlt : p.im < lensHeight p.re := by
    rw [hpim, hpre, lensHeight_of_sin_eq_one hx₀]; norm_num
  have hne : ∀ x, Real.sin x = 0 → x ≠ p.re := fun x hx he => by
    rw [he, hpre, hx₀] at hx
    norm_num at hx
  have d1 := graphArg_sub_graphArg_zero hpos hlt (lensHeight_eq_zero_iff.2 hsa) (hne _ hsa)
  have d2 := graphArg_sub_graphArg_zero hpos hlt (lensHeight_eq_zero_iff.2 hsb) (hne _ hsb)
  rw [if_neg (by rw [hpre]; exact not_lt.2 ha)] at d1
  rw [if_pos (by rw [hpre]; exact hb)] at d2
  have hw := hasWinding_of_graph contDiff_lensHeight.continuous (h.continuousOn.mono sphere_subset_closedBall)
    h.im_eq_zero h.im_eq_height (p := p) hpos.ne' hlt.ne' (n := -1) (by push_cast; linarith)
  have := hw.nonneg (h.continuousOn.sub continuousOn_const)
    (h.differentiableOn.sub_const p)
  omega

end IsLensLoop

/-- **The corners of a disc between the axis and the graph**: equal, or the ends of one lens, the
first an even multiple of `π`. -/
theorem corners_of_lensLoop {F : ℂ → ℂ} (h : IsLensLoop F) {k m : ℤ}
    (hk : (F (-I)).re = k * π) (hm : (F I).re = m * π) :
    k = m ∨ (Even k ∧ (m = k + 1 ∨ m = k - 1)) := by
  have hA : ∀ x₀, Real.sin x₀ = 1 → (m : ℝ) * π < x₀ → (k : ℝ) * π < x₀ := fun x₀ hx hb =>
    hk ▸ h.lt_of_lt hx (hm ▸ hb)
  have hB : ∀ x₀, Real.sin x₀ = -1 → x₀ < (m : ℝ) * π → x₀ < (k : ℝ) * π := fun x₀ hx hb => by
    have := h.neg.lt_of_lt (x₀ := -x₀) (by simp [hx]) (by simp [hm, hb])
    simp [hk] at this
    exact this
  have hpi := Real.pi_pos
  have hsin : ∀ j : ℤ, Real.sin (π / 2 + j * π) = if Even j then 1 else -1 := fun j => by
    rw [Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one]
    split_ifs with he
    · exact he.neg_one_zpow
    · exact (Int.not_even_iff_odd.1 he).neg_one_zpow
  have hcmp : ∀ j i : ℤ, j < i → π / 2 + (j : ℝ) * π < (i : ℝ) * π := fun j i hji => by
    have : ((j : ℝ) + 1) ≤ i := by exact_mod_cast hji
    nlinarith
  have hcmp' : ∀ j i : ℤ, i ≤ j → (i : ℝ) * π < π / 2 + (j : ℝ) * π := fun j i hji => by
    have : (i : ℝ) ≤ j := by exact_mod_cast hji
    nlinarith
  -- no maximum between the second and the first corner
  have hA' : ∀ j : ℤ, Even j → m ≤ j → k ≤ j := fun j hj hmj => by
    by_contra hkj
    push Not at hkj
    exact lt_asymm (hcmp j k hkj) (hA _ (by rw [hsin, if_pos hj]) (hcmp' j m hmj))
  -- no minimum between the first and the second corner
  have hB' : ∀ j : ℤ, Odd j → j < m → j < k := fun j hj hjm => by
    by_contra hkj
    push Not at hkj
    exact lt_asymm (hcmp' j k hkj)
      (hB _ (by rw [hsin, if_neg (Int.not_even_iff_odd.2 hj)]) (hcmp j m hjm))
  rcases lt_trichotomy k m with hlt | he | hgt
  · right
    rcases Int.even_or_odd k with hev | hod
    · refine ⟨hev, Or.inl ?_⟩
      by_contra hne
      have := hB' (k + 1) hev.add_one (by omega)
      omega
    · have := hB' k hod hlt
      omega
  · exact Or.inl he
  · right
    rcases Int.even_or_odd m with hev | hod
    · have := hA' m hev le_rfl
      omega
    · have hk' : m + 1 = k := by
        by_contra hne
        have := hA' (m + 1) hod.add_one (by omega)
        omega
      exact ⟨hk' ▸ hod.add_one, Or.inr (by omega)⟩

/-- No open set other than the empty one lies in the union of the axis and a graph. -/
theorem eq_empty_of_subset_graphs {O : Set ℂ} (hO : IsOpen O) {g : ℝ → ℝ}
    (h : ∀ p ∈ O, p.im = 0 ∨ p.im = g p.re) : O = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO p hp
  have hmem : ∀ t : ℝ, |t| < r → (p + (t : ℂ) * I) ∈ O := fun t ht => hball (by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    exact ht)
  have key : ∀ t : ℝ, |t| < r → p.im + t = 0 ∨ p.im + t = g p.re := fun t ht => by
    simpa using h _ (hmem t ht)
  have h0 := key 0 (by simpa using hr)
  have h1 := key (r / 4) (by rw [abs_of_pos (by linarith)]; linarith)
  have h2 := key (r / 2) (by rw [abs_of_pos (by linarith)]; linarith)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith

/-- **A disc with equal corners is constant.** -/
theorem eqOn_const_of_lensLoop {F : ℂ → ℂ} (h : IsLensLoop F) (he : F (-I) = F I) :
    ∀ z ∈ closedBall (0 : ℂ) 1, F z = F (-I) := by
  have hval : ∀ z ∈ ball (0 : ℂ) 1, (F z).im = 0 ∨ (F z).im = lensHeight (F z).re := by
    intro z hz
    by_contra hcon
    push Not at hcon
    have hw := hasWinding_of_graph contDiff_lensHeight.continuous
      (h.continuousOn.mono sphere_subset_closedBall) h.im_eq_zero h.im_eq_height (p := F z) hcon.1
      hcon.2.symm (n := 0) (by rw [he]; push_cast; ring)
    exact hw.forall_ne_zero_of_zero (h.continuousOn.sub continuousOn_const)
      (h.differentiableOn.sub_const _) z (ball_subset_closedBall hz) (sub_self _)
  rcases (h.differentiableOn.analyticOnNhd isOpen_ball).is_constant_or_isOpen
    (convex_ball (0 : ℂ) 1).isPreconnected with ⟨w, hw⟩ | ho
  · have hcl : EqOn F (fun _ => w) (closedBall 0 1) := by
      have hc := h.continuousOn
      rw [← closure_ball (0 : ℂ) one_ne_zero] at hc ⊢
      exact EqOn.of_subset_closure hw hc continuousOn_const subset_closure Subset.rfl
    intro z hz
    rw [hcl hz, hcl (by simp : -I ∈ closedBall (0 : ℂ) 1)]
  · exfalso
    have := eq_empty_of_subset_graphs (ho _ Subset.rfl isOpen_ball)
      (g := lensHeight) (by rintro _ ⟨z, hz, rfl⟩; exact hval z hz)
    exact (image_eq_empty.1 this ▸ notMem_empty (0 : ℂ)) (by simp)

/-- **The disc stays in the strip** of half width one. -/
theorem abs_im_le_one_of_lensLoop {F : ℂ → ℂ} (h : IsLensLoop F) :
    ∀ z ∈ closedBall (0 : ℂ) 1, |(F z).im| ≤ 1 := by
  have hb : ∀ z : ℂ, ‖z‖ = 1 → |(F z).im| ≤ 1 := fun z hz => by
    rcases le_total 0 z.re with hre | hre
    · simp [h.im_eq_zero z hz hre]
    · rw [h.im_eq_height z hz hre]
      exact abs_lensHeight_le_one _
  have key : ∀ c : ℂ, c = I ∨ c = -I → ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖Complex.exp (c * F z)‖ ≤ Real.exp 1 := by
    intro c hc z hz
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (f := fun z => Complex.exp (c * F z)) ⟨(h.differentiableOn.const_mul c).cexp, ?_⟩ ?_
      (by rwa [closure_ball (0 : ℂ) one_ne_zero])
    · rw [closure_ball (0 : ℂ) one_ne_zero]
      exact (continuousOn_const.mul h.continuousOn).cexp
    · intro w hw
      rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hw
      rw [Complex.norm_exp, Real.exp_le_exp]
      rcases abs_le.1 (hb w hw) with ⟨h1, h2⟩
      rcases hc with rfl | rfl <;> simp <;> linarith
  intro z hz
  have h1 := key I (Or.inl rfl) z hz
  have h2 := key (-I) (Or.inr rfl) z hz
  rw [Complex.norm_exp, Real.exp_le_exp] at h1 h2
  simp at h1 h2
  exact abs_le.2 ⟨by linarith, h2⟩

end FloerAnalysis.OneHandle
