import Canon.Lemmas.Topology.Bruschlinsky
import Canon.Lemmas.Topology.CircleLog
import Canon.Surface.Curve

/-!
# A contractible curve that bounds no disc

On a surface a contractible simple closed curve bounds a disc.  In three dimensions it need not: in
the open solid torus `Circle × ℂ` there is a simple closed curve whose lifts to the universal cover
are the round links of an infinite chain.  Each link can be contracted in the cover, but a disc with
this boundary would lift to disjoint discs, and these would unhook the chain.

* `Checks.ContractibleNoDisc.exists_isContractibleCurve_not_boundsDisk`
-/

open Complex Set Topology
open scoped Real

noncomputable section

namespace Checks.ContractibleNoDisc

/-- The universal cover of the open solid torus, with a screw motion as generator of the covering
translations. -/
def wrap (p : ℂ × ℝ) : Circle × ℂ :=
  (Circle.exp (2 * π * p.2 / 3), p.1 * exp (-(π * p.2 / 6 : ℝ) * I))

/-- The covering map is continuous. -/
theorem continuous_wrap : Continuous wrap := by
  unfold wrap
  fun_prop

/-- One link of the chain, a round circle. -/
def link : C(Circle, ℂ × ℝ) where
  toFun z := ((2 * (z : ℂ).re : ℝ), 2 * (z : ℂ).im)
  continuous_toFun := by
    have h1 : Continuous fun z : Circle => (z : ℂ).re :=
      Complex.continuous_re.comp continuous_subtype_val
    have h2 : Continuous fun z : Circle => (z : ℂ).im :=
      Complex.continuous_im.comp continuous_subtype_val
    exact (Complex.continuous_ofReal.comp (continuous_const.mul h1)).prodMk
      (continuous_const.mul h2)

/-- The screw motion does not change the point of the solid torus. -/
theorem wrap_screw (s t : ℝ) : wrap (s * I, t) = wrap (s, t - 3) := by
  refine Prod.ext ?_ ?_
  · show Circle.exp _ = Circle.exp _
    refine Circle.exp_eq_exp.2 ⟨1, ?_⟩
    push_cast
    ring
  · show (s : ℂ) * I * exp _ = s * exp _
    have : exp (-(π * (t - 3) / 6 : ℝ) * I) = exp (-(π * t / 6 : ℝ) * I) * exp (π / 2 * I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [this, Complex.exp_pi_div_two_mul_I]
    ring

/-- The link stays simple in the solid torus. -/
theorem injective_wrap_link : Function.Injective fun z => wrap (link z) := by
  intro z z' h
  have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe z
    rw [Complex.normSq_apply] at this
    linarith
  have hz' : (z' : ℂ).re ^ 2 + (z' : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe z'
    rw [Complex.normSq_apply] at this
    linarith
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
  have h2 : ((2 * (z : ℂ).re : ℝ) : ℂ) * exp (-(π * (2 * (z : ℂ).im) / 6 : ℝ) * I) =
      ((2 * (z' : ℂ).re : ℝ) : ℂ) * exp (-(π * (2 * (z' : ℂ).im) / 6 : ℝ) * I) :=
    congrArg Prod.snd h
  have hm' : 2 * (z : ℂ).im = 2 * (z' : ℂ).im + 3 * m := by
    have hm2 : 2 * π * (2 * (z : ℂ).im) / 3 = 2 * π * (2 * (z' : ℂ).im) / 3 + m * (2 * π) := hm
    have hpi := Real.pi_ne_zero
    field_simp at hm2
    linarith
  have hexp : exp (-(π * (2 * (z : ℂ).im) / 6 : ℝ) * I) =
      exp (-(π * (2 * (z' : ℂ).im) / 6 : ℝ) * I) * exp (-(π * m / 2 : ℝ) * I) := by
    rw [← Complex.exp_add, hm']
    congr 1
    push_cast
    ring
  rw [hexp, mul_comm (exp _) (exp _), ← mul_assoc, mul_left_inj' (Complex.exp_ne_zero _)] at h2
  have hb : (m : ℝ) ≤ 1 ∧ -1 ≤ (m : ℝ) := by
    have a1 : (z : ℂ).im ≤ 1 := by nlinarith [sq_nonneg (z : ℂ).re]
    have a2 : -1 ≤ (z : ℂ).im := by nlinarith [sq_nonneg (z : ℂ).re]
    have b1 : (z' : ℂ).im ≤ 1 := by nlinarith [sq_nonneg (z' : ℂ).re]
    have b2 : -1 ≤ (z' : ℂ).im := by nlinarith [sq_nonneg (z' : ℂ).re]
    have c1 : (m : ℝ) < 2 := by linarith
    have c2 : -2 < (m : ℝ) := by linarith
    have d1 : m < 2 := by exact_mod_cast c1
    have d2 : -2 < m := by exact_mod_cast c2
    exact ⟨by exact_mod_cast (show m ≤ 1 by omega), by exact_mod_cast (show -1 ≤ m by omega)⟩
  have hm3 : m = 0 ∨ m = 1 ∨ m = -1 := by
    have d1 : m ≤ 1 := by exact_mod_cast hb.1
    have d2 : -1 ≤ m := by exact_mod_cast hb.2
    omega
  have key : ∀ a b : ℝ, (a : ℂ) * I = b → a = 0 ∧ b = 0 := fun a b hab => by
    have h1 := congrArg Complex.re hab
    have h2 := congrArg Complex.im hab
    simp at h1 h2
    exact ⟨h2, h1.symm⟩
  have far : ∀ {a b c d : ℝ}, a = 0 → c = 0 → a ^ 2 + b ^ 2 = 1 → c ^ 2 + d ^ 2 = 1 →
      b = d + 3 / 2 ∨ b = d - 3 / 2 → False := by
    rintro a b c d rfl rfl h1 h2 (rfl | rfl)
    · have : d = -(3 / 4) := by linarith
      rw [this] at h2
      norm_num at h2
    · have : d = 3 / 4 := by linarith
      rw [this] at h2
      norm_num at h2
  rcases hm3 with rfl | rfl | rfl
  · have h3 : 2 * (z : ℂ).re = 2 * (z' : ℂ).re := by
      simp only [Int.cast_zero, mul_zero, zero_div, ofReal_zero, neg_zero, zero_mul,
        Complex.exp_zero, mul_one] at h2
      exact_mod_cast h2
    refine Circle.ext (Complex.ext (by linarith) ?_)
    simp only [Int.cast_zero, mul_zero, add_zero] at hm'
    linarith
  · exfalso
    have he : exp (-(π * (1 : ℤ) / 2 : ℝ) * I) = -I := by
      rw [show -((π * (1 : ℤ) / 2 : ℝ) : ℂ) * I = -(π / 2 * I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    rw [he] at h2
    obtain ⟨a, b⟩ := key (-(2 * (z : ℂ).re)) (2 * (z' : ℂ).re) (by
      rw [← h2]
      push_cast
      ring)
    push_cast at hm'
    exact far (by linarith) (by linarith) hz hz' (Or.inl (by linarith))
  · exfalso
    have he : exp (-(π * (-1 : ℤ) / 2 : ℝ) * I) = I := by
      rw [show -((π * (-1 : ℤ) / 2 : ℝ) : ℂ) * I = π / 2 * I by push_cast; ring,
        Complex.exp_pi_div_two_mul_I]
    rw [he] at h2
    obtain ⟨a, b⟩ := key _ _ h2
    push_cast at hm'
    exact far (by linarith) (by linarith) hz hz' (Or.inr (by linarith))

/-- The curve in the solid torus. -/
def curve : C(Circle, Circle × ℂ) :=
  (⟨wrap, continuous_wrap⟩ : C(ℂ × ℝ, Circle × ℂ)).comp link

/-- On the closed disc every function without zeros has a continuous logarithm. -/
theorem exists_log_disc {F : Metric.closedBall (0 : ℂ) 1 → ℂ} (hF : Continuous F)
    (h0 : ∀ x, F x ≠ 0) :
    ∃ L : Metric.closedBall (0 : ℂ) 1 → ℂ, Continuous L ∧ ∀ x, exp (L x) = F x := by
  obtain ⟨l, hl, h⟩ := CircleLog.exists_continuous_log
    (fun z : ℂ => F ⟨CircleLog.retract z, CircleLog.retract_mem z⟩)
    (hF.comp (CircleLog.continuous_retract.subtype_mk _)) fun z => h0 _
  exact ⟨fun x => l x, hl.comp continuous_subtype_val, fun x =>
    (h x).trans (congrArg F (Subtype.ext (CircleLog.retract_of_mem x.2)))⟩

/-- A circle about `1` with radius `2` winds around the origin. -/
theorem not_exists_log : ¬ ∃ l : Circle → ℂ, Continuous l ∧
    ∀ z : Circle, exp (l z) = 1 + 2 * I * z := by
  rintro ⟨l, hl, h⟩
  obtain ⟨l₁, hl₁, h₁⟩ := CircleLog.exists_log_of_homotopy
    (fun p : unitInterval × Circle => ((1 - p.1 : ℝ) : ℂ) + 2 * I * p.2) (by fun_prop)
    (fun p h0 => by
      have h1 : ‖2 * I * (p.2 : ℂ)‖ = 2 := by simp [Circle.norm_coe]
      have h2 : 2 * I * (p.2 : ℂ) = ((-(1 - p.1 : ℝ) : ℝ) : ℂ) := by
        push_cast at h0 ⊢
        linear_combination h0
      rw [h2, Complex.norm_real, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by linarith [p.1.2.2])]
        at h1
      linarith [p.1.2.1]) l hl fun z => by rw [h]; simp
  refine CircleLog.not_exists_log_sq ⟨fun z => 2 * (l₁ z - log (2 * I)), by fun_prop, fun z => ?_⟩
  have h2 : (2 * I : ℂ) ≠ 0 := by simp
  have h3 : exp (l₁ z) = 2 * I * z := by rw [h₁]; simp
  change exp (2 * (l₁ z - log (2 * I))) = _
  rw [show (2 : ℂ) * (l₁ z - log (2 * I)) = ((2 : ℕ) : ℂ) * (l₁ z - log (2 * I)) by norm_num,
    Complex.exp_nat_mul, Complex.exp_sub, Complex.exp_log h2, h3, mul_div_cancel_left₀ _ h2]

/-- **A contractible curve that bounds no disc.** -/
theorem exists_isContractibleCurve_not_boundsDisk :
    ∃ C : Set (Circle × ℂ), Surface.IsContractibleCurve C ∧ ¬ Surface.BoundsDisk C := by
  have hemb : IsEmbedding curve :=
    (curve.continuous.isClosedEmbedding injective_wrap_link).isEmbedding
  refine ⟨range curve, ⟨curve, hemb, rfl, ?_⟩, ?_⟩
  · exact ((id_nullhomotopic (ℂ × ℝ)).comp_left link).comp_right ⟨wrap, continuous_wrap⟩
  rintro ⟨f, hf, hfC⟩
  have hex : ∀ z : Circle, ∃ x, f x = curve z := fun z => by
    have : curve z ∈ f '' {x | ‖(x : ℂ)‖ = 1} := hfC ▸ mem_range_self z
    obtain ⟨x, -, hx⟩ := this
    exact ⟨x, hx⟩
  choose φ hφ using hex
  have hφc : Continuous φ := hf.continuous_iff.2 (by
    rw [show f ∘ φ = curve from funext hφ]
    exact curve.continuous)
  -- the lift of the disc
  have hf1 : Continuous fun x => ((f x).1 : ℂ) :=
    continuous_subtype_val.comp (continuous_fst.comp hf.continuous)
  obtain ⟨L, hL, hLexp⟩ := exists_log_disc hf1 fun x => Circle.coe_ne_zero _
  have hθ : ∀ x, Circle.exp (L x).im = (f x).1 := fun x => by
    have hre : (L x).re = 0 := by
      have := congrArg norm (hLexp x)
      rw [Complex.norm_exp, Circle.norm_coe, Real.exp_eq_one_iff] at this
      exact this
    refine Circle.ext ?_
    rw [Circle.coe_exp, ← hLexp]
    congr 1
    exact Complex.ext (by simp [hre]) (by simp)
  have hθc : Continuous fun x => (L x).im := Complex.continuous_im.comp hL
  obtain ⟨g, hg, hg'⟩ := Bruschlinsky.exists_isLocallyConstant_of_exp_eq_one
    (⟨fun z : Circle => (L (φ z)).im - 2 * π * (2 * (z : ℂ).im) / 3,
      (hθc.comp hφc).sub (by
        have : Continuous fun z : Circle => (z : ℂ).im :=
          Complex.continuous_im.comp continuous_subtype_val
        fun_prop)⟩ : C(Circle, ℝ)) fun z => by
      change Circle.exp ((L (φ z)).im - 2 * π * (2 * (z : ℂ).im) / 3) = 1
      rw [Circle.exp_sub, hθ, hφ]
      exact div_self' _
  have hn : ∀ z, (L (φ z)).im = 2 * π * (2 * (z : ℂ).im) / 3 + g 1 * (2 * π) := fun z => by
    have h1 : (L (φ z)).im - 2 * π * (2 * (z : ℂ).im) / 3 = g z * (2 * π) := hg' z
    rw [hg.apply_eq_of_preconnectedSpace z 1] at h1
    linarith
  have hpi := Real.pi_ne_zero
  let t : Metric.closedBall (0 : ℂ) 1 → ℝ := fun x => 3 * (L x).im / (2 * π) - 3 * g 1
  let w : Metric.closedBall (0 : ℂ) 1 → ℂ := fun x => (f x).2 * exp ((π * t x / 6 : ℝ) * I)
  have htc : Continuous t := by fun_prop
  have hwc : Continuous w := (continuous_snd.comp hf.continuous).mul (by fun_prop)
  have ht : ∀ z, t (φ z) = 2 * (z : ℂ).im := fun z => by
    simp only [t, hn]
    field_simp
    ring
  have hw : ∀ z, w (φ z) = (2 * (z : ℂ).re : ℝ) := fun z => by
    have h1 : (f (φ z)).2 = (2 * (z : ℂ).re : ℝ) * exp (-(π * (2 * (z : ℂ).im) / 6 : ℝ) * I) :=
      congrArg Prod.snd (hφ z)
    simp only [w, h1, ht]
    rw [mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
  have hwrap : ∀ x, wrap (w x, t x) = f x := fun x => by
    refine Prod.ext ?_ ?_
    · show Circle.exp (2 * π * t x / 3) = (f x).1
      rw [← hθ x]
      refine Circle.exp_eq_exp.2 ⟨-g 1, ?_⟩
      simp only [t]
      push_cast
      field_simp
      ring
    · show w x * exp (-(π * t x / 6 : ℝ) * I) = (f x).2
      simp only [w]
      rw [mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, mul_one]
  -- the next link of the chain is not met
  let F : Metric.closedBall (0 : ℂ) 1 → ℂ := fun x =>
    ((√((w x).im ^ 2 + (t x - 3) ^ 2) - 2 : ℝ) : ℂ) + (w x).re * I
  have hFc : Continuous F := by
    have h1 : Continuous fun x => (w x).im := Complex.continuous_im.comp hwc
    have h2 : Continuous fun x => (w x).re := Complex.continuous_re.comp hwc
    fun_prop
  have hF0 : ∀ x, F x ≠ 0 := by
    intro x hx
    have hre : (w x).re = 0 := by
      have := congrArg Complex.im hx
      simpa [F] using this
    have him : √((w x).im ^ 2 + (t x - 3) ^ 2) = 2 := by
      have := congrArg Complex.re hx
      simp only [F, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Complex.zero_re, add_zero] at this
      linarith
    have hsq : (w x).im ^ 2 + (t x - 3) ^ 2 = 4 := by
      have := Real.sq_sqrt (show 0 ≤ (w x).im ^ 2 + (t x - 3) ^ 2 by positivity)
      rw [him] at this
      linarith
    have hnorm : ‖(⟨(w x).im / 2, (t x - 3) / 2⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
      linarith
    let z : Circle := ⟨⟨(w x).im / 2, (t x - 3) / 2⟩, mem_sphere_zero_iff_norm.2 hnorm⟩
    have h1 : f x = f (φ z) := by
      rw [hφ, ← hwrap x]
      have h2 : w x = ((w x).im : ℂ) * I := Complex.ext (by simp [hre]) (by simp)
      rw [h2, wrap_screw]
      show wrap _ = wrap (((2 * ((w x).im / 2) : ℝ) : ℂ), 2 * ((t x - 3) / 2))
      rw [mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ two_ne_zero]
    have h3 : t (φ z) = 2 * ((t x - 3) / 2) := ht z
    rw [← hf.injective h1] at h3
    linarith
  obtain ⟨l, hl, hlexp⟩ := exists_log_disc hFc hF0
  refine not_exists_log ⟨fun z => l (φ z), hl.comp hφc, fun z => ?_⟩
  have him : (z : ℂ).im ≤ 1 := (Complex.im_le_norm _).trans (Circle.norm_coe z).le
  rw [hlexp]
  simp only [F, hw, ht, Complex.ofReal_im, Complex.ofReal_re]
  rw [show (0 : ℝ) ^ 2 + (2 * (z : ℂ).im - 3) ^ 2 = (3 - 2 * (z : ℂ).im) ^ 2 by ring,
    Real.sqrt_sq (by linarith)]
  refine Complex.ext ?_ ?_
  · simp
    ring
  · simp

end Checks.ContractibleNoDisc

end
