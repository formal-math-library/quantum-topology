/-
The shape of the discs of a small free pair over a disc of the diagram.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeProjection
import Canon.Lemmas.FloerAnalysis.LINK.FreeQuotient
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The shape of the discs of a small free pair

The strip is the closed quadrant without the origin by `z = i exp (- π / 2 · i (s + i t))`: the end
`t → -∞` goes to the origin, the edge `s = 0` to the imaginary and `s = 1` to the real axis.  A
disc of the pair of parameter `τ` and factor `l` has the shape of a disc `v` of the diagram and
coefficients `x` when it projects to `v`, its point near the centre has coordinate `l e` where one
is inside and the product of the two is `l Z e` where two are, `Z` their sum and
`e = ± N (-z) / N z` the function from the point over `∓ 1` to itself.

## Main definitions

* `FloerAnalysis.Link.quadrantTime`, `FloerAnalysis.Link.stripTime`: the change of variable.
* `FloerAnalysis.Link.innerQuotient`: the function of the inner point.
* `FloerAnalysis.Link.IsFreeShape`: the shape.

## Main results

* `FloerAnalysis.Link.quadrantTime_stripTime`, `FloerAnalysis.Link.stripTime_quadrantTime`: the
  change of variable is one to one.
* `FloerAnalysis.Link.differentiableAt_comp_stripTime`: it keeps holomorphic functions.
-/

open Set Metric Filter Topology Complex HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Link

/-! ### The change of variable -/

/-- The point of the quadrant of a time of the strip. -/
def quadrantTime (q : ℝ × ℝ) : ℂ :=
  I * exp (-(π / 2 : ℝ) * I * (q.1 + I * q.2))

/-- The time of the strip of a point of the quadrant. -/
def stripTime (z : ℂ) : ℝ × ℝ :=
  ((1 + (2 / π : ℝ) * I * Complex.log z).re, (1 + (2 / π : ℝ) * I * Complex.log z).im)

/-- The two parts of the point. -/
theorem quadrantTime_re_im (q : ℝ × ℝ) :
    (quadrantTime q).re = Real.exp (π / 2 * q.2) * Real.sin (π / 2 * q.1) ∧
      (quadrantTime q).im = Real.exp (π / 2 * q.2) * Real.cos (π / 2 * q.1) := by
  simp [quadrantTime, Complex.exp_re, Complex.exp_im]

/-- The point is `exp` of the logarithm that defines the time. -/
theorem quadrantTime_eq_exp (q : ℝ × ℝ) :
    quadrantTime q = exp ((π / 2 : ℝ) * (q.2 + (1 - q.1) * I)) := by
  conv_rhs => rw [show ((π / 2 : ℝ) : ℂ) * (q.2 + (1 - q.1) * I) =
    -(π / 2 : ℝ) * I * (q.1 + I * q.2) + (π : ℂ) / 2 * I by
      push_cast; linear_combination (π : ℂ) / 2 * (q.2 : ℂ) * Complex.I_mul_I]
  rw [exp_add, exp_pi_div_two_mul_I, quadrantTime]
  ring

/-- Its norm. -/
theorem norm_quadrantTime (q : ℝ × ℝ) : ‖quadrantTime q‖ = Real.exp (π / 2 * q.2) := by
  rw [quadrantTime_eq_exp, norm_exp]
  simp

/-- It is continuous. -/
theorem continuous_quadrantTime : Continuous quadrantTime := by
  unfold quadrantTime
  fun_prop

/-- A time of the strip gives a point of the closed quadrant other than the origin. -/
theorem quadrantTime_mem {q : ℝ × ℝ} (hq : q ∈ strip) :
    quadrantTime q ∈ closedQuadrant \ {0} := by
  obtain ⟨⟨h0, h1⟩, -⟩ := hq
  obtain ⟨hre, him⟩ := quadrantTime_re_im q
  have hπ := Real.pi_pos
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hre]
    exact mul_nonneg (Real.exp_pos _).le
      (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith))
  · rw [him]
    exact mul_nonneg (Real.exp_pos _).le
      (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith))
  · exact mul_ne_zero I_ne_zero (exp_ne_zero _)

/-- The edge `s = 0` is the imaginary axis and the edge `s = 1` the real one. -/
theorem quadrantTime_edges (t : ℝ) :
    (quadrantTime (0, t)).re = 0 ∧ (quadrantTime (1, t)).im = 0 := by
  constructor
  · rw [(quadrantTime_re_im _).1]
    simp
  · rw [(quadrantTime_re_im _).2]
    simp

/-- The time of the point of a time is the time. -/
theorem stripTime_quadrantTime {q : ℝ × ℝ} (hq : q ∈ strip) :
    stripTime (quadrantTime q) = q := by
  obtain ⟨⟨h0, h1⟩, -⟩ := hq
  have hπ := Real.pi_pos
  have hlog : Complex.log (quadrantTime q) = (π / 2 : ℝ) * (q.2 + (1 - q.1) * I) := by
    rw [quadrantTime_eq_exp]
    refine Complex.log_exp ?_ ?_ <;> simp <;> nlinarith
  have hπ' : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  have h : 1 + (2 / π : ℝ) * I * Complex.log (quadrantTime q) = q.1 + q.2 * I := by
    rw [hlog]
    push_cast
    field_simp
    linear_combination (1 - (q.1 : ℂ)) * Complex.I_mul_I
  unfold stripTime
  rw [h]
  simp

/-- The point of the time of a point is the point. -/
theorem quadrantTime_stripTime {z : ℂ} (hz : z ∈ closedQuadrant) (h0 : z ≠ 0) :
    stripTime z ∈ strip ∧ quadrantTime (stripTime z) = z := by
  have hπ := Real.pi_pos
  have ha : 0 ≤ arg z ∧ arg z ≤ π / 2 :=
    ⟨arg_nonneg_iff.2 hz.2, arg_le_pi_div_two_iff.2 (Or.inl hz.1)⟩
  have hs : stripTime z = (1 - 2 / π * arg z, 2 / π * Real.log ‖z‖) := by
    simp [stripTime, log_re, log_im]
    ring
  refine ⟨?_, ?_⟩
  · rw [hs]
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · rw [sub_nonneg, div_mul_eq_mul_div, div_le_one hπ]
      linarith [ha.2]
    · simp only [sub_le_self_iff]
      exact mul_nonneg (by positivity) ha.1
  · rw [hs, quadrantTime_eq_exp]
    conv_rhs => rw [← exp_log h0]
    congr 1
    apply Complex.ext <;> simp [log_re, log_im] <;> field_simp

/-- An interior time gives a point of the open quadrant. -/
theorem quadrantTime_mem_quadrant {q : ℝ × ℝ} (hq : q ∈ interior strip) :
    quadrantTime q ∈ quadrant := by
  have h : q.1 ∈ Ioo (0 : ℝ) 1 := by
    rw [strip, interior_prod_eq, interior_Icc, interior_univ] at hq
    exact hq.1
  obtain ⟨hre, him⟩ := quadrantTime_re_im q
  have hπ := Real.pi_pos
  refine ⟨?_, ?_⟩
  · rw [hre]
    exact mul_pos (Real.exp_pos _)
      (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [h.1]) (by nlinarith [h.2]))
  · rw [him]
    exact mul_pos (Real.exp_pos _)
      (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [h.1], by nlinarith [h.2]⟩)

/-- A point of the open quadrant gives an interior time. -/
theorem stripTime_mem_interior {z : ℂ} (hz : z ∈ quadrant) : stripTime z ∈ interior strip := by
  have h0 : z ≠ 0 := fun h => by simp [h, quadrant] at hz
  obtain ⟨hm, he⟩ := quadrantTime_stripTime ⟨hz.1.le, hz.2.le⟩ h0
  rw [strip, interior_prod_eq, interior_Icc, interior_univ]
  refine ⟨⟨hm.1.1.lt_of_ne fun h => ?_, hm.1.2.lt_of_ne fun h => ?_⟩, mem_univ _⟩
  · have := (quadrantTime_edges (stripTime z).2).1
    rw [show ((0 : ℝ), (stripTime z).2) = stripTime z from Prod.ext h rfl, he] at this
    exact hz.1.ne' this
  · have := (quadrantTime_edges (stripTime z).2).2
    rw [show ((1 : ℝ), (stripTime z).2) = stripTime z from Prod.ext h.symm rfl, he] at this
    exact hz.2.ne' this

/-- The time is continuous on the closed quadrant without the origin. -/
theorem continuousOn_stripTime : ContinuousOn stripTime (closedQuadrant \ {0}) := by
  intro z hz
  have hsl : z ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    rcases hz.1.1.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr fun h' => hz.2 (Complex.ext h.symm h')
  have hl : ContinuousAt (fun z => 1 + (2 / π : ℝ) * I * Complex.log z) z :=
    continuousAt_const.add (continuousAt_const.mul (continuousAt_clog hsl))
  exact ((continuous_re.continuousAt.comp hl).prodMk
    (continuous_im.continuousAt.comp hl)).continuousWithinAt

/-- **Holomorphic in the time is holomorphic in the point.** -/
theorem differentiableAt_comp_stripTime {f : ℝ × ℝ → ℂ} {z : ℂ} (hz : z ∈ quadrant)
    (hd : DifferentiableAt ℝ f (stripTime z))
    (hcr : fderiv ℝ f (stripTime z) (1, 0) + I * fderiv ℝ f (stripTime z) (0, 1) = 0) :
    DifferentiableAt ℂ (f ∘ stripTime) z := by
  set L : ℂ → ℂ := fun z => 1 + (2 / π : ℝ) * I * Complex.log z
  set F : ℂ → ℂ := fun w => f (w.re, w.im)
  have hL : DifferentiableAt ℂ L z :=
    (differentiableAt_log (mem_slitPlane_iff.2 (Or.inl hz.1))).const_mul _ |>.const_add _
  have hF : HasFDerivAt F ((fderiv ℝ f (stripTime z)).comp
      (reCLM.prod imCLM : ℂ →L[ℝ] ℝ × ℝ)) (L z) :=
    HasFDerivAt.comp (g := f) (f := fun w : ℂ => (w.re, w.im)) (L z) hd.hasFDerivAt
      (reCLM.prod imCLM : ℂ →L[ℝ] ℝ × ℝ).hasFDerivAt
  have hFd : DifferentiableAt ℂ F (L z) := by
    refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hF.differentiableAt, ?_⟩
    rw [hF.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, reCLM_apply,
      imCLM_apply, I_re, I_im, one_re, one_im, smul_eq_mul]
    linear_combination fderiv ℝ f (stripTime z) (0, 1) * I_mul_I - I * hcr
  exact hFd.comp z hL

/-! ### The shape -/

/-- The function of the inner point: `- N (-z) / N z` from the point over `-1`, that of `true`,
and `N (-z) / N z` from the one over `1`, the weights those of the parameters `- τ` and `τ`. -/
def innerQuotient (a : Bool) (τ : ℝ) {m : ℕ} (x : Fin m → ℝ) (z : ℂ) : ℂ :=
  if a then -freeQuotient (1 + τ * I) x z else freeQuotient (1 - τ * I) x z

/-- The weight of the polynomial. -/
def innerWeight (a : Bool) (τ : ℝ) : ℂ := if a then 1 + τ * I else 1 - τ * I

/-- The sign of the point. -/
def innerSign (a : Bool) : ℂ := if a then -1 else 1

/-- The function by its weight and sign. -/
theorem innerQuotient_eq (a : Bool) (τ : ℝ) {m : ℕ} (x : Fin m → ℝ) (z : ℂ) :
    innerQuotient a τ x z = innerSign a * freeQuotient (innerWeight a τ) x z := by
  cases a <;> simp [innerQuotient, innerWeight, innerSign]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d m : ℕ}

/-- **The shape of a disc of the pair over a disc `v` of the diagram**, with radius `ρ`, factor
`l`, parameter `τ`, point `a` and coefficients `x`. -/
structure IsFreeShape (c : BoundaryCoordinates X 1) (β : ℝ → ℝ) (ρ l : ℝ) (a : Bool) (τ : ℝ)
    (x : Fin m → ℝ) (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X d))
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X (d + 1))) : Prop where
  /-- It stays in the two regions. -/
  mem : ∀ q ∈ strip, stripForm u q ∈ pairRegion c β ρ ∪ innerRegion c ρ
  /-- It projects to `v`. -/
  projection : ∀ q ∈ strip, freeProjection c β ρ (stripForm u q) = stripForm v q
  /-- The inner point has the coordinate `l e`. -/
  inner : ∀ q ∈ strip, stripForm u q ∈ innerRegion c ρ → ∀ w ∈ points (stripForm u q),
    w ∈ coordDisc c ρ → c.coord 0 w = l * innerQuotient a τ x (quadrantTime q)
  /-- The product of two points is `l e` times their sum, written without division. -/
  pair : ∀ q ∈ strip, stripForm u q ∈ pairRegion c β ρ →
    (discValues c 1 (stripForm u q)).prod * freePoly (innerWeight a τ) x (quadrantTime q) =
      l * innerSign a * pairSum β (discValues c 1 (stripForm u q)) *
        freePoly (innerWeight a τ) x (-quadrantTime q)

end FloerAnalysis.Link

end
