/-
The compactified strip as a square over the closed unit disk.
-/
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.HeegaardFloer.WhitneyPath

/-!
# The compactified strip

The square of the pairs `(τ, s)` maps onto the closed unit disk so that, for `0 < τ < 1`, the pair
`(τ, s)` goes to the point of the strip with coordinates `s + i t`, `t = log (τ / (1 - τ)) / π`,
and the edges `τ = 0`, `τ = 1` go to `-i` and `i`.  In closed form the image is
`-i (q - i τ) / (q + i τ)` with `q = (1 - τ) e^{iπs}`, which is continuous on the whole square.

## Main results

* `FloerAnalysis.GLUB.squarePoint`: the map.
* `FloerAnalysis.GLUB.surjective_squarePoint`, `FloerAnalysis.GLUB.isQuotientMap_squarePoint`.
* `FloerAnalysis.GLUB.squareHomotopy`: it is deformed into `HeegaardFloer.WhitneyPath.strip`
  keeping the two collapsed edges at `-i`, `i` and the two other edges on their arcs.
-/

noncomputable section

open Complex Metric Set Filter Topology
open scoped Real unitInterval

namespace FloerAnalysis.GLUB

open HeegaardFloer

/-- The time `log (τ / (1 - τ)) / π` of the point `τ` of the open interval. -/
def stripTime (τ : ℝ) : ℝ :=
  Real.log (τ / (1 - τ)) / π

/-- The number `1 / (1 + e^{-πt})` in the open interval, of time `t`. -/
def squareTime (t : ℝ) : ℝ :=
  1 / (1 + Real.exp (-(π * t)))

/-- The number `squareTime t` lies in the open unit interval. -/
theorem squareTime_mem (t : ℝ) : squareTime t ∈ Ioo (0 : ℝ) 1 := by
  have h := Real.exp_pos (-(π * t))
  refine ⟨by rw [squareTime]; positivity, ?_⟩
  rw [squareTime, div_lt_one (by positivity)]
  linarith

/-- The time of `squareTime t` is `t`. -/
theorem stripTime_squareTime (t : ℝ) : stripTime (squareTime t) = t := by
  have h : squareTime t / (1 - squareTime t) = Real.exp (π * t) := by
    have hpos := Real.exp_pos (-(π * t))
    rw [squareTime, Real.exp_neg]
    field_simp
    ring
  rw [stripTime, h, Real.log_exp]
  field_simp

/-- In the open interval `squareTime` is inverse to `stripTime`. -/
theorem squareTime_stripTime {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    squareTime (stripTime τ) = τ := by
  have hq : 0 < τ / (1 - τ) := div_pos h0 (sub_pos.2 h1)
  have he : Real.exp (-(π * stripTime τ)) = (1 - τ) / τ := by
    rw [stripTime, mul_div_cancel₀ _ Real.pi_ne_zero, Real.exp_neg, Real.exp_log hq, inv_div]
  rw [squareTime, he]
  field_simp
  ring

/-- The denominator `(1 - τ) e^{iπs} + i τ` does not vanish on the square. -/
theorem squareDenom_ne_zero (p : I × I) :
    (1 - ((p.1 : ℝ) : ℂ)) * cexp (π * Complex.I * (p.2 : ℝ)) + Complex.I * (p.1 : ℝ) ≠ 0 := by
  rcases eq_or_ne (p.1 : ℝ) 0 with h | h
  · simp [h]
  · intro he
    have him := congrArg Complex.im he
    have hsin : 0 ≤ Real.sin (π * (p.2 : ℝ)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le p.2.2.1)
        (mul_le_of_le_one_right Real.pi_pos.le p.2.2.2)
    simp [Complex.exp_im, Complex.exp_re] at him
    have h0 : 0 < (p.1 : ℝ) := lt_of_le_of_ne p.1.2.1 h.symm
    nlinarith [mul_nonneg (sub_nonneg.2 p.1.2.2) hsin]

/-- The complex number `-i (q - i τ) / (q + i τ)`, `q = (1 - τ) e^{iπs}`, of the pair `(τ, s)`. -/
def squarePointFun (p : I × I) : ℂ :=
  -Complex.I * ((1 - ((p.1 : ℝ) : ℂ)) * cexp (π * Complex.I * (p.2 : ℝ)) - Complex.I * (p.1 : ℝ)) /
    ((1 - ((p.1 : ℝ) : ℂ)) * cexp (π * Complex.I * (p.2 : ℝ)) + Complex.I * (p.1 : ℝ))

/-- For `0 < τ < 1` the pair `(τ, s)` goes to the point of the strip of time `stripTime τ`. -/
theorem squarePointFun_eq_stripMap (p : I × I) (h0 : 0 < (p.1 : ℝ)) (h1 : (p.1 : ℝ) < 1) :
    squarePointFun p = stripMap (((p.2 : ℝ) : ℂ) + ((stripTime p.1 : ℝ) : ℂ) * Complex.I) := by
  have hq : 0 < (p.1 : ℝ) / (1 - (p.1 : ℝ)) := div_pos h0 (sub_pos.2 h1)
  have he : Real.exp (-(π * stripTime p.1)) = (1 - (p.1 : ℝ)) / (p.1 : ℝ) := by
    rw [stripTime, mul_div_cancel₀ _ Real.pi_ne_zero, Real.exp_neg, Real.exp_log hq, inv_div]
  have hexp : cexp (π * Complex.I * (((p.2 : ℝ) : ℂ) + ((stripTime p.1 : ℝ) : ℂ) * Complex.I)) =
      ((1 - ((p.1 : ℝ) : ℂ)) / (p.1 : ℝ)) * cexp (π * Complex.I * (p.2 : ℝ)) := by
    rw [show (π : ℂ) * Complex.I * (((p.2 : ℝ) : ℂ) + ((stripTime p.1 : ℝ) : ℂ) * Complex.I) =
      ((-(π * stripTime p.1) : ℝ) : ℂ) + π * Complex.I * (p.2 : ℝ) by
        push_cast
        linear_combination ((π : ℂ) * (stripTime p.1 : ℝ)) * Complex.I_mul_I]
    rw [Complex.exp_add, ← Complex.ofReal_exp, he]
    push_cast
    rfl
  rw [stripMap, hexp, squarePointFun]
  have : ((p.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  field_simp

/-- The square maps into the closed disk. -/
theorem squarePointFun_mem (p : I × I) : squarePointFun p ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff]
  rcases p.1.2.1.eq_or_lt with h0 | h0
  · simp [squarePointFun, ← h0]
  rcases p.1.2.2.eq_or_lt with h1 | h1
  · simp [squarePointFun, h1]
  rw [squarePointFun_eq_stripMap p h0 h1]
  exact norm_stripMap_le (by simpa using p.2.2.1) (by simpa using p.2.2.2)

/-- The map of the square onto the closed disk that collapses the edges `τ = 0`, `τ = 1` and is
the map of the strip in between. -/
def squarePoint : C(I × I, closedBall (0 : ℂ) 1) where
  toFun p := ⟨squarePointFun p, squarePointFun_mem p⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold squarePointFun
    exact Continuous.div (by fun_prop) (by fun_prop) squareDenom_ne_zero

/-- The values of the map of the square. -/
theorem coe_squarePoint (p : I × I) : (squarePoint p : ℂ) = squarePointFun p := rfl

/-- The edge `τ = 0` goes to `-i`. -/
theorem coe_squarePoint_zero (s : I) : (squarePoint (0, s) : ℂ) = -Complex.I := by
  simp [coe_squarePoint, squarePointFun, neg_div]

/-- The edge `τ = 1` goes to `i`. -/
theorem coe_squarePoint_one (s : I) : (squarePoint (1, s) : ℂ) = Complex.I := by
  simp [coe_squarePoint, squarePointFun]

/-- A point of the strip is the image of a pair with `0 < τ < 1`. -/
theorem coe_squarePoint_squareTime (s : I) (t : ℝ) (τ : I) (hτ : (τ : ℝ) = squareTime t) :
    (squarePoint (τ, s) : ℂ) = stripMap (((s : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
  rw [coe_squarePoint, squarePointFun_eq_stripMap _ (hτ ▸ (squareTime_mem t).1)
    (hτ ▸ (squareTime_mem t).2)]
  simp only [hτ, stripTime_squareTime]

/-- The edge `s = 0` goes to the left arc. -/
theorem squarePoint_left (τ : I) :
    ‖(squarePoint (τ, 0) : ℂ)‖ = 1 ∧ (squarePoint (τ, 0) : ℂ).re ≤ 0 := by
  rcases τ.2.1.eq_or_lt with h0 | h0
  · rw [show τ = 0 from Subtype.ext h0.symm, coe_squarePoint_zero]
    simp
  rcases τ.2.2.eq_or_lt with h1 | h1
  · rw [show τ = 1 from Subtype.ext h1, coe_squarePoint_one]
    simp
  rw [coe_squarePoint, squarePointFun_eq_stripMap _ h0 h1]
  exact ⟨norm_stripMap_of_re_eq_zero (by simp), (re_stripMap_neg_of_re_eq_zero (by simp)).le⟩

/-- The edge `s = 1` goes to the right arc. -/
theorem squarePoint_right (τ : I) :
    ‖(squarePoint (τ, 1) : ℂ)‖ = 1 ∧ 0 ≤ (squarePoint (τ, 1) : ℂ).re := by
  rcases τ.2.1.eq_or_lt with h0 | h0
  · rw [show τ = 0 from Subtype.ext h0.symm, coe_squarePoint_zero]
    simp
  rcases τ.2.2.eq_or_lt with h1 | h1
  · rw [show τ = 1 from Subtype.ext h1, coe_squarePoint_one]
    simp
  rw [coe_squarePoint, squarePointFun_eq_stripMap _ h0 h1]
  exact ⟨norm_stripMap_of_re_eq_one (by simp), (re_stripMap_pos_of_re_eq_one (by simp)).le⟩

/-- Every point of the disk comes from the square. -/
theorem surjective_squarePoint : Function.Surjective squarePoint := by
  intro z
  by_cases hp : (z : ℂ) = Complex.I
  · exact ⟨(1, 0), Subtype.ext ((coe_squarePoint_one 0).trans hp.symm)⟩
  by_cases hn : (z : ℂ) = -Complex.I
  · exact ⟨(0, 0), Subtype.ext ((coe_squarePoint_zero 0).trans hn.symm)⟩
  set w := stripInv (z : ℂ)
  refine ⟨(⟨squareTime w.im, Ioo_subset_Icc_self (squareTime_mem _)⟩,
    ⟨w.re, StripDisc.re_stripInv_mem z.2⟩), Subtype.ext ?_⟩
  rw [coe_squarePoint_squareTime _ w.im _ rfl, Complex.re_add_im]
  exact StripDisc.stripMap_stripInv hp hn

/-- The disk is a quotient of the square. -/
theorem isQuotientMap_squarePoint : Topology.IsQuotientMap squarePoint :=
  squarePoint.continuous.isClosedMap.isQuotientMap squarePoint.continuous surjective_squarePoint

/-- The product of the interval with the disk is a quotient of the cube. -/
theorem isQuotientMap_prodMap_squarePoint :
    Topology.IsQuotientMap (Prod.map (id : I → I) squarePoint) :=
  (continuous_id.prodMap squarePoint.continuous).isClosedMap.isQuotientMap
    (continuous_id.prodMap squarePoint.continuous)
    (Function.surjective_id.prodMap surjective_squarePoint)

/-- Away from the two collapsed edges the map of the square is injective. -/
theorem eq_of_squarePoint_eq {p p' : I × I} (h : squarePoint p = squarePoint p') :
    p = p' ∨ (p.1 = 0 ∧ p'.1 = 0) ∨ (p.1 = 1 ∧ p'.1 = 1) := by
  have key : ∀ q : I × I, 0 < (q.1 : ℝ) → (q.1 : ℝ) < 1 →
      halfPlanePoint (squarePoint q : ℂ) =
          cexp (π * Complex.I * (((q.2 : ℝ) : ℂ) + ((stripTime q.1 : ℝ) : ℂ) * Complex.I)) := by
    intro q h0 h1
    rw [coe_squarePoint, squarePointFun_eq_stripMap q h0 h1]
    exact halfPlanePoint_stripMap (exp_pi_I_mul_add_I_ne_zero (by simpa using q.2.2.1) (by simpa using q.2.2.2))
  have hI : halfPlanePoint Complex.I = 0 := by simp [halfPlanePoint]
  have hnI : halfPlanePoint (-Complex.I) = 0 := by simp [halfPlanePoint]
  rcases p.1.2.1.eq_or_lt with a0 | a0
  · rcases p'.1.2.1.eq_or_lt with b0 | b0
    · exact Or.inr (Or.inl ⟨Subtype.ext a0.symm, Subtype.ext b0.symm⟩)
    have e : (squarePoint p' : ℂ) = -Complex.I := by
      rw [← h, show p = (0, p.2) from Prod.ext (Subtype.ext a0.symm) rfl, coe_squarePoint_zero]
    rcases p'.1.2.2.eq_or_lt with b1 | b1
    · rw [show p' = (1, p'.2) from Prod.ext (Subtype.ext b1) rfl, coe_squarePoint_one] at e
      exact absurd e (by simp [Complex.ext_iff]; norm_num)
    exact absurd ((key p' b0 b1).symm.trans (e ▸ hnI)) (Complex.exp_ne_zero _)
  rcases p.1.2.2.eq_or_lt with a1 | a1
  · rcases p'.1.2.2.eq_or_lt with b1 | b1
    · exact Or.inr (Or.inr ⟨Subtype.ext a1, Subtype.ext b1⟩)
    have e : (squarePoint p' : ℂ) = Complex.I := by
      rw [← h, show p = (1, p.2) from Prod.ext (Subtype.ext a1) rfl, coe_squarePoint_one]
    rcases p'.1.2.1.eq_or_lt with b0 | b0
    · rw [show p' = (0, p'.2) from Prod.ext (Subtype.ext b0.symm) rfl, coe_squarePoint_zero] at e
      exact absurd e (by simp [Complex.ext_iff]; norm_num)
    exact absurd ((key p' b0 b1).symm.trans (e ▸ hI)) (Complex.exp_ne_zero _)
  have ka := key p a0 a1
  rcases p'.1.2.1.eq_or_lt with b0 | b0
  · rw [h, show p' = (0, p'.2) from Prod.ext (Subtype.ext b0.symm) rfl, coe_squarePoint_zero,
      hnI] at ka
    exact absurd ka.symm (Complex.exp_ne_zero _)
  rcases p'.1.2.2.eq_or_lt with b1 | b1
  · rw [h, show p' = (1, p'.2) from Prod.ext (Subtype.ext b1) rfl, coe_squarePoint_one, hI] at ka
    exact absurd ka.symm (Complex.exp_ne_zero _)
  have kb := key p' b0 b1
  rw [← h, ka] at kb
  have hn := congrArg norm kb
  rw [Complex.norm_exp, Complex.norm_exp, Real.exp_eq_exp] at hn
  have hT : stripTime p.1 = stripTime p'.1 := by
    simp [Real.pi_ne_zero] at hn
    linarith
  have hS := congrArg Complex.arg kb
  rw [arg_exp_pi_I_mul (by simp; linarith [p.2.2.1]) (by simpa using p.2.2.2),
    arg_exp_pi_I_mul (by simp; linarith [p'.2.2.1]) (by simpa using p'.2.2.2)] at hS
  have hS' : (p.2 : ℝ) = p'.2 := by simpa [Real.pi_ne_zero] using hS
  have hτ : (p.1 : ℝ) = p'.1 := by
    rw [← squareTime_stripTime a0 a1, hT, squareTime_stripTime b0 b1]
  exact Or.inl (Prod.ext (Subtype.ext hτ) (Subtype.ext hS'))

/-- For two numbers of square at most one and `0 ≤ r ≤ 1`, the mean of their complements
`√(1 - y²)` is at most the complement of their mean. -/
theorem mean_sqrt_le {y₀ y₁ r : ℝ} (h₀ : y₀ ^ 2 ≤ 1) (h₁ : y₁ ^ 2 ≤ 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    (1 - r) * √(1 - y₀ ^ 2) + r * √(1 - y₁ ^ 2) ≤ √(1 - ((1 - r) * y₀ + r * y₁) ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  have e₀ := Real.sq_sqrt (sub_nonneg.2 h₀)
  have e₁ := Real.sq_sqrt (sub_nonneg.2 h₁)
  have key : ((1 - r) * √(1 - y₀ ^ 2) + r * √(1 - y₁ ^ 2)) ^ 2 + ((1 - r) * y₀ + r * y₁) ^ 2 =
      1 - r * (1 - r) * ((√(1 - y₀ ^ 2) - √(1 - y₁ ^ 2)) ^ 2 + (y₀ - y₁) ^ 2) := by
    linear_combination (1 - r) * e₀ + r * e₁
  nlinarith [mul_nonneg (mul_nonneg hr.1 (sub_nonneg.2 hr.2))
    (add_nonneg (sq_nonneg (√(1 - y₀ ^ 2) - √(1 - y₁ ^ 2))) (sq_nonneg (y₀ - y₁)))]

/-- The point at the mean height of two points `z₀`, `z₁` whose abscissa is the mean of theirs
moved by `c` times the gap of `mean_sqrt_le`. -/
def chordMean (r c : ℝ) (z₀ z₁ : ℂ) : ℂ :=
  Complex.equivRealProdCLM.symm
    ((1 - r) * z₀.re + r * z₁.re + c * (√(1 - ((1 - r) * z₀.im + r * z₁.im) ^ 2) -
      ((1 - r) * √(1 - z₀.im ^ 2) + r * √(1 - z₁.im ^ 2))),
    (1 - r) * z₀.im + r * z₁.im)

/-- The mean of two points of the closed disk lies in the closed disk, for `|c| ≤ 1`. -/
theorem norm_chordMean_le {r c : ℝ} {z₀ z₁ : ℂ} (h₀ : ‖z₀‖ ≤ 1) (h₁ : ‖z₁‖ ≤ 1)
    (hr : r ∈ Icc (0 : ℝ) 1) (hc : |c| ≤ 1) : ‖chordMean r c z₀ z₁‖ ≤ 1 := by
  have hs : ∀ z : ℂ, ‖z‖ ≤ 1 → z.im ^ 2 ≤ 1 ∧ |z.re| ≤ √(1 - z.im ^ 2) := by
    intro z hz
    have h : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
      have := pow_le_one₀ (n := 2) (norm_nonneg z) hz
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      linarith
    refine ⟨by nlinarith, ?_⟩
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  obtain ⟨a₀, b₀⟩ := hs z₀ h₀
  obtain ⟨a₁, b₁⟩ := hs z₁ h₁
  have hgap := mean_sqrt_le a₀ a₁ hr
  set y := (1 - r) * z₀.im + r * z₁.im with hy
  set A := (1 - r) * √(1 - z₀.im ^ 2) + r * √(1 - z₁.im ^ 2) with hA
  set xr := (1 - r) * z₀.re + r * z₁.re + c * (√(1 - y ^ 2) - A) with hx
  have hy2 : y ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (mul_nonneg hr.1 (sub_nonneg.2 hr.2)) (sq_nonneg (z₀.im - z₁.im)),
      hr.1, hr.2]
  have hxabs : |xr| ≤ √(1 - y ^ 2) := by
    have hG : |c * (√(1 - y ^ 2) - A)| ≤ √(1 - y ^ 2) - A := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hgap)]
      exact mul_le_of_le_one_left (sub_nonneg.2 hgap) hc
    have hM : |(1 - r) * z₀.re + r * z₁.re| ≤ A := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hr.2)]
        exact mul_le_mul_of_nonneg_left b₀ (sub_nonneg.2 hr.2)
      · rw [abs_mul, abs_of_nonneg hr.1]
        exact mul_le_mul_of_nonneg_left b₁ hr.1
    linarith [abs_add_le ((1 - r) * z₀.re + r * z₁.re) (c * (√(1 - y ^ 2) - A))]
  rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  have hx2 : xr * xr ≤ 1 - y ^ 2 := by
    nlinarith [abs_le.1 hxabs, Real.sq_sqrt (sub_nonneg.2 hy2), abs_nonneg xr,
      sq_abs xr, Real.sqrt_nonneg (1 - y ^ 2)]
  simp only [chordMean, Complex.equivRealProdCLM_symm_apply, ← hy, ← hA, ← hx]
  simp
  nlinarith

/-- For `c = ±1` and two points of the arc on that side, the mean lies on the arc. -/
theorem chordMean_arc {r c : ℝ} {z₀ z₁ : ℂ} (h₀ : ‖z₀‖ = 1) (h₁ : ‖z₁‖ = 1)
    (hc : c = 1 ∨ c = -1) (hr₀ : 0 ≤ c * z₀.re) (hr₁ : 0 ≤ c * z₁.re)
    (hr : r ∈ Icc (0 : ℝ) 1) :
    ‖chordMean r c z₀ z₁‖ = 1 ∧ 0 ≤ c * (chordMean r c z₀ z₁).re := by
  have hs : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ c * z.re →
      z.im ^ 2 ≤ 1 ∧ z.re = c * √(1 - z.im ^ 2) := by
    intro z hz hre
    have h : z.re ^ 2 + z.im ^ 2 = 1 := by
      have : ‖z‖ ^ 2 = 1 := by rw [hz, one_pow]
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      linarith
    refine ⟨by nlinarith, ?_⟩
    rw [show 1 - z.im ^ 2 = z.re ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    rcases hc with rfl | rfl
    · rw [abs_of_nonneg (by linarith), one_mul]
    · rw [abs_of_nonpos (by linarith)]; ring
  obtain ⟨a₀, b₀⟩ := hs z₀ h₀ hr₀
  obtain ⟨a₁, b₁⟩ := hs z₁ h₁ hr₁
  set y := (1 - r) * z₀.im + r * z₁.im with hy
  have hy2 : y ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (mul_nonneg hr.1 (sub_nonneg.2 hr.2)) (sq_nonneg (z₀.im - z₁.im)),
      hr.1, hr.2]
  have hval : chordMean r c z₀ z₁ = ⟨c * √(1 - y ^ 2), y⟩ := by
    rw [chordMean, b₀, b₁]
    apply Complex.ext <;> simp [← hy]
    ring
  have hc2 : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  refine ⟨?_, ?_⟩
  · rw [hval, Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
    simp only
    nlinarith [Real.sq_sqrt (sub_nonneg.2 hy2)]
  · rw [hval]
    simp only
    rw [← mul_assoc, hc2, one_mul]
    exact Real.sqrt_nonneg _

/-- The deformation of `WhitneyPath.strip` into `squarePoint`. -/
def squareHomotopy : C(I × (I × I), closedBall (0 : ℂ) 1) where
  toFun q := ⟨chordMean q.1 (2 * (q.2.2 : ℝ) - 1) (WhitneyPath.strip q.2) (squarePoint q.2),
    mem_closedBall_zero_iff.2 (norm_chordMean_le
      (mem_closedBall_zero_iff.1 (WhitneyPath.strip q.2).2)
      (mem_closedBall_zero_iff.1 (squarePoint q.2).2) q.1.2
      (abs_le.2 ⟨by linarith [q.2.2.2.1], by linarith [q.2.2.2.2]⟩))⟩
  continuous_toFun := by
    have h0 : Continuous fun q : I × (I × I) => ((WhitneyPath.strip q.2 : closedBall (0 : ℂ) 1) : ℂ) :=
      continuous_subtype_val.comp (WhitneyPath.strip.continuous.comp continuous_snd)
    have h1 : Continuous fun q : I × (I × I) => ((squarePoint q.2 : closedBall (0 : ℂ) 1) : ℂ) :=
      continuous_subtype_val.comp (squarePoint.continuous.comp continuous_snd)
    refine Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp ?_) _
    have a0 := Complex.continuous_re.comp h0
    have a1 := Complex.continuous_re.comp h1
    have b0 := Complex.continuous_im.comp h0
    have b1 := Complex.continuous_im.comp h1
    simp only [Function.comp_def] at a0 a1 b0 b1
    fun_prop

/-- The deformation starts at the chord map. -/
theorem squareHomotopy_zero (p : I × I) : squareHomotopy (0, p) = WhitneyPath.strip p := by
  refine Subtype.ext ?_
  show chordMean _ _ _ _ = _
  rw [chordMean]
  apply Complex.ext <;> simp

/-- The deformation ends at the map of the strip. -/
theorem squareHomotopy_one (p : I × I) : squareHomotopy (1, p) = squarePoint p := by
  refine Subtype.ext ?_
  show chordMean _ _ _ _ = _
  rw [chordMean]
  apply Complex.ext <;> simp

/-- The deformation keeps the edge `τ = 0` at `-i`. -/
theorem coe_squareHomotopy_zero (r s : I) :
    (squareHomotopy (r, (0, s)) : ℂ) = -Complex.I := by
  show chordMean _ _ _ _ = _
  rw [chordMean, WhitneyPath.coe_strip_zero, coe_squarePoint_zero]
  apply Complex.ext <;> simp <;> ring_nf
  simp

/-- The deformation keeps the edge `τ = 1` at `i`. -/
theorem coe_squareHomotopy_one (r s : I) :
    (squareHomotopy (r, (1, s)) : ℂ) = Complex.I := by
  show chordMean _ _ _ _ = _
  rw [chordMean, WhitneyPath.coe_strip_one, coe_squarePoint_one]
  apply Complex.ext <;> simp

/-- The deformation keeps the edge `s = 0` on the left arc. -/
theorem squareHomotopy_left (r τ : I) :
    ‖(squareHomotopy (r, (τ, 0)) : ℂ)‖ = 1 ∧ (squareHomotopy (r, (τ, 0)) : ℂ).re ≤ 0 := by
  have h := chordMean_arc (r := (r : ℝ)) (c := -1) (WhitneyPath.norm_strip_left τ)
    (squarePoint_left τ).1 (Or.inr rfl) (by linarith [WhitneyPath.re_strip_left τ])
    (by linarith [(squarePoint_left τ).2]) r.2
  have e : (squareHomotopy (r, (τ, 0)) : ℂ) =
      chordMean r (-1) (WhitneyPath.strip (τ, 0)) (squarePoint (τ, 0)) := by
    show chordMean _ _ _ _ = _
    simp
  rw [e]
  exact ⟨h.1, by linarith [h.2]⟩

/-- The deformation keeps the edge `s = 1` on the right arc. -/
theorem squareHomotopy_right (r τ : I) :
    ‖(squareHomotopy (r, (τ, 1)) : ℂ)‖ = 1 ∧ 0 ≤ (squareHomotopy (r, (τ, 1)) : ℂ).re := by
  have h := chordMean_arc (r := (r : ℝ)) (c := 1) (WhitneyPath.norm_strip_right τ)
    (squarePoint_right τ).1 (Or.inl rfl) (by linarith [WhitneyPath.re_strip_right τ])
    (by linarith [(squarePoint_right τ).2]) r.2
  have e : (squareHomotopy (r, (τ, 1)) : ℂ) =
      chordMean r 1 (WhitneyPath.strip (τ, 1)) (squarePoint (τ, 1)) := by
    show chordMean _ _ _ _ = _
    norm_num
  rw [e]
  exact ⟨h.1, by linarith [h.2]⟩

end FloerAnalysis.GLUB
