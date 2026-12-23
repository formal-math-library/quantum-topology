/-
A Morse function for a family of planar fields.
-/
import Canon.Lemmas.ComplementaryLemmas.ZPath.SlideComplex.Manifolds

/-!
# The function in the fibres

A function on the plane with the saddles `p = (0, 0)` and `q = (1, 0)` and the minima `(1, 1)` and
`(1, -1)`. It decreases along the fields of the family over `-1 ≤ b ≤ 1`, at least where this is
needed.

## Main results

* `ComplementaryLemmas.ZPath.SlideComplex.mem_fiberwiseCriticalSet_iff`: the critical points.
* `ComplementaryLemmas.ZPath.SlideComplex.isCriticalLocus_iff`: the critical loci.
* `ComplementaryLemmas.ZPath.SlideComplex.morseIndex_fiberRep`: the indices.
* `ComplementaryLemmas.ZPath.SlideComplex.eq_mid`: over `1` and `-1`, the descending manifold of `p` meets
  one level in one point.
-/

open Set Filter Bundle Manifold
open scoped Topology

noncomputable section

namespace ComplementaryLemmas.ZPath.SlideComplex

open HandleSlide (Tot lin lin_eq_zero_iff secondDerivInChart_apply)

/-- A function that grows from `0` at `0` to `1` at `1`. -/
def step (x : ℝ) : ℝ := x ^ 2 / (x ^ 2 + (1 - x) ^ 2)

/-- The denominator of `step` is positive. -/
theorem denom_pos (x : ℝ) : 0 < x ^ 2 + (1 - x) ^ 2 := by nlinarith [sq_nonneg (2 * x - 1)]

/-- The derivative of `step`. -/
theorem hasDerivAt_step (x : ℝ) :
    HasDerivAt step (2 * x * (1 - x) / (x ^ 2 + (1 - x) ^ 2) ^ 2) x := by
  have h := (denom_pos x).ne'
  refine ((hasDerivAt_pow 2 x).div
    ((hasDerivAt_pow 2 x).add (((hasDerivAt_id x).const_sub 1).pow 2)) h).congr_deriv ?_
  simp only [id]
  norm_num
  field_simp
  ring

theorem step_zero : step 0 = 0 := by simp [step]

theorem step_one : step 1 = 1 := by simp [step]

theorem step_nonneg (x : ℝ) : 0 ≤ step x := div_nonneg (sq_nonneg _) (denom_pos x).le

/-- The function in each fibre. -/
def val (w : Fin 2 → ℝ) : ℝ := w 1 ^ 2 / 2 - step (w 0) * (1 + w 1 ^ 2 - w 1 ^ 4 / 4)

/-- The function on the total space. -/
def f (z : Tot) : ℝ := val z.2

/-- The value at `p`. -/
theorem val_zero : val ![0, 0] = 0 := by simp [val, step_zero]

/-- The values on the line `x = 1`. -/
theorem val_one (y : ℝ) : val ![1, y] = -1 - y ^ 2 / 2 + y ^ 4 / 4 := by
  simp [val, step_one]
  ring

/-- The derivative of the function in the direction of `x`. -/
def valX (w : Fin 2 → ℝ) : ℝ :=
  -(2 * w 0 * (1 - w 0) * ((1 + w 1 ^ 2 - w 1 ^ 4 / 4) / (w 0 ^ 2 + (1 - w 0) ^ 2) ^ 2))

/-- The derivative of the function in the direction of `y`. -/
def valY (w : Fin 2 → ℝ) : ℝ := w 1 - step (w 0) * (2 * w 1 - w 1 ^ 3)

/-- The derivative of the function in the fibres. -/
theorem hasFDerivAt_val (w : Fin 2 → ℝ) : HasFDerivAt val (lin (valX w) (valY w)) w := by
  have hx := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) w
  have hy := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) w
  have hs := (hasDerivAt_step (w 0)).comp_hasFDerivAt w hx
  refine (((hy.pow 2).mul_const (1 / 2)).sub (hs.mul (((hy.pow 2).const_add 1).sub
    ((hy.pow 4).mul_const (1 / 4))))).congr_fderiv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun w ↦ ?_)
  · ext v
    simp [lin, valX, valY]
    ring
  · simp [val]
    ring

/-- The critical points: the saddles `p` and `q` and the two minima. -/
def crit : Fin 4 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![1, 1], ![1, -1]]

theorem eq_of_coords {w : Fin 2 → ℝ} {x y : ℝ} (hx : w 0 = x) (hy : w 1 = y) : w = ![x, y] :=
  funext (Fin.forall_fin_two.2 ⟨hx, hy⟩)

/-- The critical points of the function in the fibres. -/
theorem mem_fiberwiseCriticalSet_iff (z : Tot) : z ∈ fiberwiseCriticalSet f ↔ z.2 ∈ range crit := by
  obtain ⟨b, w⟩ := z
  change fderiv ℝ val w = 0 ↔ w ∈ range crit
  rw [(hasFDerivAt_val w).fderiv, lin_eq_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hd := denom_pos (w 0)
    simp [valX, hd.ne'] at h1
    rw [valY] at h2
    rcases h1 with (h1 | h1) | h1
    · rw [h1, step_zero] at h2
      exact ⟨0, (eq_of_coords h1 (by linarith)).symm⟩
    · have h1' : w 0 = 1 := by linarith
      rw [h1', step_one] at h2
      have h3 : w 1 * ((w 1 - 1) * (w 1 + 1)) = 0 := by linear_combination h2
      rcases mul_eq_zero.1 h3 with h3 | h3
      · exact ⟨1, (eq_of_coords h1' h3).symm⟩
      rcases mul_eq_zero.1 h3 with h3 | h3
      · exact ⟨2, (eq_of_coords h1' (by linarith)).symm⟩
      · exact ⟨3, (eq_of_coords h1' (by linarith)).symm⟩
    · exfalso
      have h4 : 4 < w 1 ^ 2 := by nlinarith [sq_nonneg (w 1)]
      have h5 : w 1 * (1 + step (w 0) * (w 1 ^ 2 - 2)) = 0 := by linear_combination h2
      rcases mul_eq_zero.1 h5 with h5 | h5
      · rw [h5] at h4
        norm_num at h4
      · nlinarith [mul_nonneg (step_nonneg (w 0)) (show 0 ≤ w 1 ^ 2 - 2 by linarith)]
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [crit, valX, valY, step_zero, step_one] <;> norm_num

/-- The critical loci are the four lines through the critical points. -/
theorem isCriticalLocus_iff {S : Set Tot} :
    IsCriticalLocus f S ↔ ∃ i, S = locus (crit i) :=
  (HandleSlide.isCriticalLocus_iff (countable_range crit) mem_fiberwiseCriticalSet_iff).trans
    exists_range_iff

/-- The second derivative of the function of the fibres at a critical point. -/
theorem secondDerivInChart_val {w : Fin 2 → ℝ} (hw : w 0 * (1 - w 0) = 0) (v : Fin 2 → ℝ) :
    secondDerivInChart 𝓘(ℝ, Fin 2 → ℝ) val w v v =
      -(2 * (1 - 2 * w 0) * (1 + w 1 ^ 2 - w 1 ^ 4 / 4)) * v 0 ^ 2 +
        (1 - step (w 0) * (2 - 3 * w 1 ^ 2)) * v 1 ^ 2 := by
  have hx := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) w
  have hy := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) w
  have hs := (hasDerivAt_step (w 0)).comp_hasFDerivAt w hx
  have h1 : DifferentiableAt ℝ (fun w : Fin 2 → ℝ ↦
      (1 + w 1 ^ 2 - w 1 ^ 4 / 4) / (w 0 ^ 2 + (1 - w 0) ^ 2) ^ 2) w := by
    have := (denom_pos (w 0)).ne'
    fun_prop (disch := simpa)
  have h3 : w 0 ^ 2 + (1 - w 0) ^ 2 = 1 := by linear_combination (-2) * hw
  have h4 : 2 * w 0 * (1 - w 0) = 0 := by rw [mul_assoc, hw, mul_zero]
  rw [secondDerivInChart_apply hasFDerivAt_val
    (((hx.const_mul 2).mul (hx.const_sub 1)).mul h1.hasFDerivAt).neg
    (hy.sub (hs.mul ((hy.const_mul 2).sub (hy.pow 3))))]
  simp [h3, h4]
  ring

/-- The codimension of the ascending manifold of a critical point, which is its index. -/
def codimA : Fin 4 → ℕ := ![1, 1, 0, 0]

/-- The indices of the critical points. -/
theorem morseIndex_fiberRep (b : ℝ) (i : Fin 4) :
    morseIndex 𝓘(ℝ, Fin 2 → ℝ) (fiberRep f b) (crit i) = codimA i := by
  have key {y : ℝ} (hy : y ^ 2 = 1) : morseIndex 𝓘(ℝ, Fin 2 → ℝ) val ![1, y] = 0 := by
    refine (HandleSlide.morseIndex_eq (V := ⊥) (W := ⊤)
      (fun v hv h0 ↦ absurd ((Submodule.mem_bot ℝ).1 hv) h0) (fun v _ ↦ ?_) (by simp)).trans
      (finrank_bot ℝ _)
    have h4 : y ^ 4 = 1 := by linear_combination (y ^ 2 + 1) * hy
    rw [secondDerivInChart_val (by simp)]
    simp [step_one, hy, h4]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  fin_cases i
  · refine HandleSlide.morseIndex_eq_one (g := val) (w := ![0, 0]) (u := ![1, 0]) (v := ![0, 1])
      ?_ (by simp) ?_ <;> rw [secondDerivInChart_val (by simp)] <;> simp [step_zero]
  · refine HandleSlide.morseIndex_eq_one (g := val) (w := ![1, 0]) (u := ![0, 1]) (v := ![1, 0])
      ?_ (by simp) ?_ <;> rw [secondDerivInChart_val (by simp)] <;> norm_num [step_one]
  · exact key (one_pow 2)
  · exact key (by norm_num)

section Levels

variable {b σ : ℝ} {w : Fin 2 → ℝ}

/-- The rate at which the function changes along the field. -/
def rate (b : ℝ) (w : Fin 2 → ℝ) : ℝ := valX w * vel b w 0 + valY w * vel b w 1

/-- The derivative of the function along a curve in the direction of the field. -/
theorem hasDerivAt_val {c t : ℝ} {w : ℝ → Fin 2 → ℝ} (h : HasDerivAt w (c • vel b (w t)) t) :
    HasDerivAt (fun t ↦ val (w t)) (c * rate b (w t)) t := by
  refine ((hasFDerivAt_val (w t)).comp_hasDerivAt t h).congr_deriv ?_
  simp [lin, rate]

/-- The function decreases along the field. -/
theorem rate_neg (hb : b ^ 2 ≤ 1) (hx : w 0 ∈ Ioo (0 : ℝ) 1) (hy : w 1 ^ 2 ≤ 4)
    (hq : w 0 ^ 2 * w 1 ^ 2 ≤ 1) : rate b w < 0 := by
  have hd := denom_pos (w 0)
  have hx1 : 0 < 1 - w 0 := by linarith [hx.2]
  have ha : 0 < w 0 * (1 - w 0) := mul_pos hx.1 hx1
  have hd1 : w 0 ^ 2 + (1 - w 0) ^ 2 < 1 := by nlinarith
  have hr : 0 < 1 + w 0 ^ 2 * w 1 ^ 2 := by positivity
  set P := (2 * w 0 - 1) * w 1 - w 0 ^ 2 * w 1 ^ 3 with hP
  have e : rate b w * ((w 0 ^ 2 + (1 - w 0) ^ 2) ^ 2 * (1 + w 0 ^ 2 * w 1 ^ 2)) =
      -(2 * (w 0 * (1 - w 0)) ^ 2 * (1 + w 1 ^ 2 - w 1 ^ 4 / 4) * (1 + w 0 ^ 2 * w 1 ^ 2)) -
        (w 0 ^ 2 + (1 - w 0) ^ 2) * (P * (P + 2 * b * (w 0 * (1 - w 0)) *
          (1 - w 0 ^ 2 * w 1 ^ 2) ^ 2)) := by
    rw [rate, valX, valY, vel_zero, vel_one, step, hP]
    field_simp
    ring
  have h1 : 0 ≤ 1 - w 0 ^ 2 * w 1 ^ 2 := by linarith
  have h2 : (1 - w 0 ^ 2 * w 1 ^ 2) ^ 2 ≤ 1 := by
    have : 0 ≤ w 0 ^ 2 * w 1 ^ 2 := by positivity
    nlinarith
  have h0 : 0 ≤ (1 - w 0 ^ 2 * w 1 ^ 2) ^ 2 := sq_nonneg _
  generalize (1 - w 0 ^ 2 * w 1 ^ 2) ^ 2 = Q at e h0 h2
  have h3 : 1 ≤ 1 + w 1 ^ 2 - w 1 ^ 4 / 4 := by nlinarith [sq_nonneg (w 1)]
  generalize 1 + w 1 ^ 2 - w 1 ^ 4 / 4 = h at e h3
  generalize w 0 * (1 - w 0) = a at e ha
  have h4 : -(P * (P + 2 * b * a * Q)) ≤ a ^ 2 := by
    have h5 : b ^ 2 * Q ^ 2 ≤ 1 := by nlinarith [sq_nonneg b]
    nlinarith [sq_nonneg (P + b * a * Q), mul_le_mul_of_nonneg_left h5 (sq_nonneg a)]
  have h6 : 1 ≤ h * (1 + w 0 ^ 2 * w 1 ^ 2) := by
    have : 0 ≤ w 0 ^ 2 * w 1 ^ 2 := by positivity
    nlinarith
  by_contra hneg
  have h7 : 0 ≤ rate b w * ((w 0 ^ 2 + (1 - w 0) ^ 2) ^ 2 * (1 + w 0 ^ 2 * w 1 ^ 2)) :=
    mul_nonneg (not_lt.1 hneg) (by positivity)
  rw [e] at h7
  have h8 : 0 < a ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h6 h8.le, mul_le_mul_of_nonneg_left h4 hd.le]

/-- The descending manifold of `p` over `σ = 1` and `σ = -1` is bounded. -/
theorem sq_snd_le (hσ : σ ^ 2 = 1) (hx : w 0 ∈ Ioo (0 : ℝ) 1) (hq : w 0 ^ 2 * w 1 ^ 2 < 1)
    (hw : downP σ w = 0) : w 1 ^ 2 ≤ 4 := by
  obtain ⟨h0, h1⟩ := hx
  rcases le_total (1 / 2) (w 0) with h | h
  · have : (1 / 2) ^ 2 ≤ w 0 ^ 2 := by gcongr
    nlinarith [sq_nonneg (w 1)]
  · have h2 : (3 * (1 - w 0) * w 1) ^ 2 =
        (w 0 * (3 - 2 * w 0)) ^ 2 * (1 - w 0 ^ 2 * w 1 ^ 2) ^ 2 := by
      rw [downP] at hw
      rw [sub_eq_zero.1 hw]
      linear_combination (w 0 * (3 - 2 * w 0) * (1 - w 0 ^ 2 * w 1 ^ 2)) ^ 2 * hσ
    have h3 : 0 ≤ w 0 * (3 - 2 * w 0) := mul_nonneg h0.le (by linarith)
    have h4 : w 0 * (3 - 2 * w 0) ≤ 1 := by nlinarith
    have h5 : (1 - w 0 ^ 2 * w 1 ^ 2) ^ 2 ≤ 1 := by
      have : 0 ≤ w 0 ^ 2 * w 1 ^ 2 := by positivity
      nlinarith
    have h6 : (w 0 * (3 - 2 * w 0)) ^ 2 ≤ 1 := by nlinarith
    have h7 : (3 * (1 - w 0) * w 1) ^ 2 ≤ 1 := h2 ▸ mul_le_one₀ h6 (sq_nonneg _) h5
    have h8 : 1 ≤ (3 * (1 - w 0)) ^ 2 := by nlinarith
    rw [mul_pow] at h7
    nlinarith [sq_nonneg (w 1)]

/-- The height at which the descending manifold of `p` over `1` crosses the line `x = 1 / 2`. -/
def midHeight : ℝ := height (1 / 2) (2 / 3)

/-- The point of the descending manifold of `p` over `σ = 1` and `σ = -1` on the line
`x = 1 / 2`. -/
def mid (σ : ℝ) : Fin 2 → ℝ := ![1 / 2, σ * midHeight]

/-- The equation of `midHeight`. -/
theorem midHeight_spec : 2 / 3 * (1 - midHeight ^ 2 / 4) = midHeight := by
  have := height_spec (1 / 2) (2 / 3)
  rw [← midHeight] at this
  linear_combination this

theorem midHeight_pos : 0 < midHeight := by
  have := Real.sqrt_nonneg (1 + 4 * (1 / 2) ^ 2 * (2 / 3) ^ 2)
  rw [midHeight, height]
  positivity

theorem midHeight_lt : midHeight < 1 := by
  have := midHeight_spec
  nlinarith [sq_nonneg midHeight]

/-- The value of the function at `mid σ`. -/
theorem val_mid (hσ : σ ^ 2 = 1) : val (mid σ) = -1 / 2 + midHeight ^ 4 / 8 := by
  have h4 : σ ^ 4 = 1 := by linear_combination (σ ^ 2 + 1) * hσ
  have h5 : step (1 / 2) = 1 / 2 := by norm_num [step]
  simp [val, mid, mul_pow, hσ, h4] at h5 ⊢
  rw [h5]
  ring

/-- The point `mid σ` lies on the descending manifold of `p`. -/
theorem mid_mem (hσ : σ ^ 2 = 1) :
    mid σ 0 ∈ Ioo (0 : ℝ) 1 ∧ mid σ 0 ^ 2 * mid σ 1 ^ 2 < 1 ∧ downP σ (mid σ) = 0 := by
  have h0 := midHeight_pos
  have h1 := midHeight_lt
  have h2 := midHeight_spec
  simp only [downP, mid, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, hσ]
  refine ⟨by norm_num, by nlinarith, ?_⟩
  linear_combination σ * (-3 / 2) * h2

/-- The descending manifold of `p` over `σ = 1` and `σ = -1` is a single trajectory, along which the
function decreases. So it meets the level of `mid σ` only there. -/
theorem eq_mid (hσ : σ ^ 2 = 1) (hx : w 0 ∈ Ioo (0 : ℝ) 1) (hq : w 0 ^ 2 * w 1 ^ 2 < 1)
    (hw : downP σ w = 0) (h : val w = val (mid σ)) : w = mid σ := by
  obtain ⟨x, v, hγ, hx0, hv0, hpos, hbot, htop, hv⟩ := exists_trajectory (b := σ) (x₀ := 1 / 2)
    (v₀ := σ * (2 / 3)) (N := 0) (by norm_num) (by ring)
  have hcx : Continuous x := continuous_iff_continuousAt.2 fun t ↦
    (hasDerivAt_pi.1 (hγ t) 0).continuousAt
  have hdown : ∀ t, downP σ ![x t, height (x t) (v t)] = 0 := fun t ↦ by
    have h1 := height_spec (x t) (v t)
    have h2 := (hpos t).1.ne'
    have h3 : 1 - x t ≠ 0 := by linarith [(hpos t).2]
    simp only [downP, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h4 := hv t
    rw [eq_div_iff (by positivity)] at h4
    refine mul_left_cancel₀ h2 ?_
    linear_combination (1 - x t ^ 2 * height (x t) (v t) ^ 2) * h4 - 3 * x t * (1 - x t) * h1
  have hanti : StrictAnti fun t ↦ val ![x t, height (x t) (v t)] :=
    strictAnti_of_hasDerivAt_neg (fun t ↦ hasDerivAt_val (c := 1)
      (w := fun t ↦ ![x t, height (x t) (v t)]) ((one_smul ℝ (vel σ _)).symm ▸ hγ t)) fun t ↦ by
      rw [one_mul]
      exact rate_neg hσ.le (hpos t) (sq_snd_le hσ (hpos t) (sq_height_lt _ _) (hdown t))
        (sq_height_lt _ _).le
  have hmid : ![x 0, height (x 0) (v 0)] = mid σ := by rw [hx0, hv0, height_mul hσ]; rfl
  obtain ⟨t, ht⟩ : ∃ t, x t = w 0 := by
    obtain ⟨s, hs⟩ := (hbot.eventually_lt_const hx.1).exists
    obtain ⟨r, hr⟩ := (htop.eventually_const_lt hx.2).exists
    exact mem_range_of_exists_le_of_exists_ge hcx ⟨s, hs.le⟩ ⟨r, hr.le⟩
  have hwt : w = ![x t, height (x t) (v t)] := by
    have h1 : 1 - w 0 ^ 2 * w 1 ^ 2 ≠ 0 := by linarith
    have h3 : 1 - w 0 ≠ 0 := by linarith [hx.2]
    have h4 := hx.1.ne'
    rw [← height_div hq, hv, ht]
    congr 2
    rw [downP] at hw
    congr 1
    rw [div_eq_div_iff h1 (by positivity)]
    linear_combination w 0 * hw
  have h0 : t = 0 := hanti.injective (by simp only [← hwt, hmid, h])
  rw [hwt, h0, hmid]

end Levels

end ComplementaryLemmas.ZPath.SlideComplex
