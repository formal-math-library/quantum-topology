/-
Turns of a doubly periodic function cut off outside the translates of a disc.
-/
import Canon.Lemmas.EulerStructure.Turns
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Zeros in a disc and turns along lines

Let `V` and `U` be continuous functions on the complex plane, invariant under the translations
by the Gaussian integers, `U` without zeros, which agree outside the translates of an open set
`O` whose compact closure meets none of its translates.  If the zeros of `V` are the translates
of finitely many points `a i` of `O`, and near `a i` the function `V` is `(z - a i) ^ ε i` times
a function with a continuous logarithm, then the turns of `U` along a vertical line are those
of `V` plus `∑ i, ε i * ⌊re (a i) - c⌋`, for the abscissa `c` of the line and `∑ i, ε i = 0`.

The quotient `V / U`, kept on the translates of `O` by the multiples of `i` and replaced by `1`
elsewhere, is compared with the product of the functions `exp (2 π (z - a i)) - 1` to the powers
`ε i`: their quotient extends without zeros, so their turns along any line agree.

## Main results

* `SmoothEulerStructure.hasTurns_eq_add_sum_floor`: the formula.
-/

open Complex Set Metric Filter
open scoped Topology Pointwise

noncomputable section

namespace SmoothEulerStructure

/-- The function `exp (2 π (z - a)) - 1` of period `i`, with simple zeros at `a + i ℤ`. -/
def periodicZero (a z : ℂ) : ℂ := exp (2 * Real.pi * (z - a)) - 1

/-- The function `periodicZero a` is continuous. -/
theorem continuous_periodicZero (a : ℂ) : Continuous (periodicZero a) := by
  unfold periodicZero
  fun_prop

/-- The function `periodicZero a` has period `i`. -/
theorem periodicZero_add_mul_I (a z : ℂ) (m : ℤ) :
    periodicZero a (z + m * I) = periodicZero a z := by
  have e : 2 * (Real.pi : ℂ) * (z + m * I - a) =
      2 * Real.pi * (z - a) + m * (2 * Real.pi * I) := by ring
  rw [periodicZero, periodicZero, e, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- The zeros of `periodicZero a` are the points of `a + i ℤ`. -/
theorem periodicZero_eq_zero_iff {a z : ℂ} :
    periodicZero a z = 0 ↔ ∃ m : ℤ, z = a + m * I := by
  rw [periodicZero, sub_eq_zero, exp_eq_one_iff]
  refine exists_congr fun m => ⟨fun h => ?_, fun h => by rw [h]; ring⟩
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h1 : z - a = m * I := mul_left_cancel₀ hπ (by rw [h]; ring)
  linear_combination h1

/-- Along the vertical line of abscissa `x` the function `periodicZero a` makes one turn if the
line is to the right of `a` and none if it is to the left. -/
theorem hasTurns_periodicZero {a : ℂ} {x : ℝ} (h : a.re ≠ x) :
    HasTurns (fun t : ℝ => periodicZero a (x + t * I)) (if a.re < x then 1 else 0) := by
  obtain ⟨ℓ, hℓc, hℓ, hℓp⟩ := hasTurns_exp_mul_sub_one (sub_ne_zero.2 h.symm)
  simp only [sub_pos] at hℓp
  refine ⟨fun t => ℓ (t - a.im), hℓc.comp (continuous_sub_right a.im), fun t => ?_, fun t => ?_⟩
  · rw [hℓ]
    show _ = exp (2 * Real.pi * ((x : ℂ) + t * I - a)) - 1
    have e : ((x - a.re : ℝ) : ℂ) + ((t - a.im : ℝ) : ℂ) * I = (x : ℂ) + t * I - a := by
      conv_rhs => rw [← re_add_im a]
      push_cast
      ring
    simp only [e]
  · simp only [add_sub_right_comm t 1 a.im]
    exact hℓp _

/-- A continuous function without zero at a point has a continuous logarithm near it. -/
theorem exists_log_near {g : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S) (h0 : (0 : ℂ) ∈ S)
    (hg : ContinuousOn g S) (hg0 : g 0 ≠ 0) :
    ∃ r > 0, ∃ L : ℂ → ℂ, ContinuousOn L (ball 0 r) ∧ ∀ w ∈ ball 0 r, exp (L w) = g w := by
  have h1 : IsOpen (S ∩ (fun w => g w / g 0) ⁻¹' slitPlane) :=
    (hg.div_const _).isOpen_inter_preimage hS isOpen_slitPlane
  obtain ⟨r, hr, hball⟩ := isOpen_iff.1 h1 0 ⟨h0, by simp [hg0]⟩
  refine ⟨r, hr, fun w => log (g w / g 0) + log (g 0),
    (((hg.mono fun w hw => (hball hw).1).div_const _).clog fun w hw => (hball hw).2).add
      continuousOn_const, fun w hw => ?_⟩
  rw [exp_add, exp_log (slitPlane_ne_zero (hball hw).2), exp_log hg0, div_mul_cancel₀ _ hg0]

section Cut

variable {ι : Type*} [Fintype ι]

/-- **Removing zeros.**  Let `H` be a function of period `i` which is continuous and without
zeros off the points `a j + i ℤ` and which has a continuous logarithm on a punctured disc about
each `a j`.  If `a j` and `a k` do not differ by a multiple of `i` for `j ≠ k`, the turns of `H`
along two vertical lines which avoid all the `a j` are equal. -/
theorem eq_of_hasTurns_lines_of_log {H : ℂ → ℂ} {a : ι → ℂ}
    (hH : ContinuousOn H {z | ∀ j, periodicZero (a j) z ≠ 0})
    (hH0 : ∀ z, (∀ j, periodicZero (a j) z ≠ 0) → H z ≠ 0)
    (hp : ∀ z (m : ℤ), H (z + m * I) = H z)
    (hsep : ∀ j k (m : ℤ), a j = a k + m * I → j = k)
    (hloc : ∀ j, ∃ r > 0, ∃ L : ℂ → ℂ, ContinuousOn L (ball 0 r \ {0}) ∧
      ∀ w ∈ ball 0 r \ {0}, H (a j + w) = exp (L w))
    {x y : ℝ} (hx : ∀ j, (a j).re ≠ x) (hy : ∀ j, (a j).re ≠ y) {p q : ℤ}
    (hpx : HasTurns (fun t : ℝ => H (x + t * I)) p)
    (hqy : HasTurns (fun t : ℝ => H (y + t * I)) q) : p = q := by
  classical
  set E : ι → ℂ → ℂ := fun j => periodicZero (a j) with hE
  choose r₀ hr₀ L hLc hL using hloc
  -- how small the discs have to be, in the variable `E j z`
  have hline : ∀ c : ℝ, (∀ j, (a j).re ≠ c) → ∀ j,
      ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ t : ℝ, ρ < ‖E j (c + t * I)‖ := by
    intro c hc j
    have hpos : 0 < |Real.exp (2 * Real.pi * (c - (a j).re)) - 1| := by
      rw [abs_pos, sub_ne_zero, ne_eq, Real.exp_eq_one_iff, mul_eq_zero, not_or, sub_eq_zero]
      exact ⟨by positivity, (hc j).symm⟩
    filter_upwards [eventually_lt_nhds hpos] with ρ hρ t
    refine hρ.trans_le ?_
    have h1 := abs_norm_sub_norm_le (exp (2 * Real.pi * ((c : ℂ) + t * I - a j))) 1
    rw [norm_exp, norm_one] at h1
    simpa [hE, periodicZero] using h1
  have hnear : ∀ j, ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ δ : ℂ, ‖δ‖ < ρ →
      log (1 + δ) / (2 * Real.pi) ∈ ball (0 : ℂ) (r₀ j) ∧ 1 + δ ∈ slitPlane := by
    intro j
    have hc : ContinuousAt (fun δ : ℂ => log (1 + δ) / (2 * Real.pi)) 0 :=
      ((continuousAt_const.add continuousAt_id).clog (by simp)).div_const _
    have h1 := hc.preimage_mem_nhds (isOpen_ball.mem_nhds (show _ ∈ ball (0 : ℂ) (r₀ j) by
      simpa using hr₀ j))
    have h2 : ∀ᶠ δ in 𝓝 (0 : ℂ), 1 + δ ∈ slitPlane :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (isOpen_slitPlane.mem_nhds (by simp))
    obtain ⟨ρ₀, hρ₀, h3⟩ := eventually_nhds_iff_ball.1 (Filter.Eventually.and h1 h2)
    filter_upwards [eventually_lt_nhds hρ₀] with ρ hρ δ hδ
    exact h3 δ (mem_ball_zero_iff.2 (hδ.trans hρ))
  have hsep' : ∀ j k, j ≠ k → ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ z, ‖E j z‖ < ρ → ρ ≤ ‖E k z‖ := by
    intro j k hjk
    set c := exp (2 * Real.pi * (a j - a k)) with hc
    have hc1 : c - 1 ≠ 0 := by
      show periodicZero (a k) (a j) ≠ 0
      rw [ne_eq, periodicZero_eq_zero_iff]
      exact fun ⟨m, hm⟩ => hjk (hsep j k m hm)
    have hpos : 0 < ‖c - 1‖ / (1 + ‖c‖) := div_pos (norm_pos_iff.2 hc1) (by positivity)
    filter_upwards [eventually_lt_nhds hpos] with ρ hρ z hj
    by_contra hk
    push Not at hk
    have h2 : c - 1 = E k z - E j z * c := by
      have h3 : E j z * c = exp (2 * Real.pi * (z - a k)) - c := by
        rw [hE, hc]
        simp only [periodicZero, sub_mul, one_mul, ← exp_add]
        congr 2
        ring
      rw [h3]
      simp only [hE, periodicZero]
      ring
    rw [lt_div_iff₀ (by positivity)] at hρ
    have h4 : ‖c - 1‖ ≤ ‖E k z‖ + ‖E j z‖ * ‖c‖ := by
      rw [h2, ← norm_mul]
      exact norm_sub_le _ _
    nlinarith [norm_nonneg c, mul_le_mul_of_nonneg_right hj.le (norm_nonneg c)]
  obtain ⟨ρ, ⟨⟨⟨hρx, hρy⟩, hρn⟩, hρs⟩, hρ⟩ : ∃ ρ,
      ((((∀ j, ∀ t : ℝ, ρ < ‖E j (x + t * I)‖) ∧ ∀ j, ∀ t : ℝ, ρ < ‖E j (y + t * I)‖) ∧
        ∀ j, ∀ δ : ℂ, ‖δ‖ < ρ →
          log (1 + δ) / (2 * Real.pi) ∈ ball (0 : ℂ) (r₀ j) ∧ 1 + δ ∈ slitPlane) ∧
        ∀ j k, j ≠ k → ∀ z, ‖E j z‖ < ρ → ρ ≤ ‖E k z‖) ∧ 0 < ρ := by
    have hall := ((((eventually_all.2 (hline x hx)).and (eventually_all.2 (hline y hy))).and
      (eventually_all.2 hnear)).and (eventually_all.2 fun j => eventually_all.2 fun k =>
        eventually_imp_distrib_left.2 fun hjk => hsep' j k hjk))
    exact ((hall.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  -- the logarithms in the variable `E j z`, and their cut-offs
  set G : ι → ℂ → ℂ := fun j δ => L j (log (1 + δ) / (2 * Real.pi)) with hG
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hw0 : ∀ j (δ : ℂ), ‖δ‖ < ρ → δ ≠ 0 →
      log (1 + δ) / (2 * Real.pi) ∈ ball (0 : ℂ) (r₀ j) \ {0} := by
    intro j δ hδ h0
    refine ⟨(hρn j δ hδ).1, fun h => h0 ?_⟩
    have h1 := exp_log (slitPlane_ne_zero (hρn j δ hδ).2)
    rw [mem_singleton_iff, div_eq_zero_iff, or_iff_left hπ] at h
    rw [h, exp_zero] at h1
    linear_combination -h1
  have hHG : ∀ j z, ‖E j z‖ < ρ → E j z ≠ 0 → H z = exp (G j (E j z)) := by
    intro j z hz h0
    set w := log (1 + E j z) / (2 * Real.pi) with hw
    obtain ⟨m, hm⟩ : ∃ m : ℤ, z = a j + w + m * I := by
      have h1 : exp (2 * Real.pi * w) = exp (2 * Real.pi * (z - a j)) := by
        rw [hw, mul_div_cancel₀ _ hπ, exp_log (slitPlane_ne_zero (hρn j _ hz).2)]
        simp [hE, periodicZero]
      obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h1.symm
      refine ⟨m, ?_⟩
      have h2 : z - a j = w + m * I := mul_left_cancel₀ hπ (by rw [hm]; ring)
      linear_combination h2
    rw [hm, hp, hL j _ (hw0 j _ hz h0)]
    rw [← hm]
  set χ : ℝ → ℝ := fun s => max 0 (min 1 (3 * s / ρ - 1)) with hχ
  have hχc : Continuous χ := by fun_prop
  have hχ0 : ∀ s < ρ / 3, χ s = 0 := fun s hs => by
    have : 3 * s / ρ - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hρ]
      linarith
    exact max_eq_left ((min_le_right _ _).trans this)
  have hχ1 : ∀ s, 2 * ρ / 3 < s → χ s = 1 := fun s hs => by
    have : 1 ≤ 3 * s / ρ - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hρ]
      linarith
    simp [hχ, min_eq_left this]
  have hK : ∀ j, ContinuousOn (fun δ => (χ ‖δ‖ : ℂ) * G j δ) (ball 0 ρ) := by
    intro j δ hδ
    by_cases h0 : δ = 0
    · subst h0
      refine (continuousAt_const (y := (0 : ℂ))).continuousWithinAt.congr_of_eventuallyEq ?_
        (by simp [hχ0 0 (by linarith)])
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) (div_pos hρ three_pos))]
        with δ hδ
      simp [hχ0 _ (mem_ball_zero_iff.1 hδ)]
    · have hδ' := mem_ball_zero_iff.1 hδ
      have h1 : ContinuousAt (G j) δ := by
        refine ((hLc j).continuousAt ?_).comp
          (((continuousAt_const.add continuousAt_id).clog (hρn j δ hδ').2).div_const _)
        exact (isOpen_ball.sdiff isClosed_singleton).mem_nhds (hw0 j δ hδ' h0)
      exact ((continuous_ofReal.comp (hχc.comp continuous_norm)).continuousAt.mul
        h1).continuousWithinAt
  -- the function without zeros
  let H' : ℂ → ℂ := fun z => if ∀ j, 2 * ρ / 3 < ‖E j z‖ then H z
    else exp (∑ j, if ‖E j z‖ < ρ then (χ ‖E j z‖ : ℂ) * G j (E j z) else 0)
  have hnear' : ∀ j z, ‖E j z‖ < ρ → H' z = exp ((χ ‖E j z‖ : ℂ) * G j (E j z)) := by
    intro j z hz
    by_cases hB : ∀ j, 2 * ρ / 3 < ‖E j z‖
    · have h0 : E j z ≠ 0 := fun h => by
        have := hB j
        rw [h, norm_zero] at this
        linarith
      simp only [H', if_pos hB]
      rw [hHG j z hz h0, hχ1 _ (hB j), ofReal_one, one_mul]
    · simp only [H', if_neg hB]
      rw [Finset.sum_eq_single j (fun k _ hk => if_neg (not_lt.2 (hρs j k (Ne.symm hk) z hz)))
        (fun h => absurd (Finset.mem_univ j) h), if_pos hz]
  have hfar : ∀ z, (∀ j, 2 * ρ / 3 < ‖E j z‖) → H' z = H z := fun z h => if_pos h
  have hne : ∀ z, (∀ j, 2 * ρ / 3 < ‖E j z‖) → ∀ j, E j z ≠ 0 := fun z h j h0 => by
    have := h j
    rw [h0, norm_zero] at this
    linarith
  have hEc : ∀ j, Continuous (E j) := fun j => continuous_periodicZero _
  have hH'c : Continuous H' := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : ∃ j, ‖E j z‖ < ρ
    · obtain ⟨j, hj⟩ := hz
      have ho : {z | ‖E j z‖ < ρ} ∈ 𝓝 z :=
        (isOpen_lt (hEc j).norm continuous_const).mem_nhds hj
      refine ContinuousAt.congr ?_ (eventually_of_mem ho fun w hw => (hnear' j w hw).symm)
      have h1 := (hK j).continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hj))
      exact (continuous_exp.continuousAt).comp
        (ContinuousAt.comp (g := fun δ => (χ ‖δ‖ : ℂ) * G j δ) h1 (hEc j).continuousAt)
    · push Not at hz
      have hB : ∀ j, 2 * ρ / 3 < ‖E j z‖ := fun j => by linarith [hz j]
      have ho : IsOpen {w | ∀ j, 2 * ρ / 3 < ‖E j w‖} := by
        rw [ofPred_forall]
        exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (hEc j).norm
      refine ContinuousAt.congr ((hH.mono fun w hw => hne w hw).continuousAt (ho.mem_nhds hB))
        (eventually_of_mem (ho.mem_nhds hB) fun w hw => (hfar w hw).symm)
  have hH'0 : ∀ z, H' z ≠ 0 := fun z => by
    by_cases hB : ∀ j, 2 * ρ / 3 < ‖E j z‖
    · rw [hfar z hB]
      exact hH0 z (hne z hB)
    · simp only [H', if_neg hB]
      exact exp_ne_zero _
  have hH'p : ∀ z, H' (z + I) = H' z := fun z => by
    have h1 : H (z + I) = H z := by simpa using hp z 1
    have h2 : ∀ j, E j (z + I) = E j z := fun j => by
      simpa [hE] using periodicZero_add_mul_I (a j) z 1
    simp only [H', h1, h2]
  have hon : ∀ c : ℝ, (∀ j, ∀ t : ℝ, ρ < ‖E j (c + t * I)‖) → ∀ t : ℝ,
      H (c + t * I) = H' (c + t * I) := fun c hc t =>
    (hfar _ fun j => by linarith [hc j t]).symm
  exact eq_of_hasTurns_lines hH'c hH'0 hH'p (hpx.congr (hon x hρx)) (hqy.congr (hon y hρy))

/-- The number of integers of `[-K, K]` greater than `b`, for `b` in this interval. -/
theorem card_filter_lt_intCast {b : ℝ} {K : ℤ} (hb : -(K : ℝ) ≤ b) (hb' : b < K) :
    ((Finset.Icc (-K) K).filter fun k : ℤ => b < k).card = K - ⌊b⌋ := by
  have h1 : ((Finset.Icc (-K) K).filter fun k : ℤ => b < k) = Finset.Icc (⌊b⌋ + 1) K := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨-, h2⟩, h3⟩
      exact ⟨Int.floor_lt.2 h3, h2⟩
    · rintro ⟨h2, h3⟩
      have h4 : -K ≤ ⌊b⌋ := Int.le_floor.2 (by push_cast; linarith)
      exact ⟨⟨by omega, h3⟩, Int.floor_lt.1 h2⟩
  have h5 : ⌊b⌋ < K := Int.floor_lt.2 hb'
  rw [h1, Int.card_Icc, Int.toNat_of_nonneg (by omega)]
  ring

/-- **Turns of a function cut off outside a disc.**  Let `V` and `U` be invariant under the
translations by the Gaussian integers, with `U` without zeros, and agree outside the translates
of `O`.  Let the zeros of `V` be the translates of the points `a j` of `O`, of local index
`ε j` with `∑ j, ε j = 0`.  Along the vertical line of abscissa `c` the turns of `U` are those of
`V` plus `∑ j, ε j * ⌊re (a j) - c⌋`. -/
theorem hasTurns_eq_add_sum_floor {V U : ℂ → ℂ} (hV : Continuous V) (hU : Continuous U)
    (hU0 : ∀ z, U z ≠ 0) (hVp : ∀ z (k m : ℤ), V (z + k + m * I) = V z)
    (hUp : ∀ z (k m : ℤ), U (z + k + m * I) = U z)
    {O D : Set ℂ} (hO : IsOpen O) (hD : IsCompact D) (hOD : O ⊆ D)
    (hdisj : ∀ z ∈ D, ∀ k m : ℤ, z + k + m * I ∈ D → k = 0 ∧ m = 0)
    (hout : ∀ z, (∀ k m : ℤ, z + k + m * I ∉ O) → V z = U z)
    {a : ι → ℂ} {ε : ι → ℤ} (haO : ∀ j, a j ∈ O) (ha : Function.Injective a)
    (hzero : ∀ z, V z = 0 → ∃ j, ∃ k m : ℤ, z = a j + k + m * I)
    (hloc : ∀ j, ∃ r > 0, ∃ ℓ : ℂ → ℂ, ContinuousOn ℓ (ball 0 r \ {0}) ∧
      ∀ w ∈ ball 0 r \ {0}, V (a j + w) = exp (ℓ w) * w ^ ε j)
    (hε : ∑ j, ε j = 0) {c : ℝ} (hc : ∀ j (k : ℤ), (a j).re + k ≠ c) {N n : ℤ}
    (hN : HasTurns (fun t : ℝ => V (c + t * I)) N)
    (hn : HasTurns (fun t : ℝ => U (c + t * I)) n) :
    n = N + ∑ j, ε j * ⌊(a j).re - c⌋ := by
  classical
  set q : ℂ → ℂ := fun z => V z / U z with hq
  have hqc : Continuous q := hV.div₀ hU hU0
  have hqp : ∀ z (k m : ℤ), q (z + k + m * I) = q z := fun z k m => by simp [hq, hVp, hUp]
  have hqp' : ∀ z (m : ℤ), q (z + m * I) = q z := fun z m => by simpa using hqp z 0 m
  -- the function `Q`: `q` on the translates of `O` by multiples of `i`, one elsewhere
  let O' : Set ℂ := {z | ∃ m : ℤ, z + m * I ∈ O}
  let Q : ℂ → ℂ := fun z => if z ∈ O' then q z else 1
  have hO' : IsOpen O' := by
    rw [show O' = ⋃ m : ℤ, (fun z => z + m * I) ⁻¹' O from ofPred_exists _]
    exact isOpen_iUnion fun m => hO.preimage (continuous_add_const _)
  have hclD : closure O' ⊆ {z | ∃ m : ℤ, z + m * I ∈ D} := by
    have hcl : IsClosed (D + range fun m : ℤ => (m : ℂ) * I) := by
      refine IsClosed.add_left_of_isCompact ?_ hD
      exact (((Homeomorph.mulRight₀ I I_ne_zero).isClosedEmbedding.comp
        (isometry_ofReal.isClosedEmbedding.comp Int.isClosedEmbedding_coe_real)).isClosed_range)
    refine (closure_minimal ?_ hcl).trans ?_
    · rintro z ⟨m, hm⟩
      refine Set.mem_add.2 ⟨_, hOD hm, _, ⟨-m, rfl⟩, ?_⟩
      push_cast
      ring
    · intro z hz
      obtain ⟨d, hd, _, ⟨m, rfl⟩, rfl⟩ := Set.mem_add.1 hz
      exact ⟨-m, by simpa using hd⟩
  have hedge : ∀ z ∈ frontier O', q z = 1 := by
    intro z hz
    obtain ⟨m, hm⟩ := hclD (frontier_subset_closure hz)
    have hnot : z ∉ O' := fun h => (hO'.inter_frontier_eq.subset ⟨h, hz⟩).elim
    have h1 : ∀ k l : ℤ, z + k + l * I ∉ O := fun k l hkl => by
      obtain ⟨h0, -⟩ := hdisj _ hm k (l - m) (by
        convert hOD hkl using 1
        push_cast
        ring)
      subst h0
      exact hnot ⟨l, by simpa using hkl⟩
    rw [hq]
    simp only
    rw [hout z h1, div_self (hU0 z)]
  have hQc : Continuous Q := by
    refine continuous_if (fun z hz => hedge z hz) hqc.continuousOn continuousOn_const
  have hQp : ∀ z (m : ℤ), Q (z + m * I) = Q z := by
    intro z m
    have h1 : z + m * I ∈ O' ↔ z ∈ O' := by
      constructor
      · rintro ⟨l, hl⟩
        exact ⟨m + l, by rw [show z + ((m + l : ℤ) : ℂ) * I = z + m * I + l * I by
          push_cast; ring]; exact hl⟩
      · rintro ⟨l, hl⟩
        exact ⟨l - m, by rw [show z + m * I + ((l - m : ℤ) : ℂ) * I = z + l * I by
          push_cast; ring]; exact hl⟩
    simp only [Q, h1, hqp']
  have hQ0 : ∀ z, Q z = 0 → ∃ j, periodicZero (a j) z = 0 := by
    intro z hz
    by_cases h : z ∈ O'
    · simp only [Q, if_pos h] at hz
      rw [hq] at hz
      simp only [div_eq_zero_iff, or_iff_left (hU0 z)] at hz
      obtain ⟨j, k, m, rfl⟩ := hzero z hz
      obtain ⟨l, hl⟩ := h
      obtain ⟨rfl, -⟩ := hdisj _ (hOD (haO j)) k (m + l) (by
        convert hOD hl using 1
        push_cast
        ring)
      exact ⟨j, periodicZero_eq_zero_iff.2 ⟨m, by simp⟩⟩
    · simp only [Q, if_neg h] at hz
      exact absurd hz one_ne_zero
  have hsep : ∀ j k (m : ℤ), a j = a k + m * I → j = k := by
    intro j k m h
    obtain ⟨-, rfl⟩ := hdisj _ (hOD (haO k)) 0 m (by simpa [← h] using hOD (haO j))
    exact ha (by simpa using h)
  -- the comparison function
  set F : ℂ → ℂ := fun z => ∏ j, periodicZero (a j) z ^ ε j with hF
  set H : ℂ → ℂ := fun z => Q z / F z with hH
  have hFc : ContinuousOn F {z | ∀ j, periodicZero (a j) z ≠ 0} :=
    continuousOn_finsetProd _ fun j _ =>
      (continuous_periodicZero _).continuousOn.zpow₀ _ fun z hz => Or.inl (hz j)
  have hF0 : ∀ z, (∀ j, periodicZero (a j) z ≠ 0) → F z ≠ 0 := fun z hz =>
    Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hz j)
  have hHloc : ∀ j, ∃ r > 0, ∃ L : ℂ → ℂ, ContinuousOn L (ball 0 r \ {0}) ∧
      ∀ w ∈ ball 0 r \ {0}, H (a j + w) = exp (L w) := by
    intro j
    obtain ⟨r₁, hr₁, ℓ, hℓc, hℓ⟩ := hloc j
    obtain ⟨r₂, hr₂, hr₂O⟩ := isOpen_iff.1 hO (a j) (haO j)
    let f : ℂ → ℂ := fun w => exp (2 * Real.pi * w) - 1
    let e : ℂ → ℂ := dslope f 0
    have hfd : HasDerivAt f (2 * Real.pi) 0 := by
      have := ((((hasDerivAt_id (0 : ℂ)).const_mul (2 * Real.pi : ℂ))).cexp).sub_const 1
      simpa [f] using this
    have hec : Continuous e := by
      rw [← continuousOn_univ, continuousOn_dslope univ_mem]
      exact ⟨(by fun_prop : Continuous f).continuousOn, hfd.differentiableAt⟩
    have he0 : e 0 ≠ 0 := by
      show dslope f 0 0 ≠ 0
      rw [dslope_same, hfd.deriv]
      simp [Real.pi_ne_zero]
    have hew : ∀ w : ℂ, periodicZero (a j) (a j + w) = w * e w := fun w => by
      have h1 := sub_smul_dslope f 0 w
      simp only [sub_zero, smul_eq_mul] at h1
      rw [h1]
      simp [periodicZero, f]
    let S : Set ℂ :=
      {w | e w ≠ 0} ∩ ⋂ k : {k : ι // k ≠ j}, {w | periodicZero (a k) (a j + w) ≠ 0}
    have hS : IsOpen S := (isOpen_ne_fun hec continuous_const).inter
      (isOpen_iInter_of_finite fun k => isOpen_ne_fun
        ((continuous_periodicZero _).comp (continuous_const_add _)) continuous_const)
    have h0S : (0 : ℂ) ∈ S := ⟨he0, mem_iInter.2 fun k => by
      rw [mem_ofPred_eq, add_zero, ne_eq, periodicZero_eq_zero_iff]
      exact fun ⟨m, hm⟩ => k.2 (hsep j k m hm).symm⟩
    let g : ℂ → ℂ := fun w => U (a j + w) * (e w ^ ε j *
      ∏ k : {k : ι // k ≠ j}, periodicZero (a k) (a j + w) ^ ε k)
    have hgc : ContinuousOn g S :=
      (hU.comp (continuous_const_add _)).continuousOn.mul
        ((hec.continuousOn.zpow₀ _ fun w hw => Or.inl hw.1).mul (continuousOn_finsetProd _
          fun k _ => (((continuous_periodicZero _).comp
            (continuous_const_add _)).continuousOn).zpow₀ _
            fun w hw => Or.inl (mem_iInter.1 hw.2 k)))
    have hg0 : g 0 ≠ 0 := mul_ne_zero (hU0 _) (mul_ne_zero (zpow_ne_zero _ he0)
      (Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (mem_iInter.1 h0S.2 k)))
    obtain ⟨r₃, hr₃, L₃, hL₃c, hL₃⟩ := exists_log_near hS h0S hgc hg0
    refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), fun w => ℓ w - L₃ w,
      (hℓc.mono ?_).sub (hL₃c.mono ?_), fun w hw => ?_⟩
    · exact sdiff_subset_sdiff_left (ball_subset_ball (min_le_left _ _))
    · exact fun w hw =>
        ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hw.1
    · have hw1 : w ∈ ball (0 : ℂ) r₁ \ {0} := ⟨ball_subset_ball (min_le_left _ _) hw.1, hw.2⟩
      have hwO : a j + w ∈ O' := ⟨0, by
        simpa using hr₂O (show a j + w ∈ ball (a j) r₂ by
          simpa using ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hw.1)⟩
      have hwz : w ^ ε j ≠ 0 := zpow_ne_zero _ (fun h => hw.2 h)
      have hFw : F (a j + w) = w ^ ε j * (e w ^ ε j *
          ∏ k : {k : ι // k ≠ j}, periodicZero (a k) (a j + w) ^ ε k) := by
        rw [hF, ← mul_assoc, ← mul_zpow, ← hew w]
        exact Fintype.prod_eq_mul_prod_subtype_ne _ j
      rw [exp_sub, hL₃ w (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hw.1)]
      simp only [hH, Q, if_pos hwO, hq, hℓ w hw1, hFw, g]
      field_simp
  have hHp : ∀ z (m : ℤ), H (z + m * I) = H z := fun z m => by
    simp [hH, hF, hQp, periodicZero_add_mul_I]
  have hHc : ContinuousOn H {z | ∀ j, periodicZero (a j) z ≠ 0} :=
    hQc.continuousOn.div hFc fun z hz => hF0 z hz
  have hH0 : ∀ z, (∀ j, periodicZero (a j) z ≠ 0) → H z ≠ 0 := fun z hz =>
    div_ne_zero (fun h => by
      obtain ⟨j, hj⟩ := hQ0 z h
      exact hz j hj) (hF0 z hz)
  -- turns of `Q` along a line
  obtain ⟨R, hR⟩ := hD.isBounded.subset_closedBall 0
  have hre : ∀ z ∈ O', |z.re| ≤ R := by
    rintro z ⟨m, hm⟩
    have h1 := mem_closedBall_zero_iff.1 (hR (hOD hm))
    have h2 := abs_re_le_norm (z + m * I)
    simp only [add_re, mul_re, intCast_re, intCast_im, I_re, mul_zero, zero_mul, sub_zero,
      add_zero] at h2
    exact h2.trans h1
  have hx0 : ∀ j, -R - 1 < (a j).re := fun j => by
    have := (abs_le.1 (hre (a j) ⟨0, by simpa using haO j⟩)).1
    linarith
  have hQturn : ∀ x : ℝ, (∀ j, (a j).re ≠ x) →
      HasTurns (fun t : ℝ => Q (x + t * I)) (∑ j, ε j * if (a j).re < x then 1 else 0) := by
    intro x hx
    have hE : ∀ t : ℝ, ∀ j, periodicZero (a j) (x + t * I) ≠ 0 := fun t j h => by
      obtain ⟨m, hm⟩ := periodicZero_eq_zero_iff.1 h
      have := congrArg Complex.re hm
      simp at this
      exact hx j this.symm
    have hQx : ∀ t : ℝ, Q (x + t * I) ≠ 0 := fun t h => by
      obtain ⟨j, hj⟩ := hQ0 _ h
      exact hE t j hj
    obtain ⟨p, hp⟩ := exists_hasTurns (hQc.comp (by fun_prop)) hQx fun t => by
      simp only [Function.comp_apply]
      rw [show (x : ℂ) + ((t + 1 : ℝ) : ℂ) * I = x + t * I + ((1 : ℤ) : ℂ) * I by push_cast; ring,
        hQp]
    have hFx : HasTurns (fun t : ℝ => F (x + t * I))
        (∑ j, ε j * if (a j).re < x then 1 else 0) :=
      HasTurns.prod _ fun j _ => (hasTurns_periodicZero (hx j)).zpow _
    have hleft : HasTurns (fun t : ℝ => H ((-R - 1 : ℝ) + t * I)) 0 := by
      have h1 : HasTurns (fun t : ℝ => F ((-R - 1 : ℝ) + t * I))
          (∑ j, ε j * if (a j).re < -R - 1 then 1 else 0) :=
        HasTurns.prod _ fun j _ => (hasTurns_periodicZero (hx0 j).ne').zpow _
      rw [Finset.sum_eq_zero fun j _ => by rw [if_neg (not_lt.2 (hx0 j).le), mul_zero]] at h1
      have h2 := (HasTurns.const (one_ne_zero (α := ℂ))).mul h1.inv
      rw [neg_zero, add_zero] at h2
      refine h2.congr fun t => ?_
      have h3 : ((-R - 1 : ℝ) : ℂ) + t * I ∉ O' := fun h => by
        have := (abs_le.1 (hre _ h)).1
        simp at this
        linarith
      show 1 * _ = Q _ / F _
      simp only [Q, if_neg h3, one_mul, one_div]
    have hp' : HasTurns (fun t : ℝ => Q (x + t * I)) p := hp
    have hright : HasTurns (fun t : ℝ => H (x + t * I))
        (p + -∑ j, ε j * if (a j).re < x then 1 else 0) :=
      (hp'.mul hFx.inv).congr fun t => (div_eq_mul_inv _ _).symm
    have h0 := eq_of_hasTurns_lines_of_log hHc hH0 hHp hsep hHloc hx
      (fun j => (hx0 j).ne') hright hleft
    rw [← sub_eq_add_neg, sub_eq_zero] at h0
    rwa [← h0]
  -- the turns of `q` along the line
  obtain ⟨K, hK⟩ : ∃ K : ℤ, |c| + R + 1 ≤ K := ⟨_, Int.le_ceil _⟩
  have hqline : ∀ t : ℝ, q (c + t * I) = ∏ k ∈ Finset.Icc (-K) K, Q ((c + k : ℝ) + t * I) := by
    intro t
    set z : ℂ := c + t * I with hz
    have e : ∀ k : ℤ, ((c + k : ℝ) : ℂ) + t * I = z + k := fun k => by
      rw [hz]
      push_cast
      ring
    simp only [e]
    by_cases h : ∃ k m : ℤ, z + k + m * I ∈ O
    · obtain ⟨k, m, hkm⟩ := h
      have hk : k ∈ Finset.Icc (-K) K := by
        have h1 := hre (z + k) ⟨m, hkm⟩
        simp [hz] at h1
        have h2 := abs_le.1 h1
        have h3 := abs_le.1 (le_refl |c|)
        rw [Finset.mem_Icc]
        constructor
        · exact_mod_cast (show ((-K : ℤ) : ℝ) ≤ k by push_cast; linarith)
        · exact_mod_cast (show (k : ℝ) ≤ K by linarith)
      rw [Finset.prod_eq_single_of_mem k hk fun l _ hl => if_neg fun ⟨m', hm'⟩ => hl (by
        obtain ⟨h0, -⟩ := hdisj _ (hOD hkm) (l - k) (m' - m) (by
          convert hOD hm' using 1
          push_cast
          ring)
        omega)]
      simp only [show z + k ∈ O' from ⟨m, hkm⟩, if_true]
      simpa using (hqp z k 0).symm
    · push Not at h
      rw [Finset.prod_eq_one fun k _ => if_neg fun ⟨m, hm⟩ => h k m hm, hq]
      simp only
      rw [hout z h, div_self (hU0 z)]
  have hqturn := (HasTurns.prod (Finset.Icc (-K) K) fun k _ =>
    hQturn (c + k : ℝ) fun j h => hc j (-k) (by push_cast; linarith)).congr fun t => (hqline t).symm
  have hqturn' : HasTurns (fun t : ℝ => q (c + t * I)) (N + -n) :=
    (hN.mul hn.inv).congr fun t => (div_eq_mul_inv _ _).symm
  have key := hqturn'.unique hqturn
  rw [Finset.sum_comm] at key
  have hsum : ∀ j, ∑ k ∈ Finset.Icc (-K) K, ε j * (if (a j).re < c + k then (1 : ℤ) else 0) =
      ε j * K - ε j * ⌊(a j).re - c⌋ := by
    intro j
    have h1 := abs_le.1 (hre (a j) ⟨0, by simpa using haO j⟩)
    have h3 := abs_le.1 (le_refl |c|)
    rw [← mul_sub, ← card_filter_lt_intCast (b := (a j).re - c) (K := K) (by linarith)
      (by linarith), ← Finset.mul_sum, Finset.sum_boole]
    simp only [sub_lt_iff_lt_add']
  simp only [hsum, Finset.sum_sub_distrib, ← Finset.sum_mul, hε, zero_mul] at key
  linarith

end Cut

end SmoothEulerStructure
