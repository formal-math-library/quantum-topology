/-
Faddeev's quantum dilogarithm as a quotient of infinite products.
-/
import Canon.Lemmas.AndersenKashaev.Strip
import Canon.StateIntegral.UnitaryLine
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# The quantum dilogarithm as a quotient of infinite products

Garoufalidis and Kashaev (page 14) define Faddeev's quantum dilogarithm for a parameter `b` with
`Im (b ^ 2) > 0` as the quotient of two infinite products and extend it to the other parameters.
The functions of the library are given by a line integral, which also makes sense for real `b`.
Here the two are compared.  A walk in the strip by steps `ib` upwards and `i / b` downwards, which
stays near the real line and goes to the left, where the function tends to `1`, collects the factors
of the two products.

At some points both products vanish, so the formula is multiplied out.

## Main statements

* `Checks.FaddeevProduct.faddeevPhiC_mul_tprod`: for a parameter in the open first quadrant the
  function is the quotient of the products of the page.
* `Checks.FaddeevProduct.tendsto_faddeevPhiC`: for real `b > 0` the function
  `Complex.faddeevPhiLine b` is the extension: the limit of the functions of parameters near `b`.
-/

open Complex Filter Topology AndersenKashaev
open scoped Real

namespace Checks.FaddeevProduct

variable {a : ℂ}

/-- The product of the first `n` factors of an infinite product of the page: for `s = 1` of the one
in the numerator, for `s = -1` and the inverse parameter of the one in the denominator. -/
noncomputable def partialProd (s a : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∏ j ∈ Finset.range n, (1 + exp (2 * π * a * (z + s * (j + 1 / 2) * a * I)))

/-- The first factor split off. -/
theorem partialProd_succ (s a : ℂ) (n : ℕ) (z : ℂ) :
    partialProd s a (n + 1) z =
      (1 + exp (2 * π * a * (z + s / 2 * a * I))) * partialProd s a n (z + s * a * I) := by
  rw [partialProd, Finset.prod_range_succ', mul_comm, partialProd]
  congr 1
  · push_cast
    ring_nf
  · refine Finset.prod_congr rfl fun j _ => ?_
    push_cast
    ring_nf

/-- The factors have the period `i / a`. -/
theorem partialProd_add_inv (ha : a ≠ 0) (s : ℂ) (n : ℕ) (z : ℂ) :
    partialProd s a n (z + a⁻¹ * I) = partialProd s a n z := by
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [show 2 * (π : ℂ) * a * (z + a⁻¹ * I + s * (j + 1 / 2) * a * I) =
    2 * π * a * (z + s * (j + 1 / 2) * a * I) + 2 * π * I by field_simp; ring,
    exp_add, exp_two_pi_mul_I, mul_one]

/-- The finite products are continuous. -/
theorem continuous_partialProd (s a : ℂ) (n : ℕ) : Continuous (partialProd s a n) := by
  unfold partialProd
  fun_prop

/-- One step upwards in the strip. -/
theorem exp_log_step (ha : 0 < a.re) {z : ℂ} (h : |z.im| < width a / 2)
    (h' : |z.im + a.re| < width a / 2) :
    exp (faddeevPhiLog a z) =
      (1 + exp (2 * π * a * (z + 1 / 2 * a * I))) * exp (faddeevPhiLog a (z + a * I)) := by
  have him : (z + a / 2 * I).im = z.im + a.re / 2 := by simp
  rw [width, abs_lt] at h h'
  have := exp_faddeevPhiLog_sub_half (z := z + a / 2 * I) ha (by
    rw [abs_lt, him]; constructor <;> linarith)
  rw [add_sub_cancel_right, add_assoc, ← add_mul, add_halves] at this
  rw [this]
  ring_nf

/-- The logarithm of the quantum dilogarithm is continuous in the strip. -/
theorem continuousAt_log (ha : 0 < a.re) {z : ℂ} (h : |z.im| < width a / 2) :
    ContinuousAt (faddeevPhiLog a) z :=
  (hasDerivAt_logPhi ha (isHeight_default ha).2 h).continuousAt

/-- **A walk in the strip.** From a point of the strip to another that lies `N` steps `ia` upwards
and `M` steps `i / a` downwards the function changes by the quotient of the two finite products. -/
theorem exp_log_mul (ha : 0 < a.re) (k : ℕ) : ∀ N M : ℕ, N + M = k → ∀ z : ℂ,
    |z.im| < width a / 2 → |z.im + N * a.re - M * a⁻¹.re| < width a / 2 →
      exp (faddeevPhiLog a z) * partialProd (-1) a⁻¹ M z =
        partialProd 1 a N z * exp (faddeevPhiLog a (z + N * a * I - M * a⁻¹ * I)) := by
  have ha' := inv_re_pos ha
  have h0 : a ≠ 0 := AndersenKashaev.ne_zero_of_re_pos ha
  have hw : width a⁻¹ = width a := by rw [width, width, inv_inv, add_comm]
  induction k with
  | zero =>
    rintro N M h z - -
    obtain ⟨rfl, rfl⟩ : N = 0 ∧ M = 0 := by omega
    simp [partialProd]
  | succ k ih =>
    -- from every point off one line exactly one of the two steps stays in the strip
    have key : ∀ N M : ℕ, N + M = k + 1 → ∀ z : ℂ, |z.im| < width a / 2 →
        |z.im + N * a.re - M * a⁻¹.re| < width a / 2 → z.im ≠ (a⁻¹.re - a.re) / 2 →
          exp (faddeevPhiLog a z) * partialProd (-1) a⁻¹ M z =
            partialProd 1 a N z * exp (faddeevPhiLog a (z + N * a * I - M * a⁻¹ * I)) := by
      intro N M h z hz he hne
      have hz' := abs_lt.1 hz
      rw [abs_lt] at he
      rw [width] at he hz'
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨N, rfl⟩ : ∃ n, N = n + 1 := by
          refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
          subst h0
          have : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
          push_cast at he
          nlinarith
        push_cast at he
        have h1 : |z.im + a.re| < width a / 2 := by
          rw [abs_lt, width]; constructor <;> linarith
        have him : (z + a * I).im = z.im + a.re := by simp
        have hi := ih N M (by omega) (z + a * I) (by rwa [him]) (by
          rw [abs_lt, width, him]; constructor <;> linarith)
        have hp := partialProd_add_inv (inv_ne_zero h0) (-1) M z
        rw [inv_inv] at hp
        rw [hp] at hi
        rw [exp_log_step ha hz h1, partialProd_succ, one_mul, mul_assoc, hi]
        push_cast
        ring_nf
      · obtain ⟨M, rfl⟩ : ∃ n, M = n + 1 := by
          refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
          subst h0
          have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
          push_cast at he
          nlinarith
        push_cast at he
        have him : (z - a⁻¹ * I).im = z.im - a⁻¹.re := by simp
        have h1 : |(z - a⁻¹ * I).im| < width a / 2 := by
          rw [him, abs_lt, width]; constructor <;> linarith
        have hi := ih N M (by omega) (z - a⁻¹ * I) h1 (by
          rw [abs_lt, width, him]; constructor <;> linarith)
        have hp := partialProd_add_inv h0 1 N (z - a⁻¹ * I)
        rw [sub_add_cancel] at hp
        have hs := exp_log_step ha' (hw.symm ▸ h1) (by rw [hw, him, sub_add_cancel]; exact hz)
        rw [faddeevPhiLog_inv, faddeevPhiLog_inv, sub_add_cancel] at hs
        rw [← hp, hs] at hi
        rw [partialProd_succ, show z + -1 * a⁻¹ * I = z - a⁻¹ * I by ring,
          show z + -1 / 2 * a⁻¹ * I = z - a⁻¹ * I + 1 / 2 * a⁻¹ * I by ring,
          show z + N * a * I - (M + 1 : ℕ) * a⁻¹ * I =
            z - a⁻¹ * I + N * a * I - M * a⁻¹ * I by push_cast; ring]
        linear_combination hi
    intro N M h z hz he
    rcases ne_or_eq z.im ((a⁻¹.re - a.re) / 2) with hne | heq
    · exact key N M h z hz he hne
    -- the points of that line are limits of others
    have hc : Continuous fun ε : ℝ => z + ε * I := by fun_prop
    have h00 : z + (0 : ℝ) * I = z := by simp
    have him (ε : ℝ) : (z + ε * I).im = z.im + ε := by simp
    have him' (w : ℂ) : (w + N * a * I - M * a⁻¹ * I).im = w.im + N * a.re - M * a⁻¹.re := by simp
    have hl : ContinuousAt (fun ε : ℝ => exp (faddeevPhiLog a (z + ε * I)) *
        partialProd (-1) a⁻¹ M (z + ε * I)) 0 :=
      ((continuousAt_log ha hz).comp_of_eq hc.continuousAt h00).cexp.mul
        ((continuous_partialProd _ _ _).comp hc).continuousAt
    have hr : ContinuousAt (fun ε : ℝ => partialProd 1 a N (z + ε * I) *
        exp (faddeevPhiLog a (z + ε * I + N * a * I - M * a⁻¹ * I))) 0 :=
      ((continuous_partialProd _ _ _).comp hc).continuousAt.mul
        ((continuousAt_log ha (by rwa [him'])).comp_of_eq (by fun_prop) (by rw [h00])).cexp
    have h := tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[>] 0)
      (hl.tendsto.mono_left nhdsWithin_le_nhds) (hr.tendsto.mono_left nhdsWithin_le_nhds) (by
        have e1 : ∀ᶠ ε : ℝ in 𝓝 0, |(z + ε * I).im| < width a / 2 :=
          ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by rwa [h00])
        have e2 : ∀ᶠ ε : ℝ in 𝓝 0, |(z + ε * I).im + N * a.re - M * a⁻¹.re| < width a / 2 :=
          ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by rwa [h00])
        filter_upwards [e1.filter_mono nhdsWithin_le_nhds, e2.filter_mono nhdsWithin_le_nhds,
          self_mem_nhdsWithin] with ε h1 h2 h3
        exact key N M h _ h1 h2 (by rw [him, heq]; simpa using (Set.mem_Ioi.1 h3).ne'))
    simpa only [h00] using h

/-- The finite products converge to the infinite one. -/
theorem tendsto_partialProd {s : ℂ} (h : 0 < (s * a ^ 2).im) (z : ℂ) :
    Tendsto (fun n => partialProd s a n z) atTop
      (𝓝 (∏' j : ℕ, (1 + exp (2 * π * a * (z + s * (j + 1 / 2) * a * I))))) := by
  refine (multipliable_one_add_of_summable ?_).hasProd.tendsto_prod_nat
  have hr : Real.exp (-(2 * π * (s * a ^ 2).im)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have := Real.pi_pos
    nlinarith
  refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left
    (Real.exp (2 * π * (a * z).re - π * (s * a ^ 2).im))).congr fun j => ?_
  rw [norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  have : 2 * (π : ℂ) * a * (z + s * (j + 1 / 2) * a * I) =
      (2 * π : ℝ) * (a * z) + (2 * π * (j + 1 / 2) : ℝ) * (s * a ^ 2 * I) := by
    push_cast
    ring
  rw [this, add_re, re_ofReal_mul, re_ofReal_mul, mul_I_re]
  ring

/-- To the left the logarithm of the quantum dilogarithm decays exponentially. -/
theorem exists_norm_log_le (ha : 0 < a.re) {Y : ℝ} (hY : Y < width a / 2) :
    ∃ C c : ℝ, 0 < c ∧ ∀ z : ℂ, |z.im| ≤ Y →
      ‖faddeevPhiLog a z‖ ≤ C * Real.exp (2 * z.re * c) := by
  obtain ⟨hc, hh⟩ := isHeight_default ha
  obtain ⟨K, hK, hle⟩ := norm_kernel_le ha hh
  refine ⟨K * ∫ t : ℝ, Real.exp (-(width a - 2 * Y) * |t|), _, hc, fun z hz => ?_⟩
  have hi := StateIntegral.integrable_exp_neg_mul_abs (a := width a - 2 * Y) (by linarith)
  refine (MeasureTheory.norm_integral_le_of_norm_le
    (hi.const_mul (K * Real.exp (2 * z.re * (a.re⁻¹ + a⁻¹.re⁻¹)⁻¹)))
    (Eventually.of_forall fun t => (hle z t).trans ?_)).trans (le_of_eq ?_)
  · gcongr
  · rw [MeasureTheory.integral_const_mul]
    ring

/-- The quantum dilogarithm as a quotient of infinite products, in the form that the walk gives. -/
theorem exp_log_mul_tprod (ha : 0 < a.re) (him : 0 < a.im) {z : ℂ} (hz : |z.im| < width a / 2) :
    exp (faddeevPhiLog a z) *
        ∏' j : ℕ, (1 + exp (2 * π * a⁻¹ * (z + -1 * (j + 1 / 2) * a⁻¹ * I))) =
      ∏' j : ℕ, (1 + exp (2 * π * a * (z + 1 * (j + 1 / 2) * a * I))) := by
  have ha' := inv_re_pos ha
  have hn : 0 < normSq a := normSq_pos.2 (AndersenKashaev.ne_zero_of_re_pos ha)
  have h1 : 0 < (1 * a ^ 2).im := by
    rw [one_mul, sq, mul_im]; positivity
  have h2 : 0 < (-1 * a⁻¹ ^ 2).im := by
    rw [neg_one_mul, neg_im, sq, mul_im, inv_im]
    have : 0 < a⁻¹.re * (a.im / normSq a) := by positivity
    rw [neg_div]
    linarith
  -- after `M` steps downwards and `N M` upwards the point is near the real line
  let N (M : ℕ) : ℕ := ⌊(M * a⁻¹.re - z.im) / a.re + 1 / 2⌋₊
  have hM : Tendsto (fun M : ℕ => M * a⁻¹.re - z.im) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const ha')
  have hN : Tendsto N atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_atTop_add_const_right _ _ (hM.atTop_div_const ha))
  let w (M : ℕ) : ℂ := z + N M * a * I - M * a⁻¹ * I
  have hwim (M : ℕ) : (w M).im = z.im + N M * a.re - M * a⁻¹.re := by simp [w]
  have hw : ∀ᶠ M in atTop, |(w M).im| ≤ a.re / 2 := by
    filter_upwards [hM.eventually_ge_atTop 0] with M h0
    have hx : 0 ≤ (M * a⁻¹.re - z.im) / a.re := by positivity
    have h3 := Nat.floor_le (by positivity : 0 ≤ (M * a⁻¹.re - z.im) / a.re + 1 / 2)
    have h4 := Nat.lt_floor_add_one ((M * a⁻¹.re - z.im) / a.re + 1 / 2)
    rw [← sub_le_iff_le_add, le_div_iff₀ ha] at h3
    rw [← lt_sub_iff_add_lt, div_lt_iff₀ ha] at h4
    rw [hwim, abs_le]
    constructor <;> linarith
  have hre : Tendsto (fun M => (w M).re) atTop atBot := by
    have hle (M : ℕ) : (w M).re ≤ z.re - M * (a.im / normSq a) := by
      have : (w M).re = z.re - N M * a.im - M * (a.im / normSq a) := by
        simp [w]; ring
      rw [this]
      have : 0 ≤ N M * a.im := by positivity
      linarith
    exact tendsto_atBot_mono hle <| tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (div_pos him hn)))
  have hlim : Tendsto (fun M => faddeevPhiLog a (w M)) atTop (𝓝 0) := by
    obtain ⟨C, c, hc, hle⟩ := exists_norm_log_le ha (Y := a.re / 2) (by rw [width]; linarith)
    refine squeeze_zero_norm' (hw.mono fun M h => hle _ h) ?_
    simpa using (Real.tendsto_exp_atBot.comp
      ((hre.const_mul_atBot two_pos).atBot_mul_const hc)).const_mul C
  refine tendsto_nhds_unique_of_eventuallyEq
    ((tendsto_partialProd h2 z).const_mul (exp (faddeevPhiLog a z)))
    (by simpa using ((tendsto_partialProd h1 z).comp hN).mul (hlim.cexp)) ?_
  filter_upwards [hw] with M hM
  exact exp_log_mul ha _ (N M) M rfl z hz (hwim M ▸ hM.trans_lt (by rw [width]; linarith))

/-- **The quantum dilogarithm as a quotient of infinite products.** For a parameter `a` in the open
first quadrant, with `c = i (a + 1 / a) / 2`, `q = exp (2πi a ^ 2)` and `q' = exp (-2πi / a ^ 2)`,
the value at a point `z` of the strip, times the product of the `1 - exp (2π (z - c) / a) q' ^ n`,
is the product of the `1 - exp (2πa (z + c)) q ^ n`. -/
theorem faddeevPhiC_mul_tprod (ha : 0 < a.re) (him : 0 < a.im) {z : ℂ}
    (hz : |z.im| < (a + a⁻¹).re / 2) :
    faddeevPhiC a z * ∏' n : ℕ, (1 - exp (2 * π * a⁻¹ * (z - I / 2 * (a + a⁻¹))) *
        exp (-2 * π * I * a⁻¹ ^ 2) ^ n) =
      ∏' n : ℕ, (1 - exp (2 * π * a * (z + I / 2 * (a + a⁻¹))) * exp (2 * π * I * a ^ 2) ^ n) := by
  have h0 : a ≠ 0 := AndersenKashaev.ne_zero_of_re_pos ha
  rw [add_re] at hz
  rw [faddeevPhiC_eq_exp_faddeevPhiLog ha hz]
  have h1 (n : ℕ) : 1 - exp (2 * π * a⁻¹ * (z - I / 2 * (a + a⁻¹))) *
      exp (-2 * π * I * a⁻¹ ^ 2) ^ n =
        1 + exp (2 * π * a⁻¹ * (z + -1 * (n + 1 / 2) * a⁻¹ * I)) := by
    rw [← exp_nat_mul, ← exp_add, show 2 * π * a⁻¹ * (z - I / 2 * (a + a⁻¹)) +
      n * (-2 * π * I * a⁻¹ ^ 2) = 2 * π * a⁻¹ * (z + -1 * (n + 1 / 2) * a⁻¹ * I) - π * I by
        field_simp; ring, exp_sub, exp_pi_mul_I, div_neg, div_one, sub_neg_eq_add]
  have h2 (n : ℕ) : 1 - exp (2 * π * a * (z + I / 2 * (a + a⁻¹))) * exp (2 * π * I * a ^ 2) ^ n =
      1 + exp (2 * π * a * (z + 1 * (n + 1 / 2) * a * I)) := by
    rw [← exp_nat_mul, ← exp_add, show 2 * π * a * (z + I / 2 * (a + a⁻¹)) +
      n * (2 * π * I * a ^ 2) = 2 * π * a * (z + 1 * (n + 1 / 2) * a * I) + π * I by
        field_simp; ring, exp_add, exp_pi_mul_I, mul_neg_one, sub_neg_eq_add]
  simp only [h1, h2]
  exact exp_log_mul_tprod ha him hz

/-- **The extension to real parameters.** On the real line the function of a real parameter `b > 0`
is the limit of the functions of complex parameters near `b`. -/
theorem tendsto_faddeevPhiC {b : ℝ} (hb : 0 < b) (x : ℝ) :
    Tendsto (fun a => faddeevPhiC a x) (𝓝 b) (𝓝 (faddeevPhiLine b x)) := by
  have hre : 0 < (b : ℂ).re := by simpa using hb
  have him (a : ℂ) (ha : 0 < a.re) : |(x : ℂ).im| < width a / 2 := by simpa using width_pos ha
  have hc : ContinuousAt (fun a => exp (faddeevPhiLog a x)) b :=
    (differentiableAt_faddeevPhiLog hre (fun _ _ => differentiableAt_const _)
      (him b hre)).continuousAt.cexp
  have hb' : faddeevPhiLine b x = exp (faddeevPhiLog b x) := by
    rw [← faddeevPhiC_eq_exp_faddeevPhiLog hre (him b hre), faddeevPhiC_ofReal hb, faddeevPhiLine,
      dif_pos hb.ne']
    rfl
  rw [hb']
  refine hc.tendsto.congr' ?_
  filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hre)] with a ha
  exact (faddeevPhiC_eq_exp_faddeevPhiLog ha (him a ha)).symm

end Checks.FaddeevProduct
