/-
The growth of an argument round a rectangle as the sum of the orders inside.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.LocalOrder
import Canon.Lemmas.Topology.RectangleArgumentPrinciple

/-!
# Orders in a rectangle

A continuous function without zeros on a rectangle less finitely many inner points, with an order
at each of them, turns round the boundary as often as the orders add up to.  About each point it is
deformed, through a logarithm of the quotient by the power of the order, to that power.

## Main results

* `BorderedFloer.Strips.Index.boundaryIncrement_eq_sum_order`.
-/

open Set Filter Metric Complex
open scoped Topology Real

noncomputable section

namespace BorderedFloer.Strips.Index

open Adjunction

variable {F : ℂ → ℂ} {p : ℂ} {m : ℤ}

/-- A function with the order `m` is, on a punctured disc, the power times an exponential of a
continuous function. -/
theorem exists_log_punctured (h : HasOrder F p m) :
    ∃ r > (0 : ℝ), ∃ l : ℂ → ℂ, ContinuousOn l (ball p r \ {p}) ∧
      ∀ z ∈ ball p r \ {p}, F z = (z - p) ^ m * exp (l z) := by
  obtain ⟨R, L, hL, he⟩ := h
  set K : ℂ → ℂ := fun w => L w - (m : ℂ) * w with hK
  have hre : ∀ z ∈ ball p (Real.exp R) \ {p}, (log (z - p)).re < R := fun z hz => by
    rw [log_re, Real.log_lt_iff_lt_exp (norm_pos_iff.2 (sub_ne_zero.2 hz.2)), ← dist_eq_norm]
    exact hz.1
  have hper : ∀ (j : ℤ) (w : ℂ), w.re < R → K (w + j * (2 * π * I)) = K w := fun j w hw => by
    induction j using Int.induction_on with
    | zero => simp
    | succ i ih =>
      have h1 := (he (w + (i : ℤ) * (2 * π * I)) (by simpa using hw)).2
      rw [show w + (((i : ℤ) + 1 : ℤ) : ℂ) * (2 * π * I) =
        w + ((i : ℤ) : ℂ) * (2 * π * I) + 2 * π * I by push_cast; ring, hK]
      simp only [hK] at ih ⊢
      rw [h1]
      linear_combination ih
    | pred i ih =>
      have h1 := (he (w + ((-i : ℤ) - 1 : ℤ) * (2 * π * I)) (by simpa using hw)).2
      rw [show w + (((-i : ℤ) - 1 : ℤ) : ℂ) * (2 * π * I) + 2 * π * I =
        w + ((-i : ℤ) : ℂ) * (2 * π * I) by push_cast; ring] at h1
      simp only [hK] at ih ⊢
      rw [h1] at ih
      push_cast at ih ⊢
      linear_combination ih
  refine ⟨Real.exp R, Real.exp_pos R, fun z => K (log (z - p)), fun z₀ hz₀ => ?_, fun z hz => ?_⟩
  · -- near the point one branch of the logarithm serves
    have h0 : z₀ - p ≠ 0 := sub_ne_zero.2 hz₀.2
    set ℓ : ℂ → ℂ := fun z => log (z₀ - p) + log ((z - p) / (z₀ - p)) with hℓ
    have hℓc : ContinuousAt ℓ z₀ :=
      continuousAt_const.add (((continuousAt_id.sub continuousAt_const).div_const _).clog
        (by simp [div_self h0, one_mem_slitPlane]))
    have hℓ0 : ℓ z₀ = log (z₀ - p) := by simp [hℓ, div_self h0]
    have hopen : IsOpen {w : ℂ | w.re < R} := isOpen_lt continuous_re continuous_const
    have hmem : ∀ᶠ z in 𝓝 z₀, (ℓ z).re < R :=
      hℓc.eventually (hopen.mem_nhds (by rw [hℓ0]; exact hre z₀ hz₀))
    have hKc : ContinuousAt (fun z => K (ℓ z)) z₀ := by
      refine ContinuousAt.comp (g := K) ?_ hℓc
      exact ((hL.continuousAt (hopen.mem_nhds (by rw [hℓ0]; exact hre z₀ hz₀))).sub
        (continuousAt_const.mul continuousAt_id))
    refine ((hKc.congr ?_).continuousWithinAt :)
    filter_upwards [hmem, (isOpen_ball.sdiff isClosed_singleton).mem_nhds hz₀] with z hz hzb
    have hexp : exp (log (z - p)) = exp (ℓ z) := by
      rw [hℓ, exp_add, exp_log h0, exp_log (sub_ne_zero.2 hzb.2),
        exp_log (div_ne_zero (sub_ne_zero.2 hzb.2) h0), mul_div_cancel₀ _ h0]
    obtain ⟨j, hj⟩ := exp_eq_exp_iff_exists_int.1 hexp
    rw [hj, hper j _ hz]
  · have hd : z - p ≠ 0 := sub_ne_zero.2 hz.2
    have h1 := (he _ (hre z hz)).1
    rw [exp_log hd, add_sub_cancel] at h1
    rw [h1, hK]
    simp only
    rw [exp_sub, exp_int_mul, exp_log hd, mul_div_cancel₀ _ (zpow_ne_zero _ hd)]

/-- A factor, one outside any given neighbourhood, that turns a function with an order into the
power. -/
theorem exists_correction (h : HasOrder F p m) {U : Set ℂ} (hU : U ∈ 𝓝 p) :
    ∃ c : ℂ → ℂ, ContinuousOn c {p}ᶜ ∧ (∀ z, c z ≠ 0) ∧ (∀ z ∉ U, ∀ᶠ z' in 𝓝 z, c z' = 1) ∧
      ∀ᶠ z in 𝓝[≠] p, F z * c z = (z - p) ^ m := by
  classical
  obtain ⟨r, hr, l, hl, hF⟩ := exists_log_punctured h
  obtain ⟨e, he, heU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU (ball_mem_nhds p hr))
  set β : ℂ → ℝ := fun z => max 0 (min 1 (4 * ‖z - p‖ / e - 1)) with hβ
  have hβ0 : ∀ z, ‖z - p‖ ≤ e / 4 → β z = 0 := fun z hz => by
    have : 4 * ‖z - p‖ / e ≤ 1 := by rw [div_le_one he]; linarith
    simp only [hβ]
    rw [max_eq_left]
    exact min_le_of_right_le (by linarith)
  have hβ1 : ∀ z, e / 2 ≤ ‖z - p‖ → β z = 1 := fun z hz => by
    have : 2 ≤ 4 * ‖z - p‖ / e := by rw [le_div_iff₀ he]; linarith
    simp only [hβ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  set c : ℂ → ℂ := fun z => if z ∈ ball p e then exp (((β z - 1 : ℝ) : ℂ) * l z) else 1 with hc
  have hone : ∀ z, e / 2 ≤ ‖z - p‖ → c z = 1 := fun z hz => by
    by_cases hb : z ∈ ball p e
    · simp [hc, hβ1 z hz]
    · simp only [hc, if_neg hb]
  refine ⟨c, fun z₀ (hz₀ : z₀ ≠ p) => ContinuousAt.continuousWithinAt ?_, fun z => ?_,
    fun z hz => ?_, ?_⟩
  · by_cases hb : z₀ ∈ ball p e
    · have hlc : ContinuousAt l z₀ := hl.continuousAt
        ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨(heU hb).2, hz₀⟩)
      have hβc : Continuous β := by fun_prop
      refine (((continuous_ofReal.continuousAt.comp
        (hβc.continuousAt.sub (continuousAt_const (y := (1 : ℝ))))).mul hlc).cexp).congr ?_
      filter_upwards [isOpen_ball.mem_nhds hb] with z hz
      simp only [hc, if_pos hz]
      simp
    · refine (continuousAt_const (y := (1 : ℂ))).congr ?_
      rw [mem_ball, dist_eq_norm, not_lt] at hb
      filter_upwards [(isOpen_lt continuous_const
        (show Continuous fun z : ℂ => ‖z - p‖ by fun_prop)).mem_nhds
          (show e / 2 < ‖z₀ - p‖ by linarith)] with z hz
      exact (hone z (le_of_lt hz)).symm
  · simp only [hc]
    split_ifs
    exacts [exp_ne_zero _, one_ne_zero]
  · have hlt : e / 2 < ‖z - p‖ := by
      by_contra hlt
      exact hz (heU (by rw [mem_ball, dist_eq_norm]; linarith)).1
    filter_upwards [(isOpen_lt continuous_const
      (show Continuous fun w : ℂ => ‖w - p‖ by fun_prop)).mem_nhds hlt] with w hw
    exact hone w (le_of_lt hw)
  · filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds p (show 0 < e / 4 by linarith)),
      self_mem_nhdsWithin] with z hz hne
    rw [mem_ball, dist_eq_norm] at hz
    have hb : z ∈ ball p e := by rw [mem_ball, dist_eq_norm]; linarith
    simp only [hF z ⟨(heU hb).2, hne⟩, hc, if_pos hb, hβ0 z hz.le, mul_assoc, ← exp_add]
    simp

/-- **The orders inside add up to the turns round the boundary.** -/
theorem boundaryIncrement_eq_sum_order {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (S : Finset ℂ)
    (m : ℂ → ℤ) (hS : ∀ q ∈ S, q.re ∈ Ioo a b ∧ q.im ∈ Ioo c d)
    (hF : ContinuousOn F ((Icc a b ×ℂ Icc c d) \ S))
    (h0 : ∀ z ∈ (Icc a b ×ℂ Icc c d) \ S, F z ≠ 0) (hord : ∀ q ∈ S, HasOrder F q (m q)) :
    boundaryIncrement (fun q => F (ofPair q)) a b c d = (∑ q ∈ S, m q : ℤ) * (2 * π * I) := by
  classical
  have hU : ∀ q ∈ S, ((S.erase q : Set ℂ))ᶜ ∩ (re ⁻¹' Ioo a b ∩ im ⁻¹' Ioo c d) ∈ 𝓝 q :=
    fun q hq => inter_mem ((S.erase q).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp))
      (((isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)).mem_nhds
        (hS q hq))
  choose! cf hcc hc0 hc1 hcF using fun q hq => exists_correction (hord q hq) (hU q hq)
  set G : ℂ → ℂ := fun z => F z * ∏ q ∈ S, cf q z with hG
  have hbd : ∀ x ∈ rectBoundary a b c d, G (ofPair x) = F (ofPair x) := fun x hx => by
    rw [hG]
    simp only
    rw [Finset.prod_eq_one fun q hq => (hc1 q hq _ ?_).self_of_nhds, mul_one]
    exact fun h => ofPair_ne_of_mem_rectBoundary (p := ofPair x) h.2.1 h.2.2 hx rfl
  rw [← boundaryIncrement_congr hab hcd hbd]
  refine boundaryIncrement_eq_sum_index hab hcd S m hS (hF.mul (continuousOn_finsetProd _
    fun q hq => (hcc q hq).mono fun z hz (h : z = q) => hz.2 (h ▸ hq)))
    (fun z hz => mul_ne_zero (h0 z hz) (Finset.prod_ne_zero_iff.2 fun q hq => hc0 q hq z))
    fun q hq => ⟨1, 0, one_pos, ?_⟩
  have hoth : ∀ q' ∈ S.erase q, ∀ᶠ z in 𝓝[≠] q, cf q' z = 1 := fun q' hq' => by
    obtain ⟨hne, hq'S⟩ := Finset.mem_erase.1 hq'
    -- the factor of another point is one near `q`, which it does not reach
    exact (hc1 q' hq'S q fun h => h.1 (Finset.mem_coe.2 (Finset.mem_erase.2
      ⟨Ne.symm hne, hq⟩))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hcF q hq, (S.erase q).eventually_all.2 hoth, self_mem_nhdsWithin]
    with z hz hz' hne
  rw [hG]
  simp only
  rw [← Finset.mul_prod_erase S (fun q' => cf q' z) hq, Finset.prod_eq_one hz', mul_one, hz,
    one_mul, mul_inv_cancel₀ (zpow_ne_zero _ (sub_ne_zero.2 hne))]
  simp

end BorderedFloer.Strips.Index
