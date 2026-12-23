/-
Unfolded powers near the power are told apart by changes of the variable near the identity.
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Rigidity of unfolded powers

If injective changes of the variable on a closed disc, tending to the identity, carry unfoldings
`z ^ m + ∑ b_j z ^ j`, with `j ≤ m - 2` and coefficients tending to zero, to unfoldings of the same
kind, then in the end the coefficients agree and the changes are the identity.  The differences of
the coefficients are contour integrals of the displacement times a quantity tending to zero, while
the displacement is bounded by them.

## Main results

* `BorderedFloer.Strips.eventually_unfolding_rigid`.
-/

open Set Filter Metric Complex
open scoped Topology Real

noncomputable section

namespace BorderedFloer.Strips

variable {m : ℕ}

/-- The unfolded power as a polynomial. -/
private def unfoldedPower (m : ℕ) (b : Fin (m - 1) → ℂ) : Polynomial ℂ :=
  Polynomial.X ^ m + ∑ j, Polynomial.C (b j) * Polynomial.X ^ (j : ℕ)

private theorem eval_unfoldedPower (b : Fin (m - 1) → ℂ) (z : ℂ) :
    (unfoldedPower m b).eval z = z ^ m + ∑ j, b j * z ^ (j : ℕ) := by
  simp [unfoldedPower, Polynomial.eval_finsetSum]

private theorem derivative_unfoldedPower_ne_zero (hm : 0 < m) (b : Fin (m - 1) → ℂ) :
    (unfoldedPower m b).derivative ≠ 0 := by
  intro h
  have h1 : (unfoldedPower m b).derivative.coeff (m - 1) = m := by
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hm]
    have : ∀ j : Fin (m - 1),
        (Polynomial.C (b j) * Polynomial.X ^ (j : ℕ)).coeff m = 0 := fun j => by
      rw [Polynomial.coeff_C_mul_X_pow, if_neg]
      have := j.2
      omega
    rw [unfoldedPower, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
      Finset.sum_eq_zero fun j _ => this j, Polynomial.coeff_X_pow_self, add_zero, one_mul,
      ← Nat.cast_add_one, Nat.sub_add_cancel hm]
  rw [h, Polynomial.coeff_zero] at h1
  exact hm.ne' (Nat.cast_eq_zero.1 h1.symm)

/-- A continuous injective change of the variable between unfolded powers is holomorphic off
finitely many points. -/
private theorem exists_finite_differentiableAt (hm : 0 < m) {ρ : ℝ} {b b' : Fin (m - 1) → ℂ}
    {θ : ℂ → ℂ} (hc : ContinuousOn θ (closedBall 0 ρ)) (hi : InjOn θ (closedBall 0 ρ))
    (heq : ∀ z ∈ closedBall (0 : ℂ) ρ,
      (unfoldedPower m b').eval (θ z) = (unfoldedPower m b).eval z) :
    ∃ s : Set ℂ, s.Countable ∧ ∀ z ∈ ball (0 : ℂ) ρ \ s, DifferentiableAt ℂ θ z := by
  set p := unfoldedPower m b'
  set q := unfoldedPower m b
  refine ⟨closedBall 0 ρ ∩ θ ⁻¹' {w | p.derivative.IsRoot w}, ?_, fun z hz => ?_⟩
  · exact (Finite.of_finite_image ((Polynomial.finite_setOfPred_isRoot
      (derivative_unfoldedPower_ne_zero hm b')).subset (image_subset_iff.2 inter_subset_right))
        (hi.mono inter_subset_left)).countable
  have hd : p.derivative.eval (θ z) ≠ 0 := fun h => hz.2 ⟨ball_subset_closedBall hz.1, h⟩
  have hstrict : HasStrictFDerivAt (fun w => p.eval w) _ (θ z) :=
    (p.hasStrictDerivAt (θ z)).hasStrictFDerivAt_equiv hd
  set T := HasStrictFDerivAt.toOpenPartialHomeomorph (fun w => p.eval w) hstrict
  have hT : (T : ℂ → ℂ) = fun w => p.eval w := hstrict.toOpenPartialHomeomorph_coe
  have hmem : θ z ∈ T.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hca : ContinuousAt θ z :=
    hc.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hz.1) ball_subset_closedBall)
  have hTz : T (θ z) = q.eval z := by
    rw [hT]
    exact heq z (ball_subset_closedBall hz.1)
  have hev : θ =ᶠ[𝓝 z] fun y => T.symm (q.eval y) := by
    filter_upwards [isOpen_ball.mem_nhds hz.1,
      hca.preimage_mem_nhds (T.open_source.mem_nhds hmem)] with y hy hys
    have h1 := T.left_inv hys
    rw [hT] at h1
    simp only [heq y (ball_subset_closedBall hy)] at h1
    exact h1.symm
  have hsymm : DifferentiableAt ℂ T.symm (q.eval z) := by
    rw [← hTz]
    refine (T.hasDerivAt_symm (T.map_source hmem) hd ?_).differentiableAt
    rw [T.left_inv hmem, hT]
    exact (p.hasStrictDerivAt (θ z)).hasDerivAt
  exact ((hsymm.comp z q.differentiableAt).congr_of_eventuallyEq hev)

/-- The displacement times a factor near `m z ^ (m - 1)` is the difference of the unfoldings. -/
private theorem mul_factor_eq {b b' : Fin (m - 1) → ℂ} {z y : ℂ}
    (h : (unfoldedPower m b').eval y = (unfoldedPower m b).eval z) :
    (y - z) * ((∑ i ∈ Finset.range m, y ^ i * z ^ (m - 1 - i)) +
        ∑ j : Fin (m - 1), b' j * ∑ i ∈ Finset.range (j : ℕ), y ^ i * z ^ ((j : ℕ) - 1 - i)) =
      ∑ j : Fin (m - 1), (b j - b' j) * z ^ (j : ℕ) := by
  have hg : ∀ n : ℕ, (y - z) * ∑ i ∈ Finset.range n, y ^ i * z ^ (n - 1 - i) = y ^ n - z ^ n :=
    fun n => by rw [mul_comm, geom_sum₂_mul]
  rw [eval_unfoldedPower, eval_unfoldedPower] at h
  rw [mul_add, hg, Finset.mul_sum]
  simp only [mul_left_comm (y - z), hg, mul_sub, sub_mul, Finset.sum_sub_distrib]
  linear_combination h

/-- A contour integral picks a coefficient. -/
private theorem integral_sum_div_pow {ρ : ℝ} (hρ : 0 < ρ) (c : Fin (m - 1) → ℂ) (j : Fin (m - 1)) :
    (∮ z in C(0, ρ), (∑ l, c l * z ^ (l : ℕ)) / z ^ ((j : ℕ) + 1)) = 2 * π * I * c j := by
  have hne : ∀ z ∈ sphere (0 : ℂ) ρ, z ≠ 0 := fun z hz => ne_of_mem_sphere hz hρ.ne'
  have heq : EqOn (fun z : ℂ => (∑ l, c l * z ^ (l : ℕ)) / z ^ ((j : ℕ) + 1))
      (fun z => ∑ l, c l * (z - 0) ^ ((l : ℤ) - ((j : ℕ) + 1 : ℕ))) (sphere 0 ρ) := fun z hz => by
    simp only [sub_zero, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [zpow_sub₀ (hne z hz), zpow_natCast, zpow_natCast, mul_div_assoc]
  rw [circleIntegral.integral_congr hρ.le heq, circleIntegral.integral_fun_sum,
    Finset.sum_eq_single j, circleIntegral.integral_const_mul]
  · rw [show ((j : ℕ) : ℤ) - ((j : ℕ) + 1 : ℕ) = -1 by push_cast; ring]
    simp only [zpow_neg_one]
    rw [circleIntegral.integral_sub_center_inv 0 hρ.ne']
    ring
  · intro l _ hl
    rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub_zpow_of_ne ?_, mul_zero]
    intro h
    refine hl (Fin.ext ?_)
    push_cast at h
    omega
  · simp
  · intro l _
    refine ContinuousOn.circleIntegrable hρ.le (continuousOn_const.mul ?_)
    exact (continuousOn_id.sub continuousOn_const).zpow₀ _ fun z hz => .inl (by
      simpa using hne z hz)

/-- **Rigidity.** -/
theorem eventually_unfolding_rigid (hm : 0 < m) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {α : Type*} {l : Filter α} {b b' : α → Fin (m - 1) → ℂ} (hb' : Tendsto b' l (𝓝 0))
    {θ : α → ℂ → ℂ}
    (hθ : ∀ᶠ n in l, ContinuousOn (θ n) (closedBall 0 ρ) ∧ InjOn (θ n) (closedBall 0 ρ) ∧
      ∀ z ∈ closedBall (0 : ℂ) ρ,
        θ n z ^ m + ∑ j, b' n j * θ n z ^ (j : ℕ) = z ^ m + ∑ j, b n j * z ^ (j : ℕ))
    (hlim : TendstoUniformlyOn θ id l (sphere 0 ρ)) :
    ∀ᶠ n in l, b n = b' n ∧ EqOn (θ n) id (closedBall 0 ρ) := by
  set C := (m : ℝ) * ρ ^ (m - 1)
  have hC : 0 < C := mul_pos (Nat.cast_pos.2 hm) (pow_pos hρ _)
  set M : (Fin (m - 1) → ℂ) → ℂ → ℂ → ℂ := fun c y z =>
    (∑ i ∈ Finset.range m, y ^ i * z ^ (m - 1 - i)) +
      ∑ j : Fin (m - 1), c j * ∑ i ∈ Finset.range (j : ℕ), y ^ i * z ^ ((j : ℕ) - 1 - i)
  obtain ⟨ε, hε, hεC, hεsmall⟩ :
      ∃ ε > 0, ε ≤ C / 2 ∧ ε * ((m : ℝ) * (2 / C) / ρ ^ m) < 1 := by
    refine ⟨min (C / 2) (1 / (2 * ((m : ℝ) * (2 / C) / ρ ^ m + 1))),
      lt_min (half_pos hC) (by positivity), min_le_left _ _, ?_⟩
    set K := (m : ℝ) * (2 / C) / ρ ^ m
    have hK : 0 ≤ K := by positivity
    calc min (C / 2) (1 / (2 * (K + 1))) * K ≤ 1 / (2 * (K + 1)) * K :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hK
      _ < 1 := by rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; linarith
  -- the factor is near its limit
  have hM : ∀ᶠ n in l, ∀ z ∈ sphere (0 : ℂ) ρ,
      ‖M (b' n) (θ n z) z - m * z ^ (m - 1)‖ ≤ ε := by
    refine (isCompact_sphere (0 : ℂ) ρ).induction_on
      (p := fun s => ∀ᶠ n in l, ∀ z ∈ s, z ∈ sphere (0 : ℂ) ρ →
        ‖M (b' n) (θ n z) z - m * z ^ (m - 1)‖ ≤ ε)
      (.of_forall fun n z hz => hz.elim)
      (fun s t hst h => h.mono fun n hn z hz => hn z (hst hz))
      (fun s t h h' => (h.and h').mono fun n hn z hz => hz.elim (hn.1 z) (hn.2 z))
      (fun z₀ hz₀ => ?_) |>.mono fun n hn z hz => hn z hz hz
    have hcont : Continuous fun a : (Fin (m - 1) → ℂ) × ℂ × ℂ =>
        ‖M a.1 a.2.1 a.2.2 - m * a.2.2 ^ (m - 1)‖ := by fun_prop
    have hzero : ‖M 0 z₀ z₀ - m * z₀ ^ (m - 1)‖ < ε := by
      have h1 : (∑ i ∈ Finset.range m, z₀ ^ i * z₀ ^ (m - 1 - i)) = m * z₀ ^ (m - 1) := by
        rw [Finset.sum_congr rfl (g := fun _ => z₀ ^ (m - 1)) fun i hi => by
          rw [← pow_add, show i + (m - 1 - i) = m - 1 by
            have := Finset.mem_range.1 hi; omega]]
        simp
      simp [M, h1, hε]
    have ht : Tendsto (fun a : α × ℂ => (b' a.1, θ a.1 a.2, a.2))
        (l ×ˢ 𝓝[sphere 0 ρ] z₀) (𝓝 (0, z₀, z₀)) := by
      refine (hb'.comp tendsto_fst).prodMk_nhds (Tendsto.prodMk_nhds ?_
        (tendsto_snd.mono_right nhdsWithin_le_nhds))
      refine Metric.tendsto_nhds.2 fun e he => ?_
      filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hlim (e / 2) (half_pos he)).prod_inl
          (𝓝[sphere (0 : ℂ) ρ] z₀),
        tendsto_snd.eventually (nhdsWithin_le_nhds (ball_mem_nhds z₀ (half_pos he))),
        tendsto_snd.eventually eventually_mem_nhdsWithin] with a ha hd has
      calc dist (θ a.1 a.2) z₀ ≤ dist (θ a.1 a.2) a.2 + dist a.2 z₀ := dist_triangle _ _ _
        _ < e / 2 + e / 2 := add_lt_add (by rw [dist_comm]; exact ha a.2 has) hd
        _ = e := add_halves e
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1
      ((hcont.tendsto _).comp ht |>.eventually (gt_mem_nhds hzero))
    exact ⟨{z | pb z}, hpb, hpa.mono fun n hn z hz _ => (hab hn hz).le⟩
  filter_upwards [hθ, hM] with n ⟨hc, hi, heq⟩ hMn
  have heq' : ∀ z ∈ closedBall (0 : ℂ) ρ,
      (unfoldedPower m (b' n)).eval (θ n z) = (unfoldedPower m (b n)).eval z := fun z hz => by
    rw [eval_unfoldedPower, eval_unfoldedPower]
    exact heq z hz
  obtain ⟨s, hs, hsd⟩ := exists_finite_differentiableAt hm hc hi heq'
  set η : ℂ → ℂ := fun z => θ n z - z
  have hηc : ContinuousOn η (closedBall 0 ρ) := hc.sub continuousOn_id
  have hηd : ∀ z ∈ ball (0 : ℂ) ρ \ s, DifferentiableAt ℂ η z := fun z hz =>
    (hsd z hz).sub differentiableAt_id
  set c : Fin (m - 1) → ℂ := fun j => b n j - b' n j
  have hkey : ∀ z ∈ closedBall (0 : ℂ) ρ,
      η z * M (b' n) (θ n z) z = ∑ j, c j * z ^ (j : ℕ) := fun z hz => mul_factor_eq (heq' z hz)
  have hnorm : ∀ z ∈ sphere (0 : ℂ) ρ, ‖(m : ℂ) * z ^ (m - 1)‖ = C := fun z hz => by
    rw [norm_mul, norm_pow, mem_sphere_zero_iff_norm.1 hz, Complex.norm_natCast]
  set S := ∑ j, ‖c j‖
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hη : ∀ z ∈ sphere (0 : ℂ) ρ, ‖η z‖ ≤ 2 / C * S := fun z hz => by
    have hQ : ‖∑ j, c j * z ^ (j : ℕ)‖ ≤ S := (norm_sum_le _ _).trans <|
      Finset.sum_le_sum fun j _ => by
        rw [norm_mul, norm_pow, mem_sphere_zero_iff_norm.1 hz]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hρ.le hρ1)
    have hMge : C / 2 ≤ ‖M (b' n) (θ n z) z‖ := by
      have h1 := norm_sub_norm_le ((m : ℂ) * z ^ (m - 1)) (M (b' n) (θ n z) z)
      rw [norm_sub_rev, hnorm z hz] at h1
      linarith [hMn z hz]
    rw [← hkey z (sphere_subset_closedBall hz), norm_mul] at hQ
    rw [div_mul_eq_mul_div, le_div_iff₀ hC]
    nlinarith [norm_nonneg (η z)]
  have hcj : ∀ j, ‖c j‖ ≤ ε * (2 / C * S) / ρ ^ m := fun j => by
    have hjm : (j : ℕ) + 1 + 1 ≤ m := by have := j.2; omega
    have hzero : (∮ z in C(0, ρ), η z * ((m : ℂ) * z ^ (m - 1 - ((j : ℕ) + 1)))) = 0 :=
      circleIntegral_eq_zero_of_differentiable_on_off_countable hρ.le hs
        (hηc.mul (by fun_prop)) fun z hz => (hηd z hz).mul (by fun_prop)
    have hsplit : EqOn (fun z : ℂ => (∑ l, c l * z ^ (l : ℕ)) / z ^ ((j : ℕ) + 1))
        (fun z => η z * ((m : ℂ) * z ^ (m - 1 - ((j : ℕ) + 1))) +
          η z * (M (b' n) (θ n z) z - m * z ^ (m - 1)) / z ^ ((j : ℕ) + 1)) (sphere 0 ρ) :=
      fun z hz => by
      have hz0 : z ≠ 0 := ne_of_mem_sphere hz hρ.ne'
      simp only
      rw [← hkey z (sphere_subset_closedBall hz), mul_sub, sub_div,
        show η z * ((m : ℂ) * z ^ (m - 1 - ((j : ℕ) + 1))) =
          η z * ((m : ℂ) * z ^ (m - 1)) / z ^ ((j : ℕ) + 1) by
          rw [pow_sub₀ z hz0 (by omega)]; field_simp]
      ring
    have hηs : ContinuousOn η (sphere 0 ρ) := hηc.mono sphere_subset_closedBall
    have hθs : ContinuousOn (θ n) (sphere 0 ρ) := hc.mono sphere_subset_closedBall
    have hint : CircleIntegrable
        (fun z => η z * (M (b' n) (θ n z) z - m * z ^ (m - 1)) / z ^ ((j : ℕ) + 1)) 0 ρ := by
      refine ContinuousOn.circleIntegrable hρ.le (ContinuousOn.div (hηs.mul ?_) (by fun_prop)
        fun z hz => pow_ne_zero _ (ne_of_mem_sphere hz hρ.ne'))
      simp only [M]
      fun_prop
    have h1 := integral_sum_div_pow hρ c j
    have hint' : CircleIntegrable
        (fun z => η z * ((m : ℂ) * z ^ (m - 1 - ((j : ℕ) + 1)))) 0 ρ :=
      ContinuousOn.circleIntegrable hρ.le (hηs.mul (by fun_prop))
    rw [circleIntegral.integral_congr hρ.le hsplit, circleIntegral.integral_add hint' hint, hzero,
      zero_add] at h1
    have h2 := circleIntegral.norm_integral_le_of_norm_le_const hρ.le
      (f := fun z => η z * (M (b' n) (θ n z) z - m * z ^ (m - 1)) / z ^ ((j : ℕ) + 1))
      (C := 2 / C * S * ε / ρ ^ ((j : ℕ) + 1)) fun z hz => by
        rw [norm_div, norm_mul, norm_pow, mem_sphere_zero_iff_norm.1 hz]
        gcongr
        · exact hη z hz
        · exact hMn z hz
    have h0 : ‖(2 : ℂ) * π * I * c j‖ = 2 * π * ‖c j‖ := by simp [abs_of_pos Real.pi_pos]
    rw [h1, h0] at h2
    have h3 : ρ * (2 / C * S * ε / ρ ^ ((j : ℕ) + 1)) ≤ ε * (2 / C * S) / ρ ^ m := by
      rw [show ρ * (2 / C * S * ε / ρ ^ ((j : ℕ) + 1)) = ε * (2 / C * S) / ρ ^ (j : ℕ) by
        rw [pow_succ]; field_simp]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos hρ _)
        (pow_le_pow_of_le_one hρ.le hρ1 (by omega))
    refine le_trans ?_ h3
    nlinarith [Real.pi_pos]
  have hS : S = 0 := by
    have h1 : S ≤ ε * ((m : ℝ) * (2 / C) / ρ ^ m) * S := by
      calc S ≤ ∑ _j : Fin (m - 1), ε * (2 / C * S) / ρ ^ m := Finset.sum_le_sum fun j _ => hcj j
        _ = (m - 1 : ℕ) * (ε * (2 / C * S) / ρ ^ m) := by simp
        _ ≤ m * (ε * (2 / C * S) / ρ ^ m) := by gcongr; omega
        _ = ε * ((m : ℝ) * (2 / C) / ρ ^ m) * S := by ring
    nlinarith
  have hη0 : ∀ z ∈ sphere (0 : ℂ) ρ, η z = 0 := fun z hz =>
    norm_le_zero_iff.1 ((hη z hz).trans (by rw [hS, mul_zero]))
  refine ⟨funext fun j => sub_eq_zero.1 (norm_le_zero_iff.1
    ((Finset.single_le_sum (fun i _ => norm_nonneg (c i)) (Finset.mem_univ j)).trans hS.le)),
    fun z hz => ?_⟩
  by_cases hzs : z ∈ sphere (0 : ℂ) ρ
  · exact sub_eq_zero.1 (hη0 z hzs)
  have hzb : z ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.2
    ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun h => hzs (mem_sphere_zero_iff_norm.2 h))
  have h1 := circleIntegral_div_sub_of_differentiable_on_off_countable hs hzb hηc hηd
  rw [circleIntegral.integral_congr hρ.le (g := fun _ => (0 : ℂ)) fun w hw => by simp [hη0 w hw]]
    at h1
  refine sub_eq_zero.1 (mul_left_cancel₀ (show (2 : ℂ) * π * I ≠ 0 by simp [Real.pi_ne_zero]) ?_)
  rw [mul_zero, show θ n z - id z = η z from rfl, ← h1]
  simp [circleIntegral]

end BorderedFloer.Strips
