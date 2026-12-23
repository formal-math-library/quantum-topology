/-
The order of a function of the plane at a point does not change along homotopies.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.LocalOrder

/-!
# Orders and homotopies

## Main results

* `BorderedFloer.Strips.Adjunction.HasOrder.of_homotopy`: homotopies through functions without
  zeros near the point do not change the order.
* `BorderedFloer.Strips.Adjunction.HasOrder.of_norm_sub_le`: neither do real linear maps that
  preserve the orientation, nor small changes.
-/

open Complex Filter Set Topology
open HeegaardFloer.ModelDisk
open scoped ComplexConjugate

noncomputable section

namespace BorderedFloer.Strips.Adjunction

/-- **Homotopies** through functions without zeros near the point do not change the order. -/
theorem HasOrder.of_homotopy {H : ℝ → ℂ → ℂ} {a : ℂ} {m : ℤ} (h : HasOrder (H 0) a m)
    (hH : ∀ᶠ z in 𝓝[≠] a, ∀ κ ∈ Icc (0 : ℝ) 1,
      ContinuousAt (fun q : ℝ × ℂ => H q.1 q.2) (κ, z) ∧ H κ z ≠ 0) : HasOrder (H 1) a m := by
  obtain ⟨R, hR⟩ := exists_forall_exp hH
  let S : Set (ℝ × ℂ) := {q | q.2.re < R}
  have hS : Convex ℝ S := (convex_halfSpace_re_lt R).linear_preimage (LinearMap.snd ℝ ℝ ℂ)
  have hsimple : IsSimplyConnected S := by
    have := hS.contractibleSpace ⟨(0, ((R - 1 : ℝ) : ℂ)), by simp [S]⟩
    exact SimplyConnectedSpace.ofContractible _
  let κ (t : ℝ) : ℝ := projIcc 0 1 zero_le_one t
  have hκ (t : ℝ) : κ t ∈ Icc (0 : ℝ) 1 := (projIcc 0 1 zero_le_one t).2
  have hκc : Continuous κ := continuous_subtype_val.comp continuous_projIcc
  let F (q : ℝ × ℂ) : ℂ := H (κ q.1) (a + exp q.2)
  have hF : ContinuousOn F S := fun q hq =>
    ((hR q.2 hq (κ q.1) (hκ _)).1.comp (f := fun q : ℝ × ℂ => (κ q.1, a + exp q.2))
      (by fun_prop)).continuousWithinAt
  obtain ⟨L, hL, he⟩ := exists_continuousOn_eqOn_exp_comp hsimple
    (isOpen_lt (continuous_re.comp continuous_snd) continuous_const) hF
    (by rintro ⟨q, hq, h'⟩; exact (hR q.2 hq (κ q.1) (hκ _)).2 h')
  have hS' (q) (hq : q ∈ S) : ((q.1, q.2 + 2 * Real.pi * I) : ℝ × ℂ) ∈ S := by
    simpa [S] using hq
  obtain ⟨n, hn⟩ := ContinuousLog.exists_int_of_exp_eq hS.isPreconnected
    (φ := fun q => L (q.1, q.2 + 2 * Real.pi * I)) (hL.comp (by fun_prop) hS') hL (fun q hq => by
      have e1 : exp (L (q.1, q.2 + 2 * Real.pi * I)) = F (q.1, q.2 + 2 * Real.pi * I) :=
        he (hS' q hq)
      have e2 : exp (L q) = F q := he hq
      rw [e1, e2]
      simp only [F, exp_add, exp_two_pi_mul_I, mul_one]) (x₀ := (0, ((R - 1 : ℝ) : ℂ)))
        (by simp [S])
  have h1 (t : ℝ) : HasOrder (H (κ t)) a n :=
    ⟨R, fun w => L (t, w), hL.comp (by fun_prop) fun w hw => hw, fun w hw =>
      ⟨(he (show (t, w) ∈ S from hw)).symm, hn (t, w) hw⟩⟩
  have h2 : κ 0 = 0 := by simp [κ]
  have h3 : κ 1 = 1 := by simp [κ]
  have h4 := h1 0
  rw [h2] at h4
  have h5 := h1 1
  rwa [h3, h4.unique h] at h5

/-- A real linear map of the plane that preserves the orientation does not change the order of a
function, and small changes do not either. -/
theorem HasOrder.of_norm_sub_le {F G : ℂ → ℂ} {a : ℂ} {m : ℤ} (h : HasOrder G a m) {M : ℂ →L[ℝ] ℂ}
    (hM : 0 < M.det) (hF : ∀ᶠ z in 𝓝[≠] a, ContinuousAt F z)
    (hFG : ∀ ε > 0, ∀ᶠ z in 𝓝[≠] a, ‖F z - M (G z)‖ ≤ ε * ‖G z‖) : HasOrder F a m := by
  rw [clm_det, normSq_eq_norm_sq, normSq_eq_norm_sq] at hM
  set p := clmHol M
  set q := clmAnti M
  have hqp : ‖q‖ < ‖p‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
  have hp : p ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hqp)
  refine (h.const_mul hp).of_re_div_pos hF ?_
  filter_upwards [hFG _ (show 0 < (‖p‖ - ‖q‖) / 2 by linarith), h.eventually_ne_zero] with z hz h0
  have h1 : p * G z ≠ 0 := mul_ne_zero hp h0
  have hlt : ‖F z - p * G z‖ < ‖p * G z‖ := by
    have hpos : 0 < ‖G z‖ := norm_pos_iff.2 h0
    rw [norm_mul, show F z - p * G z = (F z - M (G z)) + q * conj (G z) by
      rw [clm_apply M (G z)]; ring]
    refine (norm_add_le _ _).trans_lt ((add_le_add hz le_rfl).trans_lt ?_)
    rw [norm_mul, RCLike.norm_conj]
    nlinarith
  have h3 : ‖F z / (p * G z) - 1‖ < 1 := by
    rw [div_sub_one h1, norm_div, div_lt_one (norm_pos_iff.2 h1)]
    exact hlt
  have h4 := (abs_re_le_norm _).trans_lt h3
  rw [sub_re, one_re] at h4
  linarith [(abs_lt.1 h4).1]

end BorderedFloer.Strips.Adjunction
