/-
Zeros of the limit of thick curves in the fibres are seen in the mean.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.FibreZeros

/-!
# Zeros in the mean

Let thick curves tend to the zeros of a holomorphic function `f` of two variables. Near an isolated
zero of `f` in a fibre the integrals of their two-forms over the fibres do not tend to zero.

## Main result

* `EmbeddedContact.TendstoZeros.exists_forall_le_setIntegral`
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedContact

variable {W : Set (ℂ × ℂ)} {Z : ℕ → Set (ℂ × ℂ)}
  {τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {f : ℂ × ℂ → ℂ}

/-- A part of a sequence with limit zeros has the same limit. -/
theorem TendstoZeros.comp_add_nat (h : TendstoZeros W Z τ f) (k : ℕ) :
    TendstoZeros W (fun n => Z (n + k)) (fun n => τ (n + k)) f where
  analyticOnNhd := h.analyticOnNhd
  frequently_ne := h.frequently_ne
  eventually_notMem K hK hKW hf := (tendsto_add_atTop_nat k).eventually
    (h.eventually_notMem K hK hKW hf)
  eventually_eq D m hD hDW hm := (tendsto_add_atTop_nat k).eventually
    (h.eventually_eq D m hD hDW hm)

/-- **Isolated zeros in the fibres** are seen in the mean: near such a zero there is a set on which
the integrals of the two-forms do not tend to zero. -/
theorem TendstoZeros.exists_forall_le_setIntegral (hW : IsOpen W) (h : TendstoZeros W Z τ f)
    (hτ : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (τ n) W ∧ (∀ p ∈ W, extDeriv (τ n) p = 0) ∧
      ∀ p ∈ W \ Z n, τ n p = 0) {p : ℂ × ℂ} (hp : p ∈ W)
    (h0 : analyticOrderAt (fun w => f (p.1, w)) p.2 ≠ 0)
    (h1 : analyticOrderAt (fun w => f (p.1, w)) p.2 ≠ ⊤) {O : Set (ℂ × ℂ)} (hO : O ∈ 𝓝 p) :
    ∃ B ⊆ O, MeasurableSet B ∧ ∃ c > 0, ∀ᶠ n in atTop, c ≤ ∫ x in B, τ n x ![(0, 1), (0, I)] := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 hτ
  obtain ⟨x₁, w⟩ := p
  have hfa : AnalyticAt ℂ (fun z => f (x₁, z)) w :=
    (h.analyticOnNhd (x₁, w) hp).comp₂ analyticAt_const analyticAt_id
  have hne : ∀ᶠ z in 𝓝 w, z ≠ w → f (x₁, z) ≠ 0 := by
    rcases hfa.eventually_eq_zero_or_eventually_ne_zero with h2 | h2
    · exact absurd (analyticOrderAt_eq_top.2 h2) h1
    · exact eventually_nhdsWithin_iff.1 h2
  have hOW : interior O ∩ W ∈ 𝓝 (x₁, w) := inter_mem (interior_mem_nhds.2 hO) (hW.mem_nhds hp)
  have h2 : ∀ᶠ z in 𝓝 w, (x₁, z) ∈ interior O ∩ W :=
    (by fun_prop : Continuous fun z : ℂ => (x₁, z)).continuousAt hOW
  obtain ⟨r, hr, hrO⟩ := nhds_basis_closedBall.eventually_iff.1 (h2.and hne)
  have h3 : ∀ᶠ x in 𝓝 x₁, ∀ z ∈ closedBall w r,
      (x, z) ∈ interior O ∩ W ∧ (r / 2 ≤ dist z w → f (x, z) ≠ 0) := by
    refine (isCompact_closedBall w r).eventually_forall_of_forall_eventually fun z hz => ?_
    obtain ⟨hzW, hz0⟩ := hrO hz
    refine .and ((isOpen_interior.inter hW).mem_nhds hzW) ?_
    rcases eq_or_ne z w with rfl | hzw
    · have h4 : ∀ᶠ p : ℂ × ℂ in 𝓝 (x₁, z), p.2 ∈ ball z (r / 2) :=
        continuous_snd.continuousAt (ball_mem_nhds z (half_pos hr))
      exact h4.mono fun p hp hp' => absurd hp hp'.not_gt
    · exact ((h.analyticOnNhd _ hzW.2).continuousAt.eventually_ne (hz0 hzw)).mono fun p hp _ => hp
  obtain ⟨δ, hδ, hδx⟩ := nhds_basis_closedBall.eventually_iff.1 h3
  obtain ⟨m, A, hA, hm⟩ := (h.comp_add_nat k).exists_forall_setIntegral_fibre_eq
    (fun n => hk _ (Nat.le_add_left k n)) hδ hr (half_lt_self hr)
      fun x hx z hz => ⟨(hδx hx z hz).1.2, (hδx hx z hz).2⟩
  have hx₁ := mem_ball_self (x := x₁) hδ
  have hm0 : 0 < m := by
    rw [← (hA x₁ hx₁).2]
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨w, ((hA x₁ hx₁).1 w).2
      ⟨mem_ball_self hr, ?_⟩, Nat.pos_of_ne_zero fun h4 => ?_⟩
    · by_contra h4
      exact h0 (hfa.analyticOrderAt_eq_zero.2 h4)
    · exact (ENat.toNat_eq_zero.1 h4).elim h0 h1
  have hv : 0 < volume.real (ball x₁ δ) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ hδ).ne' measure_ball_lt_top.ne
  refine ⟨ball x₁ δ ×ˢ ball w r, fun p hp => interior_subset
    (hδx (ball_subset_closedBall hp.1) p.2 (ball_subset_closedBall hp.2)).1.1,
      measurableSet_ball.prod measurableSet_ball, volume.real (ball x₁ δ) * m, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop k, (tendsto_sub_atTop_nat k).eventually hm] with n hn hn'
  rw [Nat.sub_add_cancel hn] at hn'
  have h4 : IntegrableOn (fun x => τ n x ![(0, 1), (0, I)]) (ball x₁ δ ×ˢ ball w r)
      ((volume : Measure ℂ).prod volume) := by
    have h5 : ContinuousOn (fun p => τ n p ![(0, 1), (0, I)]) W :=
      (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![(0, 1), (0, I)]).continuous.comp_continuousOn
        (hk n hn).1.continuousOn
    refine ((h5.mono fun p hp => ?_).integrableOn_compact ((isCompact_closedBall x₁ δ).prod
      (isCompact_closedBall w r))).mono_set
        (prod_mono ball_subset_closedBall ball_subset_closedBall)
    exact (hδx hp.1 p.2 hp.2).1.2
  rw [Measure.volume_eq_prod, setIntegral_prod _ h4, setIntegral_congr_fun measurableSet_ball hn',
    setIntegral_const, smul_eq_mul]

end EmbeddedContact
