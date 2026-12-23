/-
The critical points of a smooth family of periodic functions near a time at which all of them
are non-degenerate.
-/
import Canon.Lemmas.Analysis.NondegenerateCritical
import Canon.Lemmas.Reidemeister.Smooth.MovingCurve
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Canon.Lemmas.Analysis.ImplicitSmooth

/-!
# The critical points of a family of periodic functions

Let `H u`, for a real parameter `u`, be a jointly smooth family of `2π`-periodic functions of one
real variable, and suppose that at the time `u₀` all critical points of `H u₀` are
non-degenerate.  Over one period they are finitely many, `s 0 < s 1 < ⋯`.  By the implicit
function theorem each of them moves smoothly with the time, and by compactness of a period no
other critical point appears for the times near `u₀`.

## Main results

* `ParametricMorse.exists_critical_family`: the critical points of `H u` for `u` near `u₀` are
  the values of smooth functions of `u`, they stay in order and stay non-degenerate, and there
  are no others.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace ParametricMorse

/-- The critical points of a smooth family of periodic functions near a time at which they are
non-degenerate: they move smoothly, stay in order and stay non-degenerate, and there are no
others. -/
theorem exists_critical_family {H : ℝ → ℝ → ℝ} (hH : ContDiff ℝ ∞ (Function.uncurry H))
    (hper : ∀ u, Function.Periodic (H u) (2 * Real.pi)) {u₀ : ℝ}
    (hM : ∀ x, deriv (H u₀) x = 0 → deriv (deriv (H u₀)) x ≠ 0) {c : ℕ}
    {s : Fin (c + 1) → ℝ} (hs : StrictMono s) (hlast : s (Fin.last c) = s 0 + 2 * Real.pi)
    (hcrit : ∀ x, deriv (H u₀) x = 0 ↔
      ∃ (e : Fin c) (k : ℤ), x = s e.castSucc + k * (2 * Real.pi)) :
    ∃ (σ : Fin (c + 1) → ℝ → ℝ) (ε : ℝ), 0 < ε ∧ (∀ j, ContDiff ℝ ∞ (σ j)) ∧
      (∀ j, σ j u₀ = s j) ∧
      ∀ u ∈ Ioo (u₀ - ε) (u₀ + ε),
        StrictMono (fun j => σ j u) ∧ σ (Fin.last c) u = σ 0 u + 2 * Real.pi ∧
        (∀ x, deriv (H u) x = 0 ↔
          ∃ (e : Fin c) (k : ℤ), x = σ e.castSucc u + k * (2 * Real.pi)) ∧
        ∀ x, deriv (H u) x = 0 → deriv (deriv (H u)) x ≠ 0 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · exfalso
    have h0 : s (Fin.last 0) = s 0 := rfl
    rw [h0] at hlast
    linarith [Real.pi_pos]
  have : NeZero c := ⟨hc.ne'⟩
  set D : ℝ → ℝ → ℝ := fun u x => deriv (H u) x
  have hDs : ContDiff ℝ ∞ (Function.uncurry D) := Reidemeister.Smooth.contDiff_deriv_moving hH
  have hD2s : ContDiff ℝ ∞ (Function.uncurry fun u x => deriv (D u) x) :=
    Reidemeister.Smooth.contDiff_deriv_moving hDs
  have hDper : ∀ (u x : ℝ) (k : ℤ), D u (x + k * (2 * Real.pi)) = D u x := fun u x k =>
    ((NondegenerateCritical.periodic_deriv (hper u)).int_mul k) x
  have hD2per : ∀ (u x : ℝ) (k : ℤ), deriv (D u) (x + k * (2 * Real.pi)) = deriv (D u) x :=
    fun u x k => ((NondegenerateCritical.periodic_deriv
      (NondegenerateCritical.periodic_deriv (hper u))).int_mul k) x
  have hex : ∀ e : Fin c, ∃ (ψ : ℝ → ℝ) (ε δ : ℝ), 0 < ε ∧ 0 < δ ∧ δ ≤ 1 ∧ ContDiff ℝ ∞ ψ ∧
      ψ u₀ = s e.castSucc ∧ ∀ u, dist u u₀ < ε → |ψ u - s e.castSucc| < δ ∧ D u (ψ u) = 0 ∧
        ∀ y, |y - s e.castSucc| < δ → D u y = 0 → y = ψ u := by
    intro e
    have h0 : Function.uncurry D (u₀, s e.castSucc) = 0 := (hcrit _).2 ⟨e, 0, by simp⟩
    have hd : deriv (fun y => Function.uncurry D (u₀, y)) (s e.castSucc) ≠ 0 := hM _ h0
    exact exists_contDiff_implicit hDs h0 hd one_pos
  choose ψ εe δe hε hδ hδ1 hψs hψ0 hψ using hex
  let σ : Fin (c + 1) → ℝ → ℝ := Fin.lastCases (fun u => ψ 0 u + 2 * Real.pi) ψ
  have hσc : ∀ e : Fin c, σ e.castSucc = ψ e := fun e => Fin.lastCases_castSucc e
  have hσl : σ (Fin.last c) = fun u => ψ 0 u + 2 * Real.pi := Fin.lastCases_last
  have hσs : ∀ j, ContDiff ℝ ∞ (σ j) := by
    intro j
    induction j using Fin.lastCases with
    | last => rw [hσl]; exact (hψs 0).add contDiff_const
    | cast e => rw [hσc]; exact hψs e
  have hσ0 : ∀ j, σ j u₀ = s j := by
    intro j
    induction j using Fin.lastCases with
    | last => rw [hσl, hlast, ← Fin.castSucc_zero, ← hψ0 0]
    | cast e => rw [hσc]; exact hψ0 e
  have hE1 : ∀ᶠ u in 𝓝 u₀, ∀ i : Fin c, σ i.castSucc u < σ i.succ u := by
    rw [eventually_all]
    intro i
    have h1 : ContinuousAt (fun u => σ i.succ u - σ i.castSucc u) u₀ :=
      ((hσs _).continuous.sub (hσs _).continuous).continuousAt
    have h2 : 0 < σ i.succ u₀ - σ i.castSucc u₀ := by
      rw [hσ0, hσ0]
      exact sub_pos.2 (hs Fin.castSucc_lt_succ)
    filter_upwards [h1.eventually (eventually_gt_nhds h2)] with u hu
    linarith
  have hE2 : ∀ᶠ u in 𝓝 u₀, ∀ e : Fin c, dist u u₀ < εe e := by
    rw [eventually_all]
    exact fun e => Metric.ball_mem_nhds u₀ (hε e)
  have hE3 : ∀ᶠ u in 𝓝 u₀, ∀ y ∈ Icc (s 0) (s 0 + 2 * Real.pi), D u y = 0 →
      ∃ (e : Fin c) (k : ℤ), y = ψ e u + k * (2 * Real.pi) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun y _ => ?_
    by_cases hy : D u₀ y = 0
    · obtain ⟨e, k, hk⟩ := (hcrit y).1 hy
      have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, y),
          p ∈ Metric.ball u₀ (εe e) ×ˢ Metric.ball y (δe e) :=
        prod_mem_nhds (Metric.ball_mem_nhds _ (hε e)) (Metric.ball_mem_nhds _ (hδ e))
      filter_upwards [h1] with p hp h0
      refine ⟨e, k, ?_⟩
      have h2 : |p.2 - k * (2 * Real.pi) - s e.castSucc| < δe e := by
        have h3 : dist p.2 y < δe e := hp.2
        rw [Real.dist_eq, hk] at h3
        rwa [sub_sub, add_comm (k * (2 * Real.pi) : ℝ)]
      have h4 : D p.1 (p.2 - k * (2 * Real.pi)) = 0 := by
        rw [← hDper p.1 _ k, sub_add_cancel]
        exact h0
      have h5 := (hψ e p.1 hp.1).2.2 _ h2 h4
      linarith
    · have hc : ContinuousAt (Function.uncurry D) (u₀, y) := hDs.continuous.continuousAt
      filter_upwards [hc.eventually_ne hy] with p hp h0
      exact absurd h0 hp
  have hE4 : ∀ᶠ u in 𝓝 u₀, ∀ e : Fin c, deriv (D u) (ψ e u) ≠ 0 := by
    rw [eventually_all]
    intro e
    have hc : ContinuousAt (fun u => Function.uncurry (fun u x => deriv (D u) x) (u, ψ e u)) u₀ :=
      (hD2s.continuous.comp (continuous_id.prodMk (hψs e).continuous)).continuousAt
    have hne : Function.uncurry (fun u x => deriv (D u) x) (u₀, ψ e u₀) ≠ 0 := by
      rw [hψ0]
      exact hM _ ((hcrit _).2 ⟨e, 0, by simp⟩)
    exact hc.eventually_ne hne
  obtain ⟨ε, hεpos, hall⟩ := Metric.eventually_nhds_iff.1 (hE1.and (hE2.and (hE3.and hE4)))
  refine ⟨σ, ε, hεpos, hσs, hσ0, fun u hu => ?_⟩
  have hdist : dist u u₀ < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2]
  obtain ⟨h1, h2, h3, h4⟩ := hall hdist
  have hcr : ∀ x, deriv (H u) x = 0 ↔
      ∃ (e : Fin c) (k : ℤ), x = σ e.castSucc u + k * (2 * Real.pi) := by
    intro x
    constructor
    · intro hx
      have hyx : toIcoMod Real.two_pi_pos (s 0) x +
          toIcoDiv Real.two_pi_pos (s 0) x * (2 * Real.pi) = x := by
        have h5 := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (s 0) x
        rwa [zsmul_eq_mul] at h5
      have hymem : toIcoMod Real.two_pi_pos (s 0) x ∈ Icc (s 0) (s 0 + 2 * Real.pi) :=
        Ico_subset_Icc_self (toIcoMod_mem_Ico _ _ _)
      have hy0 : D u (toIcoMod Real.two_pi_pos (s 0) x) = 0 := by
        rw [← hDper u _ (toIcoDiv Real.two_pi_pos (s 0) x), hyx]
        exact hx
      obtain ⟨e, k, hk⟩ := h3 _ hymem hy0
      refine ⟨e, k + toIcoDiv Real.two_pi_pos (s 0) x, ?_⟩
      rw [hσc]
      push_cast
      linarith
    · rintro ⟨e, k, rfl⟩
      rw [hσc]
      exact (hDper u _ k).trans (hψ e u (h2 e)).2.1
  refine ⟨Fin.strictMono_iff_lt_succ.2 h1, ?_, hcr, fun x hx => ?_⟩
  · rw [hσl, ← Fin.castSucc_zero, hσc]
  · obtain ⟨e, k, rfl⟩ := (hcr x).1 hx
    rw [hσc]
    exact fun h => h4 e ((hD2per u _ k).symm.trans h)

end ParametricMorse

end
