/-
Lifts of a map to the circle along the winding curve.
-/
import Canon.Lemmas.FloerAnalysis.SURG.CircleLabel
import Canon.Lemmas.FloerAnalysis.SURG.WindingCurve

/-!
# Lifts along the winding curve

Let `f` be a map of the surface to the circle that has degree one along the core of the band, with
lift `L` there.  The lift along the winding curve starts as that along the longitude.  At a
crossing with a radius on which `f` is `1` it is `L` of the level plus a constant that does not
depend on the number of turns, and after the band it is that along the longitude less
`2 π (a + b + 1)`.  These are the labels of the generators of a surgery.

## Main results

* `FloerAnalysis.Surgery.exists_bandLift`: the lift on the plane of the band.
* `FloerAnalysis.Surgery.IsBandRadius.exists_windingLift`: the lift along the winding curve.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter

noncomputable section

namespace FloerAnalysis.Surgery

open Isotopy (IsBand)

variable {S : Type*} [TopologicalSpace S]

/-- A map of the plane of the band to the circle has a continuous argument that extends a given
one on the core and grows with it under the period. -/
theorem exists_bandLift (f : C(S, Circle)) {G : ℝ × ℝ → S} (hG : Continuous G)
    (hper : ∀ s t, G (s + 2 * π, t) = G (s, t)) {L : ℝ → ℝ} (hL : Continuous L)
    (hLG : ∀ s, Circle.exp (L s) = f (G (s, 0))) {n : ℤ}
    (hn : ∀ s, L (s + 2 * π) = L s + n * (2 * π)) :
    ∃ M : ℝ × ℝ → ℝ, Continuous M ∧ (∀ p, Circle.exp (M p) = f (G p)) ∧
      (∀ s, M (s, 0) = L s) ∧ ∀ s t, M (s + 2 * π, t) = M (s, t) + n * (2 * π) := by
  obtain ⟨M, ⟨hM0, hM⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (f.comp ⟨G, hG⟩) ((0, 0) : ℝ × ℝ) (L 0) (hLG 0)
  have hMG : ∀ p, Circle.exp (M p) = f (G p) := congrFun hM
  refine ⟨M, M.continuous, hMG, fun s => ?_, fun s t => ?_⟩
  · have := sub_eq_sub_of_exp_eq isPreconnected_univ (P := fun u => M (u, 0)) (Q := L)
      (M.continuous.comp (by fun_prop)).continuousOn hL.continuousOn
      (fun u _ => (hMG (u, 0)).trans (hLG u).symm) (mem_univ 0) (mem_univ s)
    linarith
  · have h1 := sub_eq_sub_of_exp_eq isPreconnected_univ (P := fun u => M (s + 2 * π, u))
      (Q := fun u => M (s, u) + n * (2 * π)) (M.continuous.comp (by fun_prop)).continuousOn
      ((M.continuous.comp (by fun_prop)).add continuous_const).continuousOn
      (fun u _ => by rw [hMG, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hMG, hper])
      (mem_univ 0) (mem_univ t)
    have h2 : ∀ u, M (u, 0) = L u := fun u => by
      have := sub_eq_sub_of_exp_eq isPreconnected_univ (P := fun u => M (u, 0)) (Q := L)
        (M.continuous.comp (by fun_prop)).continuousOn hL.continuousOn
        (fun u _ => (hMG (u, 0)).trans (hLG u).symm) (mem_univ 0) (mem_univ u)
      linarith
    rw [h2, h2, hn s] at h1
    linarith

/-- On a radius on which the map is `1` the lift does not depend on the height. -/
theorem bandLift_eq_core {f : C(S, Circle)} {G : ℝ × ℝ → S} {M : ℝ × ℝ → ℝ} (hM : Continuous M)
    (hMG : ∀ p, Circle.exp (M p) = f (G p)) {s : ℝ} (hs : ∀ t, |t| < 1 → f (G (s, t)) = 1) {t : ℝ}
    (ht : |t| < 1) : M (s, t) = M (s, 0) := by
  have := sub_eq_sub_of_exp_eq isPreconnected_Ioo (a := (0 : ℝ)) (b := t) (s := Ioo (-1 : ℝ) 1)
    (P := fun u => M (s, u)) (Q := fun _ => (0 : ℝ)) (hM.comp (by fun_prop)).continuousOn
    continuousOn_const (fun u hu => by rw [hMG, hs u (abs_lt.2 hu), Circle.exp_zero])
    (by norm_num) (abs_lt.1 ht)
  linarith

variable [ChartedSpace ℂ S]

/-- **The lift along the winding curve.**  It is the lift along the longitude before the band, a
fixed shift of the lift on the core at the crossings with radii where `f` is `1`, and drops by
`a + b + 1` degrees across the band. -/
theorem IsBandRadius.exists_windingLift {G : ℝ × ℝ → S} {c : Circle → S} {s₀ : ℝ}
    (hc : IsBandRadius G c s₀) (hG : IsBand G) {δ ε : ℝ} (a b : ℕ) (h : IsMiddle δ ε) (hδ : δ < 1)
    {f : C(S, Circle)} {M : ℝ × ℝ → ℝ} (hM : Continuous M)
    (hMG : ∀ p, Circle.exp (M p) = f (G p)) (hM2 : ∀ s t, M (s + 2 * π, t) = M (s, t) + 2 * π)
    {H₀ : ℝ → ℝ} (hH₀ : IsCircleLift f c H₀) {H : ℝ → ℝ}
    (hH : IsCircleLift f (windingCurve G c δ ε a b) H) (h0 : H (-δ) = H₀ (-δ)) :
    (∀ θ, |θ| < 1 →
        H θ = H₀ (-δ) - M (s₀, -δ) + M (s₀ + windingShift δ ε a b θ, θ)) ∧
      (∀ θ ∈ Icc δ (2 * π - δ), H θ = H₀ θ - 2 * π * (a + b + 1)) ∧
      ∀ n : ℤ, (∀ θ, H₀ (θ + 2 * π) = H₀ θ + n * (2 * π)) →
        ∀ θ, H (θ + 2 * π) = H θ + (n - (a + b + 1 : ℤ) : ℤ) * (2 * π) := by
  have hπ := Real.pi_gt_three
  have hpos := h.pos.trans h.lt
  have hs : ∀ θ, |θ| < 1 → Circle.exp (H θ) =
      Circle.exp (M (s₀ + windingShift δ ε a b θ, θ)) := fun θ hθ => by
    rw [hH.2, hc.windingCurve_exp hG a b hθ, hMG]
  have hband : ∀ θ, |θ| < 1 →
      H θ = H₀ (-δ) - M (s₀, -δ) + M (s₀ + windingShift δ ε a b θ, θ) := by
    intro θ hθ
    have hw : windingShift δ ε a b (-δ) = 0 := by
      simp [windingShift, h.windingTurns_of_le a b le_rfl]
    have := sub_eq_sub_of_exp_eq isPreconnected_Ioo (s := Ioo (-1 : ℝ) 1) (a := -δ) (b := θ)
      (P := H) (Q := fun u => M (s₀ + windingShift δ ε a b u, u)) hH.1.continuousOn
      (hM.comp (continuous_const.add (h.isShift hδ a b).contDiff.continuous |>.prodMk
        continuous_id)).continuousOn (fun u hu => hs u (abs_lt.2 hu))
      ⟨by linarith, by linarith⟩ (abs_lt.1 hθ)
    rw [hw, add_zero, h0] at this
    linarith
  have hδ1 : |δ| < 1 := abs_lt.2 ⟨by linarith, hδ⟩
  have hMd : ∀ (k : ℤ) s t, M (s + k * (2 * π), t) = M (s, t) + k * (2 * π) := by
    intro k s t
    have hp : Periodic (fun u => M (u, t) - u) (2 * π) := fun u => by
      simp only [hM2]
      ring
    have := hp.int_mul k s
    linarith
  -- the increase along the band for both curves
  have hH₀δ : H₀ δ - H₀ (-δ) = M (s₀, δ) - M (s₀, -δ) := by
    have := sub_eq_sub_of_exp_eq isPreconnected_Ioo (s := Ioo (-1 : ℝ) 1) (a := -δ) (b := δ)
      (P := H₀) (Q := fun u => M (s₀, u)) hH₀.1.continuousOn
      (hM.comp (by fun_prop)).continuousOn
      (fun u hu => by rw [hH₀.2, hc.apply_exp u (abs_lt.2 hu), hMG])
      ⟨by linarith, by linarith⟩ (abs_lt.1 hδ1)
    linarith
  have hout : ∀ θ ∈ Icc δ (2 * π - δ), H θ = H₀ θ - 2 * π * (a + b + 1) := by
    intro θ hθ
    have heq : ∀ u ∈ Icc δ (2 * π - δ), Circle.exp (H u) = Circle.exp (H₀ u) := fun u hu => by
      rw [hH.2, hH₀.2, hc.windingCurve_eq hG a b h hδ fun φ hφ he => ?_]
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
      rw [abs_lt] at hφ
      have h1 : (0 : ℝ) < m := by nlinarith [hu.1]
      have h2 : (m : ℝ) < 1 := by nlinarith [hu.2]
      have : (0 : ℤ) < m := by exact_mod_cast h1
      have : m < 1 := by exact_mod_cast h2
      omega
    have := sub_eq_sub_of_exp_eq isPreconnected_Icc (a := δ) (b := θ) hH.1.continuousOn
      hH₀.1.continuousOn heq ⟨le_rfl, by linarith⟩ hθ
    have hb := hband δ hδ1
    rw [windingShift, h.windingTurns_of_ge a b le_rfl,
      show s₀ + -(2 * π * ((a : ℝ) + b + 1)) = s₀ + ((-((a : ℤ) + b + 1) : ℤ) : ℝ) * (2 * π) by
        push_cast; ring, hMd] at hb
    push_cast at hb
    linarith
  refine ⟨hband, hout, fun n hn θ => ?_⟩
  obtain ⟨k, hk⟩ := hH.exists_degree
  have h1 := hk (-δ)
  rw [show -δ + 2 * π = 2 * π - δ by ring,
    hout (2 * π - δ) ⟨by linarith, le_rfl⟩, show 2 * π - δ = -δ + 2 * π by ring, hn, h0] at h1
  have : ((n - (a + b + 1 : ℤ) : ℤ) : ℝ) * (2 * π) = k * (2 * π) := by push_cast; linarith
  rw [hk, this]

end FloerAnalysis.Surgery
