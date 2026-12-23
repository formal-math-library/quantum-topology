/-
A homeomorphism of an infinite compact space does not stretch all short distances.
-/
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Locally expanding homeomorphisms

If a homeomorphism of a compact metric space onto itself stretches all short distances by a factor
greater than one, then the space is finite: the inverse contracts short distances, so its powers
carry a finite cover by small sets to finite covers by smaller and smaller sets.

## Main results

* `Pinching.finite_of_expanding`.
-/

open Set Topology Metric Filter

namespace ComplementaryLemmas.Pinching

/-- **A compact space with a locally expanding homeomorphism is finite.** -/
theorem finite_of_expanding {T : Type*} [MetricSpace T] [CompactSpace T] (f : T ≃ₜ T) {c : ℝ}
    (hc : 1 < c) (h : ∀ x, ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, c * dist a b ≤ dist (f a) (f b)) :
    Finite T := by
  choose U hU hexp using h
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set T)) isCompact_univ
    (c := fun x => interior (U x)) (fun x => isOpen_interior)
    fun x _ => mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hU x)⟩
  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous f.symm.continuous) δ hδ
  have hc0 : 0 < c := by linarith
  have step : ∀ a b, dist (f a) (f b) < η → c * dist a b ≤ dist (f a) (f b) := fun a b hab => by
    obtain ⟨x, hx⟩ := hleb a (mem_univ a)
    have h1 := hunif hab
    rw [f.symm_apply_apply, f.symm_apply_apply] at h1
    exact hexp x a (interior_subset (hx (mem_ball_self hδ))) b
      (interior_subset (hx (by rwa [mem_ball, dist_comm])))
  have iter : ∀ (n : ℕ) (a b : T), dist (f^[n] a) (f^[n] b) < η →
      c ^ n * dist a b ≤ dist (f^[n] a) (f^[n] b) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro a b hab
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hab ⊢
      have h1 := step _ _ hab
      have h2 := ih a b (lt_of_le_of_lt (le_mul_of_one_le_left dist_nonneg hc.le)
        (h1.trans_lt hab))
      calc c ^ (n + 1) * dist a b = c * (c ^ n * dist a b) := by ring
        _ ≤ c * dist (f^[n] a) (f^[n] b) := mul_le_mul_of_nonneg_left h2 hc0.le
        _ ≤ _ := h1
  obtain ⟨s, hs, hcov⟩ := Metric.totallyBounded_iff.1
    (isCompact_univ (X := T)).totallyBounded (η / 2) (half_pos hη)
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  obtain ⟨t, ht⟩ := Infinite.exists_subset_card_eq T (hs.toFinset.card + 1)
  have hc' : ∀ x : T, ∃ y ∈ s, x ∈ ball y (η / 2) := fun x => by simpa using hcov (mem_univ x)
  choose y hy hball using hc'
  have close : ∀ n : ℕ, ∃ p ∈ t.offDiag, c ^ n * dist p.1 p.2 < η := fun n => by
    obtain ⟨a, ha, b, hb, hab, hy'⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := t) (t := hs.toFinset) (by rw [ht]; exact Nat.lt_succ_self _)
      (f := fun x => y (f^[n] x)) fun x _ => hs.mem_toFinset.2 (hy _)
    refine ⟨(a, b), Finset.mem_offDiag.2 ⟨ha, hb, hab⟩, ?_⟩
    have h1 := hball (f^[n] a)
    have h2 := hball (f^[n] b)
    rw [mem_ball] at h1 h2
    rw [← show y (f^[n] a) = y (f^[n] b) from hy'] at h2
    have h3 := dist_triangle_right (f^[n] a) (f^[n] b) (y (f^[n] a))
    have h4 : dist (f^[n] a) (f^[n] b) < η := by linarith
    exact (iter n a b h4).trans_lt h4
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image t.offDiag (fun p => dist p.1 p.2)
    ((close 0).imp fun p hp => hp.1)
  have hpos : 0 < dist p.1 p.2 := dist_pos.2 (Finset.mem_offDiag.1 hp).2.2
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (η / dist p.1 p.2) hc
  obtain ⟨q, hq, hlt⟩ := close n
  rw [div_lt_iff₀ hpos] at hn
  exact absurd (hn.trans_le (mul_le_mul_of_nonneg_left (hmin q hq) (by positivity))) hlt.not_gt

end ComplementaryLemmas.Pinching
