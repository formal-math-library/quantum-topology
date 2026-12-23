/-
Continuous parameters of a moving point on a moving link.
-/
import Canon.Knot.Basic
import Canon.Lemmas.ContinuousLog.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Parameters on a moving link

A point that moves continuously on a continuously moving link stays on one component and has a
continuous parameter there: the parameters of the circle are a continuous function, as their graph
is compact, and so have a continuous angle.

## Main results

* `FloerLinks.OnePigment.MoveWrithe.exists_param`: the component and the parameter.
* `FloerLinks.OnePigment.MoveWrithe.exists_uIcc_of_between`: how far an interval can be moved
  by a period.
-/

noncomputable section

open Set Complex
open scoped Manifold Real

namespace FloerLinks.OnePigment.MoveWrithe

variable {n : ℕ} {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {R : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- **A moving point has a continuous parameter.** -/
theorem exists_param (hΦ : ∀ i, Continuous fun p : ℝ × ℝ => Φ p.1 i p.2)
    (hR : ContinuousOn R (Icc 0 1)) (hmem : ∀ t ∈ Icc (0 : ℝ) 1, R t ∈ (Φ t).carrier) :
    ∃ (i : Fin n) (ρ : ℝ → ℝ), ContinuousOn ρ (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Φ t i (ρ t) = R t := by
  classical
  set B := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * π)
  have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
  let K : Fin n → Set (ℝ × ℝ) := fun i => B ∩ {p | Φ p.1 i p.2 = R p.1}
  have hK : ∀ i, IsCompact (K i) := fun i => by
    have hc : ContinuousOn (fun p : ℝ × ℝ => (Φ p.1 i p.2, R p.1)) B :=
      (hΦ i).continuousOn.prodMk (hR.comp continuousOn_fst fun p hp => hp.1)
    exact hB.of_isClosed_subset (hc.preimage_isClosed_of_isClosed
      (isClosed_Icc.prod isClosed_Icc) isClosed_diagonal) inter_subset_left
  have hcover : ∀ t ∈ Icc (0 : ℝ) 1, ∃ i θ, (t, θ) ∈ K i := fun t ht => by
    obtain ⟨i, θ, hθ⟩ := mem_iUnion.1 (hmem t ht)
    obtain ⟨θ', hθ', e⟩ := ((Φ t).periodic i).exists_mem_Ico₀ Real.two_pi_pos θ
    exact ⟨i, θ', ⟨ht, Ico_subset_Icc_self hθ'⟩, e.symm.trans hθ⟩
  have huniq : ∀ {i j t θ θ'}, (t, θ) ∈ K i → (t, θ') ∈ K j →
      i = j ∧ exp (θ * I) = exp (θ' * I) := by
    intro i j t θ θ' h h'
    obtain ⟨rfl, m, hm⟩ := (Φ t).injective ((h.2 : Φ t i θ = R t).trans h'.2.symm)
    refine ⟨rfl, exp_eq_exp_iff_exists_int.2 ⟨m, ?_⟩⟩
    rw [show θ = θ' + m * (2 * π) by linarith]
    push_cast
    ring
  -- one component
  obtain ⟨i, θ₀, h₀⟩ := hcover 0 (left_mem_Icc.2 zero_le_one)
  have hone : ∀ t ∈ Icc (0 : ℝ) 1, ∃ θ, (t, θ) ∈ K i := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t, ht, hno⟩ := hcon
    obtain ⟨j, θ, hj⟩ := hcover t ht
    have hji : j ≠ i := fun e => hno θ (e ▸ hj)
    set s₁ := Prod.fst '' K i
    set s₂ := ⋃ l ∈ {l : Fin n | l ≠ i}, Prod.fst '' K l
    have h₁ : IsClosed s₁ := ((hK i).image continuous_fst).isClosed
    have h₂ : IsClosed s₂ :=
      (Set.toFinite _).isClosed_biUnion fun l _ => ((hK l).image continuous_fst).isClosed
    have hsub : Icc (0 : ℝ) 1 ⊆ s₁ ∪ s₂ := fun t ht => by
      obtain ⟨l, θ, hl⟩ := hcover t ht
      rcases eq_or_ne l i with rfl | hne
      exacts [.inl ⟨_, hl, rfl⟩, .inr (mem_biUnion hne ⟨_, hl, rfl⟩)]
    obtain ⟨x, -, ⟨⟨x₁, θ₁⟩, hx₁, rfl⟩, hx₂⟩ := isPreconnected_closed_iff.1
      isPreconnected_Icc s₁ s₂ h₁ h₂ hsub
      ⟨0, left_mem_Icc.2 zero_le_one, ⟨_, h₀, rfl⟩⟩ ⟨t, ht, mem_biUnion hji ⟨_, hj, rfl⟩⟩
    obtain ⟨l, hl, ⟨x₂, θ₂⟩, hy, e⟩ := mem_iUnion₂.1 hx₂
    obtain rfl : x₂ = x₁ := e
    exact hl (huniq hy hx₁).1
  choose! θ hθ using hone
  -- its point of the circle is continuous
  set u : ℝ → ℂ := fun t => exp (θ t * I)
  have hu : ContinuousOn u (Icc 0 1) := by
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨Prod.fst '' (K i ∩
      {p | exp ((p.2 : ℂ) * I) ∈ C}), ?_, ?_⟩
    · exact (((hK i).inter_right (hC.preimage (by fun_prop))).image continuous_fst).isClosed
    · ext t
      constructor
      · rintro ⟨h, ht⟩
        exact ⟨⟨(t, θ t), ⟨hθ t ht, h⟩, rfl⟩, ht⟩
      · rintro ⟨⟨⟨s, θ'⟩, ⟨h, h'⟩, rfl⟩, ht⟩
        exact ⟨show exp _ ∈ C from (huniq (hθ s ht) h).2 ▸ h', ht⟩
  obtain ⟨φ, hφ, hφe⟩ := ContinuousLog.hasLogOn_of_isCompact_convex isCompact_Icc
    (convex_Icc (0 : ℝ) 1) hu fun t _ => exp_ne_zero _
  refine ⟨i, fun t => (φ t).im, continuous_im.comp_continuousOn hφ, fun t ht => ?_⟩
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 (hφe t ht).symm
  have e : (φ t).im = θ t + m * (2 * π) := by
    rw [hm]
    simp
  have hper : Φ t i (θ t + m * (2 * π)) = Φ t i (θ t) := ((Φ t).periodic i).int_mul m (θ t)
  show Φ t i (φ t).im = R t
  rw [e, hper]
  exact (hθ t ht).2

/-- A point strictly between two that are less than a period apart, moved by periods, is past one
of the periodic copies of the far one. -/
theorem exists_uIcc_of_between {a r b : ℝ} (hr : a < r ∧ r < b ∨ b < r ∧ r < a)
    (hab : |b - a| < 2 * π) {k : ℤ} (hk : k ≠ 0) :
    ∃ l : ℤ, b + l * (2 * π) ∈ uIcc a (r + k * (2 * π)) := by
  rw [abs_lt] at hab
  have hp := Real.pi_pos
  rcases lt_or_gt_of_ne hk with hk | hk
  · have h : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have h' : (k : ℝ) * (2 * π) ≤ -1 * (2 * π) := mul_le_mul_of_nonneg_right h (by positivity)
    rcases hr with hr | hr
    · exact ⟨-1, mem_uIcc.2 (.inr ⟨by push_cast; linarith, by push_cast; linarith⟩)⟩
    · exact ⟨0, mem_uIcc.2 (.inr ⟨by push_cast; linarith, by push_cast; linarith⟩)⟩
  · have h : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have h' : 1 * (2 * π) ≤ (k : ℝ) * (2 * π) := mul_le_mul_of_nonneg_right h (by positivity)
    rcases hr with hr | hr
    · exact ⟨0, mem_uIcc.2 (.inl ⟨by push_cast; linarith, by push_cast; linarith⟩)⟩
    · exact ⟨1, mem_uIcc.2 (.inl ⟨by push_cast; linarith, by push_cast; linarith⟩)⟩

end FloerLinks.OnePigment.MoveWrithe

end
