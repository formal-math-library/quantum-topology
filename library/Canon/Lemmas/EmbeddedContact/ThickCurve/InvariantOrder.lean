/-
The orders of holomorphic functions whose zeros do not depend on the first variable.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.LocalTuples

/-!
# Zeros that do not depend on the first variable

If the zeros of a holomorphic function of two variables do not depend on the first variable, then
neither do their orders.

## Main result

* `EmbeddedContact.eventually_analyticOrderAt_eq`.
-/

open Metric Topology

noncomputable section

namespace EmbeddedContact

/-- **Zeros that do not depend on the first variable** have orders that do not, either. -/
theorem eventually_analyticOrderAt_eq {f : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (hf : AnalyticAt ℂ f p)
    (h0 : ∃ᶠ x in 𝓝 p, f x ≠ 0) (h : ∀ᶠ q in 𝓝 (p, p.1), f q.1 = 0 → f (q.2, q.1.2) = 0) :
    ∀ᶠ x in 𝓝 p, analyticOrderAt (fun w => f (x.1, w)) x.2 ≠ ⊤ ∧
      analyticOrderAt (fun w => f (x.1, w)) x.2 = analyticOrderAt (fun w => f (p.1, w)) x.2 := by
  obtain ⟨ε, hε, h1⟩ := eventually_nhds_iff_ball.1 (h.and
    ((continuousAt_fst (p := (p, p.1))).eventually hf.eventually_analyticAt))
  have h2 {x w x' : ℂ} (hx : x ∈ ball p.1 ε) (hw : w ∈ ball p.2 ε) (hx' : x' ∈ ball p.1 ε) :
      ((x, w), x') ∈ ball (p, p.1) ε := by
    simp only [mem_ball, Prod.dist_eq, max_lt_iff] at *
    exact ⟨⟨hx, hw⟩, hx'⟩
  have hp := mem_ball_self (x := p.1) hε
  obtain ⟨r, hr, hrε, d, b, hb0, hb, -, h3, h4⟩ := FloerAnalysis.exists_zeros_of_analyticAt
    (σ₀ := p.1) (w₀ := p.2) hf h0 (ball_mem_nhds _ hε)
  have h4 := h4.resolve_left fun h5 => h0 <| by
    filter_upwards [prod_mem_nhds (ball_mem_nhds p.1 hε) (ball_mem_nhds p.2 hr)] with x hx
    refine not_not.2 ((h1 _ (h2 hp (hrε hx.2) hx.1)).1 ?_)
    exact apply_eq_zero_of_analyticOrderAt_ne_zero (f := fun w => f (p.1, w))
      (by simp [h5 x.2 hx.2])
  have h5 : ∀ᶠ σ in 𝓝[≠] p.1, ∀ i, b σ i = p.2 := by
    filter_upwards [h3, hb.filter_mono nhdsWithin_le_nhds,
      nhdsWithin_le_nhds (ball_mem_nhds p.1 hε)] with σ h6 h7 h8 i
    have h9 : f (σ, b σ i) = 0 := by
      refine apply_eq_zero_of_analyticOrderAt_ne_zero (f := fun w => f (σ, w)) ?_
      rw [← h6 _ (h7 i)]
      have : Nonempty {j // b σ j = b σ i} := ⟨⟨i, rfl⟩⟩
      exact_mod_cast Nat.card_pos.ne'
    have h10 := (h1 _ (h2 h8 (hrε (h7 i)) hp)).1 h9
    by_contra h11
    have h12 := h4 _ (h7 i)
    have : IsEmpty {j // b p.1 j = b σ i} := ⟨fun j => h11 (j.2.symm.trans (hb0 _))⟩
    have h13 : AnalyticAt ℂ (fun w => f (p.1, w)) (b σ i) :=
      (h1 _ (h2 hp (hrε (h7 i)) hp)).2.comp₂ analyticAt_const analyticAt_id
    rw [Nat.card_of_isEmpty, Nat.cast_zero, eq_comm, h13.analyticOrderAt_eq_zero] at h12
    exact h12 h10
  filter_upwards [continuousAt_snd.eventually_mem (ball_mem_nhds p.2 hr),
    (continuousAt_fst (p := p)).eventually (eventually_nhdsWithin_iff.1 (h3.and h5))] with x hx h6
  rw [← h4 _ hx]
  obtain h7 | h7 := eq_or_ne x.1 p.1
  · simp [h7, ← h4 _ hx]
  · obtain ⟨h8, h9⟩ := h6 h7
    simp [← h8 _ hx, h9, hb0]

end EmbeddedContact
