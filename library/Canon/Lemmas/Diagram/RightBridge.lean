/-
The segment on the right of the two arcs of a saddle, seen from the arcs that run into the disc.
-/
import Canon.Lemmas.Diagram.PlaneMovie
import Canon.Lemmas.Diagram.PlaneCrossings

/-!
# The bridge of a saddle, seen from the curves that run into the disc

At a saddle the two arcs of the first diagram in the disc are joined by a straight segment on
their right (`Diagram.PlaneDiagram.HasRightBridgeIn`).  The ends of the segment are given by
parameters counted from the two points at which the curves enter the disc.  Here they are
counted from earlier parameter points of the two curves, from which the curves run to the disc
without meeting a crossing: the form in which the segment is used for a code of the diagram.
-/

open Metric Set

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- Let the two arcs that run into a disc from the points `p₀` and `p₁` of the closed disc be
joined by a straight segment on their right, and let no crossing lie in the closed disc.  Let the
curve `i` run from the parameter `s` to the point `p₀`, which it reaches at `s + δ`, without
meeting a crossing, and the curve `i'` from `s'` to `p₁` likewise.  Then the two curves run on,
without meeting a crossing, to parameters `s + t` and `s' + t'` at the two ends of the segment:
no point of the diagram lies on the segment strictly between its ends, and the segment leaves
both curves to their right. -/
theorem HasRightBridgeIn.exists_runs {D : PlaneDiagram n} {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {p₀ p₁ : EuclideanSpace ℝ (Fin 2)} (h : D.HasRightBridgeIn x r p₀ p₁)
    (hfree : ∀ z ∈ D.crossings, z ∉ closedBall x r) (hp₀ : p₀ ∈ closedBall x r)
    (hp₁ : p₁ ∈ closedBall x r) {i i' : Fin n} {s s' δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ')
    (hs : D i (s + δ) = p₀) (hs' : D i' (s' + δ') = p₁)
    (hrun : ∀ θ ∈ Ioo 0 δ, D i (s + θ) ∉ D.crossings)
    (hrun' : ∀ θ ∈ Ioo 0 δ', D i' (s' + θ) ∉ D.crossings) :
    ∃ t t' : ℝ, 0 < t ∧ 0 < t' ∧ (∀ θ ∈ Ioc 0 t, D i (s + θ) ∉ D.crossings) ∧
      (∀ θ ∈ Ioc 0 t', D i' (s' + θ) ∉ D.crossings) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, ∀ j τ,
        D j τ ≠ D i (s + t) + u • (D i' (s' + t') - D i (s + t))) ∧
      planeDet (deriv (D i) (s + t)) (D i' (s' + t') - D i (s + t)) < 0 ∧
      planeDet (deriv (D i') (s' + t')) (D i (s + t) - D i' (s' + t')) < 0 := by
  obtain ⟨i₀, i₁, s₀, s₁, θ₀, θ₁, h0, h1, hθ₀, hθ₁, hb₀, hb₁, hseg, hw, hw'⟩ := h
  -- a curve that reaches a point of the closed disc is there the curve of the bridge
  have key : ∀ {j j₀ : Fin n} {σ σ₀ η θ : ℝ} {p : EuclideanSpace ℝ (Fin 2)}, 0 < η →
      p ∈ closedBall x r → D j (σ + η) = p → D j₀ σ₀ = p → 0 < θ →
      (∀ τ ∈ Ioo 0 η, D j (σ + τ) ∉ D.crossings) →
      (∀ τ ∈ Ioc 0 θ, D j₀ (σ₀ + τ) ∈ ball x r) →
      SameParam j₀ j (σ₀ + θ) (σ + (η + θ)) ∧
        ∀ τ ∈ Ioc 0 (η + θ), D j (σ + τ) ∉ D.crossings := by
    intro j j₀ σ σ₀ η θ p hη hp hj hj₀ hθ hrun hball
    have hsp : SameParam j₀ j σ₀ (σ + η) := by
      by_contra hne
      exact hfree _ (D.mem_crossings (hj₀.trans hj.symm) hne) (hj₀ ▸ hp)
    have hadd : ∀ τ : ℝ, SameParam j₀ j (σ₀ + τ) (σ + (η + τ)) := fun τ => by
      obtain ⟨hjj, m, hm⟩ := hsp
      exact ⟨hjj, m, by linarith⟩
    refine ⟨hadd θ, fun τ hτ => ?_⟩
    rcases lt_trichotomy τ η with hlt | rfl | hgt
    · exact hrun τ ⟨hτ.1, hlt⟩
    · rw [hj]
      exact fun hc => hfree _ hc hp
    · have h2 := D.apply_eq_of_sameParam (hadd (τ - η))
      rw [show σ + (η + (τ - η)) = σ + τ by ring] at h2
      rw [← h2]
      exact fun hc => hfree _ hc (ball_subset_closedBall
        (hball (τ - η) ⟨by linarith, by linarith [hτ.2]⟩))
  obtain ⟨hsp, hfr⟩ := key hδ hp₀ hs h0 hθ₀ hrun hb₀
  obtain ⟨hsp', hfr'⟩ := key hδ' hp₁ hs' h1 hθ₁ hrun' hb₁
  refine ⟨δ + θ₀, δ' + θ₁, by linarith, by linarith, hfr, hfr', ?_, ?_, ?_⟩
  · rw [← D.apply_eq_of_sameParam hsp, ← D.apply_eq_of_sameParam hsp']
    exact hseg
  · rw [← D.apply_eq_of_sameParam hsp, ← D.apply_eq_of_sameParam hsp',
      ← D.deriv_eq_of_sameParam hsp]
    exact hw
  · rw [← D.apply_eq_of_sameParam hsp, ← D.apply_eq_of_sameParam hsp',
      ← D.deriv_eq_of_sameParam hsp']
    exact hw'

end PlaneDiagram

end Diagram
