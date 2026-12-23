import Canon.Lemmas.Diagram.PlaneReidemeister

/-!
# The move at an event time, in its round disc

At an event time of the projection of a family of links the diagrams shortly before and of the
hybrid link differ by one Reidemeister move in a round disc about the point of the event that is
at least twice as wide as the bump of the hybrid; and whatever curves agree with those of the
event time over that bump are not in general position.

## Main results

* `Diagram.IsEventTimeAt.exists_moveInRoundDisc`, `Diagram.IsEventTimeAt.not_isGenericOn`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Diagram

variable {n : ℕ}

open PlaneDiagram in
/-- At an event time the diagrams of `F s` and of the hybrid link differ by a kink, a bigon or a
slide of a triangle, in a round disc about the point of the event of radius at least `2 ρ`; a
triangle slides only when the curves of the event time are immersed with transversal double
points. -/
theorem IsEventTimeAt.exists_moveInRoundDisc
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {e : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (he : IsEventTimeAt (fun u i t => vertProj (F u i t)) e x) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ, IsBumpAt χ x ρ → ∃ δ > 0, ∀ s t,
      e - δ < s → s < e → e < t → t < e + δ →
      ∀ (G : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (D H : PlaneDiagram n),
        (∀ l τ, G l τ = F (s + (t - s) * χ (vertProj (F e l τ))) l τ) →
        D.IsProjectionOf (F s) → H.IsProjectionOf G →
        (∀ l τ, vertProj (F e l τ) ∉ Metric.ball x ρ → (H.IsOver l τ ↔ D.IsOver l τ)) →
        ∃ R, 2 * ρ ≤ R ∧
          ((∃ i a b u v, D.AddsKink H x R i a b u v ∨ H.AddsKink D x R i a b u v) ∨
            (∃ i j a b a' b' p q, D.AddsBigon H x R i j a b a' b' p q ∨
              H.AddsBigon D x R i j a b a' b' p q) ∨
            ((∀ l τ, deriv (fun τ => vertProj (F e l τ)) τ ≠ 0) ∧
              ∀ l m τ σ, vertProj (F e l τ) = vertProj (F e m σ) → ¬ SameParam l m τ σ →
                planeDet (deriv (fun τ => vertProj (F e l τ)) τ)
                  (deriv (fun τ => vertProj (F e m τ)) σ) ≠ 0) ∧
            ∃ i j k a b a' b' a'' b'' y z w y' z' w',
              D.SlidesTriangle H x R i j k a b a' b' a'' b'' y z w y' z' w') := by
  rcases he with ⟨i, t₀, hc, rfl⟩ | ⟨i, j, s₀, t₀, ht, rfl⟩ | ⟨i, j, k, s₀, t₀, r₀, ht, rfl⟩
  · obtain ⟨ρ₀, hρ₀, h⟩ := hc.exists_addsKink F hF
    refine ⟨ρ₀, hρ₀, fun ρ hρ hρ' χ hχ => ?_⟩
    obtain ⟨δ, hδ, h⟩ := h ρ hρ hρ' χ hχ
    refine ⟨δ, hδ, fun s t h1 h2 h3 h4 G D H hG hD hH hover => ?_⟩
    obtain ⟨R, a, b, u, v, hR, hk⟩ := h s t h1 h2 h3 h4 G D H hG hD hH hover
    exact ⟨R, hR, Or.inl ⟨i, a, b, u, v, hk⟩⟩
  · -- name the upper branch first
    have hne : F e i s₀ 2 ≠ F e j t₀ 2 := fun heq =>
      ht.not_sameParam ((F e).injective (eq_of_vertProj_eq_of_apply_two_eq ht.eq heq))
    obtain ⟨i', j', s', t', ht', hlt, hx⟩ : ∃ i' j' s' t',
        IsTangencyTime (fun u i t => vertProj (F u i t)) e i' j' s' t' ∧
          F e j' t' 2 < F e i' s' 2 ∧ vertProj (F e i' s') = vertProj (F e i s₀) := by
      rcases lt_or_gt_of_ne hne with h | h
      exacts [⟨j, i, t₀, s₀, ht.symm, h, ht.eq.symm⟩, ⟨i, j, s₀, t₀, ht, h, rfl⟩]
    obtain ⟨ρ₀, hρ₀, h⟩ := ht'.exists_addsBigon F hF hlt
    rw [hx] at h
    refine ⟨ρ₀, hρ₀, fun ρ hρ hρ' χ hχ => ?_⟩
    obtain ⟨δ, hδ, h⟩ := h ρ hρ hρ' χ hχ
    refine ⟨δ, hδ, fun s t h1 h2 h3 h4 G D H hG hD hH hover => ?_⟩
    obtain ⟨R, a, b, a', b', p, q, hR, hk⟩ := h s t h1 h2 h3 h4 G D H hG hD hH hover
    exact ⟨R, hR, Or.inr (Or.inl ⟨i', j', a, b, a', b', p, q, hk⟩)⟩
  · obtain ⟨i', j', k', s', t', r', ht', h12, h23, hx⟩ := ht.exists_height_lt
    obtain ⟨ρ₀, hρ₀, h⟩ := ht'.exists_slidesTriangle F hF h12 h23
    rw [hx] at h
    refine ⟨ρ₀, hρ₀, fun ρ hρ hρ' χ hχ => ?_⟩
    obtain ⟨δ, hδ, h⟩ := h ρ hρ hρ' χ hχ
    refine ⟨δ, hδ, fun s t h1 h2 h3 h4 G D H hG hD hH hover => ?_⟩
    obtain ⟨R, a, b, a', b', a'', b'', y, z, w, y', z', w', hR, hk, -⟩ :=
      h s t h1 h2 h3 h4 G D H hG hD hH hover
    exact ⟨R, hR, Or.inr (Or.inr ⟨⟨ht.deriv_ne_zero, ht.transversal⟩,
      i', j', k', a, b, a', b', a'', b'', y, z, w, y', z', w', hk⟩)⟩

/-- Curves that agree with those of an event time near the point of the event are not in general
position. -/
theorem IsEventTimeAt.not_isGenericOn {c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {e : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (he : IsEventTimeAt c e x)
    {Q : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} (hQ : ∀ i τ, c e i τ = x → Q i =ᶠ[𝓝 τ] c e i) :
    ¬ Reidemeister.IsGenericOn (2 * Real.pi) Q fun _ => univ := by
  intro h
  rcases he with ⟨i, t₀, hc, hx⟩ | ⟨i, j, s, t, ht, hx⟩ | ⟨i, j, k, s, t, r, ht, hx⟩
  · exact h.deriv_ne_zero i t₀ (mem_univ _) ((hQ i t₀ hx).deriv_eq.trans hc.deriv_eq_zero)
  · have hi := hQ i s hx
    have hj := hQ j t (ht.eq.symm.trans hx)
    refine h.transversal i j s (mem_univ _) t (mem_univ _) ?_ ht.not_sameParam ?_
    · exact hi.eq_of_nhds.trans (ht.eq.trans hj.eq_of_nhds.symm)
    · rw [hi.deriv_eq, hj.deriv_eq, ht.planeDet_eq_zero]
  · have hi := (hQ i s hx).eq_of_nhds
    have hj := (hQ j t (ht.eq₁₂.symm.trans hx)).eq_of_nhds
    have hk := (hQ k r (ht.eq₂₃.symm.trans (ht.eq₁₂.symm.trans hx))).eq_of_nhds
    rcases h.no_triple i j k s (mem_univ _) t (mem_univ _) r (mem_univ _)
      (hi.trans (ht.eq₁₂.trans hj.symm)) (hj.trans (ht.eq₂₃.trans hk.symm)) with h' | h' | h'
    exacts [ht.not_sameParam₁₂ h', ht.not_sameParam₂₃ h', ht.not_sameParam₁₃ h']

end Diagram
