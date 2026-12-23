/-
Components of surfaces of cobordisms that reach the time zero.
-/
import Canon.Knot.CobordismStack
import Canon.Lemmas.Knot.Cobordism.AmbientTrack

/-!
# Components that reach the time zero

In a stack, the components of the two parts reach the seam and from there the time zero, if those
of the parts reach their lower ends.  Along a family of links every point of a level moves to a
point of the first one.

## Main results

* `FarFloer.HaydenSundberg.exists_snd_eq_zero_of_stack`;
* `FarFloer.HaydenSundberg.exists_snd_eq_zero_of_levels`.
-/

noncomputable section

open scoped Manifold ContDiff unitInterval
open Set Knot Knot.LinkCobordism

namespace FarFloer.HaydenSundberg

variable {n₀ n₁ n₂ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}

/-- In a stack every component reaches the time zero, if in both parts every component does. -/
theorem exists_snd_eq_zero_of_stack {S : LinkCobordism L₀ L₁} {S' : LinkCobordism L₁ L₂}
    (hS : ∀ p : S.surface, ∃ q ∈ connectedComponent p, q.1.2 = 0)
    (hS' : ∀ p : S'.surface, ∃ q ∈ connectedComponent p, q.1.2 = 0)
    (p : (S.stack S').surface) : ∃ q ∈ connectedComponent p, q.1.2 = 0 := by
  have hj : ∀ a : S.surface, (a.1.1, a.1.2 / 2) ∈ (S.stack S').surface := fun a => by
    refine ⟨Or.inl ⟨by linarith [a.2.2.2], ?_⟩, by linarith [a.2.2.1], by linarith [a.2.2.2]⟩
    simpa [mul_div_cancel₀] using a.2.1
  have hk : ∀ b : S'.surface, (b.1.1, (b.1.2 + 1) / 2) ∈ (S.stack S').surface := fun b => by
    refine ⟨Or.inr ⟨by linarith [b.2.2.1], ?_⟩, by linarith [b.2.2.1], by linarith [b.2.2.2]⟩
    simpa [mul_div_cancel₀] using b.2.1
  let j : S.surface → (S.stack S').surface := fun a => ⟨_, hj a⟩
  let k : S'.surface → (S.stack S').surface := fun b => ⟨_, hk b⟩
  have hjc : Continuous j := by fun_prop
  have hkc : Continuous k := by fun_prop
  -- from the lower part
  have low : ∀ (z : (S.stack S').surface) (a : S.surface), j a = z →
      ∃ q ∈ connectedComponent z, q.1.2 = 0 := by
    rintro _ a rfl
    obtain ⟨q, hq, h0⟩ := hS a
    exact ⟨j q, hjc.image_connectedComponent_subset a (mem_image_of_mem j hq),
      show q.1.2 / 2 = 0 by rw [h0, zero_div]⟩
  have cover : ∀ z : (S.stack S').surface, (∃ a, j a = z) ∨
      ∃ b, k b = z ∧ 1 / 2 < z.1.2 := fun z => by
    rcases le_or_gt z.1.2 (1 / 2) with h | h
    · exact Or.inl ⟨⟨(z.1.1, 2 * z.1.2 + 0), ((stack_isPieceOn_left S S' _ h _).1).1 z.2.1,
        show 0 ≤ 2 * z.1.2 + 0 by linarith [z.2.2.1], show 2 * z.1.2 + 0 ≤ 1 by linarith⟩,
        Subtype.ext (Prod.ext rfl (show (2 * z.1.2 + 0) / 2 = z.1.2 by ring))⟩
    · exact Or.inr ⟨⟨(z.1.1, 2 * z.1.2 + -1), ((stack_isPieceOn_right S S' _ h.le _).1).1 z.2.1,
        show 0 ≤ 2 * z.1.2 + -1 by linarith, show 2 * z.1.2 + -1 ≤ 1 by linarith [z.2.2.2]⟩,
        Subtype.ext (Prod.ext rfl (show (2 * z.1.2 + -1 + 1) / 2 = z.1.2 by ring)), h⟩
  rcases cover p with ⟨a, ha⟩ | ⟨b, rfl, -⟩
  · exact low p a ha
  -- from the upper part through the seam
  obtain ⟨b', hb', h0⟩ := hS' b
  rcases cover (k b') with ⟨a, ha⟩ | ⟨_, -, h⟩
  · obtain ⟨q, hq, hq0⟩ := low _ a ha
    exact ⟨q, connectedComponent_eq (hkc.image_connectedComponent_subset b
      (mem_image_of_mem k hb')) ▸ hq, hq0⟩
  · rw [show (k b').1.2 = (b'.1.2 + 1) / 2 from rfl, h0] at h
    norm_num at h

/-- Every component of a surface whose levels are a family of links reaches the time zero. -/
theorem exists_snd_eq_zero_of_levels {S : LinkCobordism L₀ L₁} {n : ℕ}
    (Ψ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hΨ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Ψ p.1 i p.2)
    (hlev : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S.carrier ↔ x ∈ (Ψ t).carrier)
    (p : S.surface) : ∃ q ∈ connectedComponent p, q.1.2 = 0 := by
  obtain ⟨⟨x, t⟩, hx, ht⟩ := p
  obtain ⟨i, θ, rfl⟩ := Link.mem_carrier.1 ((hlev t ht x).1 hx)
  let γ : I → S.surface := fun s =>
    ⟨(Ψ s i θ, (s : ℝ)), (hlev s s.2 _).2 (Link.mem_carrier.2 ⟨i, θ, rfl⟩), s.2⟩
  have hγ : Continuous γ := Continuous.subtype_mk
    (((hΨ i).continuous.comp (continuous_subtype_val.prodMk continuous_const)).prodMk
      continuous_subtype_val) _
  exact ⟨γ 0, (isPreconnected_range hγ).subset_connectedComponent ⟨⟨t, ht⟩, rfl⟩ ⟨0, rfl⟩, rfl⟩

end FarFloer.HaydenSundberg
