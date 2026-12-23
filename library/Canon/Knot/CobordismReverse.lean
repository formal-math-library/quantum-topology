/-
The reverse of a link cobordism.
-/
import Canon.Knot.Cobordism
import Canon.Lemmas.Knot.Cobordism.TimeFlip

/-!
# The reverse of a link cobordism

A link cobordism from `L₀` to `L₁` turned upside down is a link cobordism from `L₁` to `L₀`.

## Main definitions

* `Knot.LinkCobordism.reverse S`: the image of `S` under `(x, t) ↦ (x, 1 - t)`, oriented so that
  it is a link cobordism from the last link of `S` to its first one.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace LinkCobordism

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- The **reverse** of the link cobordism `S` from `L₀` to `L₁`, a link cobordism from `L₁` to
`L₀`: the image of `S` under the reflection `(x, t) ↦ (x, 1 - t)`, with the opposite of the
orientation that the reflection carries over, so that both links keep their directions.

See more: levine-zemke-khovanov-homology-ribbon p.2
Convention: the source calls it the mirror, seen as a cobordism the other way; the time `t` becomes `1 - t` and the orientation of the surface is the one making both ends keep the orientations of their links. -/
def reverse (S : LinkCobordism L₀ L₁) : LinkCobordism L₁ L₀ where
  carrier := {p | (p.1, 1 - p.2) ∈ S.carrier}
  coframe p := rescaleCoframe (-1) (S.coframe (p.1, 1 - p.2))
  exists_chart' := by
    intro p hp
    obtain ⟨V, φ, hφ, q, hq, hqp⟩ := S.exists_chart' _ hp
    refine ⟨Prod.swap ⁻¹' V, timeFlip ∘ φ ∘ Prod.swap, hφ.timeFlip, q.swap, ?_, ?_⟩
    · show q.swap.swap ∈ V
      rw [Prod.swap_swap]
      exact hq
    · show timeFlip (φ q.swap.swap) = p
      rw [Prod.swap_swap, hqp, ← timeFlip_apply, timeFlip_timeFlip]
  isCompact' := by
    have h : {p : EuclideanSpace ℝ (Fin 3) × ℝ | (p.1, 1 - p.2) ∈ S.carrier} ∩
        {p | 0 ≤ p.2 ∧ p.2 ≤ 1} = timeFlip '' (S.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) := by
      rw [image_timeFlip]
      ext p
      constructor
      · rintro ⟨hp, h0, h1⟩
        exact ⟨hp, by show (0 : ℝ) ≤ 1 - p.2; linarith, by show 1 - p.2 ≤ 1; linarith⟩
      · rintro ⟨hp, h0, h1⟩
        have h0' : (0 : ℝ) ≤ 1 - p.2 := h0
        have h1' : 1 - p.2 ≤ 1 := h1
        exact ⟨hp, by linarith, by linarith⟩
    rw [h]
    exact S.isCompact'.image timeFlip.continuous
  bottom' := by
    obtain ⟨ε, hε, h⟩ := S.top'
    refine ⟨ε, hε, fun t ht => ⟨fun x => (h (1 - t) (by linarith)).1 x, fun i s => ?_⟩⟩
    show rescaleCoframe (-1) (S.coframe (L₁ i s, 1 - t)) = _
    rw [(h (1 - t) (by linarith)).2 i s, rescaleCoframe_collarCoframe (by norm_num)]
  top' := by
    obtain ⟨ε, hε, h⟩ := S.bottom'
    refine ⟨ε, hε, fun t ht => ⟨fun x => (h (1 - t) (by linarith)).1 x, fun i s => ?_⟩⟩
    show rescaleCoframe (-1) (S.coframe (L₀ i s, 1 - t)) = _
    rw [(h (1 - t) (by linarith)).2 i s, rescaleCoframe_collarCoframe (by norm_num)]

end LinkCobordism

end Knot
