/-
The picture of a closed braid is a closed braid diagram.
-/
import Canon.Diagram.ClosedBraidDiagram
import Canon.Lemmas.Braid.ClosureBridge

/-!
# The picture of a closed braid

Seen from above, the closed braid of a word on `n` strands turns around the axis with increasing
angle, and a ray from the axis that passes through no crossing meets one point of each strand.

## Main results

* `Braid.IsClosedBraidFrom.isClosedBraidDiagram_planeDiagram`: its plane diagram is a closed
  `n`-braid diagram about the origin.
-/

open scoped Manifold ContDiff
open Diagram

namespace Braid

namespace IsClosedBraidFrom

open ClosedBraid

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- The plane diagram of the closed braid of a word on `n` strands is a closed `n`-braid diagram
about the origin. -/
theorem isClosedBraidDiagram_planeDiagram (h : IsClosedBraidFrom w f L) :
    h.planeDiagram.IsClosedBraidDiagram 0 n := by
  have hpolar : ∀ (p : ℝ × ℝ) θ, vertProj (cyl p θ) = polarPoint 0 p.1 θ := fun p θ => by
    rw [vertProj_cyl]
    ext l
    fin_cases l <;> simp [polarPoint]
  have hpos : ∀ k θ, 0 < (strandPos w k θ).1 := fun k θ =>
    lt_of_lt_of_le one_pos (one_le_strandPos_fst w k θ)
  have hD := h.isProjectionOf_planeDiagram
  refine ⟨fun i => ?_, fun φ hφ => ?_⟩
  · refine ⟨fun t => (strandPos w (f i) (Function.minimalPeriod (strandPerm w) (f i) * t)).1,
      fun t => Function.minimalPeriod (strandPerm w) (f i) * t, continuous_const.mul continuous_id,
      fun s t hst => mul_lt_mul_of_pos_left hst (h.period_pos i), fun t => ⟨hpos _ _, ?_⟩⟩
    rw [h.planeDiagram_apply, h.2 i t, hpolar]
  set q : Fin n → EuclideanSpace ℝ (Fin 2) := fun k =>
    h.planeDiagram (h.baseOf k) (h.paramOf k φ) with hq
  have hqp : ∀ k, q k = polarPoint 0 (strandPos w k φ).1 φ := fun k => by
    rw [hq, ← hpolar]
    exact h.diagram_paramOf hD k φ
  have hset : {x | (∃ r, 0 < r ∧ x = polarPoint 0 r φ) ∧ ∃ i t, h.planeDiagram i t = x} =
      Set.range q := by
    ext x
    constructor
    · rintro ⟨⟨r, hr, rfl⟩, i, t, hit⟩
      have e : vertProj (L i t) = vertProj (cyl (r, 0) φ) := by
        rw [← h.planeDiagram_apply, hit, hpolar]
      rw [h.2 i t] at e
      obtain ⟨-, z, hz⟩ := (vertProj_cyl_eq_iff (hpos _ _) hr).1 e
      refine ⟨(strandPerm w ^ z) (f i), ?_⟩
      rw [← hit, hqp, h.planeDiagram_apply, h.apply_eq i t z, hpolar]
      have ha : (Function.minimalPeriod (strandPerm w) (f i) : ℝ) * t - z * (2 * Real.pi) = φ := by
        linarith
      rw [ha]
    · rintro ⟨k, rfl⟩
      exact ⟨⟨_, hpos k φ, hqp k⟩, _, _, rfl⟩
  have hinj : Function.Injective q := fun k k' e => by
    by_contra hk
    have e' : vertProj (cyl (strandPos w k φ) φ) = vertProj (cyl (strandPos w k' φ) φ) := by
      rwa [hpolar, hpolar, ← hqp, ← hqp]
    have hcr : q k ∈ h.planeDiagram.crossings := (h.paramOf_mem_crossings_iff hD k φ).2
      ⟨k', fun e => hk e.symm, ((vertProj_cyl_eq_iff (hpos _ _) (hpos _ _)).1 e').1.symm⟩
    exact hφ _ (hpos k φ) (hqp k ▸ hcr)
  rw [hset, ← Set.image_univ, hinj.injOn.encard_image, Set.encard_univ]
  simp

end IsClosedBraidFrom

end Braid
