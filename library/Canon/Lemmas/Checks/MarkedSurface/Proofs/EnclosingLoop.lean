import Canon.Lemmas.MarkedSurface.TaggedArc.EnoughEdges
import Canon.Lemmas.MarkedSurface.TaggedArc.TaggedDictionary
import Canon.MarkedSurface.TaggedArc.Proofs.PositiveLift

/-!
# The loop closely wrapped around an arc

An arc of a bordered surface that ends at a puncture and at another marked point is enclosed,
together with the puncture, by exactly one loop.

## Main results

* `Checks.existsUnique_isEnclosingLoop`: there is one such loop.
-/

open Set MarkedSurface
open scoped Manifold ContDiff

namespace Checks

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S}

/-- **One loop wraps closely around an arc.** On a bordered surface let the arc `a` join the
puncture `b` to another marked point `p`. Exactly one loop encloses `a` and `b`, and it is based
at `p`. -/
theorem existsUnique_isEnclosingLoop (h : IsBordered o M) {a : Arc (𝓡∂ 2) M} {p b : S}
    (hb : IsPuncture (𝓡∂ 2) M b) (hba : b ∈ a.ends) (hpa : p ∈ a.ends) (hp : p ≠ b) :
    (∃! l : Arc (𝓡∂ 2) M, l.IsEnclosingLoop a b) ∧
      ∀ l : Arc (𝓡∂ 2) M, l.IsEnclosingLoop a b → l.ends = {p} := by
  obtain ⟨G, C, _, _, _, E, _, _, _, pr, cusp, κ, L, -⟩ := h.exists_isPositiveLift
  have := L.isFareyAction
  have hι := h.hasEnoughEdges L
  obtain ⟨q, rfl⟩ := exists_markedPoint_eq L hb.1
  rw [ends_eq_image_markedPoint L] at hpa
  obtain ⟨r, hr, rfl⟩ := hpa
  have hq := (markedPoint_mem_ends_iff L a q).1 hba
  have hrq : r ≠ q := fun e => hp (congrArg _ e)
  have key (l : Arc (𝓡∂ 2) M) : l.IsEnclosingLoop a (markedPoint L q) ↔
      FareySet.IsLoopAround (arcOrbit L l) (arcOrbit L a) q :=
    (isEnclosingLoop_iff L).trans
      ⟨fun ⟨_, e, hl⟩ => markedPoint_injective L e ▸ hl, fun hl => ⟨q, rfl, hl⟩⟩
  simp only [key]
  refine ⟨?_, fun l hl => ?_⟩
  · have hqp := (isPuncture_markedPoint_iff L q).1 hb
    obtain ⟨x, hx⟩ := (L.arcSystem hι).exists_isLoop hqp hq hr hrq
    obtain ⟨l, rfl⟩ := arcOrbit_surjective L x
    exact ⟨l, hx, fun l' hl' => arcOrbit_injective L (hl'.unique hx)⟩
  · obtain ⟨-, r', -, ha, he⟩ := hl.ends_eq
    rw [ha] at hr
    obtain rfl := hr.resolve_right hrq
    rw [ends_eq_image_markedPoint L, he, image_singleton]

end Checks
