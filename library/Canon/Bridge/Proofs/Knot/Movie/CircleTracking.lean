import Canon.Other.Proofs.Knot.Cobordism.Elementary
import Canon.Other.Proofs.Lemmas.Knot.LinkSameImage

/-!
# Following a component off a region

A continuous family of closed curves, each of which lies over a closed region or on a fixed link,
stays on a component of that link that misses the region if it starts on it.

## Main results

* `Canon.Link.mapsTo_range_of_off`.
-/

noncomputable section

open Set

namespace Canon.Link

/-- A connected family of points that lie over a closed region or on a link stays on a component
that misses the region once it has a point of it. -/
theorem mapsTo_range_of_off {K : Link} {Q : Set (ℝ × ℝ)} (hQ : IsClosed Q)
    {i : Fin K.numComponents} (hi : ∀ t, K.shadow i t ∉ Q) {α : Type*} [TopologicalSpace α]
    {C : α → EuclideanSpace ℝ (Fin 3)} {S : Set α} (hS : IsPreconnected S) (hC : ContinuousOn C S)
    (hoff : ∀ p ∈ S, (C p 0, C p 1) ∉ Q → C p ∈ K.image) {p₀ : α} (hp₀ : p₀ ∈ S)
    (h₀ : C p₀ ∈ range (K.curve i)) : MapsTo C S (range (K.curve i)) := by
  have hclosed : ∀ m, IsClosed (range (K.curve m)) := fun m => by
    rw [← (K.periodic m).image_Icc one_pos 0]
    exact (isCompact_Icc.image (K.smooth m).continuous).isClosed
  set B := {x : EuclideanSpace ℝ (Fin 3) | (x 0, x 1) ∈ Q} ∪
    ⋃ m ∈ {m | m ≠ i}, range (K.curve m)
  have hB : IsClosed B := (hQ.preimage (by fun_prop)).union
    ((Set.toFinite _).isClosed_biUnion fun m _ => hclosed m)
  have hcover : C '' S ⊆ range (K.curve i) ∪ B := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases hq : (C p 0, C p 1) ∈ Q
    · exact .inr (.inl hq)
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hoff p hp hq)
    by_cases hmi : m = i
    · exact .inl (hmi ▸ hm)
    · exact .inr (.inr (mem_iUnion₂.2 ⟨m, hmi, hm⟩))
  intro p hp
  refine (hcover ⟨p, hp, rfl⟩).resolve_right fun hpB => ?_
  obtain ⟨x, -, ⟨t, rfl⟩, hxB⟩ := isPreconnected_closed_iff.1 (hS.image C hC) _ _ (hclosed i) hB
    hcover ⟨_, ⟨p₀, hp₀, rfl⟩, h₀⟩ ⟨_, ⟨p, hp, rfl⟩, hpB⟩
  rcases hxB with hxQ | hxm
  · exact hi t hxQ
  · obtain ⟨m, hm, u, hu⟩ := mem_iUnion₂.1 hxm
    exact hm (K.eq_imp _ _ _ _ hu).1

end Canon.Link

end
