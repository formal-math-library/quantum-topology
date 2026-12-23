/-
Connectedness of the ends of a bordism.
-/
import Canon.Bordism.DisjointUnion
import Canon.Lemmas.Bordism.Collar

/-!
# Connectedness of the ends of a bordism

The incoming end of a bordism `W` from `M` to `N` is the image of `{0} × M` under the collar
`W.inCollar`, and likewise for the outgoing end.

## Main results

* `BordismB.isPreconnected_inCollar_image`, `BordismB.isPreconnected_outCollar_image`: an end over a
  connected manifold is connected.
* `BordismB.not_isPreconnected_inCollar_sum`, `BordismB.not_isPreconnected_outCollar_sum`: an end
  over the disjoint union of two non-empty manifolds is not connected.
-/

open scoped Manifold
open Set

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The points of the product `[0, ∞) × X` over the point `0` form a connected set when `X` is
connected. -/
theorem isPreconnected_setOf_halfLineCoord_eq_zero (X : Type*) [TopologicalSpace X]
    [PreconnectedSpace X] : IsPreconnected {p : EuclideanHalfSpace 1 × X | p.1.1 0 = 0} := by
  have h : {p : EuclideanHalfSpace 1 × X | p.1.1 0 = 0} =
      ({Manifold.halfLineMk 0} : Set (EuclideanHalfSpace 1)) ×ˢ (univ : Set X) := by
    ext p
    constructor
    · intro hp
      refine ⟨Manifold.halfLine_ext ?_, mem_univ _⟩
      exact (show Manifold.halfLineCoord p.1 = 0 from hp).trans
        (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm
    · rintro ⟨hp, -⟩
      rw [mem_singleton_iff] at hp
      change (p.1.1 0 = 0)
      rw [hp]
      exact Manifold.halfLineCoord_mk_of_nonneg le_rfl
  rw [h]
  exact isPreconnected_singleton.prod isPreconnected_univ

/-- The incoming end of a bordism from a connected manifold is connected. -/
theorem isPreconnected_inCollar_image (W : BordismB M N) [PreconnectedSpace M.carrier] :
    IsPreconnected (W.inCollar '' {p | p.1.1 0 = 0}) :=
  (isPreconnected_setOf_halfLineCoord_eq_zero M.carrier).image _
    W.continuous_inCollar.continuousOn

/-- The outgoing end of a bordism to a connected manifold is connected. -/
theorem isPreconnected_outCollar_image (W : BordismB M N) [PreconnectedSpace N.carrier] :
    IsPreconnected (W.outCollar '' {p | p.1.1 0 = 0}) :=
  (isPreconnected_setOf_halfLineCoord_eq_zero N.carrier).image _
    W.continuous_outCollar.continuousOn

/-- The incoming end of a bordism from the disjoint union of two non-empty manifolds is not
connected. -/
theorem not_isPreconnected_inCollar_sum {M₁ M₂ : ClosedOrientedManifold m}
    [Nonempty M₁.carrier] [Nonempty M₂.carrier] (W : BordismB (M₁.sum M₂) N) :
    ¬ IsPreconnected (W.inCollar '' {p | p.1.1 0 = 0}) := by
  intro hc
  have hopen : IsOpenMap W.inCollar := W.isLocalDiffeomorph_inCollar.isOpenMap
  have hU : IsOpen (W.inCollar ''
      {p | p.2 ∈ range (Sum.inl : M₁.carrier → M₁.carrier ⊕ M₂.carrier)}) :=
    hopen _ (isOpen_range_inl.preimage continuous_snd)
  have hV : IsOpen (W.inCollar ''
      {p | p.2 ∈ range (Sum.inr : M₂.carrier → M₁.carrier ⊕ M₂.carrier)}) :=
    hopen _ (isOpen_range_inr.preimage continuous_snd)
  have h0 : (Manifold.halfLineMk 0 : EuclideanHalfSpace 1).1 0 = 0 :=
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  obtain ⟨m₁⟩ := ‹Nonempty M₁.carrier›
  obtain ⟨m₂⟩ := ‹Nonempty M₂.carrier›
  obtain ⟨z, -, ⟨p, hp, rfl⟩, ⟨q, hq, hqp⟩⟩ := hc _ _ hU hV
    (by
      rintro _ ⟨p, hp, rfl⟩
      rcases hp2 : p.2 with c | c
      · exact Or.inl ⟨p, ⟨c, hp2.symm⟩, rfl⟩
      · exact Or.inr ⟨p, ⟨c, hp2.symm⟩, rfl⟩)
    ⟨_, ⟨(Manifold.halfLineMk 0, Sum.inl m₁), h0, rfl⟩, ⟨_, ⟨m₁, rfl⟩, rfl⟩⟩
    ⟨_, ⟨(Manifold.halfLineMk 0, Sum.inr m₂), h0, rfl⟩, ⟨_, ⟨m₂, rfl⟩, rfl⟩⟩
  have hpq := W.injective_inCollar hqp
  obtain ⟨c, hc⟩ := hp
  obtain ⟨c', hc'⟩ := hq
  rw [hpq, ← hc] at hc'
  exact Sum.inr_ne_inl hc'

/-- The outgoing end of a bordism to the disjoint union of two non-empty manifolds is not
connected. -/
theorem not_isPreconnected_outCollar_sum {N₁ N₂ : ClosedOrientedManifold m}
    [Nonempty N₁.carrier] [Nonempty N₂.carrier] (W : BordismB M (N₁.sum N₂)) :
    ¬ IsPreconnected (W.outCollar '' {p | p.1.1 0 = 0}) := by
  intro hc
  have hopen : IsOpenMap W.outCollar := W.isLocalDiffeomorph_outCollar.isOpenMap
  have hU : IsOpen (W.outCollar ''
      {p | p.2 ∈ range (Sum.inl : N₁.carrier → N₁.carrier ⊕ N₂.carrier)}) :=
    hopen _ (isOpen_range_inl.preimage continuous_snd)
  have hV : IsOpen (W.outCollar ''
      {p | p.2 ∈ range (Sum.inr : N₂.carrier → N₁.carrier ⊕ N₂.carrier)}) :=
    hopen _ (isOpen_range_inr.preimage continuous_snd)
  have h0 : (Manifold.halfLineMk 0 : EuclideanHalfSpace 1).1 0 = 0 :=
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  obtain ⟨n₁⟩ := ‹Nonempty N₁.carrier›
  obtain ⟨n₂⟩ := ‹Nonempty N₂.carrier›
  obtain ⟨z, -, ⟨p, hp, rfl⟩, ⟨q, hq, hqp⟩⟩ := hc _ _ hU hV
    (by
      rintro _ ⟨p, hp, rfl⟩
      rcases hp2 : p.2 with c | c
      · exact Or.inl ⟨p, ⟨c, hp2.symm⟩, rfl⟩
      · exact Or.inr ⟨p, ⟨c, hp2.symm⟩, rfl⟩)
    ⟨_, ⟨(Manifold.halfLineMk 0, Sum.inl n₁), h0, rfl⟩, ⟨_, ⟨n₁, rfl⟩, rfl⟩⟩
    ⟨_, ⟨(Manifold.halfLineMk 0, Sum.inr n₂), h0, rfl⟩, ⟨_, ⟨n₂, rfl⟩, rfl⟩⟩
  have hpq := W.injective_outCollar hqp
  obtain ⟨c, hc⟩ := hp
  obtain ⟨c', hc'⟩ := hq
  rw [hpq, ← hc] at hc'
  exact Sum.inr_ne_inl hc'

end BordismB
