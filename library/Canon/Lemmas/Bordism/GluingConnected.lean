/-
The parts of a connected gluing of bordisms.
-/
import Canon.Bordism.Ends
import Canon.Bordism.Gluing

/-!
# The parts of a connected gluing

## Main results

* `BordismB.IsGluing.connectedSpace_left`, `BordismB.IsGluing.connectedSpace_right`: if a connected
  bordism is glued from two bordisms along a connected manifold, then both are connected.
-/

open Set Function

namespace BordismB

/-- Let a connected space be the union of two compact parts which meet in a connected set. Then the
first part is connected. -/
theorem connectedSpace_of_range_union {A B C Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace Y] [CompactSpace A] [CompactSpace B] [T2Space Y]
    [ConnectedSpace Y] [ConnectedSpace C] {f : A → Y} {g : B → Y} {a : C → A}
    (hf : Continuous f) (hg : Continuous g) (hfi : Injective f) (ha : Continuous a)
    (h : range f ∪ range g = univ) (hfg : ∀ x y, f x = g y → x ∈ range a) : ConnectedSpace A := by
  have key : ∀ U : Set A, IsClopen U → (∀ z, a z ∉ U) → U = ∅ := by
    intro U hU haU
    have h₁ : f '' U = (f '' Uᶜ ∪ range g)ᶜ := by
      refine subset_antisymm ?_ fun y hy => ?_
      · rintro _ ⟨u, hu, rfl⟩ (⟨x, hx, he⟩ | ⟨y, hy⟩)
        · exact hx (hfi he ▸ hu)
        · obtain ⟨z, rfl⟩ := hfg u y hy.symm
          exact haU z hu
      · rcases h.symm.subset (mem_univ y) with ⟨x, rfl⟩ | hy'
        · exact mem_image_of_mem f (by_contra fun hx => hy (Or.inl (mem_image_of_mem f hx)))
        · exact (hy (Or.inr hy')).elim
    have h₂ : IsClopen (f '' U) := ⟨(hU.1.isCompact.image hf).isClosed, h₁ ▸
      (((hU.compl.1.isCompact.image hf).isClosed).union (isCompact_range hg).isClosed).isOpen_compl⟩
    refine (isClopen_iff.1 h₂).elim image_eq_empty.1 fun h₃ => ?_
    obtain ⟨z⟩ := ‹ConnectedSpace C›.toNonempty
    obtain ⟨u, hu, he⟩ := h₃.symm.subset (mem_univ (f (a z)))
    exact (haU z (hfi he ▸ hu)).elim
  have : PreconnectedSpace A := preconnectedSpace_iff_clopen.2 fun U hU => by
    refine (isClopen_iff.1 (hU.preimage ha)).imp (fun h => key U hU fun z hz => ?_) fun h => ?_
    · exact h.subset (show z ∈ a ⁻¹' U from hz)
    · exact compl_empty_iff.1 (key _ hU.compl fun z hz => hz (h.symm.subset (mem_univ z)))
  exact ⟨‹ConnectedSpace C›.toNonempty.map a⟩

namespace IsGluing

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  [ConnectedSpace X.carrier] [ConnectedSpace N.carrier]

/-- The first part of a connected gluing along a connected manifold is connected. -/
theorem connectedSpace_left (h : IsGluing W₁ W₂ X j₁ j₂) : ConnectedSpace W₁.carrier :=
  connectedSpace_of_range_union h.1.1 h.1.2 h.2.1.1 W₁.outEnd.continuous h.2.2.1.1 fun w₁ w₂ hw =>
    ((h.2.2.1.2 w₁ w₂).1 hw).imp fun _ hy => hy.1.symm

/-- The second part of a connected gluing along a connected manifold is connected. -/
theorem connectedSpace_right (h : IsGluing W₁ W₂ X j₁ j₂) : ConnectedSpace W₂.carrier :=
  connectedSpace_of_range_union h.1.2 h.1.1 h.2.1.2 W₂.inEnd.continuous
    ((union_comm _ _).trans h.2.2.1.1) fun w₂ w₁ hw =>
      ((h.2.2.1.2 w₁ w₂).1 hw.symm).imp fun _ hy => hy.2.symm

end IsGluing

end BordismB
