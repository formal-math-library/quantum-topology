/-
Two manifolds glued along a part of their boundaries.
-/
import Canon.Lemmas.StatementNotions.PLCollar.Collar

/-!
# Gluing along a part of the boundary

Let two closed piecewise-linear manifolds `A` and `B` meet in a manifold `V`, and let the boundary
of `A` be the union of `V` and `Q`, that of `B` the union of `V` and `R`, where `Q` and `R` are
manifolds with the boundary of `V`.  Then the union of `A` and `B` is a manifold whose boundary is
the union of `Q` and `R`.

## Main results

* `FurtherTheorems.ShadowExistence.isLocallyCube_attach`
-/

open Set Filter Topology PLBlob PLTopology

namespace FurtherTheorems.ShadowExistence

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ}
  {A B Q R Y : Set V}

/-- The union of two manifolds that meet in a part of their boundaries, and its boundary. -/
theorem isLocallyCube_attach (hA : IsClosed A) (hB : IsClosed B) (hQ : IsClosed Q)
    (hR : IsClosed R) (hAx : ∀ x ∈ A, IsLocallyCube (k + 2) A x)
    (hBx : ∀ x ∈ B, IsLocallyCube (k + 2) B x)
    (hVx : ∀ x ∈ A ∩ B, IsLocallyCube (k + 1) (A ∩ B) x)
    (hQx : ∀ x ∈ Q, IsLocallyCube (k + 1) Q x) (hRx : ∀ x ∈ R, IsLocallyCube (k + 1) R x)
    (hAb : boundarySet (k + 2) A = A ∩ B ∪ Q) (hBb : boundarySet (k + 2) B = A ∩ B ∪ R)
    (hVb : boundarySet (k + 1) (A ∩ B) = Y) (hQb : boundarySet (k + 1) Q = Y)
    (hRb : boundarySet (k + 1) R = Y) (hVQ : A ∩ B ∩ Q = Y) (hVR : A ∩ B ∩ R = Y) :
    (∀ x ∈ A ∪ B, IsLocallyCube (k + 2) (A ∪ B) x) ∧ boundarySet (k + 2) (A ∪ B) = Q ∪ R := by
  have hQA : Q ⊆ A := subset_union_right.trans (hAb.symm.subset.trans (boundarySet_subset A))
  have hRB : R ⊆ B := subset_union_right.trans (hBb.symm.subset.trans (boundarySet_subset B))
  have key : ∀ x ∈ A ∪ B, IsLocallyCube (k + 2) (A ∪ B) x ∧
      (x ∈ boundarySet (k + 2) (A ∪ B) ↔ x ∈ Q ∪ R) := by
    intro x hx
    by_cases hxB : x ∈ B
    swap
    · have hxA := hx.resolve_right hxB
      have hg := (sameGerm_of_eventually hxA (eventually_of_mem (hB.isOpen_compl.mem_nhds hxB)
        fun z hz => or_iff_left hz : ∀ᶠ z in 𝓝 x, z ∈ A ∪ B ↔ z ∈ A)).symm
      refine ⟨isLocallyCube_of_sameGerm hg (hAx x hxA),
        (mem_boundarySet_iff_of_sameGerm hg).trans ?_⟩
      rw [hAb]
      exact ⟨fun h => h.elim (fun h => absurd h.2 hxB) .inl,
        fun h => h.elim .inr fun h => absurd (hRB h) hxB⟩
    by_cases hxA : x ∈ A
    swap
    · have hg := (sameGerm_of_eventually hxB (eventually_of_mem (hA.isOpen_compl.mem_nhds hxA)
        fun z hz => or_iff_right hz : ∀ᶠ z in 𝓝 x, z ∈ A ∪ B ↔ z ∈ B)).symm
      refine ⟨isLocallyCube_of_sameGerm hg (hBx x hxB),
        (mem_boundarySet_iff_of_sameGerm hg).trans ?_⟩
      rw [hBb]
      exact ⟨fun h => h.elim (fun h => absurd h.1 hxA) .inr,
        fun h => h.elim (fun h => absurd (hQA h) hxA) .inr⟩
    have hxV : x ∈ A ∩ B := ⟨hxA, hxB⟩
    by_cases hxY : x ∈ Y
    · have h := isLocallyCube_union_corner hA hB hQ hR (hAx x hxA) (hBx x hxB) (hVx x hxV)
        (hQx x (hVQ.symm ▸ hxY : x ∈ A ∩ B ∩ Q).2) (hRx x (hVR.symm ▸ hxY : x ∈ A ∩ B ∩ R).2)
        (.of_forall fun z => by rw [hAb]) (.of_forall fun z => by rw [hBb])
        (.of_forall fun z => by rw [hVb]) (.of_forall fun z => by rw [hQb])
        (.of_forall fun z => by rw [hRb]) hVQ hVR hxY
      exact ⟨h.1, iff_of_true h.2 (.inl (hVQ.symm ▸ hxY : x ∈ A ∩ B ∩ Q).2)⟩
    · have hxQ : x ∉ Q := fun h => hxY (hVQ ▸ ⟨hxV, h⟩)
      have hxR : x ∉ R := fun h => hxY (hVR ▸ ⟨hxV, h⟩)
      have h := isLocallyCube_union hA hB hxV (hAx x hxA) (hBx x hxB)
        (by
          filter_upwards [hQ.isOpen_compl.mem_nhds hxQ] with z hz
          rw [hAb]
          exact or_iff_left hz)
        (by
          filter_upwards [hR.isOpen_compl.mem_nhds hxR] with z hz
          rw [hBb]
          exact or_iff_left hz)
      exact ⟨h.1, iff_of_false h.2 fun h => h.elim hxQ hxR⟩
  refine ⟨fun x hx => (key x hx).1, ?_⟩
  ext x
  by_cases hx : x ∈ A ∪ B
  · exact (key x hx).2
  · exact iff_of_false (fun h => hx (boundarySet_subset _ h))
      fun h => hx (h.imp (@hQA x) (@hRB x))

end FurtherTheorems.ShadowExistence
