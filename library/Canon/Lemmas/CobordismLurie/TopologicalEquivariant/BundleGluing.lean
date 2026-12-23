import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# The skeletons of a CW complex as quotients

In a CW complex a skeleton is a quotient of the previous one and the closed cells of the new
dimension, and the complex is a quotient of its skeletons.

## Main results

* `CobordismLurie.isQuotientMap_skeletonGlue`: a skeleton as a quotient.
* `CobordismLurie.isQuotientMap_sigma_skeletonLT`: the complex as a quotient of its skeletons.
-/

open Set Metric Topology Topology.RelCWComplex

namespace CobordismLurie

variable {X : Type*} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]

/-- The previous skeleton and the closed cells of one dimension map to the next skeleton. -/
noncomputable def skeletonGlue (n : ℕ) :
    (skeletonLT C (n : ℕ∞) : Set X) ⊕ (Σ _ : RelCWComplex.cell C n,
      closedBall (0 : Fin n → ℝ) 1) → (skeletonLT C ((n : ℕ∞) + 1) : Set X) :=
  Sum.elim (fun x => ⟨x, RelCWComplex.skeletonLT_mono le_self_add x.2⟩)
    fun p => ⟨RelCWComplex.map n p.1 p.2,
      RelCWComplex.closedCell_subset_skeletonLT n p.1 (mem_image_of_mem _ p.2.2)⟩

/-- The characteristic maps and the inclusion of the previous skeleton are continuous. -/
theorem continuous_skeletonGlue (n : ℕ) : Continuous (skeletonGlue C n) :=
  continuous_sum_dom.2 ⟨continuous_subtype_val.subtype_mk _, continuous_sigma fun i =>
    ((RelCWComplex.continuousOn n i).comp_continuous continuous_subtype_val
      fun p => p.2).subtype_mk _⟩

/-- A skeleton of a CW complex is a quotient of the previous skeleton and the closed cells of
the new dimension. -/
theorem isQuotientMap_skeletonGlue (n : ℕ) : IsQuotientMap (skeletonGlue C n) := by
  have hcov : (skeletonLT C (n : ℕ∞) : Set X) ∪ ⋃ j : RelCWComplex.cell C n,
      RelCWComplex.closedCell n j = skeletonLT C ((n : ℕ∞) + 1) :=
    Topology.RelCWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ n
  have hsurj : Function.Surjective (skeletonGlue C n) := by
    rintro ⟨x, hx⟩
    rcases hcov.ge hx with h | h
    · exact ⟨Sum.inl ⟨x, h⟩, rfl⟩
    · obtain ⟨j, v, hv, rfl⟩ := mem_iUnion.1 h
      exact ⟨Sum.inr ⟨j, v, hv⟩, rfl⟩
  refine isQuotientMap_iff_isClosed.2 ⟨hsurj, fun s => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · exact hs.preimage (continuous_skeletonGlue C n)
  obtain ⟨hl, hr⟩ := isClosed_sum_iff.1 hs
  have hle : ∀ x ∈ skeletonLT C ((n : ℕ∞) + 1), ∀ m (j : RelCWComplex.cell C m),
      (n : ℕ∞) + 1 ≤ m → x ∉ RelCWComplex.openCell m j := fun x hx m j hm =>
    Set.disjoint_left.1 (RelCWComplex.disjoint_skeletonLT_openCell hm) hx
  suffices IsClosed (Subtype.val '' s) by
    rw [← preimage_image_eq s Subtype.val_injective]
    exact this.preimage continuous_subtype_val
  have hA : Subtype.val '' s ⊆ (skeletonLT C ((n : ℕ∞) + 1) : Set X) :=
    Subtype.coe_image_subset _ _
  have hlow : IsClosed (Subtype.val '' s ∩ (skeletonLT C (n : ℕ∞) : Set X)) := by
    have h : Subtype.val '' (Sum.inl ⁻¹' (skeletonGlue C n ⁻¹' s)) =
        Subtype.val '' s ∩ (skeletonLT C (n : ℕ∞) : Set X) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨_, hy, rfl⟩, y.2⟩
      · rintro ⟨⟨y, hy, rfl⟩, hx⟩
        exact ⟨⟨y, hx⟩, hy, rfl⟩
    rw [← h]
    exact (skeletonLT C (n : ℕ∞)).closed.isClosedMap_subtype_val _ hl
  refine CWComplex.isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell
    (hA.trans (skeletonLT C _).subset_complex) fun m _ j => ?_
  rcases lt_trichotomy m n with hm | rfl | hm
  · right
    have hsub : RelCWComplex.closedCell m j ⊆ (skeletonLT C (n : ℕ∞) : Set X) :=
      (RelCWComplex.closedCell_subset_skeletonLT m j).trans
        (RelCWComplex.skeletonLT_mono (by exact_mod_cast hm))
    rw [← inter_eq_right.2 hsub, ← inter_assoc]
    exact hlow.inter RelCWComplex.isClosed_closedCell
  · right
    have h : (fun v : closedBall (0 : Fin m → ℝ) 1 => RelCWComplex.map (C := C) m j v) ''
        ((fun v => skeletonGlue C m (Sum.inr ⟨j, v⟩)) ⁻¹' s) =
          Subtype.val '' s ∩ RelCWComplex.closedCell m j := by
      ext x
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨_, hv, rfl⟩, mem_image_of_mem _ v.2⟩
      · rintro ⟨⟨y, hy, rfl⟩, v, hv, hxv⟩
        refine ⟨⟨v, hv⟩, ?_, hxv⟩
        show skeletonGlue C m (Sum.inr ⟨j, v, hv⟩) ∈ s
        exact (Subtype.ext hxv : skeletonGlue C m (Sum.inr ⟨j, v, hv⟩) = y) ▸ hy
    rw [← h]
    have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : Fin m → ℝ) 1)
    exact ((isClosed_sigma_iff.1 hr j).isCompact.image
      ((RelCWComplex.continuousOn m j).comp_continuous continuous_subtype_val
        fun v => v.2)).isClosed
  · left
    exact Set.disjoint_left.2 fun x hx => hle x (hA hx) m j (by exact_mod_cast hm)

/-- The inclusions of the skeletons of a CW complex. -/
noncomputable def sigmaSkeleton : (Σ n : ℕ, (skeletonLT C (n : ℕ∞) : Set X)) → C :=
  fun p => ⟨p.2, (skeletonLT C _).subset_complex p.2.2⟩

/-- A CW complex is a quotient of the disjoint union of its skeletons. -/
theorem isQuotientMap_sigma_skeletonLT : IsQuotientMap (sigmaSkeleton C) := by
  have hc : Continuous (sigmaSkeleton C) :=
    continuous_sigma fun n => continuous_subtype_val.subtype_mk _
  refine isQuotientMap_iff_isClosed.2 ⟨?_, fun s => ⟨fun hs => hs.preimage hc, fun hs => ?_⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 ((RelCWComplex.iUnion_skeletonLT_eq_complex (C := C)).ge hx)
    exact ⟨⟨n, x, hn⟩, rfl⟩
  suffices IsClosed (Subtype.val '' s) by
    rw [← preimage_image_eq s Subtype.val_injective]
    exact this.preimage continuous_subtype_val
  refine CWComplex.isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell
    (Subtype.coe_image_subset _ _) fun m _ j => Or.inr ?_
  have hsub : RelCWComplex.closedCell m j ⊆ (skeletonLT C ((m + 1 : ℕ) : ℕ∞) : Set X) := by
    push_cast
    exact RelCWComplex.closedCell_subset_skeletonLT m j
  have h := (skeletonLT C ((m + 1 : ℕ) : ℕ∞)).closed.isClosedMap_subtype_val _
    (isClosed_sigma_iff.1 hs (m + 1))
  have heq : Subtype.val '' ((fun v => sigmaSkeleton C ⟨m + 1, v⟩) ⁻¹' s) =
      Subtype.val '' s ∩ (skeletonLT C ((m + 1 : ℕ) : ℕ∞) : Set X) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨_, hy, rfl⟩, y.2⟩
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      exact ⟨⟨y, hx⟩, hy, rfl⟩
  have h' := (congrArg IsClosed heq).mp h
  rw [← inter_eq_right.2 hsub, ← inter_assoc]
  exact h'.inter RelCWComplex.isClosed_closedCell

end CobordismLurie
