/-
All boundary tori of a triangulated piece.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.PieceBoundary

/-!
# The boundary tori of a piece

The parts of the boundary of a triangulated piece in space with torus frontier are disjoint full
subcomplexes that make up its frontier, and are no more than the vertices of the triangulation.

## Main results

* `LowDimensionalTopology.Tower.exists_boundary_tori`
-/

noncomputable section

open Set Topology TopManifold

namespace LowDimensionalTopology.Tower

/-- **All boundary tori at once.** -/
theorem exists_boundary_tori {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hM : IsTopologicalManifold 3 P) (hcpt : IsCompact P)
    {T : Finset (Finset (EuclideanSpace ℝ (Fin 3)))}
    (hT : ∀ s ∈ T, s.Nonempty ∧ s.card ≤ 4 ∧
      AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3)) ∧
      ∀ u ⊆ s, u.Nonempty → u ∈ T)
    (hfr : ∀ x ∈ frontier P, ∃ s ∈ T, convexHull ℝ (s : Set _) ⊆ frontier P ∧
      x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    (htor : ∀ x ∈ frontier P, Nonempty (connectedComponentIn (frontier P) x ≃ₜ Circle × Circle))
    {k : ℕ} (E : Fin k ≃ ConnectedComponents ↥(boundary 3 P))
    (b : ∀ i, BoundaryPart (M := ↥P) (E i)) (hb : ∀ i, ∃ s ∈ T, (b i).1.1.1 ∈ s) :
    ∃ (U : Fin k → Set (EuclideanSpace ℝ (Fin 3)))
      (Tc : Fin k → Finset (Finset (EuclideanSpace ℝ (Fin 3))))
      (ι : ∀ i, BoundaryPart (M := ↥P) (E i) ≃ₜ U i),
      k ≤ 4 * T.card ∧ frontier P = ⋃ i, U i ∧
      (Pairwise fun i i' => Disjoint (U i) (U i')) ∧
      (∀ i, IsClosed (U i) ∧ IsConnected (U i) ∧ U i ⊆ P ∧
        Nonempty (U i ≃ₜ Circle × Circle)) ∧
      (∀ i, Tc i ⊆ T ∧ (∀ s ∈ Tc i, ∀ u ⊆ s, u.Nonempty → u ∈ Tc i) ∧
        U i = ⋃ s ∈ Tc i, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (∀ i a, (ι i a).1 = a.1.1.1) ∧
      ∀ i, ∀ y : P, y.1 ∈ U i → y ∈ boundary 3 P := by
  classical
  choose Tc₀ U ι hTc₀ hU hUF hι hUT _ using fun i =>
    exists_boundary_complex hM hcpt.isClosed hfr htor (E i)
  have hmem : ∀ i (y : EuclideanSpace ℝ (Fin 3)),
      y ∈ U i ↔ ∃ a : BoundaryPart (M := ↥P) (E i), a.1.1.1 = y := fun i y =>
    ⟨fun hy => ⟨(ι i).symm ⟨y, hy⟩, by rw [← hι i, (ι i).apply_symm_apply]⟩,
      fun ⟨a, ha⟩ => ha ▸ hι i a ▸ (ι i a).2⟩
  have hbd := boundary_eq_preimage_frontier hM
  have heq : ∀ {i i'} (a : BoundaryPart (M := ↥P) (E i)) (a' : BoundaryPart (M := ↥P) (E i')),
      a.1.1.1 = a'.1.1.1 → i = i' := fun {i i'} a a' h => E.injective <| by
    rw [← show ConnectedComponents.mk a.1 = E i from a.2,
      ← show ConnectedComponents.mk a'.1 = E i' from a'.2,
      show a.1 = a'.1 from Subtype.ext (Subtype.ext h)]
  refine ⟨U, fun i => T.filter fun s : Finset (EuclideanSpace ℝ (Fin 3)) =>
      convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ U i, ι, ?_, ?_, fun i i' hne => ?_,
    fun i => ⟨?_, ?_, fun y hy => hcpt.isClosed.frontier_subset (hUF i hy), hUT i⟩,
    fun i => ⟨Finset.filter_subset _ _, fun s hs u hu hne => ?_, ?_⟩, hι, fun i y hy => ?_⟩
  · choose s hs hbs using hb
    calc k = (Finset.univ.image fun i => (b i).1.1.1).card := by
          rw [Finset.card_image_of_injective _ fun i i' h => heq (b i) (b i') h, Finset.card_univ,
            Fintype.card_fin]
      _ ≤ (T.biUnion id).card := Finset.card_le_card fun v hv => by
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
          exact Finset.mem_biUnion.2 ⟨s i, hs i, hbs i⟩
      _ ≤ T.card * 4 := Finset.card_biUnion_le_card_mul _ _ _ fun s hs => (hT s hs).2.1
      _ = 4 * T.card := mul_comm _ _
  · refine Subset.antisymm (fun x hx => ?_) (iUnion_subset hUF)
    let w : ↥(boundary 3 P) :=
      ⟨⟨x, hcpt.isClosed.frontier_subset hx⟩, (Set.ext_iff.1 hbd _).2 hx⟩
    exact mem_iUnion.2 ⟨E.symm (ConnectedComponents.mk w),
      (hmem _ x).2 ⟨⟨w, (E.apply_symm_apply _).symm⟩, rfl⟩⟩
  · refine disjoint_left.2 fun y hy hy' => hne ?_
    obtain ⟨a, ha⟩ := (hmem i y).1 hy
    obtain ⟨a', ha'⟩ := (hmem i' y).1 hy'
    exact heq a a' (ha.trans ha'.symm)
  · rw [hU i]
    exact (Tc₀ i).finite_toSet.isClosed_biUnion fun s _ => s.finite_toSet.isClosed_convexHull ℝ
  · have h : range (fun a => ((ι i a).1 : EuclideanSpace ℝ (Fin 3))) = U i :=
      Subset.antisymm (range_subset_iff.2 fun a => (ι i a).2) fun y hy => by
        obtain ⟨a, ha⟩ := (hmem i y).1 hy
        exact ⟨a, (hι i a).trans ha⟩
    exact h ▸ isConnected_range (continuous_subtype_val.comp (ι i).continuous)
  · obtain ⟨hsT, hsub⟩ := Finset.mem_filter.1 hs
    exact Finset.mem_filter.2 ⟨(hT s hsT).2.2.2 u hu hne,
      (convexHull_mono (Finset.coe_subset.2 hu)).trans hsub⟩
  · refine Subset.antisymm (fun y hy => ?_)
      (iUnion₂_subset fun s hs => (Finset.mem_filter.1 hs).2)
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 ((hU i).subset hy)
    exact mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨hTc₀ i hs, fun z hz =>
      (hU i).symm.subset (mem_iUnion₂.2 ⟨s, hs, hz⟩)⟩, hys⟩
  · exact (Set.ext_iff.1 hbd y).2 (hUF i hy)

end LowDimensionalTopology.Tower

end
