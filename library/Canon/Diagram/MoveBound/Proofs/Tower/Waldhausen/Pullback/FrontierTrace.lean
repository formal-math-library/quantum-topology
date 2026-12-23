/-
The trace of the preimage of a surface on the frontier of a piece.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Depth.Push
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.RimFaces

/-!
# The trace of a pulled surface on the frontier

On a simplex of the frontier of a matched piece the map of the frontier is a relabelling of the
weights, and the rim of the preimage of the surface lies over that of the target.  So the frontier
with the trace of the surface is carried onto the boundary of the target with the trace of its
surface.

## Main results

* `LowDimensionalTopology.Tower.IsPulledCut.exists_frontierTrace`: **the trace.**

This file contains auxiliary lemmas only.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy Topology

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **The trace of a pulled surface on the frontier.**  The boundary of the list of a piece lies
over the frontier, where the map relabels weights and the surface is the preimage of the surface
of the target. -/
theorem IsPulledCut.exists_frontierTrace {s w j : ℕ} {dY d : ℕ × List (List ℕ)}
    {X : Set (EuclideanSpace ℝ (Fin 3))} {g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ}
    {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
    {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))}
    {V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
    {y : Fin (tetraList dY).length × Fin 10 → ℕ}
    {Vd : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    {x : Fin (tetraList d).length × Fin 10 → ℕ} {d₁ : ℕ × List (List ℕ)}
    {L q : (Fin (d₁.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}
    {f₁ : Fin (d₁.1 + 1) → Fin (dY.1 + 1)}
    {π₁ : Fin (d₁.1 + 1) → Fin (d₁.1 + 1) → List (Fin (dY.1 + 1))}
    (hY : IsTetrahedronList dY) (hp : IsMatchedPiece s dY X g d P f π)
    (hy : IsTargetCut s j dY V y) (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁) :
    TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d) ∧
    (∀ z ∈ tetrahedraSpace d, z ∈ edgeSet (tetrahedraSpace d) ↔ P z ∈ frontier X) ∧
    (∀ z ∈ tetrahedraSpace d, P z ∈ frontier X →
      ((z ∈ placedBand Vd x {0} ↔ g (P z) ∈ placedBand V y {0}) ∧
      InjOn f {i | z i ≠ 0} ∧ (∀ i, z i ≠ 0 → g (P z) (f i) = z i) ∧
      (∀ i', g (P z) i' ≠ 0 → ∃ i, z i ≠ 0 ∧ f i = i'))) ∧
    ∀ z ∈ tetrahedraSpace d, P z ∈ frontier X → ∀ v ∈ stdSimplex ℝ (Fin (dY.1 + 1)),
      (∀ i', v i' ≠ 0 → g (P z) i' ≠ 0) →
      ∃ u ∈ tetrahedraSpace d, P u ∈ frontier X ∧ g (P u) = v ∧ ∀ i, u i ≠ 0 → z i ≠ 0 := by
  classical
  have : CompactSpace (tetrahedraSpace d) := compactSpace_tetrahedraSpace
  have hemb : IsEmbedding ((tetrahedraSpace d).domRestrict P) :=
    ((P.continuous_of_finiteDimensional.comp continuous_subtype_val).isClosedEmbedding
      fun a b e => Subtype.ext (hp.injOn a.2 b.2 e)).isEmbedding
  obtain ⟨φ, -⟩ := exists_homeomorph_image hemb
  have hXc : IsClosed X := hp.isPolyhedronWith.isClosed
  have hedge : P '' edgeSet (tetrahedraSpace d) = frontier X := by
    rw [← edgeSet_image hemb, hp.image_eq, edgeSet_eq_frontier hXc hp.isManifold]
  refine ⟨hp.isManifold.of_homeomorph (φ.trans (Homeomorph.setCongr hp.image_eq)).symm,
    fun z hz => ⟨fun h => hedge.subset (mem_image_of_mem P h), fun h => ?_⟩, ?_⟩
  · obtain ⟨u, hu, e⟩ := hedge.superset h
    exact hp.injOn (edgeSet_subset _ hu) hz e ▸ hu
  -- a part of the support of a point of the frontier
  have hface : ∀ z ∈ tetrahedraSpace d, P z ∈ frontier X →
      ∀ u ∈ stdSimplex ℝ (Fin (d.1 + 1)), (∀ i, u i ≠ 0 → z i ≠ 0) →
        u ∈ tetrahedraSpace d ∧ P u ∈ frontier X := fun z hz hfr u hu hsupp => by
    have hu' : u ∈ tetrahedraSpace d := by
      obtain ⟨-, l, hl, hzl⟩ := mem_space_iff_support.1 hz
      exact mem_space_iff_support.2 ⟨hu, l, hl, fun i hi => hzl i (hsupp i hi)⟩
    exact ⟨hu', hp.frontier_faces z hz u hu'
      (fun i hi => by_contra fun h => hsupp i h hi) hfr⟩
  have hvertex : ∀ z ∈ tetrahedraSpace d, P z ∈ frontier X → ∀ i, z i ≠ 0 →
      Pi.single i 1 ∈ tetrahedraSpace d ∧ P (Pi.single i 1) ∈ frontier X := fun z hz hfr i hi =>
    hface z hz hfr _ (single_mem_stdSimplex ℝ i) fun a ha => by
      rcases eq_or_ne a i with rfl | hne
      exacts [hi, absurd (Pi.single_eq_of_ne hne 1) ha]
  -- the map in weights
  have hlin : ∀ z ∈ tetrahedraSpace d, P z ∈ frontier X →
      g (P z) = ∑ i, z i • Pi.single (M := fun _ => ℝ) (f i) 1 := fun _ hz hfr =>
    hp.map_frontier_eq_sum hz hfr
  have hinj : ∀ z ∈ tetrahedraSpace d, P z ∈ frontier X → InjOn f {i | z i ≠ 0} :=
    fun z hz hfr a ha b hb e => by
      obtain ⟨ha', hfa⟩ := hvertex z hz hfr a ha
      obtain ⟨hb', hfb⟩ := hvertex z hz hfr b hb
      have h := hp.injOn ha' hb' (hp.bijOn.injOn hfa hfb
        (by rw [hp.vertex_frontier z hz hfr a ha, hp.vertex_frontier z hz hfr b hb, e]))
      by_contra hne
      simpa [hne] using congrFun h a
  have hvalue : ∀ z ∈ tetrahedraSpace d, P z ∈ frontier X → ∀ i, z i ≠ 0 →
      g (P z) (f i) = z i := fun z hz hfr i hi => by
    rw [hlin z hz hfr, Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro a _ hai
      by_cases ha : z a = 0
      · simp [ha]
      · simp [Pi.single_eq_of_ne fun e => hai (hinj z hz hfr ha hi e.symm)]
    · simp
  have hsupp : ∀ z ∈ tetrahedraSpace d, P z ∈ frontier X → ∀ i', g (P z) i' ≠ 0 →
      ∃ i, z i ≠ 0 ∧ f i = i' := fun _ hz hfr i' hi' => ((hp.map_spec hz hfr).2.1 i').1 hi'
  refine ⟨fun z hz hfr => ⟨?_, hinj z hz hfr, hvalue z hz hfr, hsupp z hz hfr⟩,
    fun z hz hfr v hv hsub => ?_⟩
  · exact hU.frontier_band_iff hY hy hp hz hfr
  · -- lifting a weight of the face of the image
    set u : Fin (d.1 + 1) → ℝ := fun i => if z i = 0 then 0 else v (f i) with hu
    have hne : ∀ i, u i ≠ 0 → z i ≠ 0 := fun i hi h => hi (if_pos h)
    have hu1 : ∑ i, u i = 1 := by
      simp only [hu, Finset.sum_ite, Finset.sum_const_zero, zero_add]
      have hinjF : Set.InjOn f ↑(Finset.univ.filter fun i => ¬z i = 0) := fun a ha b hb =>
        hinj z hz hfr (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
      rw [← hv.2, ← Finset.sum_image (g := f) (f := v) hinjF]
      refine Finset.sum_subset (Finset.subset_univ _) fun i' _ hi' => by_contra fun h => hi' ?_
      obtain ⟨i, hi, rfl⟩ := hsupp z hz hfr i' (hsub i' h)
      exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩
    have hu0 : ∀ i, 0 ≤ u i := fun i => by
      simp only [hu]
      split_ifs
      exacts [le_rfl, hv.1 _]
    obtain ⟨huS, hufr⟩ := hface z hz hfr u ⟨hu0, hu1⟩ hne
    refine ⟨u, huS, hufr, funext fun i' => ?_, hne⟩
    rw [hlin u huS hufr, Finset.sum_apply]
    by_cases hi' : ∃ i, z i ≠ 0 ∧ f i = i'
    · obtain ⟨i, hi, rfl⟩ := hi'
      rw [Finset.sum_eq_single i]
      · simp [hu, hi]
      · intro a _ hai
        by_cases ha : z a = 0
        · simp [hu, ha]
        · simp [Pi.single_eq_of_ne fun e => hai (hinj z hz hfr ha hi e.symm)]
      · simp
    · push Not at hi'
      rw [Finset.sum_eq_zero]
      · exact (by_contra fun h => by
          obtain ⟨i, hi, e⟩ := hsupp z hz hfr i' (hsub i' (Ne.symm h))
          exact hi' i hi e)
      · intro a _
        by_cases ha : z a = 0
        · simp [hu, ha]
        · simp [Pi.single_eq_of_ne (Ne.symm (hi' a ha))]

end LowDimensionalTopology.Tower
