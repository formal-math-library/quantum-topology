/-
Targets in a realisation for the sections of a normal fibred submanifold.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.CylinderTargets
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.EdgeOrder
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.SectionChords
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.ThreeEdges
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realises

/-!
# Targets of sections

A section with two edges is sent to the component chosen for its chord in a realisation, one with
three or more to the only component that meets all of these edges.  The choice respects gaps,
regions and the order on each edge.

## Main results

* `SkeinStructure.Guts.DiscSystem.ThinPosition.exists_targets`
-/

open Set Topology Metric
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem.ThinPosition

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P C C₀ : Set X} {m : ℕ}
  {D : DiscSystem P m}

omit [T2Space X] in
/-- The edges met from a point are those met from its component. -/
theorem meetingEdges_eq_of_mem {i : Fin m} {z z' : closedBall (0 : ℂ) 1}
    (h : z' ∈ connectedComponentIn (D.middleTrace C i) z) :
    D.meetingEdges C i z' = D.meetingEdges C i z := by
  simp only [meetingEdges, connectedComponentIn_eq h]

omit [T2Space X] in
/-- A section without three edges meets two. -/
theorem exists_meetingEdges_eq_pair (T : D.ThinPosition C) (hX : IsPared P) (hD : D.IsPrime)
    {i : Fin m} {z : closedBall (0 : ℂ) 1} (hz : z ∈ D.middleTrace C i)
    (h3 : ¬ 3 ≤ (D.meetingEdges C i z).ncard) :
    ∃ j j', j ≠ j' ∧ D.meetingEdges C i z = {j, j'} := by
  obtain ⟨j, hj, j', hj', hne⟩ := T.exists_meetingEdges_ne hX hD hz
  refine ⟨j, j', hne, (eq_of_subset_of_ncard_le ?_ ?_).symm⟩
  · exact insert_subset_iff.2 ⟨hj, singleton_subset_iff.2 hj'⟩
  · rw [ncard_pair hne]
    omega

omit [T2Space X] in
/-- A gap in a section without three edges is between its two edges. -/
theorem exists_meetingEdges_eq_of_gap (hD : D.IsPrime) {i : Fin m} {j : Fin (D.sides i)}
    {z : closedBall (0 : ℂ) 1} (h3 : ¬ 3 ≤ (D.meetingEdges C i z).ncard)
    (hg : range (D.gapArc i j) ⊆ connectedComponentIn (D.middleTrace C i) z) :
    ∃ k : Fin (D.sides i), (k : ℕ) = ((j : ℕ) + 1) % D.sides i ∧ j ≠ k ∧
      D.meetingEdges C i z = {j, k} := by
  obtain ⟨hj, hk⟩ := mem_meetingEdges_of_gap hg
  refine ⟨_, rfl, hD.ne_nextSlot j, (eq_of_subset_of_ncard_le ?_ ?_).symm⟩
  · exact insert_subset_iff.2 ⟨hj, singleton_subset_iff.2 hk⟩
  · rw [ncard_pair (hD.ne_nextSlot j)]
    omega

omit [T2Space X] in
/-- A point of a component on a side stands for all of it. -/
theorem side_mem_region_congr (T : D.ThinPosition C) {i i' : Fin m} {b b' : Bool}
    {v u v' u' : closedBall (0 : ℂ) 1} (hv : v ∈ connectedComponentIn (D.middleTrace C i) u)
    (hv' : v' ∈ connectedComponentIn (D.middleTrace C i') u')
    (h : D.side i' b' u' ∈ D.region C (D.side i b u)) :
    D.side i' b' v' ∈ D.region C (D.side i b v) := by
  have hu := connectedComponentIn_nonempty_iff.1 ⟨_, hv⟩
  have hu' := connectedComponentIn_nonempty_iff.1 ⟨_, hv'⟩
  rw [region, ← connectedComponentIn_eq (T.side_mem_region_of_mem_component hu hv),
    connectedComponentIn_eq h]
  exact T.side_mem_region_of_mem_component hu' hv'

/-- Two sections in a region have three edges together. -/
theorem three_le_ncard_of_mem_region (T : D.ThinPosition C) (hX : IsPared P)
    (hP : Manifold3.IsIncompressiblePair P) (hm : 0 < m) (hD : D.IsPrime) (h2 : D.HasTwoSides)
    {i : Fin m} {b : Bool} {z : closedBall (0 : ℂ) 1} {i' : Fin m} {b' : Bool}
    {z' : closedBall (0 : ℂ) 1} (hs : (i', b') ≠ (i, b))
    (hR : D.side i' b' z' ∈ D.region C (D.side i b z))
    (h3 : 3 ≤ (D.meetingEdges C i z).ncard) : 3 ≤ (D.meetingEdges C i' z').ncard := by
  obtain ⟨i₁, b₁, v, hs₁, hv, hv3, -, -⟩ := T.exists_next_section hX hP hm hD h2 b h3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (T.side_eq_of_three_edges hX hP hm hD h2 h3
    (w := (i₁, b₁)) (w' := (i', b')) hs₁ hs hv hR)
  rwa [meetingEdges_eq_of_mem ((T.side_mem_region_iff hX hm hv).1 hR)]

/-- **The targets.** -/
theorem exists_targets (T : D.ThinPosition C) (T₀ : D.ThinPosition C₀) (hX : IsPared P)
    (hP : Manifold3.IsIncompressiblePair P) (hm : 0 < m) (hD : D.IsPrime) (h2 : D.HasTwoSides)
    (hr : Realises D C₀) :
    ∃ τ : Fin m → closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1,
      (∀ i z, D.meetingEdges C i z ⊆ D.meetingEdges C₀ i (τ i z)) ∧
      (∀ i z, z ∈ D.middleTrace C i → ∀ z' ∈ connectedComponentIn (D.middleTrace C i) z,
        τ i z' ∈ connectedComponentIn (D.middleTrace C₀ i) (τ i z)) ∧
      (∀ i z (j : Fin (D.sides i)), z ∈ D.middleTrace C i →
        range (D.gapArc i j) ⊆ connectedComponentIn (D.middleTrace C i) z →
        range (D.gapArc i j) ⊆ connectedComponentIn (D.middleTrace C₀ i) (τ i z)) ∧
      (∀ i b z i' b' z', D.side i' b' z' ∈ D.region C (D.side i b z) →
        D.side i' b' (τ i' z') ∈ D.region C₀ (D.side i b (τ i z))) ∧
      ∀ (i : Fin m) (j : Fin (D.sides i)) z z' (θ θ' φ φ' : ℝ),
        {θ, θ', φ, φ'} ⊆
          Icc (π * (2 * (j : ℕ)) / D.sides i) (π * (2 * (j : ℕ) + 1) / D.sides i) →
        θ < θ' → rimPoint θ ∈ connectedComponentIn (D.middleTrace C i) z →
        rimPoint θ' ∈ connectedComponentIn (D.middleTrace C i) z' →
        rimPoint φ ∈ connectedComponentIn (D.middleTrace C₀ i) (τ i z) →
        rimPoint φ' ∈ connectedComponentIn (D.middleTrace C₀ i) (τ i z') →
        φ ≤ φ' ∨ τ i z' ∈ connectedComponentIn (D.middleTrace C₀ i) (τ i z) := by
  classical
  obtain ⟨a, hmeet, hswap, hgap, hpart, -⟩ := id hr
  -- what a target is
  let Tgt : ∀ i, closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 → Prop := fun i z w =>
    D.meetingEdges C i z ⊆ D.meetingEdges C₀ i w ∧ ∀ j j' (h : j ≠ j'),
      D.meetingEdges C i z = {j, j'} →
        a ⟨i, j, j', h⟩ ∈ connectedComponentIn (D.middleTrace C₀ i) w
  have hnot2 : ∀ {i z}, 3 ≤ (D.meetingEdges C i z).ncard → ∀ (j j' : Fin (D.sides i)), j ≠ j' →
      D.meetingEdges C i z ≠ {j, j'} := fun h j j' hjj e => by
    rw [e, ncard_pair hjj] at h
    omega
  have htwo := fun {i z} => exists_meetingEdges_eq_pair T hX hD (i := i) (z := z)
  have hchord : ∀ {i z} {j j' : Fin (D.sides i)} (h : j ≠ j'),
      D.meetingEdges C i z = {j, j'} → (⟨i, j, j', h⟩ : D.Chord) ∈ D.chords := fun {_ z _ _} h e =>
    T.mem_chords_of_meetingEdges hX hP hm hD h2 (z := z) (e.ge (Or.inl rfl)) (e.ge (Or.inr rfl))
  have hex : ∀ i z, ∃ w, Tgt i z w := by
    intro i z
    by_cases h3 : 3 ≤ (D.meetingEdges C i z).ncard
    · obtain ⟨u, hu, -, -⟩ := exists_target_of_three_edges T hX hP hm hD h2 hr true h3
      exact ⟨u, hu, fun j j' h e => absurd e (hnot2 h3 j j' h)⟩
    by_cases hz : z ∈ D.middleTrace C i
    · obtain ⟨j, j', hne, he⟩ := htwo hz h3
      have hc := hchord hne he
      have hin : a ⟨i, j, j', hne⟩ ∈ D.middleTrace C₀ i :=
        connectedComponentIn_nonempty_iff.1 ((hmeet _ hc).1.mono inter_subset_left)
      refine ⟨a ⟨i, j, j', hne⟩, ?_, fun k k' hk e => ?_⟩
      · rw [he, insert_subset_iff, singleton_subset_iff]
        exact hmeet _ hc
      · rcases pair_eq_pair_iff.1 (he.symm.trans e) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [mem_connectedComponentIn hin, hswap _ hc]
    · have hempty : D.meetingEdges C i z = ∅ := eq_empty_of_forall_notMem fun j ⟨u, hu, _⟩ =>
        hz (connectedComponentIn_nonempty_iff.1 ⟨u, hu⟩)
      exact ⟨z, by simp [hempty], fun j j' h e =>
        absurd (hempty.symm.trans e).symm (insert_nonempty j {j'}).ne_empty⟩
  choose τ hτ using hex
  -- targets of the same edges are one component
  have huniq : ∀ {i z z' w w'}, z ∈ D.middleTrace C i → Tgt i z w → Tgt i z' w' →
      D.meetingEdges C i z = D.meetingEdges C i z' →
      connectedComponentIn (D.middleTrace C₀ i) w =
        connectedComponentIn (D.middleTrace C₀ i) w' := by
    rintro i z z' w w' hz ⟨hw, hwa⟩ ⟨hw', hwa'⟩ e
    by_cases h3 : 3 ≤ (D.meetingEdges C i z).ncard
    · exact T₀.component_eq_of_three_edges h3 hw (e.subset.trans hw')
    · obtain ⟨j, j', hne, he⟩ := htwo hz h3
      rw [connectedComponentIn_eq (hwa j j' hne he),
        connectedComponentIn_eq (hwa' j j' hne (e ▸ he))]
  have hmem : ∀ {i z}, z ∈ D.middleTrace C i → τ i z ∈ D.middleTrace C₀ i := by
    intro i z hz
    obtain ⟨j, hj, -⟩ := T.exists_meetingEdges_ne hX hD hz
    exact connectedComponentIn_nonempty_iff.1 (((hτ i z).1 hj).mono inter_subset_left)
  have hcomp : ∀ {i z}, z ∈ D.middleTrace C i → ∀ {w}, Tgt i z w → w ∈ D.middleTrace C₀ i →
      τ i z ∈ connectedComponentIn (D.middleTrace C₀ i) w := fun {i z} hz {w} hw hwT => by
    rw [← huniq hz (hτ _ _) hw rfl]
    exact mem_connectedComponentIn (hmem hz)
  refine ⟨τ, fun i z => (hτ i z).1, fun i z hz z' hz' => ?_, fun i z j hz hg => ?_, ?_, ?_⟩
  · rw [huniq hz (hτ i z) (hτ i z') (meetingEdges_eq_of_mem hz').symm]
    exact mem_connectedComponentIn (hmem (connectedComponentIn_subset _ _ hz'))
  · by_cases h3 : 3 ≤ (D.meetingEdges C i z).ncard
    · obtain ⟨u, hu, hug, -⟩ := exists_target_of_three_edges T hX hP hm hD h2 hr true h3
      rw [huniq hz (hτ i z) (w' := u) ⟨hu, fun j j' h e => absurd e (hnot2 h3 j j' h)⟩ rfl]
      exact hug j hg
    · obtain ⟨k, hval, hjk, he⟩ := exists_meetingEdges_eq_of_gap hD h3 hg
      refine (hgap ⟨i, j, k, hjk⟩ (hchord hjk he) hval).trans (Eq.subset ?_)
      exact (connectedComponentIn_eq ((hτ i z).2 j k hjk he)).symm
  · intro i b z i' b' z' hR
    have hz : z ∈ D.middleTrace C i := (T.isNormal.side_mem_iff i b z).1
      (connectedComponentIn_nonempty_iff.1 ⟨_, hR⟩).1
    have hz' : z' ∈ D.middleTrace C i' :=
      (T.isNormal.side_mem_iff i' b' z').1 (connectedComponentIn_subset _ _ hR).1
    have hyR : D.side i b z ∈ D.region C (D.side i b z) :=
      mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hR⟩)
    by_cases hs : (i', b') = (i, b)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
      refine T₀.side_mem_region_of_mem_component (hmem hz) ?_
      rw [huniq hz (hτ i' z) (hτ i' z')
        (meetingEdges_eq_of_mem ((T.side_mem_region_iff hX hm hyR).1 hR)).symm]
      exact mem_connectedComponentIn (hmem hz')
    by_cases h3 : 3 ≤ (D.meetingEdges C i z).ncard
    · obtain ⟨u, hu, -, hnext⟩ := exists_target_of_three_edges T hX hP hm hD h2 hr b h3
      obtain ⟨u', hu', hR₀⟩ := hnext i' b' z' hs hR
      have h3' := three_le_ncard_of_mem_region T hX hP hm hD h2 hs hR h3
      exact side_mem_region_congr T₀
        (hcomp hz ⟨hu, fun j j' h e => absurd e (hnot2 h3 j j' h)⟩
          ((T₀.isNormal.side_mem_iff i b u).1 (connectedComponentIn_nonempty_iff.1 ⟨_, hR₀⟩).1))
        (hcomp hz' ⟨hu', fun j j' h e => absurd e (hnot2 h3' j j' h)⟩
          ((T₀.isNormal.side_mem_iff i' b' u').1 (connectedComponentIn_subset _ _ hR₀).1)) hR₀
    · have h3' : ¬ 3 ≤ (D.meetingEdges C i' z').ncard := fun h => h3 <|
        three_le_ncard_of_mem_region T hX hP hm hD h2 (Ne.symm hs)
          ((connectedComponentIn_eq hR).subset hyR) h
      obtain ⟨j, k, hjk, he⟩ := htwo hz h3
      obtain ⟨l, l', hll, he'⟩ := htwo hz' h3'
      have hface : ∀ l ∈ D.meetingEdges C i' z', D.edgeFace i' b' l = D.edgeFace i b j ∨
          D.edgeFace i' b' l = D.edgeFace i b k := fun l hl =>
        T.edgeFace_eq_or_of_mem_region hX hP hm hD h2 (he.ge (Or.inl rfl)) (he.ge (Or.inr rfl)) hjk
          he.subset hR hs hl
      have hne' : D.edgeFace i' b' l ≠ D.edgeFace i' b' l' := fun h =>
        hll (hD.edgeFace_injective i' b' h)
      obtain ⟨p, p', hpp, hp, hpj, hpk⟩ : ∃ p p', p ≠ p' ∧
          D.meetingEdges C i' z' = {p, p'} ∧ D.edgeFace i b j = D.edgeFace i' b' p ∧
          D.edgeFace i b k = D.edgeFace i' b' p' := by
        rcases hface l (he'.ge (Or.inl rfl)) with e | e <;>
          rcases hface l' (he'.ge (Or.inr rfl)) with e' | e'
        · exact absurd (e.trans e'.symm) hne'
        · exact ⟨l, l', hll, he', e.symm, e'.symm⟩
        · exact ⟨l', l, hll.symm, he'.trans (pair_comm _ _), e'.symm, e.symm⟩
        · exact absurd (e.trans e'.symm) hne'
      exact side_mem_region_congr T₀
        (by
          rw [connectedComponentIn_eq ((hτ i z).2 j k hjk he) |>.symm]
          exact mem_connectedComponentIn (hmem hz))
        (by
          rw [connectedComponentIn_eq ((hτ i' z').2 p p' hpp hp) |>.symm]
          exact mem_connectedComponentIn (hmem hz'))
        (hpart _ (hchord hjk he) _ (hchord hpp hp) b b' ⟨Ne.symm hs, hpj, hpk⟩)
  · intro i j z z' θ θ' φ φ' hI hlt hθ hθ' hφ hφ'
    have hz := connectedComponentIn_nonempty_iff.1 ⟨_, hθ⟩
    have hz' := connectedComponentIn_nonempty_iff.1 ⟨_, hθ'⟩
    refine (le_or_component_eq_of_meetingEdges T T₀ hX hD hI hlt hθ hθ' (hτ i z).1 (hτ i z').1
      (huniq hz (hτ i z) (hτ i z')) hφ hφ').imp_right fun e => ?_
    exact e ▸ mem_connectedComponentIn (hmem hz')

end SkeinStructure.Guts.DiscSystem.ThinPosition

end
