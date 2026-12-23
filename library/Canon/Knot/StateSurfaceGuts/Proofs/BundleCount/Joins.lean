/-
Strips of one ball on the same faces are joined inside a submanifold that realises the chords.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Alternating.Count
import Canon.Knot.StateSurfaceGuts.Proofs.Alternating.Regions
import Canon.Knot.StateSurfaceGuts.Proofs.Alternating.StripPairs
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realises

/-!
# Joined strips

In a normal fibred submanifold that realises the chords of a prime system the region at a facial
chord holds the gap of the chord, and partners lie in one region.  So it holds the parabolic part,
and two strips of one ball on the same two faces are joined in it off the discs.

## Main results

* `SkeinStructure.Guts.DiscSystem.parabolic_subset_of_realises`
* `SkeinStructure.Guts.DiscSystem.joinedIn_of_stripFaces_eq`
-/

open Set Topology Metric Manifold3
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type} [TopologicalSpace X] [T2Space X] {P C : Set X} {m : ℕ} {D : DiscSystem P m}

omit [T2Space X] in
/-- A component of a section lies, beside the disc, in one region. -/
theorem side_mem_region (hC : D.IsNormalFibred C) {i : Fin m} (b : Bool)
    {z w : closedBall (0 : ℂ) 1} (hz : z ∈ D.middleTrace C i)
    (hw : w ∈ connectedComponentIn (D.middleTrace C i) z) :
    D.side i b w ∈ D.region C (D.side i b z) := by
  refine (isPreconnected_connectedComponentIn.image _
    (continuous_side i b).continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ (mem_connectedComponentIn hz)) ?_ (mem_image_of_mem _ hw)
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨(hC.side_mem_iff i b v).2 (connectedComponentIn_subset _ _ hv),
    (slab_mem_cut_iff _ _).2 (by cases b <;> simp [height])⟩

omit [T2Space X] in
/-- The regions at the gaps hold them, and those at gaps with the same faces agree. -/
theorem exists_region_of_realises (hX : IsPared P) (hP : IsIncompressiblePair P) (hm : 0 < m)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) (hC : D.IsNormalFibred C) (hr : Realises D C) :
    ∃ x : (Σ i, Fin (D.sides i)) → Bool → X,
      (∀ s b, D.sideGap s.1 b s.2 ⊆ D.region C (x s b)) ∧
      ∀ s b s' b', D.gapFaces s.1 b s.2 = D.gapFaces s'.1 b' s'.2 →
        x s' b' ∈ D.region C (x s b) := by
  obtain ⟨a, hedge, hswap, hgap, hpart, -⟩ := hr
  let c : ∀ s : Σ i, Fin (D.sides i), D.Chord := fun s =>
    ⟨s.1, s.2, (D.nextSlot s).2, hD.ne_nextSlot s.2⟩
  have hc : ∀ s, c s ∈ D.chords := fun s => mem_chords_of_isFacial hX hP hm hD h2 (Or.inl rfl)
  have hc' : ∀ s, (c s).swap ∈ D.chords := fun s =>
    mem_chords_of_isFacial hX hP hm hD h2 (Or.inr rfl)
  have ha : ∀ c ∈ D.chords, a c ∈ D.middleTrace C c.disc := fun c hc =>
    connectedComponentIn_nonempty_iff.1 ((hedge c hc).1.mono inter_subset_left)
  have hsw : ∀ s b, D.side s.1 b (a (c s).swap) ∈ D.region C (D.side s.1 b (a (c s))) := fun s b =>
    side_mem_region hC b (ha _ (hc s)) (hswap _ (hc s))
  refine ⟨fun s b => D.side s.1 b (a (c s)), fun s b => ?_, fun s b s' b' h => ?_⟩
  · rintro _ ⟨u, rfl⟩
    exact side_mem_region hC b (ha _ (hc s)) (hgap _ (hc s) rfl (mem_range_self u))
  · have hself : ∀ s b, D.side s.1 b (a (c s)) ∈ D.region C (D.side s.1 b (a (c s))) := fun s b =>
      side_mem_region hC b (ha _ (hc s)) (mem_connectedComponentIn (ha _ (hc s)))
    by_cases hne : (s.1, b) = (s'.1, b')
    · obtain ⟨i, j⟩ := s
      obtain ⟨i', j'⟩ := s'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
      have hinj := hD.edgeFace_injective i b
      rcases pair_eq_pair_iff.1 h with ⟨h₁, -⟩ | ⟨h₁, h₂⟩
      · obtain rfl := hinj h₁
        exact hself _ _
      · have e : (c ⟨i, j⟩).swap = c ⟨i, j'⟩ := by
          ext
          · rfl
          · exact heq_of_eq (hinj h₂)
          · exact heq_of_eq (hinj h₁)
        show D.side i b (a (c ⟨i, j'⟩)) ∈ D.region C (D.side i b (a (c ⟨i, j⟩)))
        exact e ▸ hsw ⟨i, j⟩ b
    rcases pair_eq_pair_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact hpart _ (hc s) _ (hc s') b b' ⟨hne, h₁, h₂⟩
    · have h₃ := hpart _ (hc s) _ (hc' s') b b' ⟨hne, h₁, h₂⟩
      have h₄ := hsw s' b'
      have h₅ : D.region C (D.side s.1 b (a (c s))) = D.region C (D.side s'.1 b' (a (c s'))) :=
        (connectedComponentIn_eq h₃).trans (connectedComponentIn_eq h₄).symm
      rw [h₅]
      exact hself _ _

omit [T2Space X] in
/-- **A submanifold that realises the chords holds the parabolic part.** -/
theorem parabolic_subset_of_realises (hX : IsPared P) (hP : IsIncompressiblePair P) (hm : 0 < m)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) (hC : D.IsNormalFibred C) (hr : Realises D C) :
    parabolic P ⊆ C := by
  obtain ⟨x, hx, -⟩ := exists_region_of_realises hX hP hm hD h2 hC hr
  have hpar := disjoint_parabolic_frontier hX hC.isFibred
  -- a connected parabolic set that meets the submanifold lies in it
  have hsub : ∀ S : Set X, IsPreconnected S → S ⊆ parabolic P → (S ∩ C).Nonempty → S ⊆ C := by
    rintro S hS hSP ⟨y, hyS, hyC⟩
    exact (subset_component_of_isPreconnected_parabolic hpar hC.isFibred.1 rfl hS hSP
      ⟨y, hyS, mem_connectedComponentIn hyC⟩).trans (connectedComponentIn_subset _ _)
  have hcut : ∀ u ∈ parabolic P ∩ D.cut, u ∈ C := by
    intro u hu
    obtain ⟨i, b, j, hj, -⟩ := hD.exists_gap_stripFaces hX hu
    have hg : D.side i b (D.gapArc i j 0) ∈ D.sideGap i b j := mem_range_self _
    exact hsub _ isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans inter_subset_left)
      ⟨_, hj hg, (connectedComponentIn_subset _ _ (hx ⟨i, j⟩ b hg)).1⟩ (mem_connectedComponentIn hu)
  intro u hu
  by_cases huc : u ∈ D.cut
  · exact hcut u ⟨hu, huc⟩
  simp only [cut, mem_ofPred_eq, not_forall, not_not] at huc
  obtain ⟨i, ⟨z, t⟩, -, rfl⟩ := huc
  have hline : ∀ r : ℝ, D.slab i (z, r) ∈ parabolic P := fun r =>
    (slab_mem_parabolic_iff i _).2 ((slab_mem_parabolic_iff i _).1 hu :)
  refine hsub _ (isPreconnected_range ((D.isOpenEmbedding_slab i).continuous.comp
    (continuous_const.prodMk continuous_id) : Continuous fun r : ℝ => D.slab i (z, r)))
    (range_subset_iff.2 hline) ⟨D.side i true z, ⟨_, rfl⟩, hcut _ ⟨hline _, ?_⟩⟩ ⟨t, rfl⟩
  exact (slab_mem_cut_iff i _).2 (by simp [height])

/-- **Strips on the same faces are joined** in the balls, inside a submanifold that realises the
chords. -/
theorem joinedIn_of_stripFaces_eq (hX : IsPared P) (hP : IsIncompressiblePair P) (hm : 0 < m)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) (hC : D.IsNormalFibred C) (hr : Realises D C) {u v : X}
    (hu : u ∈ parabolic P ∩ D.cut) (hv : v ∈ parabolic P ∩ D.cut)
    (h : D.stripFaces u = D.stripFaces v) : JoinedIn (C ∩ D.cut) u v := by
  obtain ⟨x, hx, hx'⟩ := exists_region_of_realises hX hP hm hD h2 hC hr
  have hsub := parabolic_subset_of_realises hX hP hm hD h2 hC hr
  have hstrip : ∀ u ∈ parabolic P ∩ D.cut, ∃ s b, D.stripFaces u = D.gapFaces s.1 b s.2 ∧
      u ∈ D.region C (x s b) := by
    intro u hu
    obtain ⟨i, b, j, hj, hf⟩ := hD.exists_gap_stripFaces hX hu
    have hg : D.side i b (D.gapArc i j 0) ∈ D.sideGap i b j := mem_range_self _
    refine ⟨⟨i, j⟩, b, hf, ?_⟩
    rw [region, connectedComponentIn_eq (hx ⟨i, j⟩ b hg)]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (hj hg)
      ((connectedComponentIn_subset _ _).trans (inter_subset_inter_left _ hsub))
      (mem_connectedComponentIn hu)
  obtain ⟨s, b, hs, hus⟩ := hstrip u hu
  obtain ⟨s', b', hs', hvs⟩ := hstrip v hv
  have huv : v ∈ D.region C u := by
    rw [region, ← connectedComponentIn_eq hus,
      connectedComponentIn_eq (hx' s b s' b' (hs.symm.trans (h.trans hs')))]
    exact hvs
  have huC := hsub hu.1
  have hreg : D.region C u ⊆ connectedComponentIn (connectedComponentIn C u ∩ D.cut) u :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn ⟨huC, hu.2⟩) (subset_inter
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn ⟨huC, hu.2⟩)
          ((connectedComponentIn_subset _ _).trans inter_subset_left))
        ((connectedComponentIn_subset _ _).trans inter_subset_right))
  have hmem : u ∈ connectedComponentIn C u ∩ D.cut := ⟨mem_connectedComponentIn huC, hu.2⟩
  exact ((hC.isPathConnected_region hX rfl hmem).joinedIn _ (mem_connectedComponentIn hmem) _
    (hreg huv)).mono ((connectedComponentIn_subset _ _).trans
      (inter_subset_inter_left _ (connectedComponentIn_subset _ _)))

end SkeinStructure.Guts.DiscSystem

end
