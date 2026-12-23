/-
A list cut along a disc off scars, with the new scars.
-/
import Canon.Bridge.Proofs.Manifold3.TwoSided
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.CutProducer
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.DiscBand
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.ScarComponents
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Manifold3.Hierarchy.Proofs.First.EdgeSides
import Canon.Manifold3.Hierarchy.Proofs.First.SimplyConnectedTwoSided
import Canon.Manifold3.Hierarchy.Proofs.StageSound

/-!
# The cut along a disc off scars

An irreducible list in space is cut along a flat essential disc off its scars.  The retriangulated
rest is again an orientable irreducible list in space, discs retreat into it, and the old scars
with the two sides of the band are its scars.

## Main results

* `LowDimensionalTopology.Tower.exists_mem_flatSet_of_mem_band`: a face off the discs is off the bands.
* `LowDimensionalTopology.Tower.exists_discCut`: the band of a disc.
* `LowDimensionalTopology.Tower.exists_scarring_cut`: the scars of the cut.
* `LowDimensionalTopology.Tower.exists_scarCut`: the cut list.
-/

open Set Function Topology
open Canon Manifold3 NormalSurface NormalSurfaces NormalSurfaces.Haken
open NormalSurfaces.Retriangulate NormalSurfaces.Haken.Hierarchy

noncomputable section

namespace LowDimensionalTopology.Tower

variable {d : ℕ × List (List ℕ)} {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {y : Fin (tetraList d).length × Fin 10 → ℕ}

/-- A point of the space with support in a closed band shares it with a point of the discs. -/
theorem exists_mem_flatSet_of_mem_band
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (hd : IsTetrahedronList d) (hy : IsLabelledNumbers V y) {p : tetrahedraSpace d}
    (hp : (p : Fin (d.1 + 1) → ℝ) ∈ placedBand V y {r | |r| ≤ 1 / 4}) :
    ∃ q ∈ flatSet V y, ∀ i, (q : Fin (d.1 + 1) → ℝ) i ≠ 0 → (p : Fin (d.1 + 1) → ℝ) i ≠ 0 := by
  classical
  obtain ⟨t, z, ⟨k, j, hj, hr⟩, hzp⟩ := mem_iUnion.1 hp
  obtain ⟨V', hV', hinj, -, -, hsp⟩ := exists_memberLabels hd
  obtain rfl : V' = V := funext fun t => funext fun b =>
    Fin.ext ((hV' t b).symm.trans (hV t b))
  have hs := hy.numbers.isFlatCoordinates.isLevelSplit (t, false) k
  have hbnd : |discLevel y t k z - (j + 1)| ≤ 1 / 4 := hr
  rw [abs_le, discLevel_eq_sum] at hbnd
  have hj1 : (j : ℝ) + 1 ≤ y (t, k.castLE (by norm_num)) := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hz1 : ∑ b, (z : Fin 4 → ℝ) b = 1 := z.2.2
  change placeMap V' t z = (p : Fin (d.1 + 1) → ℝ) at hzp
  -- corners of the support on either side
  obtain ⟨b, hb, hbz⟩ : ∃ b ∈ separatedCorners k, (z : Fin 4 → ℝ) b ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h : ∑ b, (z : Fin 4 → ℝ) b * ((y (t, k.castLE (by norm_num)) : ℝ) + 1) ≤
        ∑ b, (z : Fin 4 → ℝ) b * discWeight y t k b := Finset.sum_le_sum fun b _ => by
      by_cases hbk : b ∈ separatedCorners k
      · simp [hcon b hbk]
      · exact mul_le_mul_of_nonneg_left (hs.le b hbk) (z.2.1 b)
    rw [← Finset.sum_mul, hz1, one_mul] at h
    linarith
  obtain ⟨c, hc, hcz⟩ : ∃ c ∉ separatedCorners k, (z : Fin 4 → ℝ) c ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h : ∑ b, (z : Fin 4 → ℝ) b * discWeight y t k b ≤ 0 :=
      Finset.sum_nonpos fun b _ => by
        by_cases hbk : b ∈ separatedCorners k
        · exact mul_nonpos_of_nonneg_of_nonpos (z.2.1 b) (hs.nonpos b hbk)
        · simp [hcon b hbk]
    linarith
  have hwb : discWeight y t k b ≤ 0 := hs.nonpos b hb
  have hwc : (y (t, k.castLE (by norm_num)) : ℝ) + 1 ≤ discWeight y t k c := hs.le c hc
  -- the point of their edge on the disc
  set s := ((j : ℝ) + 1 - discWeight y t k b) / (discWeight y t k c - discWeight y t k b) with hsdef
  have hden : 0 < discWeight y t k c - discWeight y t k b := by linarith
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hden.le
  have hs1 : s ≤ 1 := (div_le_one hden).2 (by linarith)
  let u : stdSimplex ℝ (Fin 4) :=
    ⟨(1 - s) • Pi.single b 1 + s • Pi.single c 1, (convex_stdSimplex ℝ (Fin 4))
      (single_mem_stdSimplex ℝ b) (single_mem_stdSimplex ℝ c) (by linarith) hs0 (by ring)⟩
  have hu : u ∈ flatPiece y t k j := by
    rw [mem_flatPiece_iff]
    show discLevel y t k ((1 - s) • Pi.single b 1 + s • Pi.single c 1) = _
    rw [discLevel_segment, discLevel_eq_sum]
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    rw [hsdef]
    field_simp
    ring
  refine ⟨⟨placeMap V' t u, (hsp _).2 ⟨t, u, rfl⟩⟩, ⟨t, u, ⟨k, j, hj, by
    rw [mem_flatPiece_iff.1 hu]; simp⟩, rfl⟩, fun i hi => ?_⟩
  have hat : ∀ (v : Fin 4 → ℝ) a, placeMap V' t v (V' t a) = v a := fun v a => by
    simp only [placeMap, LinearMap.coe_sum, LinearMap.coe_smulRight, Finset.sum_apply,
      LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, (hinj t).eq_iff]
    simp
  obtain ⟨a, ha, rfl⟩ : ∃ a, (u : Fin 4 → ℝ) a ≠ 0 ∧ V' t a = i := by
    by_contra hcon
    push Not at hcon
    refine hi ?_
    simp only [placeMap, LinearMap.coe_sum, LinearMap.coe_smulRight, Finset.sum_apply,
      LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : (u : Fin 4 → ℝ) a = 0
    · simp [ha]
    · simp [Ne.symm (hcon a ha)]
  have hab : a = b ∨ a = c := by
    by_contra hcon
    rw [not_or] at hcon
    refine ha ?_
    show ((1 - s) • Pi.single b (1 : ℝ) + s • Pi.single c 1 : Fin 4 → ℝ) a = 0
    simp [hcon.1, hcon.2]
  rw [← hzp, hat]
  rcases hab with rfl | rfl
  exacts [hbz, hcz]

/-- **The band of a disc.**  A flat essential disc has a collar whose open band is the open flat
band and whose closed band is the closed one; what it leaves is an orientable manifold. -/
theorem exists_discCut (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d))
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (hy : IsLabelledNumbers V y) (hess : IsEssentialDisc (flatSet V y))
    (hS : Canon.IsProperlyEmbeddedSurface (flatSet V y)) :
    ∃ C : TwoSidedCut (tetrahedraSpace d), C.surface = flatSet V y ∧
      IsCutAlong C.surface (cutOff C) ∧
      cutOff C = Subtype.val ⁻¹' cutComplement V y ∧
      Subtype.val '' cutOff C = cutComplement V y ∧
      (∀ p : tetrahedraSpace d,
        p ∈ closedBand C ↔ (p : Fin (d.1 + 1) → ℝ) ∈ placedBand V y {r | |r| ≤ 1 / 4}) ∧
      IsOrientableManifold 3 (cutOff C) ∧
      ∃ j : Metric.closedBall (0 : ℂ) 1 ≃ₜ C.surface,
        ∀ z, (j z : tetrahedraSpace d) ∈ manifoldBoundary 3 (tetrahedraSpace d) ↔
          ‖(z : ℂ)‖ = 1 := by
  have := hX.1.t2Space
  have : CompactSpace (tetrahedraSpace d) := compactSpace_tetrahedraSpace
  obtain ⟨f, hf, hrange, hfb⟩ := hess.1
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  let j : Metric.closedBall (0 : ℂ) 1 ≃ₜ flatSet V y :=
    hf.toHomeomorph.trans (Homeomorph.setCongr hrange)
  have : ContractibleSpace (flatSet V y) := j.symm.contractibleSpace
  obtain ⟨ν, hν⟩ := exists_isEdgeSideChoice_of_isTwoSided hd hV hy
    (isTwoSided_of_simplyConnected hX.1 hS.isClosed.isCompact hS).toManifold3
  obtain ⟨hlist, horient, -, -, -, C, hC, hcut, himg⟩ := exists_flatStage hd hX hV hy hν
  have hoff : cutOff C = Subtype.val ⁻¹' cutComplement V y := by
    rw [← himg, preimage_image_eq _ Subtype.val_injective]
    rfl
  obtain ⟨hneg, hsmall, -, -⟩ := band_symm_small (c := 1 / 4) (by norm_num)
  -- the open band
  have hopen : ∀ p : tetrahedraSpace d, p ∈ C.collar '' (univ ×ˢ Ioo (-1) 1) ↔
      (p : Fin (d.1 + 1) → ℝ) ∈ placedBand V y {r | |r| < 1 / 4} := fun p => by
    rw [show p ∈ C.collar '' (univ ×ˢ Ioo (-1) 1) ↔ p ∉ cutOff C from not_not.symm, hoff,
      mem_preimage]
    obtain ⟨V', hV', -, -, -, hsp⟩ := exists_memberLabels hd
    obtain rfl : V' = V := funext fun t => funext fun b =>
      Fin.ext ((hV' t b).symm.trans (hV t b))
    constructor
    · intro hp
      obtain ⟨t, z, hz⟩ := (hsp _).1 p.2
      by_contra hb
      exact hp (mem_iUnion.2 ⟨t, z, fun h => hb (mem_iUnion.2 ⟨t, z, h, hz⟩), hz⟩)
    · intro hb hp
      obtain ⟨t, z, hz, hzp⟩ := mem_iUnion.1 hp
      obtain ⟨u, z', hz', he⟩ := mem_iUnion.1 hb
      exact hz ((hy.mem_flatBand_iff hneg hsmall (he.trans hzp.symm)).2 hz')
  have hband : ∀ p : tetrahedraSpace d,
      p ∈ closedBand C ↔ (p : Fin (d.1 + 1) → ℝ) ∈ placedBand V y {r | |r| ≤ 1 / 4} := by
    have hle : closedBand C ⊆ Subtype.val ⁻¹' placedBand V y {r | |r| ≤ 1 / 4} := by
      rw [closedBand, show (univ : Set C.surface) ×ˢ Icc (-1 : ℝ) 1 =
        closure (univ ×ˢ Ioo (-1) 1) by rw [closure_prod_eq, closure_univ,
          closure_Ioo (by norm_num)]]
      refine (image_closure_subset_closure_image C.isOpenEmbedding.continuous).trans
        (closure_minimal (fun p hp => ?_)
          (isCompact_placedBand_le.isClosed.preimage continuous_subtype_val))
      obtain ⟨t, z, ⟨k, i, hi, hr⟩, he⟩ := mem_iUnion.1 ((hopen p).1 hp)
      exact mem_iUnion.2 ⟨t, z, ⟨k, i, hi, le_of_lt (show |_| < (1 : ℝ) / 4 from hr)⟩, he⟩
    refine fun p => ⟨fun hp => hle hp, fun hp => ?_⟩
    obtain ⟨t, z, hz, he⟩ := mem_iUnion.1 hp
    obtain ⟨V', hV', -, -, -, hsp⟩ := exists_memberLabels hd
    obtain rfl : V' = V := funext fun t => funext fun b =>
      Fin.ext ((hV' t b).symm.trans (hV t b))
    let g : stdSimplex ℝ (Fin 4) → tetrahedraSpace d := fun v =>
      ⟨placeMap V' t v, (hsp _).2 ⟨t, v, rfl⟩⟩
    have hg : Continuous g := ((placeMap V' t).continuous_of_finiteDimensional.comp
      continuous_subtype_val).subtype_mk _
    obtain rfl : g z = p := Subtype.ext he
    refine (closure_minimal ?_ (isClosed_closedBand C))
      (image_closure_subset_closure_image hg
        (mem_image_of_mem g (flatBand_subset_closure hy.numbers t hz)))
    rintro _ ⟨v, hv, rfl⟩
    exact image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)
      ((hopen (g v)).2 (mem_iUnion.2 ⟨t, v, hv, rfl⟩))
  obtain ⟨e⟩ := IsLabelledNumbers.nonempty_homeomorph_cutList hV hy
  refine ⟨C, hC, hcut, hoff, himg, hband,
    horient.of_homeomorph (e.trans ((IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr himg)).symm), j.trans (Homeomorph.setCongr hC.symm), fun z => ?_⟩
  rw [← (TopManifold.IsTopologicalManifold.ofOther hX.1).boundary_eq_other]
  exact Set.ext_iff.1 hfb z

/-- **The scars of the cut.**  Read through a retriangulation of the cut, the old scars off a disc
and the two sides of its band are scars. -/
theorem exists_scarring_cut (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d)) {G : Finset (Finset (Fin (d.1 + 1)))}
    (hG : IsScarring d G)
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (hy : IsLabelledNumbers V y) (hdisj : Disjoint (flatSet V y) (scarSet d G))
    {C : TwoSidedCut (tetrahedraSpace d)}
    (hband : ∀ p : tetrahedraSpace d,
      p ∈ closedBand C ↔ (p : Fin (d.1 + 1) → ℝ) ∈ placedBand V y {r | |r| ≤ 1 / 4})
    (j : Metric.closedBall (0 : ℂ) 1 ≃ₜ C.surface)
    (hj : ∀ z, (j z : tetrahedraSpace d) ∈ manifoldBoundary 3 (tetrahedraSpace d) ↔
      ‖(z : ℂ)‖ = 1)
    {d' : ℕ × List (List ℕ)} (hcutM : IsTopologicalManifoldWithBoundary 3 (tetrahedraSpace d'))
    {L q : (Fin (d'.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}
    (h : tetrahedraSpace d' ≃ₜ cutOff C)
    (hsupp : ∀ (p : tetrahedraSpace d') (S : Finset (Fin (d.1 + 1))),
      (∀ i ∉ S, ((h p : tetrahedraSpace d) : Fin (d.1 + 1) → ℝ) i = 0) ↔
        ∀ v, (p : Fin (d'.1 + 1) → ℝ) v ≠ 0 → ∀ i ∉ S, L (Pi.single v 1) i = 0)
    (hq : ∀ p : tetrahedraSpace d', (q p ∈ placedBand V y {0} ↔
        ((h p : tetrahedraSpace d) : Fin (d.1 + 1) → ℝ) ∈ placedBand V y {r | |r| ≤ 1 / 4}) ∧
      (q p ∈ placedBand V y {0} ↔
        ∀ v, (p : Fin (d'.1 + 1) → ℝ) v ≠ 0 → q (Pi.single v 1) ∈ placedBand V y {0})) :
    ∃ G', IsScarring d' G' ∧ ∀ p, p ∈ scarSet d' G' ↔
      q p ∈ placedBand V y {0} ∨ ((h p : tetrahedraSpace d) : Fin (d.1 + 1) → ℝ) ∈
        Subtype.val '' scarSet d G := by
  classical
  have hM := hX.1
  have := hM.t2Space
  have : CompactSpace (tetrahedraSpace d) := compactSpace_tetrahedraSpace
  have hbd : ∀ p, p ∈ manifoldBoundary 3 (tetrahedraSpace d') ↔
      h p ∈ manifoldBoundary 3 (cutOff C) := fun p =>
    (mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 3) h.isOpenEmbedding p).symm
  -- the scars are off the closed band
  have hoffband : ∀ p ∈ scarSet d G, p ∉ closedBand C := fun p ⟨s, hs, hps⟩ hpb => by
    obtain ⟨u, hu, hus⟩ := exists_mem_flatSet_of_mem_band hV hd hy ((hband p).1 hpb)
    exact disjoint_left.1 hdisj hu ⟨s, hs, fun i hi => hps i (hus i hi)⟩
  -- the sides and the old scars
  let K : Set (tetrahedraSpace d) := bandSide C 1 ∪ bandSide C (-1) ∪ scarSet d G
  have hqside : ∀ p : tetrahedraSpace d', q p ∈ placedBand V y {0} ↔
      (h p : tetrahedraSpace d) ∈ bandSide C 1 ∪ bandSide C (-1) := fun p => by
    rw [(hq p).1, ← hband, ← closedBand_inter_cutOff]
    exact ⟨fun hp => ⟨hp, (h p).2⟩, fun hp => hp.1⟩
  have hscar : ∀ p : tetrahedraSpace d', ((h p : tetrahedraSpace d) : Fin (d.1 + 1) → ℝ) ∈
      Subtype.val '' scarSet d G ↔ (h p : tetrahedraSpace d) ∈ scarSet d G := fun p =>
    Subtype.val_injective.mem_set_image
  have hKbd : ∀ p : tetrahedraSpace d', (h p : tetrahedraSpace d) ∈ K →
      p ∈ manifoldBoundary 3 (tetrahedraSpace d') := fun p hp => by
    rw [hbd, mem_manifoldBoundary_cutOff C hM]
    exact hp.imp id fun hp => hG.subset_boundary hp
  let B : Finset (Fin (d'.1 + 1)) :=
    Finset.univ.filter fun v => q (Pi.single v 1) ∈ placedBand V y {0}
  let Bs : Finset (Fin (d.1 + 1)) → Finset (Fin (d'.1 + 1)) := fun s =>
    Finset.univ.filter fun v => ∀ i ∉ s, L (Pi.single v 1) i = 0
  let G' : Finset (Finset (Fin (d'.1 + 1))) := Finset.univ.filter fun s' =>
    s'.card ≤ 3 ∧ (∃ l ∈ d'.2, ∀ v ∈ s', (v : ℕ) ∈ l) ∧ (s' ⊆ B ∨ ∃ s ∈ G, s' ⊆ Bs s)
  have hset : ∀ p, p ∈ scarSet d' G' ↔ (h p : tetrahedraSpace d) ∈ K := fun p => by
    constructor
    · rintro ⟨s', hs', hps⟩
      obtain ⟨-, -, hB | ⟨s, hs, hBs⟩⟩ := (Finset.mem_filter.1 hs').2
      · exact Or.inl ((hqside p).1 ((hq p).2.2 fun v hv =>
          (Finset.mem_filter.1 (hB (hps v hv))).2))
      · refine Or.inr ⟨s, hs, fun i hi => by_contra fun his => hi ?_⟩
        exact (hsupp p s).2 (fun v hv => (Finset.mem_filter.1 (hBs (hps v hv))).2) i his
    · intro hp
      obtain ⟨s₃, hs₃, hps₃⟩ := exists_three_of_mem_boundary hcutM (hKbd p hp)
      let s' : Finset (Fin (d'.1 + 1)) :=
        Finset.univ.filter fun v => (p : Fin (d'.1 + 1) → ℝ) v ≠ 0
      have hcard : s'.card ≤ 3 :=
        (Finset.card_le_card fun v hv => hps₃ v (Finset.mem_filter.1 hv).2).trans hs₃
      obtain ⟨l, hl, -, hl0⟩ := mem_iUnion₂.1 p.2
      refine ⟨s', Finset.mem_filter.2 ⟨Finset.mem_univ _, hcard, ⟨l, hl, fun v hv =>
        (Finset.mem_filter.1 (by_contra fun hvl => (Finset.mem_filter.1 hv).2 (hl0 v hvl))).2⟩,
        ?_⟩, fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩
      rcases hp with hp | ⟨s, hs, hps⟩
      · exact Or.inl fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (hq p).2.1 ((hqside p).2 hp) v (Finset.mem_filter.1 hv).2⟩
      · exact Or.inr ⟨s, hs, fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (hsupp p s).1 (fun i hi => not_not.1 fun hne => hi (hps i hne)) v
            (Finset.mem_filter.1 hv).2⟩⟩
  refine ⟨G', ⟨fun s hs => (Finset.mem_filter.1 hs).2.1, fun s hs => (Finset.mem_filter.1 hs).2.2.1,
    fun p hp => hKbd p ((hset p).1 hp), ?_⟩, fun p => ?_⟩
  · obtain ⟨n, E, hEc, hEd, hEp, hEU⟩ := hG.exists_parts
    let b : manifoldBoundary 3 (tetrahedraSpace d') ≃ₜ manifoldBoundary 3 (cutOff C) :=
      h.subtype fun p => hbd p
    let F : Fin n ⊕ Bool → Set (tetrahedraSpace d) :=
      Sum.elim (fun k => Subtype.val '' E k) fun β => bandSide C (bif β then 1 else -1)
    have hσ : ∀ β : Bool, (bif β then (1 : ℝ) else -1) = 1 ∨ (bif β then (1 : ℝ) else -1) = -1 :=
      fun β => by cases β <;> simp
    have hEsub : ∀ k, Subtype.val '' E k ⊆ scarSet d G := fun k => by
      rintro _ ⟨p, hp, rfl⟩
      exact hEU.superset (mem_iUnion.2 ⟨k, hp⟩)
    have hside : ∀ β : Bool, bandSide C (bif β then 1 else -1) ⊆ closedBand C := fun β =>
      image_mono (prod_mono subset_rfl (singleton_subset_iff.2 (by cases β <;> norm_num)))
    have hFc : ∀ a, IsClosed (F a) := fun a => by
      rcases a with k | β
      · exact isClosed_manifoldBoundary.isClosedEmbedding_subtypeVal.isClosedMap _ (hEc k)
      · have := isCompact_iff_compactSpace.1 C.isCompact
        exact ((isCompact_univ.prod isCompact_singleton).image
          C.isOpenEmbedding.continuous).isClosed
    have hFd : Pairwise (Disjoint on F) := by
      rintro (k | β) (k' | β') hne
      · exact disjoint_image_of_injective Subtype.val_injective (hEd fun e => hne (congrArg _ e))
      · exact disjoint_left.2 fun x hx hx' => hoffband x (hEsub k hx) (hside β' hx')
      · exact disjoint_left.2 fun x hx hx' => hoffband x (hEsub k' hx') (hside β hx)
      · refine disjoint_left.2 fun x hx hx' => ?_
        obtain ⟨q₁, ⟨-, h₁⟩, rfl⟩ := hx
        obtain ⟨q₂, ⟨-, h₂⟩, e⟩ := hx'
        rw [C.isOpenEmbedding.injective e] at h₂
        rw [mem_singleton_iff] at h₁ h₂
        have hne' : β ≠ β' := fun e => hne (congrArg Sum.inr e)
        cases β <;> cases β' <;>
          first
            | exact hne' rfl
            | norm_num [h₁] at h₂
    let T : Fin n ⊕ Bool → Set (manifoldBoundary 3 (cutOff C)) := fun a =>
      {p | ((p.1 : cutOff C) : tetrahedraSpace d) ∈ F a}
    have hFp : ∀ a, HasPushNhds (T a) := by
      rintro (k | β)
      · exact hasPushNhds_cutOff C hM (hEp k) fun p hp => hoffband _ (hEsub k ⟨p, hp, rfl⟩)
      · exact hasPushNhds_bandSide C hM j hj (hσ β)
    let ε := (Fintype.equivFin (Fin n ⊕ Bool)).symm
    refine ⟨_, fun a => b ⁻¹' T (ε a), fun a => ?_,
      fun a a' haa' => ((hFd fun e => haa' (ε.injective e)).preimage fun p :
        manifoldBoundary 3 (tetrahedraSpace d') => (((b p).1 : cutOff C) : tetrahedraSpace d)),
      fun a => (hFp (ε a)).preimage b.isOpenEmbedding fun p _ => b.surjective p, ?_⟩
    · exact (hFc (ε a)).preimage ((continuous_subtype_val.comp continuous_subtype_val).comp
        b.continuous)
    · ext p
      rw [mem_preimage, hset, mem_iUnion]
      constructor
      · rintro ((hp | hp) | hp)
        · refine ⟨ε.symm (Sum.inr true), ?_⟩
          show _ ∈ F (ε (ε.symm (Sum.inr true)))
          rw [ε.apply_symm_apply]
          exact hp
        · refine ⟨ε.symm (Sum.inr false), ?_⟩
          show _ ∈ F (ε (ε.symm (Sum.inr false)))
          rw [ε.apply_symm_apply]
          exact hp
        · obtain ⟨k, hk⟩ := mem_iUnion.1
            (hEU.subset (show (⟨_, hG.subset_boundary hp⟩ :
              manifoldBoundary 3 (tetrahedraSpace d)) ∈ Subtype.val ⁻¹' scarSet d G from hp))
          refine ⟨ε.symm (Sum.inl k), ?_⟩
          show _ ∈ F (ε (ε.symm (Sum.inl k)))
          rw [ε.apply_symm_apply]
          exact ⟨_, hk, rfl⟩
      · rintro ⟨a, ha⟩
        have ha' : (h p.1 : tetrahedraSpace d) ∈ F (ε a) := ha
        generalize ε a = i at ha'
        rcases i with k | β
        · exact Or.inr (hEsub k ha')
        · cases β
          exacts [Or.inl (Or.inr ha'), Or.inl (Or.inl ha')]
  · rw [hset, hqside, hscar]
    rfl

/-- **The cut list.**  An irreducible list in space cut along a flat essential disc off its scars
is again such a list, by a linear map, discs retreat into it, and the sides of the band are added
to its scars. -/
theorem exists_scarCut (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d))
    (hirr : Manifold3.IsIrreducible (tetrahedraSpace d))
    {e : tetrahedraSpace d → EuclideanSpace ℝ (Fin 3)} (he : IsEmbedding e)
    {G : Finset (Finset (Fin (d.1 + 1)))} (hG : IsScarring d G)
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (hy : IsLabelledNumbers V y) {w : ℕ} (hw : ∀ t, ∑ k : Fin 10, y (t, k) ≤ w)
    (hess : IsEssentialDisc (flatSet V y))
    (hS : Canon.IsProperlyEmbeddedSurface (flatSet V y))
    (hdisj : Disjoint (flatSet V y) (scarSet d G)) :
    ∃ (φ : tetrahedraSpace (cutChains d y) ≃ₜ cutComplement V y)
      (L q : (Fin ((cutChains d y).1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ)
      (G' : Finset (Finset (Fin ((cutChains d y).1 + 1)))),
      (∀ v, L (Pi.single v 1) = centreOf
        (IsCellListing.labelFace (cutCells d (coordinateList y)) (keyPoint (d.1 + 1)) v)) ∧
      IsTetrahedronList (cutChains d y) ∧
      (tetraList (cutChains d y)).length ≤ 1400 * ((tetraList d).length * (w + 1) ^ 7) ∧
      (cutChains d y).1 ≤ 5600 * ((tetraList d).length * (w + 1) ^ 7) ∧
      (∀ p, (φ p : Fin (d.1 + 1) → ℝ) = L p) ∧
      (∀ l ∈ (cutChains d y).2, ∃ t, ∀ v : Fin ((cutChains d y).1 + 1), (v : ℕ) ∈ l →
        L (Pi.single v 1) ∈ placeMap V t '' stdSimplex ℝ (Fin 4)) ∧
      (∀ (p : tetrahedraSpace (cutChains d y)) (S : Finset (Fin (d.1 + 1))),
        (∀ i ∉ S, (φ p : Fin (d.1 + 1) → ℝ) i = 0) ↔
          ∀ v, (p : Fin ((cutChains d y).1 + 1) → ℝ) v ≠ 0 → ∀ i ∉ S, L (Pi.single v 1) i = 0) ∧
      IsOrientableManifold 3 (tetrahedraSpace (cutChains d y)) ∧
      Manifold3.IsIrreducible (tetrahedraSpace (cutChains d y)) ∧
      (∃ e' : tetrahedraSpace (cutChains d y) → EuclideanSpace ℝ (Fin 3), IsEmbedding e') ∧
      IsCutAlong (flatSet V y)
        (Subtype.val ⁻¹' cutComplement V y : Set (tetrahedraSpace d)) ∧
      Canon.Chartwise.DiscsRetreat univ
        (Subtype.val ⁻¹' cutComplement V y : Set (tetrahedraSpace d)) ∧
      IsScarring (cutChains d y) G' ∧
      (∀ p, p ∈ scarSet (cutChains d y) G' ↔ q p ∈ placedBand V y {0} ∨
        (φ p : Fin (d.1 + 1) → ℝ) ∈ Subtype.val '' scarSet d G) ∧
      (∀ p : tetrahedraSpace (cutChains d y), q p ∈ placedBand V y {0} ↔
        (φ p : Fin (d.1 + 1) → ℝ) ∈ placedBand V y {r | |r| ≤ 1 / 4}) ∧
      (∀ z ∈ placedBand V y {0}, (tetrahedraSpace (cutChains d y) ∩ q ⁻¹' {z}).ncard = 2) := by
  obtain ⟨φ, L, q, hcentre, hd', hlen, hlab, hφ, hmem, hsupp, -, -, -, htwo, -, -, hqband⟩ :=
    exists_chainList_retriangulation hV hy hw
  obtain ⟨C, hC, hcut, hoff, himg, hband, horient, j, hj⟩ := exists_discCut hd hX hV hy hess hS
  let k : cutOff C ≃ₜ cutComplement V y :=
    (IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr himg)
  let h : tetrahedraSpace (cutChains d y) ≃ₜ cutOff C := φ.trans k.symm
  have hh : ∀ p, ((h p : tetrahedraSpace d) : Fin (d.1 + 1) → ℝ) = φ p := fun p =>
    congrArg Subtype.val (k.apply_symm_apply (φ p))
  have hX' : IsOrientableManifold 3 (tetrahedraSpace (cutChains d y)) :=
    horient.of_homeomorph h.symm
  obtain ⟨G', hG', hscar⟩ := exists_scarring_cut hd hX hG hV hy hdisj hband j hj hX'.1 (L := L)
    (q := q) h (fun p S => by rw [hh]; exact hsupp p S) fun p => by rw [hh]; exact hqband p
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace C.surface := j.symm.contractibleSpace
  have : PreconnectedSpace C.surface := inferInstance
  refine ⟨φ, L, q, G', hcentre, hd', hlen, hlab, hφ, hmem, hsupp, hX', ?_,
    ⟨fun p => e (h p), he.comp (IsEmbedding.subtypeVal.comp h.isEmbedding)⟩,
    hC ▸ hoff ▸ hcut, hoff ▸ discsRetreat_cutOff C hX.1, hG', fun p => hh p ▸ hscar p,
    fun p => (hqband p).1, htwo⟩
  refine (isIrreducible_cutOff C hX.1 hirr (isPreconnected_iff_preconnectedSpace.2 inferInstance)
    ⟨j ⟨1, by simp⟩, (j ⟨1, by simp⟩).2, (hj _).2 (by simp)⟩).of_isOpenEmbedding_of_isClosed_range
      h.isOpenEmbedding ?_
  rw [h.surjective.range_eq]
  exact isClosed_univ

end LowDimensionalTopology.Tower
