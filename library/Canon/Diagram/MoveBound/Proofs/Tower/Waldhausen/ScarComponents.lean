/-
A bounded compressing disc off scars in a list with several components.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.ScarDisc
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.RimComponents

/-!
# A compressing disc off scars, component by component

A closed curve of the boundary that shows a compression lies in one component.  Numbers of the
component continued by zeros are numbers of the list with the same surface, and an essential disc
of a component is one of the whole.

## Main results

* `LowDimensionalTopology.Tower.isEssentialDisc_image_component`: the disc of a component.
* `LowDimensionalTopology.Tower.exists_numbers_of_component`: numbers of a component.
* `LowDimensionalTopology.Tower.exists_disc_off_scars_of_compressible`: the disc in any list.
-/

open Set Function Topology
open Canon Manifold3
open NormalSurface NormalSurfaces NormalSurfaces.Haken
open NormalSurfaces.Retriangulate NormalSurfaces.Haken.Hierarchy TetrahedralGluing

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **An essential disc of an open and closed part is one of the whole.** -/
theorem isEssentialDisc_image_component {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsOpenEmbedding f) (hcl : IsClosed (range f))
    (hb : ∀ x, f x ∈ TopManifold.boundary 3 Y ↔ x ∈ TopManifold.boundary 3 X) {D : Set X}
    (hD : IsEssentialDisc D) : IsEssentialDisc (f '' D) := by
  obtain ⟨⟨j, hj, rfl, hjb⟩, hno⟩ := hD
  refine ⟨⟨f ∘ j, hf.isEmbedding.comp hj, range_comp f j, ?_⟩, fun ⟨g, hg, hgC⟩ => hno ?_⟩
  · rw [← hjb]
    ext z
    exact hb (j z)
  -- the disc in the boundary stays in the part
  have hball : IsPreconnected (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).isPreconnected
  have := Subtype.preconnectedSpace hball
  have hin : ∀ z, (g z).1 ∈ range f := fun z =>
    (isPreconnected_range (continuous_subtype_val.comp hg.continuous)).subset_isClopen
      ⟨hcl, hf.isOpen_range⟩ ⟨(g ⟨1, by simp⟩).1, ⟨_, rfl⟩, by
        have h1 : g ⟨1, by simp⟩ ∈ Subtype.val ⁻¹' (f '' range j) :=
          hgC ▸ mem_image_of_mem g (by simp)
        exact image_subset_range f _ h1⟩ ⟨z, rfl⟩
  choose g' hg' using hin
  have hg'b : ∀ z, g' z ∈ TopManifold.boundary 3 X := fun z => (hb _).1 (by rw [hg']; exact (g z).2)
  let G : Metric.closedBall (0 : ℂ) 1 → TopManifold.boundary 3 X := fun z => ⟨g' z, hg'b z⟩
  have hGc : Continuous G := by
    refine Continuous.subtype_mk (hf.isEmbedding.continuous_iff.2 ?_) _
    rw [show f ∘ g' = fun z => (g z).1 from funext hg']
    exact continuous_subtype_val.comp hg.continuous
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine ⟨G, IsEmbedding.of_comp (g := fun p : TopManifold.boundary 3 X => f p.1) hGc
    (hf.continuous.comp continuous_subtype_val) ?_, ?_⟩
  · rw [show (fun p : TopManifold.boundary 3 X => f p.1) ∘ G = fun z => (g z).1 from funext hg']
    exact IsEmbedding.subtypeVal.comp hg
  · ext p
    refine ⟨fun ⟨z, hz, hzp⟩ => ?_, fun hp => ?_⟩
    · have h1 : g z ∈ Subtype.val ⁻¹' (f '' range j) := hgC ▸ mem_image_of_mem g hz
      rw [mem_preimage, ← hg', hf.injective.mem_set_image] at h1
      exact hzp ▸ h1
    · obtain ⟨z, hz, hzp⟩ : (⟨f p.1, (hb _).2 p.2⟩ : TopManifold.boundary 3 Y) ∈
          g '' {z | ‖(z : ℂ)‖ = 1} := hgC.symm ▸ mem_image_of_mem f hp
      exact ⟨z, hz, Subtype.ext (hf.injective ((hg' z).trans (congrArg Subtype.val hzp)))⟩

variable {d : ℕ × List (List ℕ)} {l : List ℕ}

/-- **Numbers of a component continued by zeros** are numbers of the list with the same
surface. -/
theorem exists_numbers_of_component (hd : IsTetrahedronList d) (hl : l ∈ d.2)
    {V' : Fin (tetraList (componentList d l)).length → Fin 4 → Fin (d.1 + 1)}
    (hV' : ∀ (t : Fin (tetraList (componentList d l)).length) (b : Fin 4),
      cornerLabel (tetraList (componentList d l)) t b = V' t b)
    {y' : Fin (tetraList (componentList d l)).length × Fin 10 → ℕ} (hy' : IsLabelledNumbers V' y')
    {B : ℕ} (hB : ∀ i, y' i ≤ B) :
    ∃ (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1))
      (y : Fin (tetraList d).length × Fin 10 → ℕ),
      (∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b) ∧
      IsLabelledNumbers V y ∧ (∀ i, y i ≤ B) ∧
      flatSet V y = inclusion (tetrahedraSpace_componentList_subset hl) ''
        (flatSet (d := componentList d l) V' y') := by
  classical
  obtain ⟨V, hV, hVinj, hVrange, hmem, -⟩ := exists_memberLabels hd
  have hidx : ∀ t : Fin (tetraList (componentList d l)).length, ∃ u : Fin (tetraList d).length,
      (tetraList d)[(u : ℕ)] = (tetraList (componentList d l))[(t : ℕ)] := fun t => by
    obtain ⟨k, hk, hkt⟩ := mem_tetraList.1 (List.getElem_mem t.isLt)
    obtain ⟨u, hu, hu'⟩ := List.mem_iff_getElem.1
      (mem_tetraList.2 ⟨k, mem_of_mem_componentList hl hk, hkt⟩ :
        (tetraList (componentList d l))[(t : ℕ)] ∈ tetraList d)
    exact ⟨⟨u, hu⟩, hu'⟩
  choose ι hι using hidx
  have hιinj : Injective ι := fun t t' h => Fin.ext
    ((nodup_tetraList (componentList d l)).getElem_inj_iff.1 (by rw [← hι, ← hι, h]))
  have hVι : ∀ t, V (ι t) = V' t := fun t => funext fun b => Fin.ext (by
    rw [← hV, ← hV', cornerLabel, cornerLabel, List.getD_eq_getElem _ _ (ι t).isLt,
      List.getD_eq_getElem _ _ t.isLt, hι])
  let y : Fin (tetraList d).length × Fin 10 → ℕ := fun p =>
    if h : ∃ t, ι t = p.1 then y' (h.choose, p.2) else 0
  have hin : ∀ t k, y (ι t, k) = y' (t, k) := fun t k => by
    have h : ∃ t', ι t' = ι t := ⟨t, rfl⟩
    simp only [y, dif_pos h, hιinj h.choose_spec]
  have hout : ∀ u, (¬ ∃ t, ι t = u) → ∀ k, y (u, k) = 0 := fun u hu k => dif_neg hu
  -- a tetrahedron with a label of the component is in it
  have hclosed : ∀ t u b c, V' t b = V u c → ∃ t', ι t' = u := fun t u b c hbc => by
    obtain ⟨k, hk, hkt⟩ :=
      mem_tetraList.1 (List.getElem_mem (l := tetraList (componentList d l)) t.isLt)
    obtain ⟨m, hm, hmu⟩ := mem_tetraList.1 (List.getElem_mem (l := tetraList d) u.isLt)
    have hlabel : ∀ (L : List (List ℕ)) (i : ℕ) (hi : i < L.length) (n : ℕ) (k : List ℕ)
        (b : Fin 4) (v : ℕ), sortLabels n k = L[i] → L[i].length = 4 → cornerLabel L i b = v →
          v ∈ k := fun L i hi n k b v hk h4 hv => by
      rw [← hv, cornerLabel, List.getD_eq_getElem _ _ hi,
        List.getD_eq_getElem _ _ (by rw [h4]; exact b.isLt)]
      refine (mem_sortLabels (n := n)).1 ?_ |>.2
      rw [hk]
      exact List.getElem_mem _
    obtain ⟨-, -, -, -, -, h4, -⟩ := exists_cornerLabels hd
    have h1 : (V' t b : ℕ) ∈ k := hlabel _ t t.isLt _ k b _ hkt
      (by rw [← hι]; exact h4 (ι t)) (hV' t b)
    have h2 : (V u c : ℕ) ∈ m := hlabel _ u u.isLt _ m c _ hmu (h4 u) (hV u c)
    have hme : m ∈ (componentList d l).2 := (mem_componentList_iff hl).2
      (((mem_componentList_iff hl).1 hk).tail ⟨hm, sharesLabel_iff.2 ⟨_, h1, hbc ▸ h2⟩⟩)
    obtain ⟨i, hi, hiu⟩ := List.mem_iff_getElem.1
      (mem_tetraList.2 ⟨m, hme, hmu⟩ : (tetraList d)[(u : ℕ)] ∈ tetraList (componentList d l))
    exact ⟨⟨i, hi⟩, Fin.ext ((nodup_tetraList d).getElem_inj_iff.1 ((hι ⟨i, hi⟩).trans hiu))⟩
  have hgaps : ∀ t b c, edgeGaps y (ι t) b c = edgeGaps y' t b c := fun t b c => by
    simp [edgeGaps, edgeCount, arcSum, hin]
  have hband : ∀ t, flatBand y (ι t) {0} = flatBand y' t {0} := fun t => by
    ext z
    simp [flatBand, discLevel, cornerLevel, squareLevel, edgeGaps, edgeCount, arcSum, hin]
  refine ⟨V, y, hV, ⟨⟨fun u => ?_, fun u k hk => ?_⟩, hVinj, hVrange,
    fun t u b c b' c' hb hc => ?_⟩, fun i => ?_, ?_⟩
  · by_cases hu : ∃ t, ι t = u
    · obtain ⟨t, rfl⟩ := hu
      simpa [hin] using hy'.numbers.compatible t
    · simp [hout u hu]
  · by_cases hu : ∃ t, ι t = u
    · obtain ⟨t, rfl⟩ := hu
      rw [hin]
      exact hy'.numbers.octagon t k hk
    · exact hout u hu k
  · by_cases ht : ∃ t', ι t' = t
    · obtain ⟨t', rfl⟩ := ht
      obtain ⟨u', rfl⟩ := hclosed t' u b b' (by rw [← hVι]; exact hb)
      rw [hgaps, hgaps]
      exact hy'.edgeGaps_eq t' u' b c b' c' (by rw [← hVι, ← hVι]; exact hb)
        (by rw [← hVι, ← hVι]; exact hc)
    · have hu : ¬ ∃ u', ι u' = u := fun ⟨u', hu'⟩ => ht
        (hclosed u' t b' b (by rw [← hVι, hu']; exact hb.symm))
      rcases eq_or_ne b c with rfl | hbc
      · obtain rfl : b' = c' := hVinj u (hb.symm.trans hc)
        rw [edgeGaps_self, edgeGaps_self]
      · have hbc' : b' ≠ c' := fun e => hbc (hVinj t (hb.trans (e ▸ hc.symm)))
        simp [edgeGaps, edgeCount, arcSum, hbc, hbc', hout t ht, hout u hu]
  · by_cases hi : ∃ t, ι t = i.1
    · simpa [y, dif_pos hi] using hB _
    · exact (hout i.1 hi i.2).trans_le (Nat.zero_le B)
  · ext p
    constructor
    · rintro ⟨u, z, hz, hzp⟩
      obtain ⟨t, rfl⟩ : ∃ t, ι t = u := by
        by_contra hu
        obtain ⟨k, j, hj, -⟩ := hz
        simp [hout u hu] at hj
      have hzp' : placeMap V' t z = (p : Fin (d.1 + 1) → ℝ) := by
        rw [← hzp]
        exact funext fun v => by simp [placeMap, hVι]
      obtain ⟨V₁, hV₁, -, -, -, hsp⟩ := exists_memberLabels (isTetrahedronList_componentList hd hl)
      obtain rfl : V₁ = V' :=
        funext fun t => funext fun b => Fin.ext ((hV₁ t b).symm.trans (hV' t b))
      exact ⟨⟨p.1, (hsp _).2 ⟨t, z, hzp'⟩⟩, ⟨t, z, hband t ▸ hz, hzp'⟩, rfl⟩
    · rintro ⟨q, ⟨t, z, hz, hzq⟩, rfl⟩
      exact ⟨ι t, z, (hband t).symm ▸ hz, hzq ▸ funext fun v => by simp [placeMap, hVι]⟩

/-- **A bounded compressing disc off scars in any list.** -/
theorem exists_disc_off_scars_of_compressible (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d))
    (hno : ∀ (x : tetrahedraSpace d) (g : FundamentalGroup (tetrahedraSpace d) x),
      g * g = 1 → g = 1)
    {G : Finset (Finset (Fin (d.1 + 1)))} (hG : IsScarring d G)
    (hcomp : ¬ Canon.IsPi1Injective (manifoldBoundary 3 (tetrahedraSpace d))) :
    ∃ (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1))
      (y : Fin (tetraList d).length × Fin 10 → ℕ),
      (∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b) ∧
      IsLabelledNumbers V y ∧ (∀ i, y i ≤ 2 ^ (20 * ((tetraList d).length + 1))) ∧
      IsEssentialDisc (flatSet V y) ∧ Canon.IsProperlyEmbeddedSurface (flatSet V y) ∧
      Disjoint (flatSet V y) (scarSet d G) := by
  classical
  obtain ⟨p, hp⟩ := not_forall.1 hcomp
  obtain ⟨l, hl, -, hpl⟩ := exists_mem_componentsList p.1.2
  obtain ⟨hi, hcl⟩ := isOpenEmbedding_inclusion_componentList hl
  set i := inclusion (tetrahedraSpace_componentList_subset hl)
  have hd' := isTetrahedronList_componentList hd hl
  have : Nonempty (tetrahedraSpace (componentList d l)) := ⟨⟨_, hpl⟩⟩
  have hX' : IsOrientableManifold 3 (tetrahedraSpace (componentList d l)) :=
    hX.of_isOpenEmbedding hi
  have : ConnectedSpace (tetrahedraSpace (componentList d l)) :=
    isConnected_iff_connectedSpace.1
      (isConnected_componentList (ne_nil_and_le_of_isTetrahedronList hd) hl)
  have hno' : ∀ (x : tetrahedraSpace (componentList d l)) (g : FundamentalGroup _ x),
      g * g = 1 → g = 1 := fun x g hg => injective_map_inclusion_componentList hl x (by
    rw [map_one]
    exact hno _ _ (by rw [← map_mul, hg, map_one]))
  -- the compression lies in the component
  have hcomp' : ¬ Canon.IsPi1Injective (manifoldBoundary 3 (tetrahedraSpace (componentList d l))) :=
    fun hinj => by
      obtain ⟨γ, hγp, hγ, hnull⟩ := exists_circleMap_of_not_injective _ hp
      obtain ⟨z, ⟨H⟩⟩ := hnull
      have hin : ∀ q, H q ∈ range i := fun q =>
        (isPreconnected_range H.continuous).subset_isClopen ⟨hcl, hi.isOpen_range⟩
          ⟨_, ⟨(0, 1), rfl⟩, by
            rw [H.apply_zero]
            exact ⟨⟨_, hpl⟩, Subtype.ext (congrArg (fun q => q.1.1) hγp).symm⟩⟩ ⟨q, rfl⟩
      choose H' hH' using hin
      have hH'c : Continuous H' := hi.isEmbedding.continuous_iff.2 (by
        rw [show i ∘ H' = H from funext hH']
        exact H.continuous)
      have hval : ∀ t, i (H' (0, t)) = (γ t).1 := fun t => (hH' (0, t)).trans (H.apply_zero t)
      let γ' : C(Circle, manifoldBoundary 3 (tetrahedraSpace (componentList d l))) :=
        ⟨fun t => ⟨H' (0, t), (mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 3) hi _).1
          (by rw [hval]; exact (γ t).2)⟩, (hH'c.comp (by fun_prop)).subtype_mk _⟩
      let j : C(manifoldBoundary 3 (tetrahedraSpace (componentList d l)),
          manifoldBoundary 3 (tetrahedraSpace d)) :=
        ⟨fun q => ⟨i q.1, (mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 3) hi q.1).2 q.2⟩,
          (hi.continuous.comp continuous_subtype_val).subtype_mk _⟩
      refine hγ ?_
      have h := (nullhomotopic_of_injective _ γ' (hinj _)
        ⟨H' (1, 1), ⟨{
          toFun := H'
          continuous_toFun := hH'c
          map_zero_left := fun t => rfl
          map_one_left := fun t => hi.injective (by
            show i (H' (1, t)) = i (H' (1, 1))
            rw [hH', hH', H.apply_one, H.apply_one]
            rfl) }⟩⟩).comp_right j
      rwa [show j.comp γ' = γ from ContinuousMap.ext fun t => Subtype.ext (hval t)] at h
  -- the scars of the component
  let G' : Finset (Finset (Fin ((componentList d l).1 + 1))) :=
    G.filter fun s => ∃ m ∈ (componentList d l).2, ∀ v ∈ s, (v : ℕ) ∈ m
  have hscar : scarSet (componentList d l) G' = i ⁻¹' scarSet d G := by
    ext q
    refine ⟨fun ⟨s, hs, hqs⟩ => ⟨s, (Finset.mem_filter.1 hs).1, hqs⟩, fun ⟨s, hs, hqs⟩ => ?_⟩
    obtain ⟨m, hm, hsm⟩ := hG.exists_member s hs
    refine ⟨s, Finset.mem_filter.2 ⟨hs, m, mem_componentList_of_mem_closedFace hl hm q.2 ?_, hsm⟩,
      hqs⟩
    obtain ⟨_, -, hq1, -⟩ := mem_iUnion₂.1 q.2
    exact ⟨hq1, fun v hv => not_not.1 fun h => hv
      (Finset.mem_filter.2 ⟨Finset.mem_univ v, hsm v (hqs v h)⟩)⟩
  have hG' : IsScarring (componentList d l) G' := by
    refine ⟨fun s hs => hG.card_le s (Finset.mem_filter.1 hs).1,
      fun s hs => (Finset.mem_filter.1 hs).2, fun q hq => ?_, ?_⟩
    · exact (mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 3) hi q).1
        (hG.subset_boundary (hscar ▸ hq :))
    obtain ⟨n, E, hEc, hEd, hEp, hEU⟩ := hG.exists_parts
    let j : manifoldBoundary 3 (tetrahedraSpace (componentList d l)) →
        manifoldBoundary 3 (tetrahedraSpace d) := fun q =>
      ⟨i q.1, (mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 3) hi q.1).2 q.2⟩
    have hjc : Continuous j := (hi.continuous.comp continuous_subtype_val).subtype_mk _
    have hj : IsOpenEmbedding j := by
      refine ⟨IsEmbedding.of_comp (g := fun q : manifoldBoundary 3 (tetrahedraSpace d) => q.1) hjc
        continuous_subtype_val (hi.isEmbedding.comp IsEmbedding.subtypeVal), ?_⟩
      have : range j = Subtype.val ⁻¹' range i := by
        ext q
        refine ⟨fun ⟨u, hu⟩ => ⟨u.1, congrArg Subtype.val hu⟩, fun ⟨u, hu⟩ => ?_⟩
        exact ⟨⟨u, (mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 3) hi u).1
          (hu ▸ q.2 :)⟩, Subtype.ext hu⟩
      exact this ▸ hi.isOpen_range.preimage continuous_subtype_val
    have hside : ∀ k, E k ⊆ range j ∨ Disjoint (E k) (range j) := fun k => by
      refine (hEp k).subset_or_disjoint ⟨?_, hj.isOpen_range⟩
      have : range j = Subtype.val ⁻¹' range i := by
        ext q
        refine ⟨fun ⟨u, hu⟩ => ⟨u.1, congrArg Subtype.val hu⟩, fun ⟨u, hu⟩ => ?_⟩
        exact ⟨⟨u, (mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 3) hi u).1
          (hu ▸ q.2 :)⟩, Subtype.ext hu⟩
      exact this ▸ hcl.preimage continuous_subtype_val
    -- only the parts in the component remain
    let A := Finset.univ.filter fun k => E k ⊆ range j
    refine ⟨A.card, fun k => j ⁻¹' E (A.equivFin.symm k).1, fun k => (hEc _).preimage hjc,
      fun k k' hkk' => (hEd fun e => hkk' (A.equivFin.symm.injective (Subtype.ext e))).preimage j,
      fun k => (hEp _).preimage hj (Finset.mem_filter.1 (A.equivFin.symm k).2).2, ?_⟩
    have e : Subtype.val ⁻¹' scarSet (componentList d l) G' = ⋃ k, j ⁻¹' E k := by
      rw [hscar, ← preimage_iUnion, ← hEU]
      rfl
    rw [e]
    ext q
    simp only [mem_iUnion, mem_preimage]
    refine ⟨fun ⟨k, hk⟩ => ?_, fun ⟨k, hk⟩ => ⟨_, hk⟩⟩
    have hkA : k ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ k,
      (hside k).resolve_right fun h => disjoint_left.1 h hk (mem_range_self q)⟩
    exact ⟨A.equivFin ⟨k, hkA⟩, by rwa [Equiv.symm_apply_apply]⟩
  obtain ⟨V', y', hV', hy', hle, hess, hsurf, hdisj⟩ :=
    exists_disc_off_scars hd' hX' hno' hG' hcomp'
  have ht : (tetraList (componentList d l)).length ≤ (tetraList d).length := by
    refine (nodup_tetraList _).subperm (fun q hq => ?_) |>.length_le
    obtain ⟨k, hk, hkq⟩ := mem_tetraList.1 hq
    exact mem_tetraList.2 ⟨k, mem_of_mem_componentList hl hk, hkq⟩
  obtain ⟨V, y, hV, hy, hB, himg⟩ := exists_numbers_of_component hd hl hV' hy' fun q =>
    (hle q).trans (Nat.pow_le_pow_right two_pos (by omega :
      20 * ((tetraList (componentList d l)).length + 1) ≤ 20 * ((tetraList d).length + 1)))
  refine ⟨V, y, hV, hy, hB, himg ▸ isEssentialDisc_image_component hi hcl (fun q => ?_) hess,
    himg ▸ hsurf.image_isOpenEmbedding hi ⟨hi.isEmbedding, hcl⟩, himg ▸ ?_⟩
  · rw [(TopManifold.IsTopologicalManifold.ofOther hX.1).boundary_eq_other,
      (TopManifold.IsTopologicalManifold.ofOther hX'.1).boundary_eq_other]
    exact mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 3) hi q
  · rw [disjoint_image_left, ← hscar]
    exact hdisj

end LowDimensionalTopology.Tower
